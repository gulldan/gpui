//! Cuts lines into words that can be shaped once and then reused in every line.
//!
//! Core Text shapes a whole line, but in most fonts nothing reaches across the space between two
//! words, so the words of a line look the same on their own. [`WordRules`] finds the characters
//! for which this isn't true from the tables of a font: Helvetica, for one, moves an "A" closer to
//! a space before it.

use std::ops::Deref;

use skrifa::{
    GlyphId, GlyphId16, Tag,
    raw::{
        FontRead, ReadError,
        collections::IntSet,
        tables::{
            aat::class,
            gdef::Gdef,
            gpos::{
                CursivePos, Gpos, MarkBasePos, MarkLigPos, MarkMarkPos, PairPos, PositionSubtables,
                ValueRecord,
            },
            gsub::{
                AlternateSubst, Gsub, LigatureSubst, MultipleSubst, ReverseChainSingleSubst,
                SingleSubst, SubstitutionSubtables,
            },
            kern::{self, Kern},
            kerx::{self, Kerx},
            layout::{
                ChainedSequenceContext, ClassDef, CoverageTable, FeatureList, LookupFlag,
                ScriptList, SequenceContext,
            },
            maxp::Maxp,
            morx::{self, LigatureSubtable, Morx},
        },
        types::BigEndian,
    },
};
use unicode_properties::{EmojiStatus, UnicodeEmoji as _};
use unicode_segmentation::UnicodeSegmentation as _;

/// A part of a line that looks the same in every line.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Word<'a> {
    /// A word with the spaces after it, or all emoji up to the next text.
    pub(crate) text: &'a str,
    pub(crate) is_emoji: bool,
}

/// What a font face does to the text around a space.
pub(crate) struct WordRules {
    /// The ordinary characters that the face has glyphs for.
    characters: CharacterSet,
    /// Those of them that look the same after a space and at the start of a line.
    word_starts: CharacterSet,
    /// Whether the face shapes Latin, Greek, Cyrillic and other text by the same rules.
    scripts_agree: bool,
}

impl WordRules {
    /// Reads the rules of a face. `table` returns the table with the given tag, and `glyphs` the
    /// glyphs of characters, 0 for those that the face lacks.
    ///
    /// No character starts a word in a face whose tables can't be read.
    pub(crate) fn new<T: Deref<Target = [u8]>>(
        table: impl Fn([u8; 4]) -> Option<T>,
        glyphs: impl FnOnce(&[u16]) -> Vec<u16>,
    ) -> Self {
        let mut rules = Self {
            characters: CharacterSet::default(),
            word_starts: CharacterSet::default(),
            scripts_agree: scripts_agree(&table).unwrap_or(false),
        };
        let ordinary = (' '..CharacterSet::END).filter(|&character| is_ordinary(character));
        let glyphs = glyphs(
            &ordinary
                .clone()
                .map(|character| character as u16)
                .collect::<Vec<_>>(),
        );
        let glyphs = ordinary.zip(glyphs).filter(|&(_, glyph)| glyph != 0);
        let space = glyphs
            .clone()
            .next()
            .filter(|&(character, _)| character == ' ');
        let tied = space.and_then(|(_, space)| glyphs_tied_to(space.into(), &table).ok());
        for (character, glyph) in glyphs {
            rules.characters.insert(character);
            if tied
                .as_ref()
                .is_some_and(|tied| !tied.contains(glyph.into()))
            {
                rules.word_starts.insert(character);
            }
        }
        rules
    }

    /// Cuts text set in the face into words, or only into text and emoji unless `at_spaces`. Returns
    /// `false` if it has to be shaped with the rest of its line.
    pub(crate) fn split<'a>(
        &self,
        text: &'a str,
        at_spaces: bool,
        mut push: impl FnMut(Word<'a>),
    ) -> bool {
        let mut start = 0;
        let mut ix = 0;
        let mut after_space = false;
        while let Some(character) = text[ix..].chars().next() {
            let is_text = self.characters.contains(character);
            let mut end = ix;
            if !is_text {
                // The digit of a keycap emoji is an ordinary character.
                let before = text[start..ix]
                    .chars()
                    .next_back()
                    .map_or(0, char::len_utf8);
                if text[ix - before..]
                    .graphemes(true)
                    .next()
                    .is_some_and(|grapheme| grapheme.len() > before)
                {
                    ix -= before;
                }
                end = ix
                    + text[ix..]
                        .graphemes(true)
                        .take_while(|grapheme| is_emoji(grapheme))
                        .map(str::len)
                        .sum::<usize>();
                if end == ix {
                    return false;
                }
            }
            let starts_word = at_spaces
                && after_space
                && character != ' '
                && self.word_starts.contains(character);
            if start < ix && (!is_text || starts_word) {
                push(Word {
                    text: &text[start..ix],
                    is_emoji: false,
                });
                start = ix;
            }
            if is_text {
                after_space = character == ' ';
                ix += character.len_utf8();
            } else {
                push(Word {
                    text: &text[start..end],
                    is_emoji: true,
                });
                after_space = false;
                start = end;
                ix = end;
            }
        }
        if start < text.len() {
            push(Word {
                text: &text[start..],
                is_emoji: false,
            });
        }
        true
    }
}

/// Whether the words of a line look the same on their own, as far as Core Text decides about it
/// rather than their fonts.
///
/// Fonts have rules for each script, and none of them reaches from one script into another. A
/// character that all scripts share, such as a digit, belongs to the script of the letter before
/// it, or after it at the start of a line. Brackets also look at what they enclose.
///
/// In the system fonts, the space around a curly quote depends on the character next to it, even if
/// that is in another font, and on whether the line starts with it.
pub(crate) fn words_stand_alone<'a>(
    words: impl Iterator<Item = (Word<'a>, &'a WordRules)> + Clone,
) -> bool {
    let mut follows_space = false;
    let mut rest = words.clone().peekable();
    while let Some((word, _)) = rest.next() {
        if word.text.starts_with(is_quote) && !follows_space
            || word.text.ends_with(is_quote) && rest.peek().is_some()
        {
            return false;
        }
        follows_space = word.text.ends_with(' ');
    }
    let mut scripts = words.clone().flat_map(|(word, _)| {
        let emoji = word.is_emoji.then_some(Script::Latin);
        let text = if word.is_emoji { "" } else { word.text };
        emoji.into_iter().chain(text.chars().filter_map(script))
    });
    // Without any letters, characters belong to Latin.
    let first = scripts.next().unwrap_or(Script::Latin);
    let is_mixed = scripts.any(|script| script != first);
    if !is_mixed && first == Script::Latin {
        return true;
    }
    let mut before = None;
    for (word, rules) in words.filter(|(word, _)| !word.is_emoji) {
        let mut letters = word.text.chars().filter_map(script);
        let first = letters.next();
        if first.is_none() && !rules.scripts_agree {
            return false;
        }
        if is_mixed {
            let starts_with_letter = word.text.chars().next().and_then(script).is_some();
            if word.text.contains(['(', ')', '[', ']', '{', '}'])
                || !starts_with_letter && first.is_some() && before.is_some() && before != first
            {
                return false;
            }
        }
        before = letters.next_back().or(first).or(before);
    }
    true
}

/// Whether a character is a curly quote.
pub(crate) fn is_quote(character: char) -> bool {
    matches!(character, '‘'..='‟')
}

/// The scripts of ordinary letters.
#[derive(Clone, Copy, PartialEq)]
enum Script {
    Latin,
    Greek,
    Cyrillic,
}

/// The script of an ordinary letter. Other ordinary characters belong to that of the text around
/// them.
fn script(character: char) -> Option<Script> {
    match character {
        'A'..='Z'
        | 'a'..='z'
        | 'ª'
        | 'º'
        | 'À'..='Ö'
        | 'Ø'..='ö'
        | 'ø'..='\u{24f}'
        | '\u{1e00}'..='\u{1eff}' => Some(Script::Latin),
        '\u{370}'..='\u{3ff}' | '\u{1f00}'..='\u{1fff}' => Some(Script::Greek),
        '\u{400}'..='\u{52f}' => Some(Script::Cyrillic),
        _ => None,
    }
}

/// Whether a character stands alone and is written from left to right, as Latin, Greek and
/// Cyrillic letters, digits, punctuation and most symbols do.
fn is_ordinary(character: char) -> bool {
    matches!(
        character,
        ' '..='~'
            | '\u{a0}'..='\u{ac}' // Latin, up to the soft hyphen
            | '\u{ae}'..='\u{24f}'
            | '\u{370}'..='\u{373}' // Greek, without its punctuation and Coptic
            | '\u{375}'..='\u{37d}'
            | '\u{37f}'..='\u{384}'
            | '\u{386}'
            | '\u{388}'..='\u{3e1}'
            | '\u{3f0}'..='\u{482}' // Greek and Cyrillic, up to its combining marks
            | '\u{48a}'..='\u{52f}'
            | '\u{1e00}'..='\u{1fff}' // Additional Latin and Greek
            | '\u{2010}'..='\u{2027}' // Punctuation, without brackets
            | '\u{2030}'..='\u{2044}'
            | '\u{2047}'..='\u{205e}'
            | '\u{2070}' // Superscript and subscript digits
            | '\u{2074}'..='\u{207c}'
            | '\u{2080}'..='\u{208c}'
            | '\u{20a0}'..='\u{20c0}' // Currencies
            | '\u{2100}'..='\u{2125}' // Letterlike symbols
            | '\u{2190}'..='\u{22ff}' // Arrows and operators
    )
}

/// Whether `grapheme` is shown as an emoji rather than as text:
/// <https://www.unicode.org/reports/tr51/#Presentation_Style>.
fn is_emoji(grapheme: &str) -> bool {
    let mut characters = grapheme.chars();
    let (Some(base), second) = (characters.next(), characters.next()) else {
        return false;
    };
    let is_shown_as_emoji = match second {
        // Digits, `#` and `*` are emoji only in a keycap.
        Some('\u{fe0f}') => !base.is_ascii() || characters.next() == Some('\u{20e3}'),
        Some('\u{1f3fb}'..='\u{1f3ff}') => true,
        _ => matches!(
            base.emoji_status(),
            EmojiStatus::EmojiPresentation
                | EmojiStatus::EmojiPresentationAndModifierBase
                | EmojiStatus::EmojiPresentationAndEmojiComponent
                | EmojiStatus::EmojiPresentationAndModifierAndEmojiComponent
        ),
    };
    is_shown_as_emoji
        && base.is_emoji_char()
        && grapheme
            .chars()
            .all(|character| character.is_emoji_char_or_emoji_component())
}

/// Ordinary characters, as bits.
struct CharacterSet([u64; Self::END as usize / 64]);

impl CharacterSet {
    const END: char = '\u{2300}';

    fn insert(&mut self, character: char) {
        self.0[character as usize / 64] |= 1 << (character as u32 % 64);
    }

    fn contains(&self, character: char) -> bool {
        self.0
            .get(character as usize / 64)
            .is_some_and(|bits| bits >> (character as u32 % 64) & 1 == 1)
    }
}

impl Default for CharacterSet {
    fn default() -> Self {
        Self([0; Self::END as usize / 64])
    }
}

/// Whether the features of a face hold the same rules for Latin, Greek, Cyrillic and other text.
fn scripts_agree<T: Deref<Target = [u8]>>(
    table: impl Fn([u8; 4]) -> Option<T>,
) -> Result<bool, ReadError> {
    let mut agree = true;
    if let Some(data) = table(*b"GSUB") {
        let gsub = Gsub::read((&*data).into())?;
        agree &= features_agree(
            &gsub.script_list()?,
            &gsub.feature_list()?,
            gsub.feature_variations().is_some(),
        )?;
    }
    if let Some(data) = table(*b"GPOS") {
        let gpos = Gpos::read((&*data).into())?;
        agree &= features_agree(
            &gpos.script_list()?,
            &gpos.feature_list()?,
            gpos.feature_variations().is_some(),
        )?;
    }
    Ok(agree)
}

fn features_agree(
    scripts: &ScriptList,
    features: &FeatureList,
    have_variations: bool,
) -> Result<bool, ReadError> {
    // The features that a script has when the text has no language.
    let script_features = |tag: &[u8; 4]| {
        let record = scripts
            .script_records()
            .iter()
            .find(|record| record.script_tag() == Tag::new(tag))?;
        let script = record.script(scripts.offset_data()).ok()?;
        let language = script.default_lang_sys()?.ok()?;
        let mut indices = vec![language.required_feature_index()];
        indices.extend(language.feature_indices().iter().map(|index| index.get()));
        Some(indices)
    };
    // The same feature can be stored once for every script.
    let same = |a: u16, b: u16| {
        a == b
            || !have_variations
                && features
                    .get(a)
                    .ok()
                    .zip(features.get(b).ok())
                    .is_some_and(|(a, b)| {
                        a.tag == b.tag && a.lookup_list_indices() == b.lookup_list_indices()
                    })
    };
    let fallback = script_features(b"DFLT");
    let latin = script_features(b"latn").or_else(|| fallback.clone());
    Ok([b"DFLT", b"grek", b"cyrl"].into_iter().all(|tag| {
        match (&latin, script_features(tag).or_else(|| fallback.clone())) {
            (Some(latin), Some(other)) => {
                latin.len() == other.len() && latin.iter().zip(&other).all(|(&a, &b)| same(a, b))
            }
            (None, None) => true,
            (Some(_), None) | (None, Some(_)) => false,
        }
    }))
}

/// Finds the glyphs that a face may change or move because of a space before them.
///
/// It takes every rule as if its feature were on, whatever the text around the space, so the
/// features, weights and sizes that an app chooses make no difference.
fn glyphs_tied_to<T: Deref<Target = [u8]>>(
    space: GlyphId,
    table: impl Fn([u8; 4]) -> Option<T>,
) -> Result<IntSet<GlyphId>, ReadError> {
    if table(*b"mort").is_some() {
        return Err(ReadError::MalformedData("obsolete rules"));
    }
    let gsub = table(*b"GSUB");
    let gsub = gsub.as_deref().map(|data| Gsub::read(data.into()));
    let gsub = gsub.transpose()?;
    let gpos = table(*b"GPOS");
    let gpos = gpos.as_deref().map(|data| Gpos::read(data.into()));
    let gpos = gpos.transpose()?;
    let gdef = table(*b"GDEF");
    let gdef = gdef.as_deref().map(|data| Gdef::read(data.into()));
    let classes = gdef.transpose()?.and_then(|gdef| gdef.glyph_class_def());
    let classes = classes.transpose()?;
    let morx = table(*b"morx");
    let morx = morx.as_deref().map(|data| Morx::read(data.into()));
    let morx = morx.transpose()?;
    let kerx = table(*b"kerx");
    let kerx = kerx.as_deref().map(|data| Kerx::read(data.into()));
    let kerx = kerx.transpose()?;
    let kern = table(*b"kern");
    let kern = kern.as_deref().map(|data| Kern::read(data.into()));
    let kern = kern.transpose()?;

    let maxp = table(*b"maxp");
    let maxp = maxp.as_deref().map(|data| Maxp::read(data.into()));

    let mut ties = Ties {
        glyph_count: maxp
            .transpose()?
            .map_or(DELETED_GLYPH, |maxp| maxp.num_glyphs()),
        spaces: IntSet::empty(),
        tied: IntSet::empty(),
        ignores_spaces: false,
        has_tie: false,
    };
    ties.spaces.insert(space);
    // A rule can make a glyph for which there are other rules.
    loop {
        let found = (ties.spaces.len(), ties.tied.len());
        if let Some(gsub) = &gsub {
            ties.follow_gsub(gsub, classes.as_ref())?;
        }
        if let Some(gpos) = &gpos {
            ties.follow_gpos(gpos, classes.as_ref())?;
        }
        if let Some(morx) = &morx {
            ties.follow_morx(morx)?;
        }
        if let Some(kerx) = &kerx {
            ties.follow_kerx(kerx)?;
        }
        if let Some(kern) = &kern {
            ties.follow_kern(kern)?;
        }
        if found == (ties.spaces.len(), ties.tied.len()) {
            return Ok(ties.tied);
        }
    }
}

struct Ties {
    glyph_count: u16,
    /// The glyphs that a space can become.
    spaces: IntSet<GlyphId>,
    /// The glyphs that some rule expects right after one of `spaces`, and those that can become one.
    tied: IntSet<GlyphId>,
    /// Whether the rules of the current lookup reach over spaces.
    ignores_spaces: bool,
    /// Whether the current lookup has a rule that ties glyphs.
    has_tie: bool,
}

/// The glyphs that a rule accepts at one place.
enum Glyphs<'a> {
    One(GlyphId),
    Covered(CoverageTable<'a>),
    Class(&'a ClassDef<'a>, u32),
}

impl Ties {
    fn follow_gsub(&mut self, gsub: &Gsub, classes: Option<&ClassDef>) -> Result<(), ReadError> {
        const UNKNOWN: ReadError = ReadError::MalformedData("unknown substitution");
        for lookup in gsub.lookup_list()?.lookups().iter() {
            let lookup = lookup?;
            let flag = lookup.lookup_flag();
            match lookup.subtables()? {
                SubstitutionSubtables::Single(tables) => {
                    for table in tables.iter() {
                        match table? {
                            SingleSubst::Format1(table) => {
                                for glyph in table.coverage()?.iter() {
                                    let new = glyph
                                        .to_u32()
                                        .wrapping_add_signed(table.delta_glyph_id().into());
                                    self.replace(glyph, GlyphId::new(new & 0xffff));
                                }
                            }
                            SingleSubst::Format2(table) => {
                                let new = table.substitute_glyph_ids().iter();
                                for (glyph, new) in table.coverage()?.iter().zip(new) {
                                    self.replace(glyph, new.get().into());
                                }
                            }
                            _ => return Err(UNKNOWN),
                        }
                    }
                }
                SubstitutionSubtables::Multiple(tables) => {
                    for table in tables.iter() {
                        let MultipleSubst::Format1(table) = table? else {
                            return Err(UNKNOWN);
                        };
                        for (glyph, sequence) in
                            table.coverage()?.iter().zip(table.sequences().iter())
                        {
                            let sequence = sequence?;
                            if sequence.glyph_count() == 0 {
                                return Err(ReadError::MalformedData("deleted glyphs"));
                            }
                            for new in sequence.substitute_glyph_ids() {
                                self.replace(glyph, new.get().into());
                            }
                        }
                    }
                }
                SubstitutionSubtables::Alternate(tables) => {
                    for table in tables.iter() {
                        let AlternateSubst::Format1(table) = table? else {
                            return Err(UNKNOWN);
                        };
                        for (glyph, set) in
                            table.coverage()?.iter().zip(table.alternate_sets().iter())
                        {
                            for new in set?.alternate_glyph_ids() {
                                self.replace(glyph, new.get().into());
                            }
                        }
                    }
                }
                SubstitutionSubtables::Ligature(tables) => {
                    self.start_lookup(flag, classes);
                    for table in tables.iter() {
                        let LigatureSubst::Format1(table) = table? else {
                            return Err(UNKNOWN);
                        };
                        for (first, set) in
                            table.coverage()?.iter().zip(table.ligature_sets().iter())
                        {
                            for ligature in set?.ligatures().iter() {
                                let ligature = ligature?;
                                let new = ligature.ligature_glyph().into();
                                let rest = ligature.component_glyph_ids().iter();
                                let rest = rest.map(|glyph| GlyphId::from(glyph.get()));
                                self.follow(
                                    [first].into_iter().chain(rest.clone()).map(Glyphs::One),
                                );
                                self.replace(first, new);
                                if rest.into_iter().any(|glyph| self.spaces.contains(glyph)) {
                                    self.spaces.insert(new);
                                }
                            }
                        }
                    }
                    self.finish_lookup(flag, classes);
                }
                SubstitutionSubtables::Contextual(tables) => {
                    self.start_lookup(flag, classes);
                    for table in tables.iter() {
                        self.follow_context(&table?)?;
                    }
                    self.finish_lookup(flag, classes);
                }
                SubstitutionSubtables::ChainContextual(tables) => {
                    self.start_lookup(flag, classes);
                    for table in tables.iter() {
                        self.follow_chained_context(&table?)?;
                    }
                    self.finish_lookup(flag, classes);
                }
                SubstitutionSubtables::Reverse(tables) => {
                    self.start_lookup(flag, classes);
                    for table in tables.iter() {
                        let ReverseChainSingleSubst::Format1(table) = table? else {
                            return Err(UNKNOWN);
                        };
                        let new = table.substitute_glyph_ids().iter();
                        for (glyph, new) in table.coverage()?.iter().zip(new) {
                            self.replace(glyph, new.get().into());
                        }
                        let backtrack: Vec<_> = table
                            .backtrack_coverages()
                            .iter()
                            .collect::<Result<_, _>>()?;
                        let lookahead: Vec<_> = table
                            .lookahead_coverages()
                            .iter()
                            .collect::<Result<_, _>>()?;
                        self.follow(
                            backtrack
                                .into_iter()
                                .rev()
                                .chain([table.coverage()?])
                                .chain(lookahead)
                                .map(Glyphs::Covered),
                        );
                    }
                    self.finish_lookup(flag, classes);
                }
                SubstitutionSubtables::EmptyExtension => {}
            }
        }
        Ok(())
    }

    fn follow_gpos(&mut self, gpos: &Gpos, classes: Option<&ClassDef>) -> Result<(), ReadError> {
        const UNKNOWN: ReadError = ReadError::MalformedData("unknown positioning");
        for lookup in gpos.lookup_list()?.lookups().iter() {
            let lookup = lookup?;
            let mut flag = lookup.lookup_flag();
            let subtables = lookup.subtables()?;
            if matches!(
                subtables,
                PositionSubtables::MarkToBase(_)
                    | PositionSubtables::MarkToLig(_)
                    | PositionSubtables::MarkToMark(_)
            ) {
                // A mark reaches over other marks.
                flag = LookupFlag::from_bits_truncate(
                    flag.to_bits() | LookupFlag::IGNORE_MARKS.to_bits(),
                );
            }
            if !matches!(subtables, PositionSubtables::Single(_)) {
                self.start_lookup(flag, classes);
            }
            match subtables {
                PositionSubtables::Single(_) | PositionSubtables::EmptyExtension => {}
                PositionSubtables::Pair(tables) => {
                    for table in tables.iter() {
                        match table? {
                            PairPos::Format1(table) => {
                                let skips_next = !table.value_format2().is_empty();
                                let coverage = table.coverage()?;
                                for (first, pairs) in coverage.iter().zip(table.pair_sets().iter())
                                {
                                    if !self.is_before_tie(first) {
                                        continue;
                                    }
                                    for pair in pairs?.pair_value_records().iter() {
                                        let pair = pair?;
                                        if skips_next || moves(pair.value_record1()) {
                                            self.tied.insert(pair.second_glyph().into());
                                            self.has_tie = true;
                                        }
                                    }
                                }
                            }
                            PairPos::Format2(table) => {
                                let skips_next = !table.value_format2().is_empty();
                                let coverage = table.coverage()?;
                                let (first, second) = (table.class_def1()?, table.class_def2()?);
                                let rows: IntSet<u16> = coverage
                                    .iter()
                                    .filter(|&glyph| self.is_before_tie(glyph))
                                    .map(|glyph| first.get(glyph) as u16)
                                    .collect();
                                for row in rows.iter() {
                                    let row = table.class1_records().get(row.into())?;
                                    for (class, pair) in row.class2_records().iter().enumerate() {
                                        if skips_next || moves(pair?.value_record1()) {
                                            Glyphs::Class(&second, class as u32)
                                                .add_to(&mut self.tied);
                                            self.has_tie = true;
                                        }
                                    }
                                }
                            }
                            _ => return Err(UNKNOWN),
                        }
                    }
                }
                PositionSubtables::Cursive(tables) => {
                    for table in tables.iter() {
                        let CursivePos::Format1(table) = table? else {
                            return Err(UNKNOWN);
                        };
                        self.attach(&table.coverage()?, &table.coverage()?);
                    }
                }
                PositionSubtables::MarkToBase(tables) => {
                    for table in tables.iter() {
                        let MarkBasePos::Format1(table) = table? else {
                            return Err(UNKNOWN);
                        };
                        self.attach(&table.base_coverage()?, &table.mark_coverage()?);
                    }
                }
                PositionSubtables::MarkToLig(tables) => {
                    for table in tables.iter() {
                        let MarkLigPos::Format1(table) = table? else {
                            return Err(UNKNOWN);
                        };
                        self.attach(&table.ligature_coverage()?, &table.mark_coverage()?);
                    }
                }
                PositionSubtables::MarkToMark(tables) => {
                    for table in tables.iter() {
                        let MarkMarkPos::Format1(table) = table? else {
                            return Err(UNKNOWN);
                        };
                        self.attach(&table.mark2_coverage()?, &table.mark1_coverage()?);
                    }
                }
                PositionSubtables::Contextual(tables) => {
                    for table in tables.iter() {
                        self.follow_context(&table?)?;
                    }
                }
                PositionSubtables::ChainContextual(tables) => {
                    for table in tables.iter() {
                        self.follow_chained_context(&table?)?;
                    }
                }
            }
            self.finish_lookup(flag, classes);
        }
        Ok(())
    }

    fn follow_context(&mut self, context: &SequenceContext) -> Result<(), ReadError> {
        match context {
            SequenceContext::Format1(table) => {
                for (first, rules) in table.coverage()?.iter().zip(table.seq_rule_sets().iter()) {
                    let Some(rules) = rules.transpose()? else {
                        continue;
                    };
                    for rule in rules.seq_rules().iter() {
                        self.follow(
                            [Glyphs::One(first)]
                                .into_iter()
                                .chain(glyphs(rule?.input_sequence())),
                        );
                    }
                }
            }
            SequenceContext::Format2(table) => {
                let input = table.class_def()?;
                for (first, rules) in table.class_seq_rule_sets().iter().enumerate() {
                    let Some(rules) = rules.transpose()? else {
                        continue;
                    };
                    for rule in rules.class_seq_rules().iter() {
                        self.follow(
                            [Glyphs::Class(&input, first as u32)]
                                .into_iter()
                                .chain(classes(&input, rule?.input_sequence())),
                        );
                    }
                }
            }
            SequenceContext::Format3(table) => {
                let input: Vec<_> = table.coverages().iter().collect::<Result<_, _>>()?;
                self.follow(input.into_iter().map(Glyphs::Covered));
            }
            _ => return Err(ReadError::MalformedData("unknown context")),
        }
        Ok(())
    }

    fn follow_chained_context(
        &mut self,
        context: &ChainedSequenceContext,
    ) -> Result<(), ReadError> {
        match context {
            ChainedSequenceContext::Format1(table) => {
                for (first, rules) in table
                    .coverage()?
                    .iter()
                    .zip(table.chained_seq_rule_sets().iter())
                {
                    let Some(rules) = rules.transpose()? else {
                        continue;
                    };
                    for rule in rules.chained_seq_rules().iter() {
                        let rule = rule?;
                        self.follow(
                            glyphs(rule.backtrack_sequence())
                                .rev()
                                .chain([Glyphs::One(first)])
                                .chain(glyphs(rule.input_sequence()))
                                .chain(glyphs(rule.lookahead_sequence())),
                        );
                    }
                }
            }
            ChainedSequenceContext::Format2(table) => {
                let backtrack = table.backtrack_class_def()?;
                let input = table.input_class_def()?;
                let lookahead = table.lookahead_class_def()?;
                for (first, rules) in table.chained_class_seq_rule_sets().iter().enumerate() {
                    let Some(rules) = rules.transpose()? else {
                        continue;
                    };
                    for rule in rules.chained_class_seq_rules().iter() {
                        let rule = rule?;
                        self.follow(
                            classes(&backtrack, rule.backtrack_sequence())
                                .rev()
                                .chain([Glyphs::Class(&input, first as u32)])
                                .chain(classes(&input, rule.input_sequence()))
                                .chain(classes(&lookahead, rule.lookahead_sequence())),
                        );
                    }
                }
            }
            ChainedSequenceContext::Format3(table) => {
                let backtrack: Vec<_> = table
                    .backtrack_coverages()
                    .iter()
                    .collect::<Result<_, _>>()?;
                let input: Vec<_> = table.input_coverages().iter().collect::<Result<_, _>>()?;
                let lookahead: Vec<_> = table
                    .lookahead_coverages()
                    .iter()
                    .collect::<Result<_, _>>()?;
                self.follow(
                    backtrack
                        .into_iter()
                        .rev()
                        .chain(input)
                        .chain(lookahead)
                        .map(Glyphs::Covered),
                );
            }
            _ => return Err(ReadError::MalformedData("unknown context")),
        }
        Ok(())
    }

    /// Follows a rule for the glyphs that it expects one after another.
    fn follow<'a>(&mut self, rule: impl Iterator<Item = Glyphs<'a>>) {
        let mut after_space = false;
        for glyphs in rule {
            if after_space {
                glyphs.add_to(&mut self.tied);
                self.has_tie = true;
            }
            after_space =
                self.ignores_spaces || self.spaces.iter().any(|space| glyphs.contains(space));
        }
    }

    /// Whether a rule of the current lookup for `glyph` and the next one can be about the glyph
    /// after a space.
    fn is_before_tie(&self, glyph: GlyphId) -> bool {
        self.ignores_spaces || self.spaces.contains(glyph)
    }

    /// Follows a rule that attaches any glyph of `after` to any one of `before`.
    fn attach(&mut self, before: &CoverageTable, after: &CoverageTable) {
        if self.ignores_spaces || self.spaces.iter().any(|space| before.get(space).is_some()) {
            self.tied.extend(after.iter());
            self.has_tie = true;
        }
    }

    fn replace(&mut self, glyph: GlyphId, new: GlyphId) {
        if self.spaces.contains(glyph) {
            self.spaces.insert(new);
        }
        if self.tied.contains(new) {
            self.tied.insert(glyph);
        }
    }

    /// Starts to read a lookup that has rules for several glyphs. It can ignore glyphs of some
    /// classes, so that its rules reach over them.
    fn start_lookup(&mut self, flag: LookupFlag, classes: Option<&ClassDef>) {
        self.has_tie = false;
        self.ignores_spaces = flag.contains(LookupFlag::IGNORE_BASE_GLYPHS)
            || self.spaces.iter().any(|space| {
                classes.is_some_and(|classes| ignores_class(flag, classes.get(space)))
            });
    }

    /// Ties the glyphs over which the rules after a space reach.
    fn finish_lookup(&mut self, flag: LookupFlag, classes: Option<&ClassDef>) {
        if self.has_tie
            && let Some(classes) = classes
        {
            let ignored = classes
                .iter()
                .filter(|&(_, class)| ignores_class(flag, class))
                .map(|(glyph, _)| glyph);
            self.tied.extend_unsorted(ignored);
        }
    }

    fn follow_morx(&mut self, morx: &Morx) -> Result<(), ReadError> {
        for chain in all(morx.chains().iter(), morx.n_chains())? {
            for subtable in all(chain.subtables().iter(), chain.n_subtables())? {
                match subtable.kind()? {
                    morx::SubtableKind::NonContextual(lookup) => {
                        for glyph in 0..self.glyph_count {
                            match lookup.value(glyph) {
                                Ok(DELETED_GLYPH) => {
                                    return Err(ReadError::MalformedData("deleted glyphs"));
                                }
                                Ok(new) => self.replace(glyph.into(), new.into()),
                                Err(_) => {}
                            }
                        }
                    }
                    morx::SubtableKind::Ligature(table) => {
                        self.check_ligatures(&table)?;
                    }
                    _ => return Err(ReadError::MalformedData("rules for a whole line")),
                }
            }
        }
        Ok(())
    }

    /// Checks that the state machine of a ligature table starts over after a space.
    fn check_ligatures(&self, table: &LigatureSubtable) -> Result<(), ReadError> {
        const SET_COMPONENT: u16 = 0x8000;
        const DONT_ADVANCE: u16 = 0x4000;
        const PERFORM_ACTION: u16 = 0x2000;
        const LAST_ACTION: u32 = 0x8000_0000;
        const TIED: ReadError = ReadError::MalformedData("ligatures around spaces");

        if table
            .ligatures
            .iter()
            .any(|glyph| self.tied.contains(glyph.get().into()))
        {
            return Err(TIED);
        }
        let states = &table.state_table;
        let classes = 0..states.n_classes as u16;
        let spaces: Vec<u16> = self
            .spaces
            .iter()
            .map(|space| states.class(space).unwrap_or(class::OUT_OF_BOUNDS.into()))
            .collect();
        // The states at the start of a text and of a line.
        for class in classes.clone() {
            let (text, line) = (states.entry(0, class)?, states.entry(1, class)?);
            if (text.new_state, text.flags, text.payload.get())
                != (line.new_state, line.flags, line.payload.get())
            {
                return Err(TIED);
            }
        }
        // How many glyphs since the start a state can count on to make ligatures of.
        let mut components = vec![Some(0)];
        let mut reached = vec![0];
        while let Some(state) = reached.pop() {
            for class in classes.clone() {
                let entry = states.entry(state as i32, class)?;
                let mut count = components[state].unwrap_or(0);
                if entry.flags & SET_COMPONENT != 0 {
                    if spaces.contains(&class) {
                        return Err(TIED);
                    }
                    if entry.flags & DONT_ADVANCE == 0 {
                        count += 1;
                    }
                }
                if entry.flags & PERFORM_ACTION != 0 {
                    let used = table
                        .ligature_actions
                        .iter()
                        .skip(entry.payload.get().into())
                        .position(|action| action.get() & LAST_ACTION != 0)
                        .ok_or(ReadError::OutOfBounds)?;
                    count = usize::checked_sub(count, used)
                        .filter(|&count| count > 0)
                        .ok_or(TIED)?;
                }
                let next = entry.new_state as usize;
                if spaces.contains(&class) && entry.flags & DONT_ADVANCE == 0 && next > 1 {
                    return Err(TIED);
                }
                if components.len() <= next {
                    components.resize(next + 1, None);
                }
                if components[next].is_none_or(|known| count < known) {
                    components[next] = Some(count);
                    reached.push(next);
                }
            }
        }
        Ok(())
    }

    fn follow_kerx(&mut self, kerx: &Kerx) -> Result<(), ReadError> {
        for subtable in all(kerx.subtables().iter(), kerx.n_tables())? {
            if subtable.is_cross_stream() || subtable.is_variable() || subtable.tuple_count() > 0 {
                return Err(ReadError::MalformedData("unusual kerning"));
            }
            match subtable.kind()? {
                kerx::SubtableKind::Format0(table) => {
                    self.follow_pairs(table.pairs(), table.n_pairs())?;
                }
                kerx::SubtableKind::Format2(table) => {
                    self.follow_kerning(|left, right| table.kerning(left, right));
                }
                kerx::SubtableKind::Format6(table) => {
                    self.follow_kerning(|left, right| table.kerning(left, right));
                }
                _ => return Err(ReadError::MalformedData("rules for a whole line")),
            }
        }
        Ok(())
    }

    fn follow_kern(&mut self, kern: &Kern) -> Result<(), ReadError> {
        let count = match kern {
            Kern::Ot(table) => table.n_tables().into(),
            Kern::Aat(table) => table.n_tables(),
        };
        for subtable in all(kern.subtables(), count)? {
            if subtable.is_cross_stream() || subtable.is_variable() {
                return Err(ReadError::MalformedData("unusual kerning"));
            }
            match subtable.kind()? {
                kern::SubtableKind::Format0(table) => {
                    self.follow_pairs(table.pairs(), table.n_pairs().into())?;
                }
                kern::SubtableKind::Format1(_) => {
                    return Err(ReadError::MalformedData("rules for a whole line"));
                }
                kern::SubtableKind::Format2(table) => {
                    self.follow_kerning(|left, right| table.kerning(left, right));
                }
                kern::SubtableKind::Format3(table) => {
                    self.follow_kerning(|left, right| table.kerning(left, right));
                }
            }
        }
        Ok(())
    }

    fn follow_pairs(&mut self, pairs: &[kerx::Subtable0Pair], count: u32) -> Result<(), ReadError> {
        if pairs.len() != count as usize {
            return Err(ReadError::OutOfBounds);
        }
        for pair in pairs {
            if pair.value() != 0 && self.spaces.contains(pair.left().into()) {
                self.tied.insert(pair.right().into());
            }
        }
        Ok(())
    }

    fn follow_kerning(&mut self, kerning: impl Fn(GlyphId, GlyphId) -> Option<i32>) {
        for space in self.spaces.iter() {
            for glyph in (0..self.glyph_count).map(GlyphId::from) {
                if kerning(space, glyph).is_some_and(|value| value != 0) {
                    self.tied.insert(glyph);
                }
            }
        }
    }
}

/// Reads all `count` items of a table. The iterators over them just end at data that they can't
/// read.
fn all<T>(
    items: impl Iterator<Item = Result<T, ReadError>>,
    count: u32,
) -> Result<Vec<T>, ReadError> {
    let items = items.take(count as usize).collect::<Result<Vec<_>, _>>()?;
    if items.len() < count as usize {
        return Err(ReadError::OutOfBounds);
    }
    Ok(items)
}

/// The id of a glyph that a rule in `morx` takes out of the text.
const DELETED_GLYPH: u16 = 0xffff;

impl Glyphs<'_> {
    fn contains(&self, glyph: GlyphId) -> bool {
        match self {
            Self::One(one) => *one == glyph,
            Self::Covered(coverage) => coverage.get(glyph).is_some(),
            Self::Class(classes, class) => classes.get(glyph) == *class,
        }
    }

    fn add_to(&self, glyphs: &mut IntSet<GlyphId>) {
        match self {
            Self::One(glyph) => {
                glyphs.insert(*glyph);
            }
            Self::Covered(coverage) => glyphs.extend(coverage.iter()),
            // Class 0 has the glyphs that aren't listed.
            Self::Class(classes, 0) => {
                let mut others = IntSet::all();
                others.remove_all(
                    classes
                        .iter()
                        .filter(|&(_, class)| class != 0)
                        .map(|(glyph, _)| glyph),
                );
                glyphs.union(&others);
            }
            Self::Class(classes, class) => glyphs.extend_unsorted(
                classes
                    .iter()
                    .filter(|(_, other)| other == class)
                    .map(|(glyph, _)| glyph),
            ),
        }
    }
}

fn glyphs<'a>(sequence: &'a [BigEndian<GlyphId16>]) -> impl DoubleEndedIterator<Item = Glyphs<'a>> {
    sequence.iter().map(|glyph| Glyphs::One(glyph.get().into()))
}

fn classes<'a>(
    classes: &'a ClassDef,
    sequence: &'a [BigEndian<u16>],
) -> impl DoubleEndedIterator<Item = Glyphs<'a>> {
    sequence
        .iter()
        .map(|class| Glyphs::Class(classes, class.get().into()))
}

/// Whether a lookup ignores the glyphs of a class: 2 for ligatures and 3 for marks.
fn ignores_class(flag: LookupFlag, class: u32) -> bool {
    match class {
        2 => flag.contains(LookupFlag::IGNORE_LIGATURES),
        3 => {
            flag.contains(LookupFlag::IGNORE_MARKS)
                || flag.contains(LookupFlag::USE_MARK_FILTERING_SET)
                || flag.mark_attachment_class().is_some()
        }
        _ => false,
    }
}

/// Whether a value can move a glyph, also in some weights or sizes only. A pair with a value for its
/// second glyph matters even if it moves nothing, because the next pair starts after that glyph.
fn moves(value: &ValueRecord) -> bool {
    value
        .bytes()
        .is_none_or(|bytes| bytes.iter().any(|&byte| byte != 0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use skrifa::{FontRef, MetadataProvider as _};

    const IBM_PLEX: &[u8] =
        include_bytes!("../../../assets/fonts/ibm-plex-sans/IBMPlexSans-Regular.ttf");
    /// The letters of [`tied_letters`] have the glyphs from 2 on, after the space.
    const SPACE: u16 = 1;
    const A: u16 = 2;
    const B: u16 = 3;
    const C: u16 = 4;
    const D: u16 = 5;
    /// A closer advance.
    const CLOSER: u16 = -10i16 as u16;

    fn ibm_plex() -> WordRules {
        let font = FontRef::new(IBM_PLEX).unwrap();
        let characters = font.charmap();
        WordRules::new(
            |tag| Some(font.table_data(Tag::new(&tag))?.as_bytes()),
            |units| {
                let glyph = |&unit: &u16| characters.map(unit).map_or(0, |glyph| glyph.to_u32());
                units.iter().map(|unit| glyph(unit) as u16).collect()
            },
        )
    }

    /// The words of `text`, with emoji in brackets.
    fn split(rules: &WordRules, text: &str) -> Option<Vec<String>> {
        let mut words = Vec::new();
        let is_split = rules.split(text, true, |word| {
            words.push(if word.is_emoji {
                format!("[{}]", word.text)
            } else {
                word.text.to_string()
            })
        });
        is_split.then_some(words)
    }

    /// The letters that can't start a word in a face with the given tables.
    fn tied_letters(tables: &[(&[u8; 4], Vec<u16>)]) -> String {
        let tables: Vec<_> = tables
            .iter()
            .map(|(tag, table)| {
                let bytes = table.iter().flat_map(|value| value.to_be_bytes());
                (**tag, bytes.collect::<Vec<u8>>())
            })
            .collect();
        let rules = WordRules::new(
            |tag| Some(&*tables.iter().find(|(other, _)| *other == tag)?.1),
            |units| {
                let glyph = |unit| " abcd".encode_utf16().position(|other| other == unit);
                let glyphs = units
                    .iter()
                    .map(|&unit| glyph(unit).map_or(0, |ix| ix as u16 + 1));
                glyphs.collect()
            },
        );
        let is_tied = |letter: &char| !rules.word_starts.contains(*letter);
        "abcd".chars().filter(is_tied).collect()
    }

    /// A `GSUB` or `GPOS` table with one lookup.
    fn lookup(kind: u16, flag: u16, subtable: &[u16]) -> Vec<u16> {
        let mut table = vec![1, 0, 10, 10, 12, 0, 1, 4, kind, flag, 1, 8];
        table.extend(subtable);
        table
    }

    /// The glyphs of a rule for certain pairs, with the values for both glyphs of one.
    fn pair(
        [first, second]: [u16; 2],
        [value, next_value]: [u16; 2],
        next_format: u16,
    ) -> [u16; 13] {
        [
            1,
            12,
            4,
            next_format,
            1,
            18,
            1,
            1,
            first,
            1,
            second,
            value,
            next_value,
        ]
    }

    /// A rule that wants one glyph after another, by coverage.
    fn sequence(glyphs: [u16; 2]) -> [u16; 11] {
        [3, 2, 0, 10, 16, 1, 1, glyphs[0], 1, 1, glyphs[1]]
    }

    #[test]
    fn words_end_after_their_spaces() {
        let rules = ibm_plex();
        for (text, words) in [
            ("", &[][..]),
            ("word", &["word"]),
            ("Hello, world  again ", &["Hello, ", "world  ", "again "]),
            ("  let x", &["  ", "let ", "x"]),
            ("5\u{a0}км до дома", &["5\u{a0}км ", "до ", "дома"]),
            ("Όλα «καλά»", &["Όλα ", "«καλά»"]),
        ] {
            assert_eq!(split(&rules, text).unwrap(), words, "{text:?}");
        }
    }

    #[test]
    fn emoji_are_words_of_their_own() {
        let rules = ibm_plex();
        for (text, words) in [
            ("hi👋", &["hi", "[👋]"][..]),
            ("👋🏽 👩‍👩‍👧‍👦🇯🇵ok", &["[👋🏽]", " ", "[👩‍👩‍👧‍👦🇯🇵]", "ok"]),
            ("press 1️⃣2️⃣ or 12", &["press ", "[1️⃣2️⃣]", " ", "or ", "12"]),
            ("I ❤️ it", &["I ", "[❤️]", " ", "it"]),
            ("🏴󠁧󠁢󠁥󠁮󠁧󠁿", &["[🏴󠁧󠁢󠁥󠁮󠁧󠁿]"]),
        ] {
            assert_eq!(split(&rules, text).unwrap(), words, "{text:?}");
        }
    }

    #[test]
    fn text_that_depends_on_its_line_is_not_split() {
        let rules = ibm_plex();
        for text in [
            "a\tb",
            "a\nb",
            "a\u{2028}b",
            "cafe\u{301}",
            "co\u{ad}operate",
            "a\u{200d}b",
            "a\u{200f}b",
            "\u{feff}a",
            "1\u{20e3}",
            "a ☺ b",
            "a 👋 שלום",
            "a مرحبا",
            "a नमस्ते",
            "a สวัสดี",
            "a 日本",
            "a 한국",
            // The font has no glyph for it.
            "a \u{1f00} \u{2300}",
        ] {
            assert_eq!(split(&rules, text), None, "{text:?}");
        }
    }

    #[test]
    fn words_stand_alone_unless_core_text_looks_past_them() {
        let same = ibm_plex();
        let differs = WordRules {
            scripts_agree: false,
            ..ibm_plex()
        };
        let stand_alone = |runs: &[&str], rules| {
            let mut words = Vec::new();
            for run in runs {
                assert!(same.split(run, true, |word| words.push((word, rules))));
            }
            words_stand_alone(words.into_iter())
        };
        for (runs, agreeing, differing) in [
            (&["it’s 12:30, (isn’t it)? 👋"][..], true, true),
            (&["Привет, мир (да)"], true, true),
            // The digits have the rules of Cyrillic here, and of Latin on their own.
            (&["Привет, 12"], true, false),
            (&["Привет, мир from Αθήνα"], true, true),
            // The quote belongs to Latin here, and to Cyrillic on its own.
            (&["to «миру»"], false, false),
            (&["«миру» to"], true, true),
            (&["to «Mary», миру"], true, true),
            (&["(to) миру"], false, false),
            (&["say “hi”"], true, true),
            (&["“hi” to"], false, false),
            (&["say “", "hi”"], false, false),
            (&["say ", "“hi”"], true, true),
            (&["say “hi”", " to"], false, false),
        ] {
            assert_eq!(stand_alone(runs, &same), agreeing, "{runs:?}");
            assert_eq!(stand_alone(runs, &differs), differing, "{runs:?}");
        }
    }

    #[test]
    fn letters_that_a_font_moves_after_a_space_start_no_word() {
        const NO_BASE_GLYPHS: u16 = 2;
        let classes = |second: u16| {
            let moved = [2, 20, 4, 0, 26, 30, 1, 2, 0, CLOSER];
            let coverage = [1, 1, SPACE];
            let (first, second) = ([2, 0], [1, second, 1, 1]);
            [&moved[..], &coverage, &first, &second].concat()
        };
        for (table, tied, why) in [
            (
                lookup(2, 0, &pair([SPACE, B], [CLOSER, 0], 0)),
                "b",
                "a pair with the space",
            ),
            (
                lookup(2, 0, &pair([A, B], [CLOSER, 0], 0)),
                "",
                "a pair of letters",
            ),
            (
                lookup(2, 0, &pair([SPACE, B], [0, 0], 0)),
                "",
                "a pair that moves nothing",
            ),
            (
                lookup(2, 0, &pair([SPACE, B], [0, 0], 4)),
                "b",
                "a pair that skips the next one",
            ),
            (lookup(2, 0, &classes(C)), "c", "a class of letters"),
            (
                lookup(2, NO_BASE_GLYPHS, &pair([A, B], [CLOSER, 0], 0)),
                "b",
                "a pair around a space",
            ),
            (
                lookup(7, 0, &sequence([SPACE, D])),
                "d",
                "a rule for a sequence",
            ),
            (
                lookup(7, 0, &sequence([D, SPACE])),
                "",
                "a rule for the end of a word",
            ),
            (
                lookup(9, 0, &[1, 8, 1, 0, 0, 0, 0, 0]),
                "abcd",
                "a lookup that can't be read",
            ),
        ] {
            assert_eq!(tied_letters(&[(b"GPOS", table)]), tied, "{why}");
        }
    }

    #[test]
    fn letters_that_a_font_replaces_after_a_space_start_no_word() {
        let single = |from: u16, to: u16| lookup(1, 0, &[2, 8, 1, to, 1, 1, from]);
        let ligature = |parts: [u16; 3]| {
            lookup(
                4,
                0,
                &[1, 8, 1, 14, 1, 1, parts[0], 1, 4, D, 3, parts[1], parts[2]],
            )
        };
        // What comes before is stored in reverse.
        let chain = |before: u16, input: u16, after: u16| {
            let coverages = [1, 1, before, 1, 1, input, 1, 1, after];
            lookup(
                6,
                0,
                &[&[3, 1, 18, 1, 24, 1, 30, 0, 0][..], &coverages].concat(),
            )
        };
        for (table, tied, why) in [
            (lookup(5, 0, &sequence([SPACE, B])), "b", "a sequence"),
            (chain(SPACE, C, A), "c", "a letter with the space before it"),
            (chain(A, SPACE, C), "c", "a space with the letter after it"),
            (chain(A, B, SPACE), "", "a letter with the space after it"),
            (
                ligature([A, SPACE, B]),
                "b",
                "a ligature with a space in it",
            ),
            (
                ligature([A, B, SPACE]),
                "",
                "a ligature with a space at its end",
            ),
            (ligature([A, B, C]), "", "a ligature of letters"),
            (
                lookup(2, 0, &[1, 8, 1, 14, 1, 1, A, 0]),
                "abcd",
                "a deleted letter",
            ),
        ] {
            assert_eq!(tied_letters(&[(b"GSUB", table)]), tied, "{why}");
        }
        // Kerning sees the glyphs that substitutions left.
        let kerning = lookup(2, 0, &pair([D, B], [CLOSER, 0], 0));
        let tables = |from| [(b"GSUB", single(from, D)), (b"GPOS", kerning.clone())];
        assert_eq!(tied_letters(&tables(SPACE)), "b");
        assert_eq!(tied_letters(&tables(A)), "");
        let kerning = lookup(2, 0, &pair([SPACE, B], [CLOSER, 0], 0));
        let tables = [(b"GSUB", single(C, B)), (b"GPOS", kerning)];
        assert_eq!(tied_letters(&tables), "bc");
    }

    #[test]
    fn letters_that_older_tables_move_after_a_space_start_no_word() {
        let kern = |coverage: u16, count: u16, pair: [u16; 3]| {
            let header = [0, 1, 0, 20, coverage, count, 6, 0, 0];
            (b"kern", [&header[..], &pair].concat())
        };
        assert_eq!(tied_letters(&[kern(1, 1, [SPACE, C, CLOSER])]), "c");
        assert_eq!(tied_letters(&[kern(1, 1, [SPACE, C, 0])]), "");
        assert_eq!(tied_letters(&[kern(1, 1, [C, SPACE, CLOSER])]), "");
        // Across the line, and a table that ends early.
        assert_eq!(tied_letters(&[kern(5, 1, [SPACE, C, CLOSER])]), "abcd");
        assert_eq!(tied_letters(&[kern(1, 2, [SPACE, C, CLOSER])]), "abcd");

        // One chain with one subtable, which has the glyphs of a trimmed array.
        let morx = |kind: u16, subtable: &[u16]| {
            let len = 12 + subtable.len() as u16 * 2;
            let header = [
                2,
                0,
                0,
                1,
                0,
                1,
                0,
                16 + len,
                0,
                0,
                0,
                1,
                0,
                len,
                0,
                kind,
                0,
                1,
            ];
            (b"morx", [&header[..], subtable].concat())
        };
        let replacement = |from: u16, to: u16| morx(4, &[8, from, 1, to]);
        let spaced = kern(1, 1, [D, C, CLOSER]);
        assert_eq!(tied_letters(&[replacement(SPACE, D), spaced.clone()]), "c");
        assert_eq!(tied_letters(&[replacement(A, D), spaced]), "");
        assert_eq!(tied_letters(&[replacement(A, DELETED_GLYPH)]), "abcd");
        assert_eq!(tied_letters(&[morx(1, &[0; 8])]), "abcd");
        assert_eq!(tied_letters(&[(b"mort", vec![0])]), "abcd");
    }
}
