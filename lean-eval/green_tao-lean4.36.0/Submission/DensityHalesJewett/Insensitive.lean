import Submission.DensityHalesJewett.Multidimensional

open Combinatorics

namespace Submission.Helpers

def replaceLastSymbol (k n : ℕ) (i : Fin k) (word : Fin n → Fin (k + 1)) :
    Fin n → Fin (k + 1) := fun coordinate =>
  if word coordinate = Fin.last k then i.castSucc else word coordinate

@[simp] lemma replaceLastSymbol_apply (k n : ℕ) (i : Fin k)
    (word : Fin n → Fin (k + 1)) (coordinate : Fin n) :
    replaceLastSymbol k n i word coordinate =
      if word coordinate = Fin.last k then i.castSucc else word coordinate := rfl

def LastSymbolEquivalent (k n : ℕ) (i : Fin k)
    (first second : Fin n → Fin (k + 1)) : Prop :=
  replaceLastSymbol k n i first = replaceLastSymbol k n i second

lemma lastSymbolEquivalent_refl (k n : ℕ) (i : Fin k)
    (word : Fin n → Fin (k + 1)) : LastSymbolEquivalent k n i word word := rfl

lemma lastSymbolEquivalent_symm {k n : ℕ} {i : Fin k}
    {first second : Fin n → Fin (k + 1)}
    (heq : LastSymbolEquivalent k n i first second) :
    LastSymbolEquivalent k n i second first := heq.symm

lemma lastSymbolEquivalent_trans {k n : ℕ} {i : Fin k}
    {first second third : Fin n → Fin (k + 1)}
    (hfirst : LastSymbolEquivalent k n i first second)
    (hsecond : LastSymbolEquivalent k n i second third) :
    LastSymbolEquivalent k n i first third := hfirst.trans hsecond

def IsLastSymbolInsensitive (k n : ℕ) (i : Fin k)
    (words : Finset (Fin n → Fin (k + 1))) : Prop :=
  ∀ ⦃first second⦄, LastSymbolEquivalent k n i first second →
    (first ∈ words ↔ second ∈ words)

lemma IsLastSymbolInsensitive.mem_congr {k n : ℕ} {i : Fin k}
    {words : Finset (Fin n → Fin (k + 1))} (hwords : IsLastSymbolInsensitive k n i words)
    {first second : Fin n → Fin (k + 1)}
    (heq : LastSymbolEquivalent k n i first second) :
    first ∈ words ↔ second ∈ words :=
  hwords heq

lemma insensitive_empty (k n : ℕ) (i : Fin k) :
    IsLastSymbolInsensitive k n i (∅ : Finset (Fin n → Fin (k + 1))) := by
  intro first second heq
  simp

lemma insensitive_univ (k n : ℕ) (i : Fin k) :
    IsLastSymbolInsensitive k n i (Finset.univ : Finset (Fin n → Fin (k + 1))) := by
  intro first second heq
  simp

lemma IsLastSymbolInsensitive.compl {k n : ℕ} {i : Fin k}
    {words : Finset (Fin n → Fin (k + 1))} (hwords : IsLastSymbolInsensitive k n i words) :
    IsLastSymbolInsensitive k n i wordsᶜ := by
  intro first second heq
  simpa only [Finset.mem_compl, not_iff_not] using hwords heq

lemma IsLastSymbolInsensitive.inter {k n : ℕ} {i : Fin k}
    {firstWords secondWords : Finset (Fin n → Fin (k + 1))}
    (hfirst : IsLastSymbolInsensitive k n i firstWords)
    (hsecond : IsLastSymbolInsensitive k n i secondWords) :
    IsLastSymbolInsensitive k n i (firstWords ∩ secondWords) := by
  intro first second heq
  simp only [Finset.mem_inter]
  exact and_congr (hfirst heq) (hsecond heq)

lemma IsLastSymbolInsensitive.union {k n : ℕ} {i : Fin k}
    {firstWords secondWords : Finset (Fin n → Fin (k + 1))}
    (hfirst : IsLastSymbolInsensitive k n i firstWords)
    (hsecond : IsLastSymbolInsensitive k n i secondWords) :
    IsLastSymbolInsensitive k n i (firstWords ∪ secondWords) := by
  intro first second heq
  simp only [Finset.mem_union]
  exact or_congr (hfirst heq) (hsecond heq)

def insensitiveIntersection {ι : Type*} [DecidableEq ι] {k n : ℕ}
    (indices : Finset ι) (families : ι → Finset (Fin n → Fin (k + 1))) :
    Finset (Fin n → Fin (k + 1)) :=
  Finset.univ.filter fun word => ∀ index ∈ indices, word ∈ families index

@[simp] lemma mem_insensitiveIntersection {ι : Type*} [DecidableEq ι] {k n : ℕ}
    {indices : Finset ι} {families : ι → Finset (Fin n → Fin (k + 1))}
    {word : Fin n → Fin (k + 1)} :
    word ∈ insensitiveIntersection indices families ↔
      ∀ index ∈ indices, word ∈ families index := by
  simp [insensitiveIntersection]

lemma insensitiveIntersection_isInsensitive {ι : Type*} [DecidableEq ι] {k n : ℕ}
    {i : Fin k} (indices : Finset ι) (families : ι → Finset (Fin n → Fin (k + 1)))
    (hfamilies : ∀ index ∈ indices, IsLastSymbolInsensitive k n i (families index)) :
    IsLastSymbolInsensitive k n i (insensitiveIntersection indices families) := by
  intro first second heq
  simp only [mem_insensitiveIntersection]
  constructor
  · intro h index hindex
    exact (hfamilies index hindex heq).mp (h index hindex)
  · intro h index hindex
    exact (hfamilies index hindex heq).mpr (h index hindex)

def replacementPreimage {k n : ℕ} (i : Fin k)
    (words : Finset (Fin n → Fin (k + 1))) : Finset (Fin n → Fin (k + 1)) :=
  Finset.univ.filter fun word => replaceLastSymbol k n i word ∈ words

@[simp] lemma mem_replacementPreimage {k n : ℕ} {i : Fin k}
    {words : Finset (Fin n → Fin (k + 1))} {word : Fin n → Fin (k + 1)} :
    word ∈ replacementPreimage i words ↔ replaceLastSymbol k n i word ∈ words := by
  simp [replacementPreimage]

lemma replacementPreimage_isInsensitive {k n : ℕ} (i : Fin k)
    (words : Finset (Fin n → Fin (k + 1))) :
    IsLastSymbolInsensitive k n i (replacementPreimage i words) := by
  intro first second heq
  simp only [mem_replacementPreimage]
  rw [heq]

def replacementIntersection {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) : Finset (Fin n → Fin (k + 1)) :=
  insensitiveIntersection Finset.univ fun i : Fin k => replacementPreimage i words

@[simp] lemma mem_replacementIntersection {k n : ℕ}
    {words : Finset (Fin n → Fin (k + 1))} {word : Fin n → Fin (k + 1)} :
    word ∈ replacementIntersection words ↔
      ∀ i : Fin k, replaceLastSymbol k n i word ∈ words := by
  simp [replacementIntersection]

@[simp] lemma replaceLastSymbol_idempotent (k n : ℕ) (i : Fin k)
    (word : Fin n → Fin (k + 1)) :
    replaceLastSymbol k n i (replaceLastSymbol k n i word) =
      replaceLastSymbol k n i word := by
  funext coordinate
  by_cases hlast : word coordinate = Fin.last k
  · simp [replaceLastSymbol, hlast, Fin.castSucc_ne_last]
  · simp [replaceLastSymbol, hlast]

lemma lastSymbolEquivalent_replaceLastSymbol (k n : ℕ) (i : Fin k)
    (word : Fin n → Fin (k + 1)) :
    LastSymbolEquivalent k n i word (replaceLastSymbol k n i word) := by
  unfold LastSymbolEquivalent
  rw [replaceLastSymbol_idempotent]

def CommutesWithLastReplacement {k r n : ℕ} (i : Fin k)
    (subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n)) : Prop :=
  ∀ parameters, subspace (replaceLastSymbol k r i parameters) =
    replaceLastSymbol k n i (subspace parameters)

def SubspaceConstantsAvoidLast {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n)) : Prop :=
  ∀ coordinate value, subspace.idxFun coordinate = Sum.inl value → value ≠ Fin.last k

noncomputable def sanitizeSubspaceConstants {k r n : ℕ} (i : Fin k)
    (subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n)) :
    Subspace (Fin r) (Fin (k + 1)) (Fin n) where
  idxFun coordinate :=
    match subspace.idxFun coordinate with
    | Sum.inl value => Sum.inl (if value = Fin.last k then i.castSucc else value)
    | Sum.inr parameter => Sum.inr parameter
  proper parameter := by
    obtain ⟨coordinate, hcoordinate⟩ := subspace.proper parameter
    exact ⟨coordinate, by simp [hcoordinate]⟩

lemma constantsAvoidLast_sanitizeSubspaceConstants {k r n : ℕ} (i : Fin k)
    (subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n)) :
    SubspaceConstantsAvoidLast (sanitizeSubspaceConstants i subspace) := by
  intro coordinate value hvalue
  cases hcoordinate : subspace.idxFun coordinate with
  | inl oldValue =>
      by_cases hlast : oldValue = Fin.last k
      · simp [sanitizeSubspaceConstants, hcoordinate, hlast] at hvalue
        subst value
        exact Fin.castSucc_ne_last i
      · simp [sanitizeSubspaceConstants, hcoordinate, hlast] at hvalue
        subst value
        exact hlast
  | inr parameter =>
      simp [sanitizeSubspaceConstants, hcoordinate] at hvalue

@[simp] lemma sanitizeSubspaceConstants_apply_lower {k r n : ℕ} (i : Fin k)
    (subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n))
    (parameters : Fin r → Fin k) :
    sanitizeSubspaceConstants i subspace
        (fun parameter => (parameters parameter).castSucc) =
      replaceLastSymbol k n i
        (subspace (fun parameter => (parameters parameter).castSucc)) := by
  funext coordinate
  cases hcoordinate : subspace.idxFun coordinate with
  | inl value =>
      by_cases hlast : value = Fin.last k <;>
        simp [sanitizeSubspaceConstants, Subspace.coe_apply, replaceLastSymbol,
          hcoordinate, hlast]
  | inr parameter =>
      simp [sanitizeSubspaceConstants, Subspace.coe_apply, replaceLastSymbol,
        hcoordinate, Fin.castSucc_ne_last]

noncomputable def extendLowerAlphabetSubspace {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n)) :
    Subspace (Fin r) (Fin (k + 1)) (Fin n) where
  idxFun coordinate :=
    match subspace.idxFun coordinate with
    | Sum.inl value => Sum.inl value.castSucc
    | Sum.inr parameter => Sum.inr parameter
  proper parameter := by
    obtain ⟨coordinate, hcoordinate⟩ := subspace.proper parameter
    exact ⟨coordinate, by simp [hcoordinate]⟩

@[simp] lemma extendLowerAlphabetSubspace_apply {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n)) (parameters : Fin r → Fin k) :
    extendLowerAlphabetSubspace subspace (fun parameter => (parameters parameter).castSucc) =
      fun coordinate => (subspace parameters coordinate).castSucc := by
  funext coordinate
  cases hcoordinate : subspace.idxFun coordinate <;>
    simp [extendLowerAlphabetSubspace, Subspace.coe_apply, hcoordinate]

lemma constantsAvoidLast_extendLowerAlphabetSubspace {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n)) :
    SubspaceConstantsAvoidLast (extendLowerAlphabetSubspace subspace) := by
  intro coordinate value hvalue
  cases hcoordinate : subspace.idxFun coordinate with
  | inl lowerValue =>
      simp [extendLowerAlphabetSubspace, hcoordinate] at hvalue
      subst value
      exact Fin.castSucc_ne_last lowerValue
  | inr parameter =>
      simp [extendLowerAlphabetSubspace, hcoordinate] at hvalue

def lowerAlphabetSubspaceRestriction {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n))
    (words : Finset (Fin n → Fin (k + 1))) : Finset (Fin r → Fin k) :=
  Finset.univ.filter fun parameters =>
    subspace (fun parameter => (parameters parameter).castSucc) ∈ words

@[simp] lemma mem_lowerAlphabetSubspaceRestriction {k r n : ℕ}
    {subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n)}
    {words : Finset (Fin n → Fin (k + 1))} {parameters : Fin r → Fin k} :
    parameters ∈ lowerAlphabetSubspaceRestriction subspace words ↔
      subspace (fun parameter => (parameters parameter).castSucc) ∈ words := by
  simp [lowerAlphabetSubspaceRestriction]

def ContainsLowerAlphabetSubspace (k r n : ℕ)
    (words : Finset (Fin n → Fin (k + 1))) : Prop :=
  ∃ subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n),
    lowerAlphabetSubspaceRestriction subspace words = Finset.univ

lemma containsLowerAlphabetSubspace_iff {k r n : ℕ}
    {words : Finset (Fin n → Fin (k + 1))} :
    ContainsLowerAlphabetSubspace k r n words ↔
      ∃ subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n),
        ∀ parameters : Fin r → Fin k,
          subspace (fun parameter => (parameters parameter).castSucc) ∈ words := by
  simp only [ContainsLowerAlphabetSubspace]
  apply exists_congr
  intro subspace
  constructor
  · intro h parameters
    have : parameters ∈ lowerAlphabetSubspaceRestriction subspace words := by
      rw [h]
      exact Finset.mem_univ parameters
    exact mem_lowerAlphabetSubspaceRestriction.mp this
  · intro h
    ext parameters
    simp [h]

lemma exists_constantsAvoidLast_of_containsLowerAlphabetSubspace {k r n : ℕ} (i : Fin k)
    {words : Finset (Fin n → Fin (k + 1))}
    (hwords : IsLastSymbolInsensitive k n i words)
    (hcontains : ContainsLowerAlphabetSubspace k r n words) :
    ∃ subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n),
      SubspaceConstantsAvoidLast subspace ∧
        ∀ parameters : Fin r → Fin k,
          subspace (fun parameter => (parameters parameter).castSucc) ∈ words := by
  obtain ⟨subspace, hsubspace⟩ := containsLowerAlphabetSubspace_iff.mp hcontains
  refine ⟨sanitizeSubspaceConstants i subspace,
    constantsAvoidLast_sanitizeSubspaceConstants i subspace, fun parameters => ?_⟩
  rw [sanitizeSubspaceConstants_apply_lower]
  exact (hwords (lastSymbolEquivalent_replaceLastSymbol k n i _)).mp
    (hsubspace parameters)

lemma constantsAvoidLast_reindex {k r n r' n' : ℕ}
    {subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n)}
    (hsubspace : SubspaceConstantsAvoidLast subspace)
    (er : Fin r ≃ Fin r') (en : Fin n ≃ Fin n') :
    SubspaceConstantsAvoidLast (subspace.reindex er (Equiv.refl _) en) := by
  intro coordinate value hvalue
  cases hcoordinate : subspace.idxFun (en.symm coordinate) with
  | inl oldValue =>
      simp [Subspace.reindex, hcoordinate] at hvalue
      subst value
      exact hsubspace (en.symm coordinate) oldValue hcoordinate
  | inr parameter =>
      simp [Subspace.reindex, hcoordinate] at hvalue

lemma commutesWithLastReplacement_of_constantsAvoidLast {k r n : ℕ} (i : Fin k)
    {subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n)}
    (hconstants : SubspaceConstantsAvoidLast subspace) :
    CommutesWithLastReplacement i subspace := by
  intro parameters
  funext coordinate
  cases hcoordinate : subspace.idxFun coordinate with
  | inl value =>
      have hvalue := hconstants coordinate value hcoordinate
      simp [Subspace.coe_apply, hcoordinate, replaceLastSymbol, hvalue]
  | inr e =>
      simp [Subspace.coe_apply, hcoordinate, replaceLastSymbol]

lemma commutesWithLastReplacement_reindex {k r n r' n' : ℕ} (i : Fin k)
    {subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n)}
    (hsubspace : SubspaceConstantsAvoidLast subspace)
    (er : Fin r ≃ Fin r') (en : Fin n ≃ Fin n') :
    CommutesWithLastReplacement i (subspace.reindex er (Equiv.refl _) en) :=
  commutesWithLastReplacement_of_constantsAvoidLast i
    (constantsAvoidLast_reindex hsubspace er en)

lemma constantsAvoidLast_composeSubspace {k r s n : ℕ}
    {outer : Subspace (Fin r) (Fin (k + 1)) (Fin n)}
    {inner : Subspace (Fin s) (Fin (k + 1)) (Fin r)}
    (houter : SubspaceConstantsAvoidLast outer)
    (hinner : SubspaceConstantsAvoidLast inner) :
    SubspaceConstantsAvoidLast (composeSubspace outer inner) := by
  intro coordinate value hvalue
  cases hcoordinate : outer.idxFun coordinate with
  | inl outerValue =>
      simp [composeSubspace, hcoordinate] at hvalue
      subst value
      exact houter coordinate outerValue hcoordinate
  | inr e =>
      have : inner.idxFun e = Sum.inl value := by
        simpa [composeSubspace, hcoordinate] using hvalue
      exact hinner e value this

lemma insensitive_subspacePullback {k r n : ℕ} {i : Fin k}
    {subspace : Subspace (Fin r) (Fin (k + 1)) (Fin n)}
    {words : Finset (Fin n → Fin (k + 1))}
    (hcommute : CommutesWithLastReplacement i subspace)
    (hwords : IsLastSymbolInsensitive k n i words) :
    IsLastSymbolInsensitive k r i (subspacePullback subspace words) := by
  intro first second heq
  rw [mem_subspacePullback, mem_subspacePullback]
  apply hwords
  change replaceLastSymbol k n i (subspace first) =
    replaceLastSymbol k n i (subspace second)
  rw [← hcommute first, ← hcommute second]
  exact congrArg subspace heq

def replacementFailureFactor {k n : ℕ} (pivot index : Fin k)
    (words : Finset (Fin n → Fin (k + 1))) : Finset (Fin n → Fin (k + 1)) :=
  if index < pivot then replacementPreimage index words
  else if index = pivot then (replacementPreimage index words)ᶜ
  else Finset.univ

def replacementFailureCell {k n : ℕ} (pivot : Fin k)
    (words : Finset (Fin n → Fin (k + 1))) : Finset (Fin n → Fin (k + 1)) :=
  insensitiveIntersection Finset.univ fun index : Fin k =>
    replacementFailureFactor pivot index words

@[simp] lemma mem_replacementFailureCell {k n : ℕ} {pivot : Fin k}
    {words : Finset (Fin n → Fin (k + 1))} {word : Fin n → Fin (k + 1)} :
    word ∈ replacementFailureCell pivot words ↔
      (∀ index < pivot, replaceLastSymbol k n index word ∈ words) ∧
        replaceLastSymbol k n pivot word ∉ words := by
  rw [replacementFailureCell, mem_insensitiveIntersection]
  constructor
  · intro h
    constructor
    · intro index hindex
      have := h index (Finset.mem_univ index)
      simpa [replacementFailureFactor, hindex] using this
    · have := h pivot (Finset.mem_univ pivot)
      simpa [replacementFailureFactor] using this
  · rintro ⟨hearlier, hpivot⟩ index _
    by_cases hindex : index < pivot
    · simpa [replacementFailureFactor, hindex] using hearlier index hindex
    · by_cases heq : index = pivot
      · subst index
        simpa [replacementFailureFactor] using hpivot
      · simp [replacementFailureFactor, hindex, heq]

lemma replacementFailureFactor_isInsensitive {k n : ℕ} (pivot index : Fin k)
    (words : Finset (Fin n → Fin (k + 1))) :
    IsLastSymbolInsensitive k n index (replacementFailureFactor pivot index words) := by
  by_cases hindex : index < pivot
  · simpa [replacementFailureFactor, hindex] using
      replacementPreimage_isInsensitive index words
  · by_cases heq : index = pivot
    · subst index
      simpa [replacementFailureFactor] using
        (replacementPreimage_isInsensitive pivot words).compl
    · simp [replacementFailureFactor, hindex, heq, insensitive_univ]

lemma replacementFailureCells_pairwiseDisjoint {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) :
    (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint fun pivot =>
      replacementFailureCell pivot words := by
  intro first _ second _ hne
  change Disjoint (replacementFailureCell first words)
    (replacementFailureCell second words)
  rw [Finset.disjoint_left]
  intro word hfirst hsecond
  rcases lt_trichotomy first second with hlt | heq | hgt
  · exact (mem_replacementFailureCell.mp hfirst).2
      ((mem_replacementFailureCell.mp hsecond).1 first hlt)
  · exact hne heq
  · exact (mem_replacementFailureCell.mp hsecond).2
      ((mem_replacementFailureCell.mp hfirst).1 second hgt)

lemma biUnion_replacementFailureCell {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) :
    (Finset.univ.biUnion fun pivot : Fin k => replacementFailureCell pivot words) =
      (replacementIntersection words)ᶜ := by
  ext word
  constructor
  · rw [Finset.mem_biUnion]
    rintro ⟨pivot, _, hpivot⟩
    rw [Finset.mem_compl, mem_replacementIntersection]
    intro hall
    exact (mem_replacementFailureCell.mp hpivot).2 (hall pivot)
  · rw [Finset.mem_compl, mem_replacementIntersection, not_forall]
    intro hfailure
    let failures := Finset.univ.filter fun index : Fin k =>
      replaceLastSymbol k n index word ∉ words
    have hfailures : failures.Nonempty := by
      obtain ⟨index, hindex⟩ := hfailure
      exact ⟨index, by simp [failures, hindex]⟩
    let pivot := failures.min' hfailures
    rw [Finset.mem_biUnion]
    refine ⟨pivot, Finset.mem_univ pivot, mem_replacementFailureCell.mpr ⟨?_, ?_⟩⟩
    · intro index hindex
      by_contra hmissing
      have hmember : index ∈ failures := by simp [failures, hmissing]
      have hle := failures.min'_le index hmember
      exact (not_le_of_gt hindex) hle
    · exact (Finset.mem_filter.mp (failures.min'_mem hfailures)).2

lemma sum_card_replacementFailureCell {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) :
    ∑ pivot : Fin k, (replacementFailureCell pivot words).card =
      ((replacementIntersection words)ᶜ).card := by
  calc
    ∑ pivot : Fin k, (replacementFailureCell pivot words).card =
        (Finset.univ.biUnion fun pivot : Fin k =>
          replacementFailureCell pivot words).card := by
      symm
      simpa using Finset.card_biUnion (replacementFailureCells_pairwiseDisjoint words)
    _ = ((replacementIntersection words)ᶜ).card := by
      rw [biUnion_replacementFailureCell]

lemma sum_card_inter_replacementFailureCell {k n : ℕ}
    (selected words : Finset (Fin n → Fin (k + 1))) :
    ∑ pivot : Fin k, (selected ∩ replacementFailureCell pivot words).card =
      (selected ∩ (replacementIntersection words)ᶜ).card := by
  have hdisjoint : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun pivot => selected ∩ replacementFailureCell pivot words) := by
    intro first _ second _ hne
    change Disjoint (selected ∩ replacementFailureCell first words)
      (selected ∩ replacementFailureCell second words)
    rw [Finset.disjoint_left]
    intro word hfirst hsecond
    have horiginal := replacementFailureCells_pairwiseDisjoint words
      (Finset.mem_univ first) (Finset.mem_univ second) hne
    change Disjoint (replacementFailureCell first words)
      (replacementFailureCell second words) at horiginal
    rw [Finset.disjoint_left] at horiginal
    exact horiginal (Finset.mem_inter.mp hfirst).2 (Finset.mem_inter.mp hsecond).2
  calc
    ∑ pivot : Fin k, (selected ∩ replacementFailureCell pivot words).card =
        (Finset.univ.biUnion fun pivot : Fin k =>
          selected ∩ replacementFailureCell pivot words).card := by
      symm
      simpa using Finset.card_biUnion hdisjoint
    _ = (selected ∩ (replacementIntersection words)ᶜ).card := by
      congr 1
      ext word
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨pivot, hselected, hpivot⟩
        refine ⟨hselected, ?_⟩
        rw [← biUnion_replacementFailureCell words, Finset.mem_biUnion]
        exact ⟨pivot, Finset.mem_univ pivot, hpivot⟩
      · rintro ⟨hselected, hcomplement⟩
        rw [← biUnion_replacementFailureCell words, Finset.mem_biUnion] at hcomplement
        obtain ⟨pivot, _, hpivot⟩ := hcomplement
        exact ⟨pivot, hselected, hpivot⟩

end Submission.Helpers
