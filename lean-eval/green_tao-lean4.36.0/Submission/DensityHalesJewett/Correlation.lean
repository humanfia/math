import Submission.DensityHalesJewett.Insensitive
import Submission.DensityHalesJewett.LineColor
import Submission.DensityHalesJewett.Uniform

open Combinatorics

namespace Submission.Helpers

noncomputable def extendLowerAlphabetLine {k n : ℕ} (line : Line (Fin k) (Fin n)) :
    Line (Fin (k + 1)) (Fin n) where
  idxFun coordinate := (line.idxFun coordinate).map Fin.castSucc
  proper := by
    obtain ⟨coordinate, hcoordinate⟩ := line.proper
    exact ⟨coordinate, by simp [hcoordinate]⟩

@[simp] lemma extendLowerAlphabetLine_apply_castSucc {k n : ℕ}
    (line : Line (Fin k) (Fin n)) (value : Fin k) :
    extendLowerAlphabetLine line value.castSucc =
      fun coordinate => (line value coordinate).castSucc := by
  funext coordinate
  cases hcoordinate : line.idxFun coordinate <;>
    simp [extendLowerAlphabetLine, Line.coe_apply, hcoordinate]

def LowerLineSectionFull {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) (line : Line (Fin k) (Fin n)) : Prop :=
  ∀ value : Fin k, extendLowerAlphabetLine line value.castSucc ∈ words

noncomputable instance {k n : ℕ} (words : Finset (Fin n → Fin (k + 1)))
    (line : Line (Fin k) (Fin n)) : Decidable (LowerLineSectionFull words line) :=
  inferInstanceAs (Decidable (∀ value : Fin k,
    extendLowerAlphabetLine line value.castSucc ∈ words))

noncomputable def lowerLineSectionColor {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) (line : Line (Fin k) (Fin n)) : Bool :=
  decide (LowerLineSectionFull words line)

@[simp] lemma lowerLineSectionColor_eq_true {k n : ℕ}
    {words : Finset (Fin n → Fin (k + 1))} {line : Line (Fin k) (Fin n)} :
    lowerLineSectionColor words line = true ↔ LowerLineSectionFull words line := by
  simp [lowerLineSectionColor]

@[simp] lemma lowerLineSectionColor_eq_false {k n : ℕ}
    {words : Finset (Fin n → Fin (k + 1))} {line : Line (Fin k) (Fin n)} :
    lowerLineSectionColor words line = false ↔ ¬LowerLineSectionFull words line := by
  simp [lowerLineSectionColor]

theorem exists_lowerLineSectionColor_monochromatic_subspace (k r : ℕ) :
    ∃ n : ℕ, ∀ words : Finset (Fin n → Fin (k + 1)),
      ∃ subspace : Subspace (Fin r) (Fin k) (Fin n),
        ∃ full : Bool, ∀ line : Line (Fin k) (Fin r),
          lowerLineSectionColor words (composeLine subspace line) = full := by
  obtain ⟨n, hn⟩ := exists_lineColor_monochromatic_subspace_fin k r Bool
  exact ⟨n, fun words => hn (lowerLineSectionColor words)⟩

@[simp] lemma extendLowerAlphabetLine_composeLine_apply_castSucc {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (line : Line (Fin k) (Fin r)) (value : Fin k) :
    extendLowerAlphabetLine (composeLine subspace line) value.castSucc =
      extendLowerAlphabetSubspace subspace
        (extendLowerAlphabetLine line value.castSucc) := by
  rw [extendLowerAlphabetLine_apply_castSucc, composeLine_apply,
    extendLowerAlphabetLine_apply_castSucc, extendLowerAlphabetSubspace_apply]

lemma lowerLineSectionFull_subspacePullback {k r n : ℕ}
    (subspace : Subspace (Fin r) (Fin k) (Fin n))
    (words : Finset (Fin n → Fin (k + 1))) (line : Line (Fin k) (Fin r)) :
    LowerLineSectionFull
        (subspacePullback (extendLowerAlphabetSubspace subspace) words) line ↔
      LowerLineSectionFull words (composeLine subspace line) := by
  constructor <;> intro hline value
  · rw [extendLowerAlphabetLine_composeLine_apply_castSucc]
    exact mem_subspacePullback.mp (hline value)
  · rw [mem_subspacePullback, ← extendLowerAlphabetLine_composeLine_apply_castSucc]
    exact hline value

@[simp] lemma replaceLastSymbol_extendLowerAlphabetLine_last {k n : ℕ}
    (line : Line (Fin k) (Fin n)) (value : Fin k) :
    replaceLastSymbol k n value (extendLowerAlphabetLine line (Fin.last k)) =
      extendLowerAlphabetLine line value.castSucc := by
  funext coordinate
  cases hcoordinate : line.idxFun coordinate <;>
    simp [extendLowerAlphabetLine, Line.coe_apply, replaceLastSymbol, hcoordinate]

lemma extendLowerAlphabetLine_last_mem_replacementIntersection {k n : ℕ}
    {words : Finset (Fin n → Fin (k + 1))} (line : Line (Fin k) (Fin n))
    (hline : ∀ value : Fin k, extendLowerAlphabetLine line value.castSucc ∈ words) :
    extendLowerAlphabetLine line (Fin.last k) ∈ replacementIntersection words := by
  rw [mem_replacementIntersection]
  intro value
  rw [replaceLastSymbol_extendLowerAlphabetLine_last]
  exact hline value

lemma extendLowerAlphabetLine_last_not_mem_of_lineFree {k n : ℕ}
    {words : Finset (Fin n → Fin (k + 1))} (hfree : LineFree words)
    (line : Line (Fin k) (Fin n))
    (hline : ∀ value : Fin k, extendLowerAlphabetLine line value.castSucc ∈ words) :
    extendLowerAlphabetLine line (Fin.last k) ∉ words := by
  intro hlast
  apply hfree
  refine ⟨extendLowerAlphabetLine line, fun value => ?_⟩
  refine Fin.lastCases hlast (fun lower => ?_) value
  exact hline lower

noncomputable def lowerLineOfWord {k n : ℕ} (word : Fin n → Fin (k + 1))
    (hproper : ∃ coordinate, word coordinate = Fin.last k) : Line (Fin k) (Fin n) where
  idxFun coordinate :=
    if hlast : word coordinate = Fin.last k then none
    else some ((word coordinate).castPred hlast)
  proper := by
    obtain ⟨coordinate, hcoordinate⟩ := hproper
    exact ⟨coordinate, by simp [hcoordinate]⟩

@[simp] lemma extendLowerAlphabetLine_lowerLineOfWord_castSucc {k n : ℕ}
    (word : Fin n → Fin (k + 1))
    (hproper : ∃ coordinate, word coordinate = Fin.last k) (value : Fin k) :
    extendLowerAlphabetLine (lowerLineOfWord word hproper) value.castSucc =
      replaceLastSymbol k n value word := by
  funext coordinate
  by_cases hlast : word coordinate = Fin.last k
  · simp [extendLowerAlphabetLine, lowerLineOfWord, Line.coe_apply,
      replaceLastSymbol, hlast]
  · simp [extendLowerAlphabetLine, lowerLineOfWord, Line.coe_apply,
      replaceLastSymbol, hlast, Fin.castSucc_castPred]

@[simp] lemma extendLowerAlphabetLine_lowerLineOfWord_last {k n : ℕ}
    (word : Fin n → Fin (k + 1))
    (hproper : ∃ coordinate, word coordinate = Fin.last k) :
    extendLowerAlphabetLine (lowerLineOfWord word hproper) (Fin.last k) = word := by
  funext coordinate
  by_cases hlast : word coordinate = Fin.last k
  · simp [extendLowerAlphabetLine, lowerLineOfWord, Line.coe_apply, hlast]
  · simp [extendLowerAlphabetLine, lowerLineOfWord, Line.coe_apply,
      hlast, Fin.castSucc_castPred]

@[simp] lemma lowerLineOfWord_extendLowerAlphabetLine_last {k n : ℕ}
    (line : Line (Fin k) (Fin n)) :
    lowerLineOfWord (extendLowerAlphabetLine line (Fin.last k))
      ⟨Classical.choose line.proper, by
        rw [show extendLowerAlphabetLine line (Fin.last k) (Classical.choose line.proper) =
          Fin.last k by
            simp [extendLowerAlphabetLine, Line.coe_apply,
              Classical.choose_spec line.proper]]⟩ = line := by
  ext coordinate
  cases hcoordinate : line.idxFun coordinate with
  | none =>
      simp [lowerLineOfWord, extendLowerAlphabetLine, Line.coe_apply, hcoordinate]
  | some value =>
      simp [lowerLineOfWord, extendLowerAlphabetLine, Line.coe_apply, hcoordinate,
        Fin.castSucc_ne_last]

def lowerWordEmbedding (k m : ℕ) :
    (Fin m → Fin k) ↪ (Fin m → Fin (k + 1)) where
  toFun word coordinate := (word coordinate).castSucc
  inj' := by
    intro first second heq
    funext coordinate
    exact Fin.castSucc_injective k (congrFun heq coordinate)

noncomputable def lowerBlockWords (k m : ℕ) : Finset (Fin m → Fin (k + 1)) :=
  Finset.univ.map (lowerWordEmbedding k m)

@[simp] lemma mem_lowerBlockWords {k m : ℕ} {word : Fin m → Fin (k + 1)} :
    word ∈ lowerBlockWords k m ↔ ∀ coordinate, word coordinate ≠ Fin.last k := by
  constructor
  · intro h coordinate
    obtain ⟨lower, _, rfl⟩ := Finset.mem_map.mp h
    exact Fin.castSucc_ne_last (lower coordinate)
  · intro h
    let lower : Fin m → Fin k := fun coordinate =>
      (word coordinate).castPred (h coordinate)
    apply Finset.mem_map.mpr
    refine ⟨lower, Finset.mem_univ _, ?_⟩
    funext coordinate
    exact Fin.castSucc_castPred (word coordinate) (h coordinate)

@[simp] lemma card_lowerBlockWords (k m : ℕ) :
    (lowerBlockWords k m).card = k ^ m := by
  simp [lowerBlockWords]

lemma inter_replacementIntersection_subset_lowerBlockWords {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) (hfree : LineFree words) :
    words ∩ replacementIntersection words ⊆ lowerBlockWords k n := by
  intro word hword
  rw [mem_lowerBlockWords]
  intro coordinate hlast
  have hproper : ∃ coordinate, word coordinate = Fin.last k := ⟨coordinate, hlast⟩
  have hlower (value : Fin k) :
      extendLowerAlphabetLine (lowerLineOfWord word hproper) value.castSucc ∈ words := by
    rw [extendLowerAlphabetLine_lowerLineOfWord_castSucc]
    exact mem_replacementIntersection.mp (Finset.mem_inter.mp hword).2 value
  have hnot := extendLowerAlphabetLine_last_not_mem_of_lineFree hfree
    (lowerLineOfWord word hproper) hlower
  rw [extendLowerAlphabetLine_lowerLineOfWord_last] at hnot
  exact hnot (Finset.mem_inter.mp hword).1

lemma card_inter_replacementIntersection_le {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) (hfree : LineFree words) :
    (words ∩ replacementIntersection words).card ≤ k ^ n := by
  calc
    (words ∩ replacementIntersection words).card ≤ (lowerBlockWords k n).card :=
      Finset.card_le_card (inter_replacementIntersection_subset_lowerBlockWords words hfree)
    _ = k ^ n := card_lowerBlockWords k n

noncomputable def badBlockWords (k m : ℕ) : Finset (Fin m → Fin (k + 1)) :=
  (lowerBlockWords k m)ᶜ

@[simp] lemma mem_badBlockWords {k m : ℕ} {word : Fin m → Fin (k + 1)} :
    word ∈ badBlockWords k m ↔ ∃ coordinate, word coordinate = Fin.last k := by
  rw [badBlockWords, Finset.mem_compl, mem_lowerBlockWords]
  simp

@[simp] lemma card_badBlockWords (k m : ℕ) :
    (badBlockWords k m).card = (k + 1) ^ m - k ^ m := by
  simp [badBlockWords, Finset.card_compl]

noncomputable def lowerLineTopEquiv (k n : ℕ) :
    Line (Fin k) (Fin n) ≃ {word // word ∈ badBlockWords k n} where
  toFun line := ⟨extendLowerAlphabetLine line (Fin.last k), by
    rw [mem_badBlockWords]
    obtain ⟨coordinate, hcoordinate⟩ := line.proper
    exact ⟨coordinate, by
      simp [extendLowerAlphabetLine, Line.coe_apply, hcoordinate]⟩⟩
  invFun word := lowerLineOfWord (k := k) (n := n) (word : Fin n → Fin (k + 1))
    ((mem_badBlockWords (k := k) (m := n) (word := word)).mp word.property)
  left_inv line := by
    apply Line.ext
    simpa only using congrArg Line.idxFun
      (lowerLineOfWord_extendLowerAlphabetLine_last line)
  right_inv word := by
    apply Subtype.ext
    exact extendLowerAlphabetLine_lowerLineOfWord_last (k := k) (n := n)
      (word : Fin n → Fin (k + 1))
      ((mem_badBlockWords (k := k) (m := n) (word := word)).mp word.property)

noncomputable instance (k n : ℕ) : Fintype (Line (Fin k) (Fin n)) :=
  Fintype.ofEquiv {word // word ∈ badBlockWords k n} (lowerLineTopEquiv k n).symm

lemma card_lowerLines (k n : ℕ) :
    Fintype.card (Line (Fin k) (Fin n)) = (k + 1) ^ n - k ^ n := by
  rw [Fintype.card_congr (lowerLineTopEquiv k n)]
  rw [Fintype.card_coe, card_badBlockWords]

noncomputable def wordPrefixSection (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin k)) (tail : Fin n → Fin k) :
    Finset (Fin m → Fin k) :=
  Finset.univ.filter fun head =>
    (wordBlockEquiv k m n).symm (head, tail) ∈ words

@[simp] lemma mem_wordPrefixSection {k m n : ℕ}
    {words : Finset (Fin (m + n) → Fin k)}
    {tail : Fin n → Fin k} {head : Fin m → Fin k} :
    head ∈ wordPrefixSection k m n words tail ↔
      (wordBlockEquiv k m n).symm (head, tail) ∈ words := by
  simp [wordPrefixSection]

lemma sum_card_wordPrefixSection (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin k)) :
    ∑ tail : Fin n → Fin k, (wordPrefixSection k m n words tail).card = words.card := by
  rw [card_eq_sum_card_wordSuffixFiber k m n words]
  simp only [wordPrefixSection, wordSuffixFiber, suffixFiber,
    Finset.card_filter, mem_splitWordFinset]
  rw [Finset.sum_comm]

lemma sum_wordDensity_wordPrefixSection (k m n : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin (m + n) → Fin k)) :
    ∑ tail : Fin n → Fin k, wordDensity k m (wordPrefixSection k m n words tail) =
      (k ^ n : ℚ) * wordDensity k (m + n) words := by
  have hsum :
      ∑ tail : Fin n → Fin k,
          ((wordPrefixSection k m n words tail).card : ℚ) = words.card := by
    exact_mod_cast sum_card_wordPrefixSection k m n words
  unfold wordDensity
  rw [← Finset.sum_div, hsum, pow_add]
  have hk0 : (k : ℚ) ≠ 0 := by positivity
  field_simp

lemma exists_wordPrefixSection_density_ge (k m n : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin (m + n) → Fin k)) :
    ∃ tail : Fin n → Fin k,
      wordDensity k (m + n) words ≤
        wordDensity k m (wordPrefixSection k m n words tail) := by
  by_contra htail
  push Not at htail
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsum :
      (∑ tail : Fin n → Fin k,
          wordDensity k m (wordPrefixSection k m n words tail)) <
        ∑ _tail : Fin n → Fin k, wordDensity k (m + n) words :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun tail _ => htail tail
  rw [sum_wordDensity_wordPrefixSection k m n hk, Finset.sum_const,
    nsmul_eq_mul] at hsum
  have : (k ^ n : ℚ) * wordDensity k (m + n) words <
      (k ^ n : ℚ) * wordDensity k (m + n) words := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow] using hsum
  exact (lt_irrefl _ this)

lemma card_wordPrefixSection_le_of_lineFree {k n : ℕ} (hk : 2 ≤ k)
    (words : Finset (Fin (1 + n) → Fin k)) (hfree : LineFree words)
    (tail : Fin n → Fin k) :
    (wordPrefixSection k 1 n words tail).card ≤ k - 1 := by
  let outer : Subspace (Fin 1) (Fin k) (Fin (1 + n)) := freePrefixSubspace tail
  have houter : subspacePullback outer words = wordPrefixSection k 1 n words tail := by
    ext parameters
    simp [outer, freePrefixSubspace_apply]
  have hsectionFree : LineFree (wordPrefixSection k 1 n words tail) := by
    rw [← houter]
    exact lineFree_subspacePullback outer words hfree
  have hcardUpper : (wordPrefixSection k 1 n words tail).card ≤ k := by
    simpa only [Fintype.card_fun, Fintype.card_fin, pow_one] using
      Finset.card_le_univ (wordPrefixSection k 1 n words tail)
  by_contra hcard
  push Not at hcard
  have hcardEq : (wordPrefixSection k 1 n words tail).card =
      Fintype.card (Fin 1 → Fin k) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]
    omega
  have huniv : wordPrefixSection k 1 n words tail = Finset.univ :=
    Finset.eq_univ_of_card _ hcardEq
  apply hsectionFree
  refine ⟨Line.diagonal (Fin k) (Fin 1), fun value => ?_⟩
  rw [huniv]
  exact Finset.mem_univ _

lemma lineFree_wordDensity_le {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (words : Finset (Fin n → Fin k)) (hfree : LineFree words) :
    wordDensity k n words ≤ (k - 1 : ℕ) / (k : ℚ) := by
  obtain ⟨suffixDimension, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpoint (tail : Fin suffixDimension → Fin k) :
      (wordPrefixSection k 1 suffixDimension words tail).card ≤ k - 1 :=
    card_wordPrefixSection_le_of_lineFree hk words hfree tail
  have hsum : words.card ≤ k ^ suffixDimension * (k - 1) := by
    rw [← sum_card_wordPrefixSection k 1 suffixDimension words]
    calc
      ∑ tail : Fin suffixDimension → Fin k,
          (wordPrefixSection k 1 suffixDimension words tail).card ≤
          ∑ _tail : Fin suffixDimension → Fin k, (k - 1) := by
            exact Finset.sum_le_sum
              (s := (Finset.univ : Finset (Fin suffixDimension → Fin k)))
              (fun tail _ => hpoint tail)
      _ = k ^ suffixDimension * (k - 1) := by simp
  have hsumRat : (words.card : ℚ) ≤
      (k ^ suffixDimension : ℚ) * (k - 1 : ℕ) := by
    exact_mod_cast hsum
  have hkPos : (0 : ℚ) < k := by positivity
  have hpower : (0 : ℚ) < k ^ suffixDimension := by positivity
  unfold wordDensity
  rw [pow_add, pow_one]
  norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ k)]
  rw [div_le_div_iff₀ (mul_pos hkPos hpower) hkPos]
  norm_num only [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ k)] at hsumRat
  have hmul := mul_le_mul_of_nonneg_right hsumRat hkPos.le
  nlinarith

@[simp] lemma wordPrefixSection_cylinderWords {k m n s : ℕ}
    (cylinder : SubspaceCylinder (Fin m) (Fin k) (Fin n) (Fin s))
    (words : Finset (Fin n → Fin k)) (tail : Fin s → Fin k) :
    wordPrefixSection k m s (cylinderWords cylinder words) tail =
      subspacePullback (cylinder.toSubspace tail) words := by
  ext parameters
  rw [mem_wordPrefixSection, mem_subspacePullback, mem_cylinderWords]

noncomputable def lowerPrefixSection (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin (k + 1)))
    (tail : Fin n → Fin (k + 1)) : Finset (Fin m → Fin k) :=
  Finset.univ.filter fun head =>
    (wordBlockEquiv (k + 1) m n).symm
      (fun coordinate => (head coordinate).castSucc, tail) ∈ words

@[simp] lemma mem_lowerPrefixSection {k m n : ℕ}
    {words : Finset (Fin (m + n) → Fin (k + 1))}
    {tail : Fin n → Fin (k + 1)} {head : Fin m → Fin k} :
    head ∈ lowerPrefixSection k m n words tail ↔
      (wordBlockEquiv (k + 1) m n).symm
        (fun coordinate => (head coordinate).castSucc, tail) ∈ words := by
  simp [lowerPrefixSection]

noncomputable def denseLowerPrefixSections (k m n q : ℕ)
    (words : Finset (Fin (m + n) → Fin (k + 1))) :
    Finset (Fin n → Fin (k + 1)) :=
  Finset.univ.filter fun tail =>
    k ^ m ≤ q * (lowerPrefixSection k m n words tail).card

@[simp] lemma mem_denseLowerPrefixSections {k m n q : ℕ}
    {words : Finset (Fin (m + n) → Fin (k + 1))}
    {tail : Fin n → Fin (k + 1)} :
    tail ∈ denseLowerPrefixSections k m n q words ↔
      k ^ m ≤ q * (lowerPrefixSection k m n words tail).card := by
  simp [denseLowerPrefixSections]

lemma sum_card_lowerPrefixSection (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin (k + 1))) :
    ∑ head : Fin m → Fin k,
        (wordSuffixFiber (k + 1) m n words
          (fun coordinate => (head coordinate).castSucc)).card =
      ∑ tail : Fin n → Fin (k + 1),
        (lowerPrefixSection k m n words tail).card := by
  classical
  simp only [wordSuffixFiber, suffixFiber, lowerPrefixSection,
    Finset.card_filter, mem_splitWordFinset]
  rw [Finset.sum_comm]

lemma card_le_two_mul_card_denseLowerPrefixSections (k m n q : ℕ)
    (hk : 1 ≤ k)
    (words : Finset (Fin (m + n) → Fin (k + 1)))
    (huniform : ∀ head : Fin m → Fin k,
      (k + 1) ^ n ≤ q * (wordSuffixFiber (k + 1) m n words
        (fun coordinate => (head coordinate).castSucc)).card) :
    (k + 1) ^ n ≤
      2 * q * (denseLowerPrefixSections k m n (2 * q) words).card := by
  let lowerCount := k ^ m
  let suffixCount := (k + 1) ^ n
  let dense := denseLowerPrefixSections k m n (2 * q) words
  have hpoint : ∀ tail ∈ (Finset.univ : Finset (Fin n → Fin (k + 1))),
      2 * q * (lowerPrefixSection k m n words tail).card ≤
        lowerCount + if tail ∈ dense then 2 * q * lowerCount else 0 := by
    intro tail _
    by_cases htail : tail ∈ dense
    · have hsection := Finset.card_le_univ (lowerPrefixSection k m n words tail)
      have hsection' : (lowerPrefixSection k m n words tail).card ≤ lowerCount := by
        simpa [lowerCount, Fintype.card_fun] using hsection
      simp only [htail, if_true]
      exact (Nat.mul_le_mul_left (2 * q) hsection').trans (Nat.le_add_left _ _)
    · have hsmall :
          2 * q * (lowerPrefixSection k m n words tail).card < lowerCount := by
        simpa only [dense, mem_denseLowerPrefixSections, not_le] using htail
      simp only [htail, if_false, add_zero]
      exact hsmall.le
  have hsumPoint := Finset.sum_le_sum hpoint
  have hsumPoint' :
      2 * q * ∑ tail : Fin n → Fin (k + 1),
          (lowerPrefixSection k m n words tail).card ≤
        suffixCount * lowerCount + dense.card * (2 * q * lowerCount) := by
    calc
      2 * q * ∑ tail : Fin n → Fin (k + 1),
            (lowerPrefixSection k m n words tail).card =
          ∑ tail : Fin n → Fin (k + 1),
            2 * q * (lowerPrefixSection k m n words tail).card := by
              rw [Finset.mul_sum]
      _ ≤ ∑ tail : Fin n → Fin (k + 1),
          (lowerCount + if tail ∈ dense then 2 * q * lowerCount else 0) := hsumPoint
      _ = suffixCount * lowerCount + dense.card * (2 * q * lowerCount) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite]
        have hfilter :
            (Finset.univ.filter fun tail : Fin n → Fin (k + 1) => tail ∈ dense) =
              dense := by ext; simp
        rw [hfilter]
        simp [suffixCount]
  have hincidence :
      lowerCount * suffixCount ≤
        q * ∑ tail : Fin n → Fin (k + 1),
          (lowerPrefixSection k m n words tail).card := by
    calc
      lowerCount * suffixCount =
          ∑ head : Fin m → Fin k, suffixCount := by
            simp [lowerCount, suffixCount]
      _ ≤ ∑ head : Fin m → Fin k,
          q * (wordSuffixFiber (k + 1) m n words
            (fun coordinate => (head coordinate).castSucc)).card := by
              apply Finset.sum_le_sum
              intro head _
              exact huniform head
      _ = q * ∑ tail : Fin n → Fin (k + 1),
          (lowerPrefixSection k m n words tail).card := by
            rw [← Finset.mul_sum, sum_card_lowerPrefixSection]
  have hlowerPos : 0 < lowerCount := by
    exact pow_pos hk m
  have hcancel : lowerCount * suffixCount ≤
      dense.card * (2 * q * lowerCount) := by
    have hdouble := Nat.mul_le_mul_left 2 hincidence
    have hdouble' : 2 * lowerCount * suffixCount ≤
        2 * q * ∑ tail : Fin n → Fin (k + 1),
          (lowerPrefixSection k m n words tail).card := by
      simpa [mul_assoc] using hdouble
    have hcombined := hdouble'.trans hsumPoint'
    nlinarith
  change suffixCount ≤ 2 * q * dense.card
  apply Nat.le_of_mul_le_mul_left (c := lowerCount)
  · simpa [mul_assoc, mul_left_comm, mul_comm] using hcancel
  · exact hlowerPos

noncomputable def lowerLineSuffixIntersection (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin (k + 1)))
    (line : Line (Fin k) (Fin m)) : Finset (Fin n → Fin (k + 1)) :=
  Finset.univ.filter fun tail =>
    LowerLineSectionFull (wordPrefixSection (k + 1) m n words tail) line

noncomputable def lowerLineIntersectionColor (k m n bound : ℕ)
    (words : Finset (Fin (m + n) → Fin (k + 1)))
    (line : Line (Fin k) (Fin m)) : Bool :=
  decide ((k + 1) ^ n ≤
    bound * (lowerLineSuffixIntersection k m n words line).card)

@[simp] lemma lowerLineIntersectionColor_eq_true {k m n bound : ℕ}
    {words : Finset (Fin (m + n) → Fin (k + 1))}
    {line : Line (Fin k) (Fin m)} :
    lowerLineIntersectionColor k m n bound words line = true ↔
      (k + 1) ^ n ≤
        bound * (lowerLineSuffixIntersection k m n words line).card := by
  simp [lowerLineIntersectionColor]

@[simp] lemma mem_lowerLineSuffixIntersection {k m n : ℕ}
    {words : Finset (Fin (m + n) → Fin (k + 1))}
    {line : Line (Fin k) (Fin m)} {tail : Fin n → Fin (k + 1)} :
    tail ∈ lowerLineSuffixIntersection k m n words line ↔
      ∀ value : Fin k,
        (wordBlockEquiv (k + 1) m n).symm
          (extendLowerAlphabetLine line value.castSucc, tail) ∈ words := by
  simp [lowerLineSuffixIntersection, LowerLineSectionFull]

@[simp] lemma lowerLineSectionColor_wordPrefixSection_eq_true {k m n : ℕ}
    {words : Finset (Fin (m + n) → Fin (k + 1))}
    {line : Line (Fin k) (Fin m)} {tail : Fin n → Fin (k + 1)} :
    lowerLineSectionColor (wordPrefixSection (k + 1) m n words tail) line = true ↔
      tail ∈ lowerLineSuffixIntersection k m n words line := by
  simp [lowerLineSuffixIntersection]

lemma lowerLineSuffixIntersection_composeParameters {k m r n s : ℕ}
    (cylinder : SubspaceCylinder (Fin r) (Fin (k + 1)) (Fin n) (Fin s))
    (subspace : Subspace (Fin m) (Fin k) (Fin r))
    (words : Finset (Fin n → Fin (k + 1))) (line : Line (Fin k) (Fin m)) :
    lowerLineSuffixIntersection k m s
        (cylinderWords
          (cylinder.composeParameters (extendLowerAlphabetSubspace subspace)) words) line =
      lowerLineSuffixIntersection k r s (cylinderWords cylinder words)
        (composeLine subspace line) := by
  ext tail
  simp only [mem_lowerLineSuffixIntersection]
  constructor <;> intro hline value
  · have hmember := hline value
    rw [mem_cylinderWords, SubspaceCylinder.composeParameters_toSubspace,
      composeSubspace_apply, ← extendLowerAlphabetLine_composeLine_apply_castSucc,
      ← mem_cylinderWords] at hmember
    exact hmember
  · have hmember := hline value
    rw [mem_cylinderWords, SubspaceCylinder.composeParameters_toSubspace,
      composeSubspace_apply, ← extendLowerAlphabetLine_composeLine_apply_castSucc,
      ← mem_cylinderWords]
    exact hmember

noncomputable def fullLowerLines {k m : ℕ}
    (words : Finset (Fin m → Fin (k + 1))) :
    Finset (Line (Fin k) (Fin m)) :=
  Finset.univ.filter fun line => LowerLineSectionFull words line

@[simp] lemma mem_fullLowerLines {k m : ℕ}
    {words : Finset (Fin m → Fin (k + 1))}
    {line : Line (Fin k) (Fin m)} :
    line ∈ fullLowerLines words ↔ LowerLineSectionFull words line := by
  simp [fullLowerLines]

lemma card_fullLowerLines_le_card_replacementIntersection_sdiff {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) (hfree : LineFree words) :
    (fullLowerLines words).card ≤ (replacementIntersection words \ words).card := by
  apply Finset.card_le_card_of_injOn
    (fun line : Line (Fin k) (Fin n) =>
      extendLowerAlphabetLine line (Fin.last k))
  · intro line hline
    change extendLowerAlphabetLine line (Fin.last k) ∈
      replacementIntersection words \ words
    change line ∈ fullLowerLines words at hline
    rw [Finset.mem_sdiff]
    have hfull := mem_fullLowerLines.mp hline
    exact ⟨extendLowerAlphabetLine_last_mem_replacementIntersection line hfull,
      extendLowerAlphabetLine_last_not_mem_of_lineFree hfree line hfull⟩
  · intro first _ second _ heq
    apply (lowerLineTopEquiv k n).injective
    exact Subtype.ext heq

lemma replacementComplement_has_excess {k n target : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) (hfree : LineFree words)
    (baseline loss gain : ℚ)
    (hdensity : baseline - loss ≤ wordDensity (k + 1) n words)
    (hfull : target * k ^ n ≤ (fullLowerLines words).card)
    (hthresholdNonneg : 0 ≤ baseline + gain)
    (hthresholdOne : baseline + gain ≤ 1)
    (hmargin :
      (loss + gain) * (((k + 1) ^ n : ℕ) : ℚ) +
          (1 - (baseline + gain)) * (k ^ n : ℚ) <
        (baseline + gain) * (target * k ^ n : ℕ)) :
    (baseline + gain) * (((replacementIntersection words)ᶜ).card : ℚ) <
      ((words ∩ (replacementIntersection words)ᶜ).card : ℚ) := by
  let structured := replacementIntersection words
  let inside := words ∩ structured
  let outside := words ∩ structuredᶜ
  let missing := structured \ words
  let universeCount := (k + 1) ^ n
  have huniverse : Fintype.card (Fin n → Fin (k + 1)) = universeCount := by
    simp [universeCount]
  have hinside : inside.card ≤ k ^ n := by
    simpa only [inside, structured] using
      card_inter_replacementIntersection_le words hfree
  have hmissing : target * k ^ n ≤ missing.card := by
    exact hfull.trans ((card_fullLowerLines_le_card_replacementIntersection_sdiff
      words hfree).trans_eq (by rfl))
  have hdensityCard :
      (baseline - loss) * (universeCount : ℚ) ≤ words.card := by
    have hpower : (0 : ℚ) < universeCount := by
      dsimp [universeCount]
      positivity
    unfold wordDensity at hdensity
    rw [div_eq_mul_inv] at hdensity
    have := mul_le_mul_of_nonneg_right hdensity hpower.le
    field_simp at this
    simpa only [universeCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using this
  have hwordsSplit : (words.card : ℚ) = inside.card + outside.card := by
    have hcard := Finset.card_inter_add_card_sdiff words structured
    rw [Finset.sdiff_eq_inter_compl] at hcard
    simpa only [inside, outside, Nat.cast_add] using congrArg (fun value : ℕ => (value : ℚ)) hcard.symm
  have hstructuredSplit : (structured.card : ℚ) = inside.card + missing.card := by
    have hcard := Finset.card_sdiff_add_card_inter structured words
    rw [Finset.inter_comm] at hcard
    simpa only [inside, missing, Nat.cast_add, add_comm] using
      congrArg (fun value : ℕ => (value : ℚ)) hcard.symm
  have hcomplementSplit : (((structuredᶜ).card : ℕ) : ℚ) =
      universeCount - structured.card := by
    rw [Finset.card_compl, huniverse, Nat.cast_sub]
    have hcard := Finset.card_le_univ structured
    rwa [huniverse] at hcard
  have hinsideRat : (inside.card : ℚ) ≤ k ^ n := by exact_mod_cast hinside
  have hmissingRat : (target * k ^ n : ℕ) ≤ (missing.card : ℚ) := by
    exact_mod_cast hmissing
  have hinsideCoefficient : 0 ≤ 1 - (baseline + gain) := sub_nonneg.mpr hthresholdOne
  have hlower :
      -(loss + gain) * universeCount -
            (1 - (baseline + gain)) * k ^ n +
          (baseline + gain) * (target * k ^ n : ℕ) ≤
        (outside.card : ℚ) - (baseline + gain) * (structuredᶜ).card := by
    rw [hwordsSplit] at hdensityCard
    rw [hcomplementSplit, hstructuredSplit]
    have hinsideBound := mul_le_mul_of_nonneg_left hinsideRat hinsideCoefficient
    have hmissingBound := mul_le_mul_of_nonneg_left hmissingRat hthresholdNonneg
    nlinarith
  have hpositive : 0 <
      -(loss + gain) * universeCount -
            (1 - (baseline + gain)) * k ^ n +
          (baseline + gain) * (target * k ^ n : ℕ) := by
    nlinarith
  have hexcess := sub_pos.mp (hpositive.trans_le hlower)
  simpa only [outside, structured] using hexcess

theorem exists_replacementFailureCell_excess {k n : ℕ}
    (selected words : Finset (Fin n → Fin (k + 1))) (threshold : ℚ)
    (hexcess : threshold * (((replacementIntersection words)ᶜ).card : ℚ) <
      ((selected ∩ (replacementIntersection words)ᶜ).card : ℚ)) :
    ∃ pivot : Fin k,
      threshold * ((replacementFailureCell pivot words).card : ℚ) <
        ((selected ∩ replacementFailureCell pivot words).card : ℚ) := by
  by_contra hpivot
  push Not at hpivot
  have hsum :
      ∑ pivot : Fin k,
          ((selected ∩ replacementFailureCell pivot words).card : ℚ) ≤
        ∑ pivot : Fin k,
          threshold * ((replacementFailureCell pivot words).card : ℚ) := by
    exact Finset.sum_le_sum fun pivot _ => hpivot pivot
  have hleft :
      ∑ pivot : Fin k,
          ((selected ∩ replacementFailureCell pivot words).card : ℚ) =
        ((selected ∩ (replacementIntersection words)ᶜ).card : ℚ) := by
    exact_mod_cast sum_card_inter_replacementFailureCell selected words
  have hright :
      ∑ pivot : Fin k,
          threshold * ((replacementFailureCell pivot words).card : ℚ) =
        threshold * (((replacementIntersection words)ᶜ).card : ℚ) := by
    rw [← Finset.mul_sum]
    congr 1
    exact_mod_cast sum_card_replacementFailureCell words
  rw [hleft, hright] at hsum
  exact (hexcess.trans_le hsum).false

lemma replacementComplement_has_margin {k n target : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) (hfree : LineFree words)
    (baseline loss gain margin : ℚ)
    (hdensity : baseline - loss ≤ wordDensity (k + 1) n words)
    (hfull : target * k ^ n ≤ (fullLowerLines words).card)
    (hthresholdNonneg : 0 ≤ baseline + gain)
    (hthresholdOne : baseline + gain ≤ 1)
    (hmargin :
      (loss + gain + margin) * (((k + 1) ^ n : ℕ) : ℚ) +
          (1 - (baseline + gain)) * (k ^ n : ℚ) ≤
        (baseline + gain) * (target * k ^ n : ℕ)) :
    (baseline + gain) * (((replacementIntersection words)ᶜ).card : ℚ) +
        margin * (((k + 1) ^ n : ℕ) : ℚ) ≤
      ((words ∩ (replacementIntersection words)ᶜ).card : ℚ) := by
  let structured := replacementIntersection words
  let inside := words ∩ structured
  let outside := words ∩ structuredᶜ
  let missing := structured \ words
  let universeCount := (k + 1) ^ n
  have huniverse : Fintype.card (Fin n → Fin (k + 1)) = universeCount := by
    simp [universeCount]
  have hinside : inside.card ≤ k ^ n := by
    simpa only [inside, structured] using
      card_inter_replacementIntersection_le words hfree
  have hmissing : target * k ^ n ≤ missing.card := by
    exact hfull.trans ((card_fullLowerLines_le_card_replacementIntersection_sdiff
      words hfree).trans_eq (by rfl))
  have hdensityCard :
      (baseline - loss) * (universeCount : ℚ) ≤ words.card := by
    have hpower : (0 : ℚ) < universeCount := by
      dsimp [universeCount]
      positivity
    unfold wordDensity at hdensity
    rw [div_eq_mul_inv] at hdensity
    have := mul_le_mul_of_nonneg_right hdensity hpower.le
    field_simp at this
    simpa only [universeCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using this
  have hwordsSplit : (words.card : ℚ) = inside.card + outside.card := by
    have hcard := Finset.card_inter_add_card_sdiff words structured
    rw [Finset.sdiff_eq_inter_compl] at hcard
    simpa only [inside, outside, Nat.cast_add] using
      congrArg (fun value : ℕ => (value : ℚ)) hcard.symm
  have hstructuredSplit : (structured.card : ℚ) = inside.card + missing.card := by
    have hcard := Finset.card_sdiff_add_card_inter structured words
    rw [Finset.inter_comm] at hcard
    simpa only [inside, missing, Nat.cast_add, add_comm] using
      congrArg (fun value : ℕ => (value : ℚ)) hcard.symm
  have hcomplementSplit : (((structuredᶜ).card : ℕ) : ℚ) =
      universeCount - structured.card := by
    rw [Finset.card_compl, huniverse, Nat.cast_sub]
    have hcard := Finset.card_le_univ structured
    rwa [huniverse] at hcard
  have hinsideRat : (inside.card : ℚ) ≤ k ^ n := by exact_mod_cast hinside
  have hmissingRat : (target * k ^ n : ℕ) ≤ (missing.card : ℚ) := by
    exact_mod_cast hmissing
  have hinsideCoefficient : 0 ≤ 1 - (baseline + gain) := sub_nonneg.mpr hthresholdOne
  have hlower :
      -(loss + gain) * universeCount -
            (1 - (baseline + gain)) * k ^ n +
          (baseline + gain) * (target * k ^ n : ℕ) ≤
        (outside.card : ℚ) - (baseline + gain) * (structuredᶜ).card := by
    rw [hwordsSplit] at hdensityCard
    rw [hcomplementSplit, hstructuredSplit]
    have hinsideBound := mul_le_mul_of_nonneg_left hinsideRat hinsideCoefficient
    have hmissingBound := mul_le_mul_of_nonneg_left hmissingRat hthresholdNonneg
    nlinarith
  have hreserve : margin * universeCount ≤
      -(loss + gain) * universeCount -
            (1 - (baseline + gain)) * k ^ n +
          (baseline + gain) * (target * k ^ n : ℕ) := by
    nlinarith
  have := hreserve.trans hlower
  simpa only [outside, structured, universeCount, add_comm] using
    (le_sub_iff_add_le.mp this)

lemma replacementComplement_has_fractional_margin {k n : ℕ}
    (words : Finset (Fin n → Fin (k + 1))) (hfree : LineFree words)
    (baseline loss gain missingFraction insideFraction margin : ℚ)
    (hdensity : baseline - loss ≤ wordDensity (k + 1) n words)
    (hmissing : missingFraction * (((k + 1) ^ n : ℕ) : ℚ) ≤
      ((replacementIntersection words \ words).card : ℚ))
    (hinside : (k ^ n : ℚ) ≤
      insideFraction * (((k + 1) ^ n : ℕ) : ℚ))
    (hthresholdNonneg : 0 ≤ baseline + gain)
    (hthresholdOne : baseline + gain ≤ 1)
    (hmargin : loss + gain + margin +
        (1 - (baseline + gain)) * insideFraction ≤
      (baseline + gain) * missingFraction) :
    (baseline + gain) * (((replacementIntersection words)ᶜ).card : ℚ) +
        margin * (((k + 1) ^ n : ℕ) : ℚ) ≤
      ((words ∩ (replacementIntersection words)ᶜ).card : ℚ) := by
  let structured := replacementIntersection words
  let inside := words ∩ structured
  let outside := words ∩ structuredᶜ
  let missing := structured \ words
  let universeCount := (k + 1) ^ n
  have huniverse : Fintype.card (Fin n → Fin (k + 1)) = universeCount := by
    simp [universeCount]
  have hinsideCard : inside.card ≤ k ^ n := by
    simpa only [inside, structured] using
      card_inter_replacementIntersection_le words hfree
  have hdensityCard :
      (baseline - loss) * (universeCount : ℚ) ≤ words.card := by
    have hpower : (0 : ℚ) < universeCount := by
      dsimp [universeCount]
      positivity
    unfold wordDensity at hdensity
    rw [div_eq_mul_inv] at hdensity
    have := mul_le_mul_of_nonneg_right hdensity hpower.le
    field_simp at this
    simpa only [universeCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using this
  have hwordsSplit : (words.card : ℚ) = inside.card + outside.card := by
    have hcard := Finset.card_inter_add_card_sdiff words structured
    rw [Finset.sdiff_eq_inter_compl] at hcard
    simpa only [inside, outside, Nat.cast_add] using
      congrArg (fun value : ℕ => (value : ℚ)) hcard.symm
  have hstructuredSplit : (structured.card : ℚ) = inside.card + missing.card := by
    have hcard := Finset.card_sdiff_add_card_inter structured words
    rw [Finset.inter_comm] at hcard
    simpa only [inside, missing, Nat.cast_add, add_comm] using
      congrArg (fun value : ℕ => (value : ℚ)) hcard.symm
  have hcomplementSplit : (((structuredᶜ).card : ℕ) : ℚ) =
      universeCount - structured.card := by
    rw [Finset.card_compl, huniverse, Nat.cast_sub]
    have hcard := Finset.card_le_univ structured
    rwa [huniverse] at hcard
  have hinsideRat : (inside.card : ℚ) ≤ insideFraction * universeCount := by
    exact (by exact_mod_cast hinsideCard : (inside.card : ℚ) ≤ k ^ n).trans
      (by simpa only [universeCount, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        using hinside)
  have hmissingRat : missingFraction * universeCount ≤ (missing.card : ℚ) := by
    simpa only [missing, structured, universeCount, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one] using hmissing
  have hinsideCoefficient : 0 ≤ 1 - (baseline + gain) :=
    sub_nonneg.mpr hthresholdOne
  have hlower :
      -(loss + gain) * universeCount -
            (1 - (baseline + gain)) * (insideFraction * universeCount) +
          (baseline + gain) * (missingFraction * universeCount) ≤
        (outside.card : ℚ) - (baseline + gain) * (structuredᶜ).card := by
    rw [hwordsSplit] at hdensityCard
    rw [hcomplementSplit, hstructuredSplit]
    have hinsideBound :=
      mul_le_mul_of_nonneg_left hinsideRat hinsideCoefficient
    have hmissingBound :=
      mul_le_mul_of_nonneg_left hmissingRat hthresholdNonneg
    nlinarith
  have hreserve : margin * universeCount ≤
      -(loss + gain) * universeCount -
            (1 - (baseline + gain)) * (insideFraction * universeCount) +
          (baseline + gain) * (missingFraction * universeCount) := by
    have hpower : (0 : ℚ) < universeCount := by
      dsimp [universeCount]
      positivity
    nlinarith
  have := hreserve.trans hlower
  simpa only [outside, structured, universeCount, add_comm] using
    (le_sub_iff_add_le.mp this)

theorem exists_replacementFailureCell_margin {k n : ℕ} (hk : 1 ≤ k)
    (selected words : Finset (Fin n → Fin (k + 1)))
    (threshold margin : ℚ) (hthreshold : 0 ≤ threshold) (hmargin : 0 < margin)
    (hglobal : threshold * (((replacementIntersection words)ᶜ).card : ℚ) +
        margin * (((k + 1) ^ n : ℕ) : ℚ) ≤
      ((selected ∩ (replacementIntersection words)ᶜ).card : ℚ)) :
    ∃ pivot : Fin k,
      margin * (((k + 1) ^ n : ℕ) : ℚ) ≤
          k * (replacementFailureCell pivot words).card ∧
        threshold * ((replacementFailureCell pivot words).card : ℚ) <
      ((selected ∩ replacementFailureCell pivot words).card : ℚ) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let excess : Fin k → ℚ := fun pivot =>
    (selected ∩ replacementFailureCell pivot words).card -
      threshold * (replacementFailureCell pivot words).card
  have hsumExcess : margin * (((k + 1) ^ n : ℕ) : ℚ) ≤ ∑ pivot, excess pivot := by
    have hselected :
        ∑ pivot : Fin k,
            ((selected ∩ replacementFailureCell pivot words).card : ℚ) =
          ((selected ∩ (replacementIntersection words)ᶜ).card : ℚ) := by
      exact_mod_cast sum_card_inter_replacementFailureCell selected words
    have hstructured :
        ∑ pivot : Fin k,
            ((replacementFailureCell pivot words).card : ℚ) =
          (((replacementIntersection words)ᶜ).card : ℚ) := by
      exact_mod_cast sum_card_replacementFailureCell words
    dsimp [excess]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hselected, hstructured]
    linarith
  by_contra hpivot
  push Not at hpivot
  have hpoint (pivot : Fin k) :
      (k : ℚ) * excess pivot < margin * (((k + 1) ^ n : ℕ) : ℚ) := by
    by_contra hle
    push Not at hle
    have hexcessPos : 0 < excess pivot := by
      have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
      have hmarginPower : 0 < margin * (((k + 1) ^ n : ℕ) : ℚ) := by positivity
      nlinarith
    have hinterCard :
        ((selected ∩ replacementFailureCell pivot words).card : ℚ) ≤
          (replacementFailureCell pivot words).card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hexcessLe : excess pivot ≤ (replacementFailureCell pivot words).card := by
      dsimp [excess]
      have hnonneg := mul_nonneg hthreshold
        (show (0 : ℚ) ≤ (replacementFailureCell pivot words).card by positivity)
      linarith
    have hcell : margin * (((k + 1) ^ n : ℕ) : ℚ) ≤
        k * (replacementFailureCell pivot words).card :=
      hle.trans (mul_le_mul_of_nonneg_left hexcessLe (by positivity))
    have hbad := hpivot pivot hcell
    dsimp [excess] at hexcessPos
    linarith
  have hsumPoint :
      ∑ pivot : Fin k, (k : ℚ) * excess pivot <
        ∑ _pivot : Fin k, margin * (((k + 1) ^ n : ℕ) : ℚ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun pivot _ => hpoint pivot
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin] at hsumPoint
  have hkpos : (0 : ℚ) < k := by exact_mod_cast hk
  have : ∑ pivot, excess pivot < margin * (((k + 1) ^ n : ℕ) : ℚ) := by
    nlinarith
  exact (this.trans_le hsumExcess).false

lemma le_wordDensity_iff_mul_pow_le_card (k n : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin n → Fin k)) (density : ℚ) :
    density ≤ wordDensity k n words ↔
      density * (k ^ n : ℚ) ≤ words.card := by
  have hpower : (0 : ℚ) < k ^ n := by positivity
  unfold wordDensity
  rw [le_div_iff₀ hpower]

lemma mul_wordDensity_lt_wordDensity_iff {k n : ℕ} (hk : 1 ≤ k)
    (factor : ℚ) (first second : Finset (Fin n → Fin k)) :
    factor * wordDensity k n first < wordDensity k n second ↔
      factor * first.card < second.card := by
  have hpower : (0 : ℚ) < k ^ n := by positivity
  unfold wordDensity
  constructor <;> intro h
  · have := mul_lt_mul_of_pos_right h hpower
    field_simp at this
    simpa [mul_assoc] using this
  · rw [show factor * (first.card / (k ^ n : ℚ)) =
      (factor * first.card) / (k ^ n : ℚ) by ring]
    exact (div_lt_div_iff_of_pos_right hpower).2 h

def HasStructuredInsensitiveCorrelation
    (k minimum n : ℕ) (structuredDensity correlationFactor : ℚ)
    (words : Finset (Fin n → Fin (k + 1))) : Prop :=
  ∃ m : ℕ, minimum ≤ m ∧
    ∃ subspace : Subspace (Fin m) (Fin (k + 1)) (Fin n),
      ∃ families : Fin k → Finset (Fin m → Fin (k + 1)),
        let pulled := subspacePullback subspace words
        let structured := insensitiveIntersection Finset.univ families
        LineFree pulled ∧
          (∀ index, IsLastSymbolInsensitive k m index (families index)) ∧
          structuredDensity ≤ wordDensity (k + 1) m structured ∧
          correlationFactor * wordDensity (k + 1) m structured <
            wordDensity (k + 1) m (pulled ∩ structured)

def ExactStructuredInsensitiveCorrelation
    (k minimum : ℕ) (density : ℚ) : Prop :=
  ∃ N : ℕ, ∃ γ : ℚ, 0 < γ ∧
    ∀ words : Finset (Fin N → Fin (k + 1)),
      density ≤ wordDensity (k + 1) N words → LineFree words →
        HasStructuredInsensitiveCorrelation k minimum N γ (density + γ) words

def StructuredInsensitiveCorrelation (k : ℕ) : Prop :=
  ∀ density : ℚ, 0 < density → ∃ γ : ℚ, 0 < γ ∧ ∀ minimum : ℕ,
    ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ words : Finset (Fin n → Fin (k + 1)),
        density ≤ wordDensity (k + 1) n words → LineFree words →
          HasStructuredInsensitiveCorrelation k minimum n γ
            (wordDensity (k + 1) n words + γ) words


lemma sum_card_lowerLineSuffixIntersection (k m n : ℕ)
    (words : Finset (Fin (m + n) → Fin (k + 1))) :
    ∑ line : Line (Fin k) (Fin m),
        (lowerLineSuffixIntersection k m n words line).card =
      ∑ tail : Fin n → Fin (k + 1),
        (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card := by
  classical
  simp only [lowerLineSuffixIntersection, fullLowerLines, Finset.card_filter]
  rw [Finset.sum_comm]

noncomputable def lineRichSuffixes (k m n bound : ℕ)
    (words : Finset (Fin (m + n) → Fin (k + 1))) :
    Finset (Fin n → Fin (k + 1)) :=
  Finset.univ.filter fun tail =>
    (k + 1) ^ m - k ^ m ≤
      2 * bound * (fullLowerLines
        (wordPrefixSection (k + 1) m n words tail)).card

@[simp] lemma mem_lineRichSuffixes {k m n bound : ℕ}
    {words : Finset (Fin (m + n) → Fin (k + 1))}
    {tail : Fin n → Fin (k + 1)} :
    tail ∈ lineRichSuffixes k m n bound words ↔
      (k + 1) ^ m - k ^ m ≤
        2 * bound * (fullLowerLines
          (wordPrefixSection (k + 1) m n words tail)).card := by
  simp [lineRichSuffixes]

lemma card_le_two_mul_bound_mul_card_lineRichSuffixes
    (k m n bound : ℕ) (hm : 1 ≤ m)
    (words : Finset (Fin (m + n) → Fin (k + 1)))
    (hlines : ∀ line : Line (Fin k) (Fin m),
      (k + 1) ^ n ≤ bound *
        (lowerLineSuffixIntersection k m n words line).card) :
    (k + 1) ^ n ≤
      2 * bound * (lineRichSuffixes k m n bound words).card := by
  let lineCount := (k + 1) ^ m - k ^ m
  let suffixCount := (k + 1) ^ n
  let rich := lineRichSuffixes k m n bound words
  have hlineCount : 0 < lineCount := by
    dsimp [lineCount]
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  have hpoint : ∀ tail ∈ (Finset.univ : Finset (Fin n → Fin (k + 1))),
      2 * bound *
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card ≤
        lineCount + if tail ∈ rich then 2 * bound * lineCount else 0 := by
    intro tail _
    by_cases htail : tail ∈ rich
    · have hsection := Finset.card_le_univ
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail))
      have hsection' :
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card ≤
            lineCount := by
        simpa [lineCount, card_lowerLines] using hsection
      simp only [htail, if_true]
      exact (Nat.mul_le_mul_left (2 * bound) hsection').trans (Nat.le_add_left _ _)
    · have hsmall :
          2 * bound *
              (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card <
            lineCount := by
        simpa only [rich, mem_lineRichSuffixes, not_le] using htail
      simp only [htail, if_false, add_zero]
      exact hsmall.le
  have hsumPoint := Finset.sum_le_sum hpoint
  have hsumPoint' :
      2 * bound * ∑ tail : Fin n → Fin (k + 1),
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card ≤
        suffixCount * lineCount + rich.card * (2 * bound * lineCount) := by
    calc
      2 * bound * ∑ tail : Fin n → Fin (k + 1),
            (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card =
          ∑ tail : Fin n → Fin (k + 1),
            2 * bound *
              (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card := by
                rw [Finset.mul_sum]
      _ ≤ ∑ tail : Fin n → Fin (k + 1),
          (lineCount + if tail ∈ rich then 2 * bound * lineCount else 0) := hsumPoint
      _ = suffixCount * lineCount + rich.card * (2 * bound * lineCount) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite]
        have hfilter :
            (Finset.univ.filter fun tail : Fin n → Fin (k + 1) => tail ∈ rich) =
              rich := by ext; simp
        rw [hfilter]
        simp [suffixCount]
  have hincidence :
      lineCount * suffixCount ≤
        bound * ∑ tail : Fin n → Fin (k + 1),
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card := by
    calc
      lineCount * suffixCount = ∑ line : Line (Fin k) (Fin m), suffixCount := by
        simp [lineCount, suffixCount, card_lowerLines]
      _ ≤ ∑ line : Line (Fin k) (Fin m),
          bound * (lowerLineSuffixIntersection k m n words line).card := by
            apply Finset.sum_le_sum
            intro line _
            exact hlines line
      _ = bound * ∑ tail : Fin n → Fin (k + 1),
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card := by
            rw [← Finset.mul_sum, sum_card_lowerLineSuffixIntersection]
  have hcancel : lineCount * suffixCount ≤
      rich.card * (2 * bound * lineCount) := by
    have hdouble := Nat.mul_le_mul_left 2 hincidence
    have hdouble' : 2 * lineCount * suffixCount ≤
        2 * bound * ∑ tail : Fin n → Fin (k + 1),
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card := by
      simpa [mul_assoc] using hdouble
    have hcombined := hdouble'.trans hsumPoint'
    nlinarith
  change suffixCount ≤ 2 * bound * rich.card
  apply Nat.le_of_mul_le_mul_left (c := lineCount)
  · simpa [mul_assoc, mul_left_comm, mul_comm] using hcancel
  · exact hlineCount

theorem exists_lineRich_dense_wordPrefixSection
    (k m n bound : ℕ) (hm : 1 ≤ m)
    (words : Finset (Fin (m + n) → Fin (k + 1)))
    (hlines : ∀ line : Line (Fin k) (Fin m),
      (k + 1) ^ n ≤ bound *
        (lowerLineSuffixIntersection k m n words line).card)
    (baseline error gain loss : ℚ)
    (hglobal : baseline - error ≤ wordDensity (k + 1) (m + n) words)
    (hupper : ∀ tail,
      wordDensity (k + 1) m (wordPrefixSection (k + 1) m n words tail) ≤
        baseline + gain)
    (hsumNonneg : 0 ≤ error + gain)
    (hbudget : (2 * bound : ℕ) * (error + gain) ≤ loss + gain) :
    ∃ tail : Fin n → Fin (k + 1),
      (k + 1) ^ m - k ^ m ≤
          2 * bound *
            (fullLowerLines
              (wordPrefixSection (k + 1) m n words tail)).card ∧
        baseline - loss ≤
          wordDensity (k + 1) m
            (wordPrefixSection (k + 1) m n words tail) := by
  let rich := lineRichSuffixes k m n bound words
  let values : (Fin n → Fin (k + 1)) → ℚ := fun tail =>
    wordDensity (k + 1) m (wordPrefixSection (k + 1) m n words tail)
  have hrichCard : Fintype.card (Fin n → Fin (k + 1)) ≤
      2 * bound * rich.card := by
    simpa only [Fintype.card_fun, Fintype.card_fin, rich] using
      card_le_two_mul_bound_mul_card_lineRichSuffixes k m n bound hm words hlines
  have haverage :
      (Fintype.card (Fin n → Fin (k + 1)) : ℚ) * (baseline - error) ≤
        ∑ tail, values tail := by
    rw [show (Fintype.card (Fin n → Fin (k + 1)) : ℚ) =
        (((k + 1) ^ n : ℕ) : ℚ) by simp,
      show ∑ tail, values tail =
          (((k + 1) ^ n : ℕ) : ℚ) * wordDensity (k + 1) (m + n) words by
        simpa only [values, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
          sum_wordDensity_wordPrefixSection (k + 1) m n (by omega) words]
    exact mul_le_mul_of_nonneg_left hglobal (by positivity)
  obtain ⟨tail, htail, hdense⟩ :=
    exists_mem_of_average_and_large_subset rich values (2 * bound)
      baseline error gain loss (by simp) hrichCard haverage
      hupper hsumNonneg hbudget
  refine ⟨tail, ?_, ?_⟩
  · simpa only [rich, mem_lineRichSuffixes] using htail
  · simpa only [values] using hdense

lemma exists_lowerLineSuffixIntersection_large {k m n q total : ℕ}
    (hm : 1 ≤ m) (words : Finset (Fin (m + n) → Fin (k + 1)))
    (hlarge : total ≤ q * ∑ line : Line (Fin k) (Fin m),
      (lowerLineSuffixIntersection k m n words line).card) :
    ∃ line : Line (Fin k) (Fin m),
      total ≤ q * ((k + 1) ^ m - k ^ m) *
        (lowerLineSuffixIntersection k m n words line).card := by
  classical
  haveI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨line, _, hline⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Line (Fin k) (Fin m)))
    (fun candidate => (lowerLineSuffixIntersection k m n words candidate).card)
    Finset.univ_nonempty
  refine ⟨line, hlarge.trans ?_⟩
  calc
    q * ∑ candidate : Line (Fin k) (Fin m),
          (lowerLineSuffixIntersection k m n words candidate).card ≤
        q * (Fintype.card (Line (Fin k) (Fin m)) *
          (lowerLineSuffixIntersection k m n words line).card) := by
      gcongr
      simpa using Finset.sum_le_card_nsmul
        (Finset.univ : Finset (Line (Fin k) (Fin m)))
        (fun candidate => (lowerLineSuffixIntersection k m n words candidate).card)
        _ (fun candidate _ => hline candidate (Finset.mem_univ candidate))
    _ = q * ((k + 1) ^ m - k ^ m) *
        (lowerLineSuffixIntersection k m n words line).card := by
      rw [card_lowerLines]
      ring

lemma fullLowerLines_nonempty_of_containsLine_lowerPrefixSection {k m n : ℕ}
    {words : Finset (Fin (m + n) → Fin (k + 1))}
    {tail : Fin n → Fin (k + 1)}
    (hline : ContainsLine (lowerPrefixSection k m n words tail)) :
    (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).Nonempty := by
  obtain ⟨line, hline⟩ := hline
  refine ⟨line, mem_fullLowerLines.mpr (fun value => ?_)⟩
  rw [extendLowerAlphabetLine_apply_castSucc, mem_wordPrefixSection]
  exact mem_lowerPrefixSection.mp (hline value)

theorem exists_dimension_lowerLineSuffixIntersection_large
    (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hDHJ : DensityHalesJewettFor k) :
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ n : ℕ, ∀ words : Finset (Fin (m + n) → Fin (k + 1)),
        (∀ head : Fin m → Fin k,
          (k + 1) ^ n ≤ q * (wordSuffixFiber (k + 1) m n words
            (fun coordinate => (head coordinate).castSucc)).card) →
        ∃ line : Line (Fin k) (Fin m),
          (k + 1) ^ n ≤
            2 * q * ((k + 1) ^ m - k ^ m) *
              (lowerLineSuffixIntersection k m n words line).card := by
  obtain ⟨dimension, hdimension⟩ := hDHJ (2 * q) (by omega)
  let m := 1 + dimension
  have hm : 1 ≤ m := by simp [m]
  have hdenseSection : ∀ family : Finset (Fin m → Fin k),
      k ^ m ≤ 2 * q * family.card → ContainsLine family := by
    intro family hfamily
    exact densityDimension_add_left hk hdimension 1 family hfamily
  refine ⟨m, hm, fun n words huniform => ?_⟩
  let dense := denseLowerPrefixSections k m n (2 * q) words
  have hdenseCard : (k + 1) ^ n ≤ 2 * q * dense.card := by
    simpa only [dense] using
      card_le_two_mul_card_denseLowerPrefixSections k m n q hk words huniform
  have hdenseFull : ∀ tail ∈ dense,
      (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).Nonempty := by
    intro tail htail
    apply fullLowerLines_nonempty_of_containsLine_lowerPrefixSection
    apply hdenseSection
    simpa only [dense, mem_denseLowerPrefixSections] using htail
  have hdenseLe : dense.card ≤
      ∑ tail : Fin n → Fin (k + 1),
        (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card := by
    calc
      dense.card = ∑ tail ∈ dense, 1 := by simp
      _ ≤ ∑ tail ∈ dense,
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card := by
            apply Finset.sum_le_sum
            intro tail htail
            exact Finset.one_le_card.mpr (hdenseFull tail htail)
      _ ≤ ∑ tail ∈ (Finset.univ : Finset (Fin n → Fin (k + 1))),
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ dense)
      _ = ∑ tail : Fin n → Fin (k + 1),
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card := by simp
  have htotal : (k + 1) ^ n ≤
      2 * q * ∑ line : Line (Fin k) (Fin m),
        (lowerLineSuffixIntersection k m n words line).card := by
    calc
      (k + 1) ^ n ≤ 2 * q * dense.card := hdenseCard
      _ ≤ 2 * q * ∑ tail : Fin n → Fin (k + 1),
          (fullLowerLines (wordPrefixSection (k + 1) m n words tail)).card :=
            Nat.mul_le_mul_left (2 * q) hdenseLe
      _ = 2 * q * ∑ line : Line (Fin k) (Fin m),
          (lowerLineSuffixIntersection k m n words line).card := by
            rw [sum_card_lowerLineSuffixIntersection]
  exact exists_lowerLineSuffixIntersection_large hm words htotal

theorem exists_uniform_homogeneous_dense_lowerLines_error
    (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hDHJ : DensityHalesJewettFor k) (ε : ℚ) (hε : 0 < ε)
    (hεle : ε ≤ (1 : ℚ) / (2 * q : ℕ)) :
    ∃ N m bound : ℕ, 1 ≤ m ∧ 1 ≤ bound ∧
      ∀ words : Finset (Fin N → Fin (k + 1)),
        (k + 1) ^ N ≤ q * words.card → LineFree words →
          ∃ s : ℕ,
            ∃ cylinder : SubspaceCylinder (Fin m) (Fin (k + 1)) (Fin N) (Fin s),
              LineFree (cylinderWords cylinder words) ∧
              (∀ parameters,
                wordDensity (k + 1) N words - ε ≤
                  wordDensity (k + 1) s
                    (wordSuffixFiber (k + 1) m s
                      (cylinderWords cylinder words) parameters)) ∧
              (∀ parameters,
                (1 : ℚ) / (2 * q : ℕ) ≤
                  wordDensity (k + 1) s
                    (wordSuffixFiber (k + 1) m s
                      (cylinderWords cylinder words) parameters)) ∧
              ∀ line : Line (Fin k) (Fin m),
                (k + 1) ^ s ≤ bound *
                  (lowerLineSuffixIntersection k m s
                    (cylinderWords cylinder words) line).card := by
  let sectionQ := 2 * q
  obtain ⟨m, hm, hsections⟩ :=
    exists_dimension_lowerLineSuffixIntersection_large k sectionQ (by omega) (by omega) hDHJ
  let lineCount := (k + 1) ^ m - k ^ m
  have hlineCount : 0 < lineCount := by
    dsimp [lineCount]
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  let bound := 2 * sectionQ * lineCount
  have hsectionQ : 0 < sectionQ := by
    dsimp [sectionQ]
    omega
  have hbound : 1 ≤ bound := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) hsectionQ) hlineCount
  obtain ⟨R, hcolor⟩ := exists_lineColor_monochromatic_subspace_fin k m Bool
  have hR : 1 ≤ R := by
    obtain ⟨testSubspace, _, _⟩ := hcolor (fun _ => false)
    let parameter : Fin m := ⟨0, hm⟩
    obtain ⟨coordinate, _⟩ := testSubspace.proper parameter
    exact Fin.pos_iff_nonempty.mpr ⟨coordinate⟩
  obtain ⟨N, huniform⟩ :=
    elementaryUniformDenseContinuations (k + 1) R (by omega) hR ε hε
  refine ⟨N, m, bound, hm, hbound, fun words hdense hfree => ?_⟩
  obtain ⟨s, cylinder, hcylinder⟩ := huniform words
  have hbase : (1 : ℚ) / (q : ℚ) ≤ wordDensity (k + 1) N words :=
    (reciprocal_le_wordDensity_iff (k + 1) N q (by omega) hq words).2 hdense
  have hhalf : (1 : ℚ) / (2 * q : ℕ) ≤ (1 : ℚ) / (q : ℚ) - ε := by
    calc
      (1 : ℚ) / (2 * q : ℕ) =
          (1 : ℚ) / (q : ℚ) - (1 : ℚ) / (2 * q : ℕ) := by
            have hq0 : (q : ℚ) ≠ 0 := by positivity
            field_simp
            push_cast
            ring
      _ ≤ (1 : ℚ) / (q : ℚ) - ε := sub_le_sub_left hεle _
  have hcylinderHalf (parameters : Fin R → Fin (k + 1)) :
      (1 : ℚ) / (2 * q : ℕ) ≤
        wordDensity (k + 1) s (cylinderSection cylinder.toSubspace words parameters) := by
    exact hhalf.trans ((sub_le_sub_right hbase ε).trans (hcylinder parameters))
  let cube := cylinderWords cylinder words
  let color : Line (Fin k) (Fin R) → Bool :=
    lowerLineIntersectionColor k R s bound cube
  obtain ⟨subspace, value, hmono⟩ := hcolor color
  let finalCylinder :=
    cylinder.composeParameters (extendLowerAlphabetSubspace subspace)
  let finalCube := cylinderWords finalCylinder words
  have hfinalFiber (parameters : Fin m → Fin (k + 1)) :
      wordSuffixFiber (k + 1) m s finalCube parameters =
        cylinderSection cylinder.toSubspace words
          (extendLowerAlphabetSubspace subspace parameters) := by
    rw [show finalCube = cylinderWords finalCylinder words by rfl,
      wordSuffixFiber_cylinderWords]
    ext tail
    simp [finalCylinder, SubspaceCylinder.composeParameters_toSubspace,
      composeSubspace_apply]
  have hfinalHalf (parameters : Fin m → Fin (k + 1)) :
      (1 : ℚ) / (2 * q : ℕ) ≤
        wordDensity (k + 1) s
          (wordSuffixFiber (k + 1) m s finalCube parameters) := by
    rw [hfinalFiber]
    exact hcylinderHalf _
  have hfinalBaseline (parameters : Fin m → Fin (k + 1)) :
      wordDensity (k + 1) N words - ε ≤
        wordDensity (k + 1) s
          (wordSuffixFiber (k + 1) m s finalCube parameters) := by
    rw [hfinalFiber]
    exact hcylinder _
  have hfinalUniform (head : Fin m → Fin k) :
      (k + 1) ^ s ≤ sectionQ *
        (wordSuffixFiber (k + 1) m s finalCube
          (fun coordinate => (head coordinate).castSucc)).card := by
    apply (reciprocal_le_wordDensity_iff (k + 1) s sectionQ
      (by omega) (by omega) _).1
    simpa only [sectionQ] using
      hfinalHalf (fun coordinate => (head coordinate).castSucc)
  obtain ⟨denseLine, hdenseLine⟩ := hsections s finalCube hfinalUniform
  have hdenseLine' : (k + 1) ^ s ≤ bound *
      (lowerLineSuffixIntersection k m s finalCube denseLine).card := by
    simpa only [bound, lineCount] using hdenseLine
  have hcolorTrue : color (composeLine subspace denseLine) = true := by
    apply lowerLineIntersectionColor_eq_true.mpr
    rw [← lowerLineSuffixIntersection_composeParameters
      cylinder subspace words denseLine]
    exact hdenseLine'
  have hvalue : value = true := (hmono denseLine).symm.trans hcolorTrue
  have hfinalDense (line : Line (Fin k) (Fin m)) :
      (k + 1) ^ s ≤ bound *
        (lowerLineSuffixIntersection k m s finalCube line).card := by
    have hlineColor : color (composeLine subspace line) = true :=
      (hmono line).trans hvalue
    have hlineDense := lowerLineIntersectionColor_eq_true.mp hlineColor
    rw [← lowerLineSuffixIntersection_composeParameters cylinder subspace words line]
      at hlineDense
    exact hlineDense
  refine ⟨s, finalCylinder, ?_, ?_, ?_, ?_⟩
  · exact lineFree_cylinderWords finalCylinder words hfree
  · intro parameters
    simpa only [finalCube] using hfinalBaseline parameters
  · intro parameters
    simpa only [finalCube] using hfinalHalf parameters
  · intro line
    simpa only [finalCube] using hfinalDense line

theorem exists_uniform_homogeneous_dense_lowerLines
    (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hDHJ : DensityHalesJewettFor k) :
    ∃ N m bound : ℕ, 1 ≤ m ∧ 1 ≤ bound ∧
      ∀ words : Finset (Fin N → Fin (k + 1)),
        (k + 1) ^ N ≤ q * words.card → LineFree words →
          ∃ s : ℕ,
            ∃ cylinder : SubspaceCylinder (Fin m) (Fin (k + 1)) (Fin N) (Fin s),
              LineFree (cylinderWords cylinder words) ∧
              (∀ parameters,
                (1 : ℚ) / (2 * q : ℕ) ≤
                  wordDensity (k + 1) s
                    (wordSuffixFiber (k + 1) m s
                      (cylinderWords cylinder words) parameters)) ∧
              ∀ line : Line (Fin k) (Fin m),
                (k + 1) ^ s ≤ bound *
                  (lowerLineSuffixIntersection k m s
                    (cylinderWords cylinder words) line).card := by
  let ε : ℚ := (1 : ℚ) / (2 * q : ℕ)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  obtain ⟨N, m, bound, hm, hbound, hresult⟩ :=
    exists_uniform_homogeneous_dense_lowerLines_error k q hk hq hDHJ ε hε le_rfl
  refine ⟨N, m, bound, hm, hbound, fun words hdense hfree => ?_⟩
  obtain ⟨s, cylinder, hcylinderFree, _, hcylinderHalf, hlines⟩ :=
    hresult words hdense hfree
  exact ⟨s, cylinder, hcylinderFree, hcylinderHalf, hlines⟩

theorem exists_uniform_homogeneous_dense_lowerLines_error_largeDimension
    (k q : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hDHJ : DensityHalesJewettFor k) :
    ∃ bound : ℕ, 1 ≤ bound ∧
      ∀ ε : ℚ, 0 < ε → ε ≤ (1 : ℚ) / (2 * q : ℕ) → ∀ minimum : ℕ,
        ∃ N m : ℕ, minimum ≤ m ∧ 1 ≤ m ∧
          ∀ words : Finset (Fin N → Fin (k + 1)),
            (k + 1) ^ N ≤ q * words.card → LineFree words →
              ∃ s : ℕ,
                ∃ cylinder : SubspaceCylinder (Fin m) (Fin (k + 1)) (Fin N) (Fin s),
                  LineFree (cylinderWords cylinder words) ∧
                  (∀ parameters,
                    wordDensity (k + 1) N words - ε ≤
                      wordDensity (k + 1) s
                        (wordSuffixFiber (k + 1) m s
                          (cylinderWords cylinder words) parameters)) ∧
                  (∀ parameters,
                    (1 : ℚ) / (2 * q : ℕ) ≤
                      wordDensity (k + 1) s
                        (wordSuffixFiber (k + 1) m s
                          (cylinderWords cylinder words) parameters)) ∧
                  ∀ line : Line (Fin k) (Fin m),
                    (k + 1) ^ s ≤ bound *
                      (lowerLineSuffixIntersection k m s
                        (cylinderWords cylinder words) line).card := by
  let sectionQ := 2 * q
  obtain ⟨sectionDimension, hsectionDimension, hsections⟩ :=
    exists_dimension_lowerLineSuffixIntersection_large
      k sectionQ (by omega) (by omega) hDHJ
  let lineCount := (k + 1) ^ sectionDimension - k ^ sectionDimension
  have hlineCount : 0 < lineCount := by
    dsimp [lineCount]
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  let bound := 2 * sectionQ * lineCount
  have hsectionQ : 0 < sectionQ := by
    dsimp [sectionQ]
    omega
  have hbound : 1 ≤ bound := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) hsectionQ) hlineCount
  refine ⟨bound, hbound, fun ε hε hεle minimum => ?_⟩
  let m := sectionDimension + minimum
  have hmMinimum : minimum ≤ m := by simp [m]
  have hm : 1 ≤ m := hsectionDimension.trans (Nat.le_add_right _ _)
  obtain ⟨R, hcolor⟩ := exists_lineColor_monochromatic_subspace_fin k m Bool
  have hR : 1 ≤ R := by
    obtain ⟨testSubspace, _, _⟩ := hcolor (fun _ => false)
    let parameter : Fin m := ⟨0, hm⟩
    obtain ⟨coordinate, _⟩ := testSubspace.proper parameter
    exact Fin.pos_iff_nonempty.mpr ⟨coordinate⟩
  obtain ⟨N, huniform⟩ :=
    elementaryUniformDenseContinuations (k + 1) R (by omega) hR ε hε
  refine ⟨N, m, hmMinimum, hm, fun words hdense hfree => ?_⟩
  obtain ⟨s, cylinder, hcylinder⟩ := huniform words
  have hbase : (1 : ℚ) / (q : ℚ) ≤ wordDensity (k + 1) N words :=
    (reciprocal_le_wordDensity_iff (k + 1) N q (by omega) hq words).2 hdense
  have hhalf : (1 : ℚ) / (2 * q : ℕ) ≤ (1 : ℚ) / (q : ℚ) - ε := by
    calc
      (1 : ℚ) / (2 * q : ℕ) =
          (1 : ℚ) / (q : ℚ) - (1 : ℚ) / (2 * q : ℕ) := by
            have hq0 : (q : ℚ) ≠ 0 := by positivity
            field_simp
            push_cast
            ring
      _ ≤ (1 : ℚ) / (q : ℚ) - ε := sub_le_sub_left hεle _
  have hcylinderHalf (parameters : Fin R → Fin (k + 1)) :
      (1 : ℚ) / (2 * q : ℕ) ≤
        wordDensity (k + 1) s (cylinderSection cylinder.toSubspace words parameters) := by
    exact hhalf.trans ((sub_le_sub_right hbase ε).trans (hcylinder parameters))
  let cube := cylinderWords cylinder words
  let color : Line (Fin k) (Fin R) → Bool :=
    lowerLineIntersectionColor k R s bound cube
  obtain ⟨subspace, value, hmono⟩ := hcolor color
  let finalCylinder :=
    cylinder.composeParameters (extendLowerAlphabetSubspace subspace)
  let finalCube := cylinderWords finalCylinder words
  have hfinalFiber (parameters : Fin m → Fin (k + 1)) :
      wordSuffixFiber (k + 1) m s finalCube parameters =
        cylinderSection cylinder.toSubspace words
          (extendLowerAlphabetSubspace subspace parameters) := by
    rw [show finalCube = cylinderWords finalCylinder words by rfl,
      wordSuffixFiber_cylinderWords]
    ext tail
    simp [finalCylinder, SubspaceCylinder.composeParameters_toSubspace,
      composeSubspace_apply]
  have hfinalHalf (parameters : Fin m → Fin (k + 1)) :
      (1 : ℚ) / (2 * q : ℕ) ≤
        wordDensity (k + 1) s
          (wordSuffixFiber (k + 1) m s finalCube parameters) := by
    rw [hfinalFiber]
    exact hcylinderHalf _
  have hfinalBaseline (parameters : Fin m → Fin (k + 1)) :
      wordDensity (k + 1) N words - ε ≤
        wordDensity (k + 1) s
          (wordSuffixFiber (k + 1) m s finalCube parameters) := by
    rw [hfinalFiber]
    exact hcylinder _
  let probeTail : Fin minimum → Fin k := fun _ => ⟨0, by omega⟩
  let probe : Subspace (Fin sectionDimension) (Fin k) (Fin m) := by
    simpa only [m] using freePrefixSubspace probeTail
  let probeSubspace := composeSubspace subspace probe
  let probeCylinder :=
    cylinder.composeParameters (extendLowerAlphabetSubspace probeSubspace)
  let probeCube := cylinderWords probeCylinder words
  have hprobeFiber (parameters : Fin sectionDimension → Fin (k + 1)) :
      wordSuffixFiber (k + 1) sectionDimension s probeCube parameters =
        cylinderSection cylinder.toSubspace words
          (extendLowerAlphabetSubspace probeSubspace parameters) := by
    rw [show probeCube = cylinderWords probeCylinder words by rfl,
      wordSuffixFiber_cylinderWords]
    ext tail
    simp [probeCylinder, SubspaceCylinder.composeParameters_toSubspace,
      composeSubspace_apply]
  have hprobeUniform (head : Fin sectionDimension → Fin k) :
      (k + 1) ^ s ≤ sectionQ *
        (wordSuffixFiber (k + 1) sectionDimension s probeCube
          (fun coordinate => (head coordinate).castSucc)).card := by
    apply (reciprocal_le_wordDensity_iff (k + 1) s sectionQ
      (by omega) (by omega) _).1
    rw [hprobeFiber]
    simpa only [sectionQ] using
      hcylinderHalf (extendLowerAlphabetSubspace probeSubspace
        (fun coordinate => (head coordinate).castSucc))
  obtain ⟨denseLine, hdenseLine⟩ := hsections s probeCube hprobeUniform
  have hdenseLine' : (k + 1) ^ s ≤ bound *
      (lowerLineSuffixIntersection k sectionDimension s probeCube denseLine).card := by
    simpa only [bound, lineCount] using hdenseLine
  have hcomposeLine :
      composeLine probeSubspace denseLine =
        composeLine subspace (composeLine probe denseLine) := by
    apply Line.ext
    funext coordinate
    simp only [composeLine, composeSubspace, probeSubspace]
    cases houter : subspace.idxFun coordinate with
    | inl value => rfl
    | inr parameter =>
        cases hinner : probe.idxFun parameter <;> rfl
  have hcolorTrue : color (composeLine subspace (composeLine probe denseLine)) = true := by
    apply lowerLineIntersectionColor_eq_true.mpr
    rw [← hcomposeLine,
      ← lowerLineSuffixIntersection_composeParameters
        cylinder probeSubspace words denseLine]
    exact hdenseLine'
  have hvalue : value = true :=
    (hmono (composeLine probe denseLine)).symm.trans hcolorTrue
  have hfinalDense (line : Line (Fin k) (Fin m)) :
      (k + 1) ^ s ≤ bound *
        (lowerLineSuffixIntersection k m s finalCube line).card := by
    have hlineColor : color (composeLine subspace line) = true :=
      (hmono line).trans hvalue
    have hlineDense := lowerLineIntersectionColor_eq_true.mp hlineColor
    rw [← lowerLineSuffixIntersection_composeParameters cylinder subspace words line]
      at hlineDense
    exact hlineDense
  refine ⟨s, finalCylinder, ?_, ?_, ?_, ?_⟩
  · exact lineFree_cylinderWords finalCylinder words hfree
  · intro parameters
    simpa only [finalCube] using hfinalBaseline parameters
  · intro parameters
    simpa only [finalCube] using hfinalHalf parameters
  · intro line
    simpa only [finalCube] using hfinalDense line

lemma exists_dimension_pow_ratio_le (k : ℕ) (hk : 1 ≤ k)
    (fraction : ℚ) (hfraction : 0 < fraction) :
    ∃ base : ℕ, ∀ m, base ≤ m →
      (k ^ m : ℚ) ≤ fraction * (((k + 1) ^ m : ℕ) : ℚ) := by
  let ratio : ℚ := k / (k + 1 : ℕ)
  have hratioNonneg : 0 ≤ ratio := by
    dsimp [ratio]
    positivity
  have hratioOne : ratio < 1 := by
    dsimp [ratio]
    rw [div_lt_one (by positivity)]
    norm_num
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hratioNonneg hratioOne
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨base, hbase⟩ := htend (fraction : ℝ) (by exact_mod_cast hfraction)
  refine ⟨base, fun m hm => ?_⟩
  have hdist := hbase m hm
  rw [dist_zero_right, norm_pow] at hdist
  change |(ratio : ℝ)| ^ m < (fraction : ℝ) at hdist
  rw [abs_of_nonneg (by exact_mod_cast hratioNonneg)] at hdist
  have hdistRat : ratio ^ m < fraction := by exact_mod_cast hdist
  have hpower : (0 : ℚ) < ((k + 1 : ℚ) ^ m) := by positivity
  rw [show ratio ^ m = (k ^ m : ℚ) / ((k + 1 : ℚ) ^ m) by
    dsimp [ratio]
    rw [div_pow]
    norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]] at hdistRat
  rw [div_lt_iff₀ hpower] at hdistRat
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hdistRat.le

lemma lowerLines_have_uniform_fraction (k m bound full : ℕ)
    (hm : 1 ≤ m) (hbound : 1 ≤ bound)
    (hfull : (k + 1) ^ m - k ^ m ≤ 2 * bound * full) :
    (1 : ℚ) / ((2 * bound * (k + 1) : ℕ) : ℚ) *
        (((k + 1) ^ m : ℕ) : ℚ) ≤ full := by
  let ratio : ℚ := k / (k + 1 : ℕ)
  have hratioNonneg : 0 ≤ ratio := by
    dsimp [ratio]
    positivity
  have hratioOne : ratio ≤ 1 := by
    dsimp [ratio]
    rw [div_le_one (by positivity)]
    norm_num
  have hpow : ratio ^ m ≤ ratio := by
    rw [show m = (m - 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_left hratioNonneg
      (pow_le_one₀ hratioNonneg hratioOne)
  have hline : (1 : ℚ) / (k + 1 : ℕ) * (((k + 1) ^ m : ℕ) : ℚ) ≤
      (((k + 1) ^ m - k ^ m : ℕ) : ℚ) := by
    have hratioPowIdentity : ratio ^ m * (((k + 1) ^ m : ℕ) : ℚ) =
        (k ^ m : ℚ) := by
      dsimp [ratio]
      rw [div_pow]
      norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      field_simp
    have hpow' : (k ^ m : ℚ) ≤
        ratio * (((k + 1) ^ m : ℕ) : ℚ) := by
      have := mul_le_mul_of_nonneg_right hpow
        (show (0 : ℚ) ≤ (((k + 1) ^ m : ℕ) : ℚ) by positivity)
      rw [hratioPowIdentity] at this
      exact this
    norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hpow'
    rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega : k ≤ k + 1) m)]
    norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hsplit : (1 : ℚ) / (k + 1 : ℕ) * (((k + 1) ^ m : ℕ) : ℚ) +
        ratio * (((k + 1) ^ m : ℕ) : ℚ) =
          (((k + 1) ^ m : ℕ) : ℚ) := by
      dsimp [ratio]
      norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hsplit
    nlinarith
  have hfullRat : (((k + 1) ^ m - k ^ m : ℕ) : ℚ) ≤
      (2 * bound : ℚ) * full := by
    exact_mod_cast hfull
  calc
    (1 : ℚ) / ((2 * bound * (k + 1) : ℕ) : ℚ) *
          (((k + 1) ^ m : ℕ) : ℚ) =
        ((1 : ℚ) / (2 * bound : ℕ)) *
          ((1 : ℚ) / (k + 1 : ℕ) * (((k + 1) ^ m : ℕ) : ℚ)) := by
            norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
            field_simp
    _ ≤ ((1 : ℚ) / (2 * bound : ℕ)) *
        (((k + 1) ^ m - k ^ m : ℕ) : ℚ) := by
          gcongr
    _ ≤ ((1 : ℚ) / (2 * bound : ℕ)) * ((2 * bound : ℚ) * full) := by
          gcongr
    _ = full := by
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      field_simp

def blockWordEquiv (α : Type*) (blocks blockSize : ℕ) :
    (Fin (blocks * blockSize) → α) ≃ (Fin blocks → Fin blockSize → α) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl α)).trans
    (Equiv.curry (Fin blocks) (Fin blockSize) α)

@[simp] lemma blockWordEquiv_apply (α : Type*) (blocks blockSize : ℕ)
    (word : Fin (blocks * blockSize) → α) (block : Fin blocks) (coordinate : Fin blockSize) :
    blockWordEquiv α blocks blockSize word block coordinate =
      word (finProdFinEquiv (block, coordinate)) := rfl

def positiveFinZero (k : ℕ) (hk : 1 ≤ k) : Fin k :=
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩

abbrev FixedBlockBase (k blocks blockSize : ℕ) (hk : 1 ≤ k) (block : Fin blocks) :=
  {base : Fin blocks → Fin blockSize → Fin k //
    base block = fun _ => positiveFinZero k hk}

def splitBlockEquiv (k blocks blockSize : ℕ) (hk : 1 ≤ k) (block : Fin blocks) :
    (Fin (blocks * blockSize) → Fin k) ≃
      FixedBlockBase k blocks blockSize hk block × (Fin blockSize → Fin k) where
  toFun word :=
    let blocksWord := blockWordEquiv (Fin k) blocks blockSize word
    (⟨Function.update blocksWord block (fun _ => positiveFinZero k hk), by
      simp⟩, blocksWord block)
  invFun pair :=
    (blockWordEquiv (Fin k) blocks blockSize).symm
      (Function.update pair.1.1 block pair.2)
  left_inv word := by
    apply (blockWordEquiv (Fin k) blocks blockSize).injective
    funext other
    by_cases hother : other = block
    · subst other
      simp
    · simp
  right_inv pair := by
    dsimp only
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · apply Subtype.ext
      funext other
      by_cases hother : other = block
      · subst other
        simpa using pair.1.2.symm
      · dsimp only
        rw [Function.update_of_ne hother, Function.update_of_ne hother]
    · simp

noncomputable def splitBlockFinset (k blocks blockSize : ℕ) (hk : 1 ≤ k)
    (block : Fin blocks) (words : Finset (Fin (blocks * blockSize) → Fin k)) :
    Finset (FixedBlockBase k blocks blockSize hk block × (Fin blockSize → Fin k)) :=
  words.map (splitBlockEquiv k blocks blockSize hk block).toEmbedding

@[simp] lemma mem_splitBlockFinset {k blocks blockSize : ℕ} {hk : 1 ≤ k}
    {block : Fin blocks} {words : Finset (Fin (blocks * blockSize) → Fin k)}
    {pair : FixedBlockBase k blocks blockSize hk block × (Fin blockSize → Fin k)} :
    pair ∈ splitBlockFinset k blocks blockSize hk block words ↔
      (splitBlockEquiv k blocks blockSize hk block).symm pair ∈ words := by
  simp [splitBlockFinset]

noncomputable def blockFiber (k blocks blockSize : ℕ) (hk : 1 ≤ k)
    (block : Fin blocks) (words : Finset (Fin (blocks * blockSize) → Fin k))
    (base : FixedBlockBase k blocks blockSize hk block) :
    Finset (Fin blockSize → Fin k) :=
  suffixFiber (splitBlockFinset k blocks blockSize hk block words) base

@[simp] lemma mem_blockFiber {k blocks blockSize : ℕ} {hk : 1 ≤ k}
    {block : Fin blocks} {words : Finset (Fin (blocks * blockSize) → Fin k)}
    {base : FixedBlockBase k blocks blockSize hk block}
    {inside : Fin blockSize → Fin k} :
    inside ∈ blockFiber k blocks blockSize hk block words base ↔
      (splitBlockEquiv k blocks blockSize hk block).symm (base, inside) ∈ words := by
  simp [blockFiber]

noncomputable def denseBlockBases (k blocks blockSize q : ℕ) (hk : 1 ≤ k)
    (block : Fin blocks) (words : Finset (Fin (blocks * blockSize) → Fin k)) :
    Finset (FixedBlockBase k blocks blockSize hk block) :=
  denseHeads q (splitBlockFinset k blocks blockSize hk block words)

@[simp] lemma mem_denseBlockBases {k blocks blockSize q : ℕ} {hk : 1 ≤ k}
    {block : Fin blocks} {words : Finset (Fin (blocks * blockSize) → Fin k)}
    {base : FixedBlockBase k blocks blockSize hk block} :
    base ∈ denseBlockBases k blocks blockSize q hk block words ↔
      k ^ blockSize ≤ 2 * q *
        (blockFiber k blocks blockSize hk block words base).card := by
  simp [denseBlockBases, blockFiber]

lemma card_le_two_mul_card_denseBlockBases
    (k blocks blockSize q : ℕ) (hk : 1 ≤ k) (block : Fin blocks)
    (words : Finset (Fin (blocks * blockSize) → Fin k))
    (hdense : k ^ (blocks * blockSize) ≤ q * words.card) :
    Fintype.card (FixedBlockBase k blocks blockSize hk block) ≤
      2 * q * (denseBlockBases k blocks blockSize q hk block words).card := by
  letI : Nonempty (Fin blockSize → Fin k) :=
    ⟨fun _ => positiveFinZero k hk⟩
  have hcard :
      Fintype.card (FixedBlockBase k blocks blockSize hk block) *
          Fintype.card (Fin blockSize → Fin k) = k ^ (blocks * blockSize) := by
    calc
      Fintype.card (FixedBlockBase k blocks blockSize hk block) *
          Fintype.card (Fin blockSize → Fin k) =
          Fintype.card
            (FixedBlockBase k blocks blockSize hk block × (Fin blockSize → Fin k)) := by
              rw [Fintype.card_prod]
      _ = Fintype.card (Fin (blocks * blockSize) → Fin k) :=
        Fintype.card_congr (splitBlockEquiv k blocks blockSize hk block).symm
      _ = k ^ (blocks * blockSize) := by simp
  have hdense' :
      Fintype.card (FixedBlockBase k blocks blockSize hk block) *
          Fintype.card (Fin blockSize → Fin k) ≤
        q * (splitBlockFinset k blocks blockSize hk block words).card := by
    simpa only [hcard, splitBlockFinset, Finset.card_map] using hdense
  simpa only [denseBlockBases] using
    card_le_two_mul_card_denseHeads q
      (splitBlockFinset k blocks blockSize hk block words) hdense'

lemma card_fixedBlockBase_mul_pow
    (k blocks blockSize : ℕ) (hk : 1 ≤ k) (block : Fin blocks) :
    Fintype.card (FixedBlockBase k blocks blockSize hk block) * k ^ blockSize =
      k ^ (blocks * blockSize) := by
  calc
    Fintype.card (FixedBlockBase k blocks blockSize hk block) * k ^ blockSize =
        Fintype.card (FixedBlockBase k blocks blockSize hk block) *
          Fintype.card (Fin blockSize → Fin k) := by simp
    _ = Fintype.card
        (FixedBlockBase k blocks blockSize hk block × (Fin blockSize → Fin k)) := by
          rw [Fintype.card_prod]
    _ = Fintype.card (Fin (blocks * blockSize) → Fin k) :=
      Fintype.card_congr (splitBlockEquiv k blocks blockSize hk block).symm
    _ = k ^ (blocks * blockSize) := by simp

noncomputable def assembleBlockLine {k blocks blockSize : ℕ} (hk : 1 ≤ k)
    {block : Fin blocks} (base : FixedBlockBase k blocks blockSize hk block)
    (line : Line (Fin k) (Fin blockSize)) :
    Line (Fin k) (Fin (blocks * blockSize)) where
  idxFun position :=
    let blockCoordinate := finProdFinEquiv.symm position
    if hblock : blockCoordinate.1 = block then line.idxFun blockCoordinate.2
    else some (base.1 blockCoordinate.1 blockCoordinate.2)
  proper := by
    obtain ⟨coordinate, hcoordinate⟩ := line.proper
    refine ⟨finProdFinEquiv (block, coordinate), ?_⟩
    simp [hcoordinate]

@[simp] lemma assembleBlockLine_apply {k blocks blockSize : ℕ}
    (hk : 1 ≤ k) {block : Fin blocks} (base : FixedBlockBase k blocks blockSize hk block)
    (line : Line (Fin k) (Fin blockSize)) (value : Fin k) :
    assembleBlockLine hk base line value =
      (splitBlockEquiv k blocks blockSize hk block).symm (base, line value) := by
  apply (blockWordEquiv (Fin k) blocks blockSize).injective
  rw [show (splitBlockEquiv k blocks blockSize hk block).symm (base, line value) =
      (blockWordEquiv (Fin k) blocks blockSize).symm
        (Function.update base.1 block (line value)) by rfl,
    Equiv.apply_symm_apply]
  funext other coordinate
  change (assembleBlockLine hk base line value) (finProdFinEquiv (other, coordinate)) =
    Function.update base.1 block (line value) other coordinate
  have hcoordinate := Equiv.symm_apply_apply finProdFinEquiv (other, coordinate)
  simp only [assembleBlockLine, Line.coe_apply]
  rw [hcoordinate]
  by_cases hother : other = block
  · subst other
    simp
  · rw [Function.update_of_ne hother]
    simp [hother]

noncomputable def selectedDenseBlockLine
    (k blocks blockSize q : ℕ) (hk : 1 ≤ k)
    (hdimension : ∀ family : Finset (Fin blockSize → Fin k),
      k ^ blockSize ≤ 2 * q * family.card → ContainsLine family)
    (words : Finset (Fin (blocks * blockSize) → Fin k))
    (block : Fin blocks)
    (base : {base // base ∈ denseBlockBases k blocks blockSize q hk block words}) :
    Line (Fin k) (Fin blockSize) :=
  Classical.choose (hdimension
    (blockFiber k blocks blockSize hk block words base.1)
    (mem_denseBlockBases.mp base.2))

lemma selectedDenseBlockLine_spec
    (k blocks blockSize q : ℕ) (hk : 1 ≤ k)
    (hdimension : ∀ family : Finset (Fin blockSize → Fin k),
      k ^ blockSize ≤ 2 * q * family.card → ContainsLine family)
    (words : Finset (Fin (blocks * blockSize) → Fin k))
    (block : Fin blocks)
    (base : {base // base ∈ denseBlockBases k blocks blockSize q hk block words})
    (value : Fin k) :
    selectedDenseBlockLine k blocks blockSize q hk hdimension words block base value ∈
      blockFiber k blocks blockSize hk block words base.1 :=
  Classical.choose_spec (hdimension
    (blockFiber k blocks blockSize hk block words base.1)
    (mem_denseBlockBases.mp base.2)) value

noncomputable def containedLines {k n : ℕ}
    (words : Finset (Fin n → Fin k)) : Finset (Line (Fin k) (Fin n)) :=
  Finset.univ.filter fun line => ∀ value, line value ∈ words

@[simp] lemma mem_containedLines {k n : ℕ}
    {words : Finset (Fin n → Fin k)} {line : Line (Fin k) (Fin n)} :
    line ∈ containedLines words ↔ ∀ value, line value ∈ words := by
  simp [containedLines]

lemma containedLines_lowerPrefixSection_eq_fullLowerLines
    (k m n : ℕ) (words : Finset (Fin (m + n) → Fin (k + 1)))
    (tail : Fin n → Fin (k + 1)) :
    containedLines (lowerPrefixSection k m n words tail) =
      fullLowerLines (wordPrefixSection (k + 1) m n words tail) := by
  ext line
  simp only [mem_containedLines, mem_fullLowerLines, LowerLineSectionFull]
  constructor <;> intro hline value
  · rw [extendLowerAlphabetLine_apply_castSucc, mem_wordPrefixSection]
    exact mem_lowerPrefixSection.mp (hline value)
  · rw [mem_lowerPrefixSection, ← extendLowerAlphabetLine_apply_castSucc,
      ← mem_wordPrefixSection]
    exact hline value

theorem exists_manyFullLowerLines_dense_wordPrefixSection
    (k m n q target : ℕ) (hk : 1 ≤ k)
    (hmany : ∀ family : Finset (Fin m → Fin k),
      k ^ m ≤ 2 * q * family.card →
        target * k ^ m ≤ (containedLines family).card)
    (words : Finset (Fin (m + n) → Fin (k + 1)))
    (huniform : ∀ head : Fin m → Fin k,
      (k + 1) ^ n ≤ q *
        (wordSuffixFiber (k + 1) m n words
          (fun coordinate => (head coordinate).castSucc)).card)
    (baseline error gain loss : ℚ)
    (hglobal : baseline - error ≤ wordDensity (k + 1) (m + n) words)
    (hupper : ∀ tail,
      wordDensity (k + 1) m (wordPrefixSection (k + 1) m n words tail) ≤
        baseline + gain)
    (hsumNonneg : 0 ≤ error + gain)
    (hbudget : (2 * q : ℕ) * (error + gain) ≤ loss + gain) :
    ∃ tail : Fin n → Fin (k + 1),
      target * k ^ m ≤
          (fullLowerLines
            (wordPrefixSection (k + 1) m n words tail)).card ∧
        baseline - loss ≤
          wordDensity (k + 1) m
            (wordPrefixSection (k + 1) m n words tail) := by
  let rich := denseLowerPrefixSections k m n (2 * q) words
  let values : (Fin n → Fin (k + 1)) → ℚ := fun tail =>
    wordDensity (k + 1) m (wordPrefixSection (k + 1) m n words tail)
  have hrichCard : Fintype.card (Fin n → Fin (k + 1)) ≤
      2 * q * rich.card := by
    simpa only [Fintype.card_fun, Fintype.card_fin, rich] using
      card_le_two_mul_card_denseLowerPrefixSections k m n q hk words huniform
  have haverage :
      (Fintype.card (Fin n → Fin (k + 1)) : ℚ) * (baseline - error) ≤
        ∑ tail, values tail := by
    rw [show (Fintype.card (Fin n → Fin (k + 1)) : ℚ) =
        (((k + 1) ^ n : ℕ) : ℚ) by simp,
      show ∑ tail, values tail =
          (((k + 1) ^ n : ℕ) : ℚ) * wordDensity (k + 1) (m + n) words by
        simpa only [values, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
          sum_wordDensity_wordPrefixSection (k + 1) m n (by omega) words]
    exact mul_le_mul_of_nonneg_left hglobal (by positivity)
  obtain ⟨tail, htail, hdense⟩ :=
    exists_mem_of_average_and_large_subset rich values (2 * q)
      baseline error gain loss (by simp) hrichCard haverage
      hupper hsumNonneg hbudget
  refine ⟨tail, ?_, ?_⟩
  · rw [← containedLines_lowerPrefixSection_eq_fullLowerLines]
    apply hmany
    simpa only [rich, mem_denseLowerPrefixSections] using htail
  · simpa only [values] using hdense

abbrev DenseBlockBaseIndex
    (k blocks blockSize q : ℕ) (hk : 1 ≤ k)
    (words : Finset (Fin (blocks * blockSize) → Fin k)) :=
  Σ block : Fin blocks,
    {base // base ∈ denseBlockBases k blocks blockSize q hk block words}

noncomputable def denseBlockFullLine
    (k blocks blockSize q : ℕ) (hk : 1 ≤ k)
    (hdimension : ∀ family : Finset (Fin blockSize → Fin k),
      k ^ blockSize ≤ 2 * q * family.card → ContainsLine family)
    (words : Finset (Fin (blocks * blockSize) → Fin k))
    (index : DenseBlockBaseIndex k blocks blockSize q hk words) :
    Line (Fin k) (Fin (blocks * blockSize)) :=
  assembleBlockLine hk index.2.1
    (selectedDenseBlockLine k blocks blockSize q hk hdimension words index.1 index.2)

lemma denseBlockFullLine_mem
    (k blocks blockSize q : ℕ) (hk : 1 ≤ k)
    (hdimension : ∀ family : Finset (Fin blockSize → Fin k),
      k ^ blockSize ≤ 2 * q * family.card → ContainsLine family)
    (words : Finset (Fin (blocks * blockSize) → Fin k))
    (index : DenseBlockBaseIndex k blocks blockSize q hk words) :
    denseBlockFullLine k blocks blockSize q hk hdimension words index ∈
      containedLines words := by
  rw [mem_containedLines]
  intro value
  rw [denseBlockFullLine, assembleBlockLine_apply, ← mem_blockFiber]
  exact selectedDenseBlockLine_spec k blocks blockSize q hk hdimension words
    index.1 index.2 value

lemma denseBlockFullLine_injective
    (k blocks blockSize q : ℕ) (hk : 1 ≤ k)
    (hdimension : ∀ family : Finset (Fin blockSize → Fin k),
      k ^ blockSize ≤ 2 * q * family.card → ContainsLine family)
    (words : Finset (Fin (blocks * blockSize) → Fin k)) :
    Function.Injective
      (denseBlockFullLine k blocks blockSize q hk hdimension words) := by
  rintro ⟨firstBlock, firstBase⟩ ⟨secondBlock, secondBase⟩ heq
  have hidx := congrArg Line.idxFun heq
  let firstLine := selectedDenseBlockLine k blocks blockSize q hk hdimension words
    firstBlock firstBase
  obtain ⟨wildcard, hwildcard⟩ := firstLine.proper
  have hblock : firstBlock = secondBlock := by
    by_contra hne
    have hfirst :
        (denseBlockFullLine k blocks blockSize q hk hdimension words
          ⟨firstBlock, firstBase⟩).idxFun
            (finProdFinEquiv (firstBlock, wildcard)) = none := by
      have hcoordinate := Equiv.symm_apply_apply finProdFinEquiv
        (firstBlock, wildcard)
      simp only [denseBlockFullLine, assembleBlockLine]
      rw [hcoordinate]
      simp [firstLine, hwildcard]
    have hsecond :
        (denseBlockFullLine k blocks blockSize q hk hdimension words
          ⟨secondBlock, secondBase⟩).idxFun
            (finProdFinEquiv (firstBlock, wildcard)) =
          some (secondBase.1.1 firstBlock wildcard) := by
      have hcoordinate := Equiv.symm_apply_apply finProdFinEquiv (firstBlock, wildcard)
      simp only [denseBlockFullLine, assembleBlockLine]
      rw [hcoordinate]
      simp [hne]
    have := congrFun hidx (finProdFinEquiv (firstBlock, wildcard))
    rw [hfirst, hsecond] at this
    contradiction
  subst secondBlock
  have hbase : firstBase = secondBase := by
    apply Subtype.ext
    apply Subtype.ext
    funext other coordinate
    by_cases hother : other = firstBlock
    · subst other
      exact (congrFun firstBase.1.2 coordinate).trans
        (congrFun secondBase.1.2 coordinate).symm
    · have hcoordinate := Equiv.symm_apply_apply finProdFinEquiv (other, coordinate)
      have hvalue := congrFun hidx (finProdFinEquiv (other, coordinate))
      simp only [denseBlockFullLine, assembleBlockLine] at hvalue
      simpa [hother] using hvalue
  cases hbase
  rfl

lemma sum_denseBlockBases_le_card_containedLines
    (k blocks blockSize q : ℕ) (hk : 1 ≤ k)
    (hdimension : ∀ family : Finset (Fin blockSize → Fin k),
      k ^ blockSize ≤ 2 * q * family.card → ContainsLine family)
    (words : Finset (Fin (blocks * blockSize) → Fin k)) :
    (∑ block : Fin blocks,
        (denseBlockBases k blocks blockSize q hk block words).card) ≤
      (containedLines words).card := by
  let embed : DenseBlockBaseIndex k blocks blockSize q hk words →
      {line // line ∈ containedLines words} := fun index =>
    ⟨denseBlockFullLine k blocks blockSize q hk hdimension words index,
      denseBlockFullLine_mem k blocks blockSize q hk hdimension words index⟩
  have hinjective : Function.Injective embed := by
    intro first second heq
    apply denseBlockFullLine_injective k blocks blockSize q hk hdimension words
    exact congrArg Subtype.val heq
  have hcard := Fintype.card_le_of_injective embed hinjective
  simpa only [DenseBlockBaseIndex, Fintype.card_sigma, Fintype.card_coe] using hcard

lemma block_dense_lines_lower_bound
    (k blocks blockSize q : ℕ) (hk : 1 ≤ k)
    (hdimension : ∀ family : Finset (Fin blockSize → Fin k),
      k ^ blockSize ≤ 2 * q * family.card → ContainsLine family)
    (words : Finset (Fin (blocks * blockSize) → Fin k))
    (hdense : k ^ (blocks * blockSize) ≤ q * words.card) :
    blocks * k ^ (blocks * blockSize) ≤
      2 * q * k ^ blockSize * (containedLines words).card := by
  have hperBlock (block : Fin blocks) :
      k ^ (blocks * blockSize) ≤
        2 * q * k ^ blockSize *
          (denseBlockBases k blocks blockSize q hk block words).card := by
    calc
      k ^ (blocks * blockSize) =
          Fintype.card (FixedBlockBase k blocks blockSize hk block) *
            k ^ blockSize := (card_fixedBlockBase_mul_pow k blocks blockSize hk block).symm
      _ ≤ (2 * q * (denseBlockBases k blocks blockSize q hk block words).card) *
            k ^ blockSize := by
          gcongr
          exact card_le_two_mul_card_denseBlockBases
            k blocks blockSize q hk block words hdense
      _ = 2 * q * k ^ blockSize *
          (denseBlockBases k blocks blockSize q hk block words).card := by ring
  have hsum :
      (∑ block : Fin blocks, k ^ (blocks * blockSize)) ≤
        ∑ block : Fin blocks,
          2 * q * k ^ blockSize *
            (denseBlockBases k blocks blockSize q hk block words).card := by
    apply Finset.sum_le_sum
    intro block _
    exact hperBlock block
  calc
    blocks * k ^ (blocks * blockSize) =
        ∑ _block : Fin blocks, k ^ (blocks * blockSize) := by simp
    _ ≤ ∑ block : Fin blocks,
        2 * q * k ^ blockSize *
          (denseBlockBases k blocks blockSize q hk block words).card := hsum
    _ = 2 * q * k ^ blockSize *
        ∑ block : Fin blocks,
          (denseBlockBases k blocks blockSize q hk block words).card := by
            rw [Finset.mul_sum]
    _ ≤ 2 * q * k ^ blockSize * (containedLines words).card := by
      gcongr
      exact sum_denseBlockBases_le_card_containedLines
        k blocks blockSize q hk hdimension words

theorem exists_dimension_many_containedLines
    (k q target minimum : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (htarget : 1 ≤ target)
    (hDHJ : DensityHalesJewettFor k) :
    ∃ m : ℕ, minimum ≤ m ∧ 1 ≤ m ∧ ∀ words : Finset (Fin m → Fin k),
      k ^ m ≤ q * words.card →
        target * k ^ m ≤ (containedLines words).card := by
  obtain ⟨blockSize, hdimension⟩ := hDHJ (2 * q) (by omega)
  have hblockSize : 1 ≤ blockSize := by
    have hdenseUniv : k ^ blockSize ≤
        2 * q * (Finset.univ : Finset (Fin blockSize → Fin k)).card := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hpower : 0 < k ^ blockSize := pow_pos (by omega) blockSize
      nlinarith
    obtain ⟨line, _⟩ := hdimension Finset.univ hdenseUniv
    obtain ⟨coordinate, _⟩ := line.proper
    exact Fin.pos_iff_nonempty.mpr ⟨coordinate⟩
  let blocks := 2 * q * k ^ blockSize * (target + minimum)
  have hblocks : 1 ≤ blocks := by
    dsimp [blocks]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq)
      (pow_pos (by omega) blockSize)) (by omega)
  have hfactor : 0 < 2 * q * k ^ blockSize :=
    Nat.mul_pos (by omega) (pow_pos (by omega) blockSize)
  have hminimumBlocks : minimum ≤ blocks := by
    calc
      minimum ≤ target + minimum := by omega
      _ ≤ (2 * q * k ^ blockSize) * (target + minimum) :=
        Nat.le_mul_of_pos_left _ hfactor
      _ = blocks := by rfl
  have hminimumDimension : minimum ≤ blocks * blockSize :=
    hminimumBlocks.trans (Nat.le_mul_of_pos_right blocks (by omega))
  refine ⟨blocks * blockSize, hminimumDimension, Nat.mul_pos hblocks hblockSize,
    fun words hdense => ?_⟩
  have hlower := block_dense_lines_lower_bound k blocks blockSize q (by omega)
    hdimension words hdense
  have heffective : (target + minimum) * k ^ (blocks * blockSize) ≤
      (containedLines words).card := by
    apply Nat.le_of_mul_le_mul_left (c := 2 * q * k ^ blockSize)
    · simpa only [blocks, mul_assoc, mul_left_comm, mul_comm] using hlower
    · exact hfactor
  exact (Nat.mul_le_mul_right _ (by omega : target ≤ target + minimum)).trans
    heffective

theorem structuredInsensitiveCorrelationExact
    (k minimum : ℕ) (density : ℚ) (hk : 2 ≤ k)
    (hdensity : 0 < density) (hdensityOne : density < 1)
    (hDHJ : DensityHalesJewettFor k) :
    ExactStructuredInsensitiveCorrelation k minimum density := by
  obtain ⟨approximation, happroximation⟩ :=
    exists_nat_one_div_lt (lt_min hdensity (sub_pos.mpr hdensityOne))
  let q := approximation + 2
  have hq : 2 ≤ q := by omega
  have hdenomOrder : (approximation + 1 : ℚ) ≤ (q : ℚ) := by
    dsimp [q]
    push_cast
    linarith
  have hreciprocalSmall : (1 : ℚ) / (q : ℚ) < min density (1 - density) :=
    (one_div_le_one_div_of_le (by positivity) hdenomOrder).trans_lt happroximation
  have hreciprocalDensity : (1 : ℚ) / (q : ℚ) < density :=
    hreciprocalSmall.trans_le (min_le_left _ _)
  have hreciprocalGap : (1 : ℚ) / (q : ℚ) < 1 - density :=
    hreciprocalSmall.trans_le (min_le_right _ _)
  let target := 8 * q
  obtain ⟨m, hmMinimum, hm, hmany⟩ :=
    exists_dimension_many_containedLines k (4 * q) target minimum hk
      (by omega) (by omega) hDHJ
  let theta : ℚ := (k ^ m : ℚ) / ((k + 1) ^ m : ℚ)
  let gamma : ℚ := theta / (8 * q * k : ℕ)
  have hthetaPos : 0 < theta := by
    dsimp [theta]
    positivity
  have hthetaNonneg : 0 ≤ theta := hthetaPos.le
  have hthetaLeOne : theta ≤ 1 := by
    dsimp [theta]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.pow_le_pow_left (by omega : k ≤ k + 1) m
  have hgammaPos : 0 < gamma := by
    dsimp [gamma]
    positivity
  have hgammaNonneg : 0 ≤ gamma := hgammaPos.le
  have hgammaLeHalf : gamma ≤ (1 : ℚ) / (2 * q : ℕ) := by
    have hdenom : (0 : ℚ) ≤ (8 * q * k : ℕ) := by positivity
    have hfirst : gamma ≤ (1 : ℚ) / (8 * q * k : ℕ) := by
      dsimp [gamma]
      exact div_le_div_of_nonneg_right hthetaLeOne hdenom
    have hdenomOrderNat : 2 * q ≤ 8 * q * k := by nlinarith
    have hdenomOrder : (((2 * q : ℕ) : ℚ)) ≤ (((8 * q * k : ℕ) : ℚ)) := by
      exact_mod_cast hdenomOrderNat
    exact hfirst.trans (one_div_le_one_div_of_le (by positivity) hdenomOrder)
  obtain ⟨N, huniform⟩ :=
    elementaryUniformDenseContinuations (k + 1) m (by omega) hm gamma hgammaPos
  refine ⟨N, gamma, hgammaPos, fun words hwords hfree => ?_⟩
  obtain ⟨s, cylinder, hcylinder⟩ := huniform words
  let cube := cylinderWords cylinder words
  have hcubeFree : LineFree cube := lineFree_cylinderWords cylinder words hfree
  have hbase : density ≤ wordDensity (k + 1) N words := hwords
  have hcubeFiber (parameters : Fin m → Fin (k + 1)) :
      wordDensity (k + 1) N words - gamma ≤
        wordDensity (k + 1) s
          (wordSuffixFiber (k + 1) m s cube parameters) := by
    rw [show cube = cylinderWords cylinder words by rfl,
      wordSuffixFiber_cylinderWords]
    exact hcylinder parameters
  have hcubeGlobal :
      wordDensity (k + 1) N words - gamma ≤
        wordDensity (k + 1) (m + s) cube :=
    le_wordDensity_of_forall_le_wordDensity_suffixFiber
      (k + 1) m s (by omega) cube _ hcubeFiber
  have hhalf (parameters : Fin m → Fin (k + 1)) :
      (1 : ℚ) / (2 * q : ℕ) ≤
        wordDensity (k + 1) s
          (wordSuffixFiber (k + 1) m s cube parameters) := by
    calc
      (1 : ℚ) / (2 * q : ℕ) =
          (1 : ℚ) / (q : ℚ) - (1 : ℚ) / (2 * q : ℕ) := by
            have hq0 : (q : ℚ) ≠ 0 := by positivity
            field_simp
            push_cast
            ring
      _ ≤ density - gamma := sub_le_sub hreciprocalDensity.le hgammaLeHalf
      _ ≤ wordDensity (k + 1) N words - gamma := sub_le_sub_right hbase gamma
      _ ≤ _ := hcubeFiber parameters
  have hlowerUniform (head : Fin m → Fin k) :
      (k + 1) ^ s ≤ 2 * q *
        (wordSuffixFiber (k + 1) m s cube
          (fun coordinate => (head coordinate).castSucc)).card := by
    apply (reciprocal_le_wordDensity_iff (k + 1) s (2 * q)
      (by omega) (by omega) _).1
    exact hhalf _
  by_cases himmediate : ∃ tail : Fin s → Fin (k + 1),
      density + gamma <
        wordDensity (k + 1) m (wordPrefixSection (k + 1) m s cube tail)
  · obtain ⟨tail, htail⟩ := himmediate
    let subspace := cylinder.toSubspace tail
    let families : Fin k → Finset (Fin m → Fin (k + 1)) := fun _ => Finset.univ
    refine ⟨m, hmMinimum, subspace, families, ?_⟩
    dsimp only
    have hpulled : subspacePullback subspace words =
        wordPrefixSection (k + 1) m s cube tail := by
      simpa only [subspace, cube] using
        (wordPrefixSection_cylinderWords cylinder words tail).symm
    constructor
    · exact lineFree_subspacePullback subspace words hfree
    constructor
    · intro index
      exact insensitive_univ k m index
    constructor
    · have hhalfLeOne : (1 : ℚ) / (2 * q : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : 1 ≤ 2 * q)
      have hgammaLeOne : gamma ≤ 1 := hgammaLeHalf.trans hhalfLeOne
      have hunivDensity :
          wordDensity (k + 1) m
              (Finset.univ : Finset (Fin m → Fin (k + 1))) = 1 := by
        unfold wordDensity
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        exact div_self (by positivity)
      simpa [families, insensitiveIntersection, hunivDensity]
        using hgammaLeOne
    · have hunivDensity :
          wordDensity (k + 1) m
              (Finset.univ : Finset (Fin m → Fin (k + 1))) = 1 := by
        unfold wordDensity
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        exact div_self (by positivity)
      rw [hpulled]
      simpa [families, insensitiveIntersection, hunivDensity]
        using htail
  · push Not at himmediate
    have hupper (tail : Fin s → Fin (k + 1)) :
        wordDensity (k + 1) m (wordPrefixSection (k + 1) m s cube tail) ≤
          density + gamma := by
      exact himmediate tail
    have hglobal : density - gamma ≤
        wordDensity (k + 1) (m + s) cube :=
      (sub_le_sub_right hbase gamma).trans hcubeGlobal
    have hbudget : ((2 * (2 * q) : ℕ) : ℚ) * (gamma + gamma) ≤
        theta + gamma := by
      have hidentity : ((2 * (2 * q) : ℕ) : ℚ) * (gamma + gamma) =
          theta / (k : ℚ) := by
        dsimp [gamma]
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        field_simp [show (q : ℚ) ≠ 0 by positivity,
          show (k : ℚ) ≠ 0 by positivity]
        all_goals ring
      have hkOne : (1 : ℚ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hthetaDiv : theta / (k : ℚ) ≤ theta :=
        div_le_self hthetaNonneg hkOne
      rw [hidentity]
      linarith
    obtain ⟨tail, hfull, hsectionDensity⟩ :=
      exists_manyFullLowerLines_dense_wordPrefixSection
        k m s (2 * q) target (by omega)
        (fun family hfamily => hmany family (by
          calc
            k ^ m ≤ 2 * (2 * q) * family.card := hfamily
            _ = 4 * q * family.card := by ring))
        cube hlowerUniform
        density gamma gamma theta hglobal hupper
        (by positivity) hbudget
    let selected := wordPrefixSection (k + 1) m s cube tail
    have hselectedFree : LineFree selected := by
      rw [show selected = subspacePullback (cylinder.toSubspace tail) words by
        simpa only [selected, cube] using wordPrefixSection_cylinderWords cylinder words tail]
      exact lineFree_subspacePullback _ words hfree
    have hthresholdNonneg : 0 ≤ density + gamma := by positivity
    have hthresholdOne : density + gamma ≤ 1 := by
      have hqOrderNat : q ≤ 2 * q := by omega
      have hqOrder : (q : ℚ) ≤ ((2 * q : ℕ) : ℚ) := by
        exact_mod_cast hqOrderNat
      have hhalfLeReciprocal : (1 : ℚ) / (2 * q : ℕ) ≤ 1 / (q : ℚ) :=
        one_div_le_one_div_of_le (by positivity) hqOrder
      have hgammaGap : gamma < 1 - density :=
        hgammaLeHalf.trans_lt (hhalfLeReciprocal.trans_lt hreciprocalGap)
      linarith
    have hmargin :
        (theta + gamma + 4 * theta) * (((k + 1) ^ m : ℕ) : ℚ) +
            (1 - (density + gamma)) * (k ^ m : ℚ) ≤
          (density + gamma) * (target * k ^ m : ℕ) := by
      have hpower : (0 : ℚ) < ((k + 1) ^ m : ℕ) := by positivity
      have hthetaMul : theta * (((k + 1) ^ m : ℕ) : ℚ) = (k ^ m : ℚ) := by
        dsimp [theta]
        norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        field_simp
      have hgammaLeTheta : gamma ≤ theta := by
        dsimp [gamma]
        apply div_le_self hthetaNonneg
        have hdenomPos : 0 < 8 * q * k := by positivity
        exact_mod_cast hdenomPos
      have hgammaMul : gamma * (((k + 1) ^ m : ℕ) : ℚ) ≤ (k ^ m : ℚ) :=
        (mul_le_mul_of_nonneg_right hgammaLeTheta hpower.le).trans_eq hthetaMul
      have hfirst :
          (theta + gamma + 4 * theta) * (((k + 1) ^ m : ℕ) : ℚ) ≤
            6 * (k ^ m : ℚ) := by nlinarith
      have hsecond :
          (1 - (density + gamma)) * (k ^ m : ℚ) ≤
            (k ^ m : ℚ) := by
        have hcoefficient : 1 - (density + gamma) ≤ 1 := by
          linarith
        have hkPowerNonneg : (0 : ℚ) ≤ (k ^ m : ℚ) := by positivity
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hcoefficient hkPowerNonneg
      have hright :
          8 * (k ^ m : ℚ) ≤
            (density + gamma) * (target * k ^ m : ℕ) := by
        have hreciprocal :
            (1 : ℚ) / (q : ℚ) * ((target * k ^ m : ℕ) : ℚ) =
              8 * (k ^ m : ℚ) := by
          dsimp [target]
          norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          field_simp [show (q : ℚ) ≠ 0 by positivity]
        rw [← hreciprocal]
        have hthresholdLower : (1 : ℚ) / (q : ℚ) ≤ density + gamma := by
          linarith
        exact mul_le_mul_of_nonneg_right hthresholdLower
          (by positivity)
      have hkPowerPos : (0 : ℚ) < (k ^ m : ℚ) := by positivity
      linarith
    have hcomplement := replacementComplement_has_margin selected hselectedFree
      density theta gamma (4 * theta) hsectionDensity hfull
      hthresholdNonneg hthresholdOne hmargin
    obtain ⟨pivot, hcellDensity, hcellCorrelation⟩ :=
      exists_replacementFailureCell_margin (by omega) selected selected
        (density + gamma) (4 * theta) hthresholdNonneg
        (by positivity) hcomplement
    let subspace := cylinder.toSubspace tail
    let families : Fin k → Finset (Fin m → Fin (k + 1)) := fun index =>
      replacementFailureFactor pivot index selected
    refine ⟨m, hmMinimum, subspace, families, ?_⟩
    dsimp only
    have hpulled : subspacePullback subspace words = selected := by
      simpa only [subspace, selected, cube] using
        (wordPrefixSection_cylinderWords cylinder words tail).symm
    have hstructured : insensitiveIntersection Finset.univ families =
        replacementFailureCell pivot selected := rfl
    constructor
    · simpa only [hpulled] using hselectedFree
    constructor
    · intro index
      exact replacementFailureFactor_isInsensitive pivot index selected
    constructor
    · rw [hstructured]
      apply (le_wordDensity_iff_mul_pow_le_card (k + 1) m (by omega) _ gamma).2
      norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hkgamma : (k : ℚ) * gamma ≤ 4 * theta := by
        have hidentity : (k : ℚ) * gamma = theta / (8 * q : ℕ) := by
          dsimp [gamma]
          norm_num only [Nat.cast_mul, Nat.cast_ofNat]
          field_simp [show (q : ℚ) ≠ 0 by positivity,
            show (k : ℚ) ≠ 0 by positivity]
        rw [hidentity]
        have hdenomOne : (1 : ℚ) ≤ ((8 * q : ℕ) : ℚ) := by
          have hdenomPos : 0 < 8 * q := by positivity
          exact_mod_cast hdenomPos
        have hdiv : theta / ((8 * q : ℕ) : ℚ) ≤ theta :=
          div_le_self hthetaNonneg hdenomOne
        nlinarith
      have hpower : (0 : ℚ) ≤ ((k + 1 : ℚ) ^ m) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hkgamma hpower
      have hcellDensity' :
          4 * theta * ((k + 1 : ℚ) ^ m) ≤
            (k : ℚ) * (replacementFailureCell pivot selected).card := by
        simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hcellDensity
      have hkpos : (0 : ℚ) < k := by positivity
      have hc : (k : ℚ) * (gamma * ((k + 1 : ℚ) ^ m)) ≤
          (k : ℚ) * (replacementFailureCell pivot selected).card := by
        calc
          (k : ℚ) * (gamma * ((k + 1 : ℚ) ^ m)) =
              (k : ℚ) * gamma * ((k + 1 : ℚ) ^ m) := by ring
          _ ≤ _ := hmul.trans hcellDensity'
      exact le_of_mul_le_mul_left hc hkpos
    · rw [hpulled, hstructured]
      exact (mul_wordDensity_lt_wordDensity_iff
        (k := k + 1) (n := m) (by omega) _ _ _).2 hcellCorrelation

set_option maxHeartbeats 800000 in
theorem structuredInsensitiveCorrelationUniformExact
    (k : ℕ) (minimumDensity : ℚ) (hk : 2 ≤ k)
    (hminimumDensity : 0 < minimumDensity)
    (hDHJ : DensityHalesJewettFor k) :
    ∃ gamma : ℚ, 0 < gamma ∧ ∀ minimum : ℕ,
      ∃ N : ℕ, ∀ density : ℚ, minimumDensity ≤ density →
        ∀ words : Finset (Fin N → Fin (k + 1)),
          density ≤ wordDensity (k + 1) N words → LineFree words →
            HasStructuredInsensitiveCorrelation
              k minimum N gamma (density + gamma) words := by
  obtain ⟨approximation, happroximation⟩ :=
    exists_nat_one_div_lt hminimumDensity
  let q := approximation + 2
  have hq : 2 ≤ q := by omega
  have hdenomOrder : (approximation + 1 : ℚ) ≤ (q : ℚ) := by
    dsimp [q]
    push_cast
    linarith
  have hreciprocalSmall : (1 : ℚ) / (q : ℚ) < minimumDensity :=
    (one_div_le_one_div_of_le (by positivity) hdenomOrder).trans_lt happroximation
  obtain ⟨bound, hbound, hhomogeneous⟩ :=
    exists_uniform_homogeneous_dense_lowerLines_error_largeDimension
      k q hk (by omega) hDHJ
  let missingFraction : ℚ := 1 / ((2 * bound * (k + 1) : ℕ) : ℚ)
  let gamma : ℚ :=
    missingFraction / ((128 * q * bound * k : ℕ) : ℚ)
  let loss : ℚ := 4 * bound * gamma
  let margin : ℚ := 4 * k * gamma
  let insideFraction : ℚ := missingFraction / (16 * q : ℕ)
  have hmissingFraction : 0 < missingFraction := by
    dsimp [missingFraction]
    positivity
  have hgamma : 0 < gamma := by
    dsimp [gamma]
    positivity
  have hgammaNonneg : 0 ≤ gamma := hgamma.le
  have hgammaHalf : gamma ≤ (1 : ℚ) / (2 * q : ℕ) := by
    dsimp [gamma, missingFraction]
    norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    field_simp
    have hboundRat : (1 : ℚ) ≤ bound := by exact_mod_cast hbound
    have hkRat : (2 : ℚ) ≤ k := by exact_mod_cast hk
    nlinarith [sq_nonneg ((bound : ℚ) - 1), sq_nonneg ((k : ℚ) - 2)]
  have hgammaReciprocal : gamma ≤ (1 : ℚ) / q :=
    hgammaHalf.trans (one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast (show q ≤ 2 * q by omega)))
  have hgammaAlphabet : gamma ≤ (1 : ℚ) / (k + 1 : ℕ) := by
    have hdenomOne : (1 : ℚ) ≤ ((128 * q * bound * k : ℕ) : ℚ) := by
      have : 0 < 128 * q * bound * k := by positivity
      exact_mod_cast this
    have hgammaMissing : gamma ≤ missingFraction := by
      dsimp [gamma]
      exact div_le_self hmissingFraction.le hdenomOne
    have hdenomOrder : k + 1 ≤ 2 * bound * (k + 1) := by
      nlinarith
    have hmissingAlphabet : missingFraction ≤ (1 : ℚ) / (k + 1 : ℕ) := by
      dsimp [missingFraction]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hdenomOrder)
    exact hgammaMissing.trans hmissingAlphabet
  have hinsideFraction : 0 < insideFraction := by
    dsimp [insideFraction]
    positivity
  obtain ⟨baseDimension, hbaseDimension⟩ :=
    exists_dimension_pow_ratio_le k (by omega) insideFraction hinsideFraction
  refine ⟨gamma, hgamma, fun minimum => ?_⟩
  obtain ⟨N, m, hmLarge, hm, hresult⟩ :=
    hhomogeneous gamma hgamma hgammaHalf (baseDimension + minimum)
  have hmMinimum : minimum ≤ m := by omega
  have hmBase : baseDimension ≤ m := by omega
  refine ⟨N, fun density hminimum words hwords hfree => ?_⟩
  have hreciprocalDensity : (1 : ℚ) / (q : ℚ) < density :=
    hreciprocalSmall.trans_le hminimum
  have hdenseReciprocal : (1 : ℚ) / (q : ℚ) ≤
      wordDensity (k + 1) N words := hreciprocalDensity.le.trans (hwords)
  have hdenseNat : (k + 1) ^ N ≤ q * words.card :=
    (reciprocal_le_wordDensity_iff (k + 1) N q (by omega) (by omega) words).1
      hdenseReciprocal
  obtain ⟨s, cylinder, hcubeFree, hcubeFiber, _, hlines⟩ :=
    hresult words hdenseNat hfree
  let zeroTail : Fin s → Fin (k + 1) := fun _ => ⟨0, by omega⟩
  let parameter : Fin m := ⟨0, hm⟩
  have hN : 1 ≤ N := by
    obtain ⟨coordinate, _⟩ := (cylinder.toSubspace zeroTail).proper parameter
    exact Fin.pos_iff_nonempty.mpr ⟨coordinate⟩
  have hdensityUpper : density ≤ (k : ℚ) / (k + 1 : ℕ) := by
    calc
      density ≤ wordDensity (k + 1) N words := hwords
      _ ≤ (((k + 1) - 1 : ℕ) : ℚ) / (k + 1 : ℚ) :=
        by simpa only [Nat.cast_add, Nat.cast_one] using
          lineFree_wordDensity_le (by omega) hN words hfree
      _ = (k : ℚ) / (k + 1 : ℕ) := by norm_num
  have hthresholdNonneg : 0 ≤ density + gamma := by
    have : 0 < density := hminimumDensity.trans_le hminimum
    positivity
  have hthresholdOne : density + gamma ≤ 1 := by
    have hdenom : (0 : ℚ) < k + 1 := by positivity
    have hsum : (k : ℚ) / (k + 1 : ℕ) + (1 : ℚ) / (k + 1 : ℕ) = 1 := by
      norm_num only [Nat.cast_add, Nat.cast_one]
      field_simp
    linarith
  let cube := cylinderWords cylinder words
  have hcubeGlobal :
      wordDensity (k + 1) N words - gamma ≤
        wordDensity (k + 1) (m + s) cube :=
    le_wordDensity_of_forall_le_wordDensity_suffixFiber
      (k + 1) m s (by omega) cube _ (fun parameters => by
        simpa only [cube] using hcubeFiber parameters)
  have hglobal : density - gamma ≤ wordDensity (k + 1) (m + s) cube :=
    (sub_le_sub_right hwords gamma).trans hcubeGlobal
  by_cases himmediate : ∃ tail : Fin s → Fin (k + 1),
      density + gamma <
        wordDensity (k + 1) m (wordPrefixSection (k + 1) m s cube tail)
  · obtain ⟨tail, htail⟩ := himmediate
    let subspace := cylinder.toSubspace tail
    let families : Fin k → Finset (Fin m → Fin (k + 1)) := fun _ => Finset.univ
    refine ⟨m, hmMinimum, subspace, families, ?_⟩
    dsimp only
    have hpulled : subspacePullback subspace words =
        wordPrefixSection (k + 1) m s cube tail := by
      simpa only [subspace, cube] using
        (wordPrefixSection_cylinderWords cylinder words tail).symm
    constructor
    · exact lineFree_subspacePullback subspace words hfree
    constructor
    · intro index
      exact insensitive_univ k m index
    constructor
    · have hgammaOne : gamma ≤ 1 := hgammaReciprocal.trans (by
          rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : 1 ≤ q))
      have hunivDensity :
          wordDensity (k + 1) m
              (Finset.univ : Finset (Fin m → Fin (k + 1))) = 1 := by
        unfold wordDensity
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        exact div_self (by positivity)
      simpa [families, insensitiveIntersection, hunivDensity] using hgammaOne
    · have hunivDensity :
          wordDensity (k + 1) m
              (Finset.univ : Finset (Fin m → Fin (k + 1))) = 1 := by
        unfold wordDensity
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        exact div_self (by positivity)
      rw [hpulled]
      simpa [families, insensitiveIntersection, hunivDensity] using htail
  · push Not at himmediate
    have hupper (tail : Fin s → Fin (k + 1)) :
        wordDensity (k + 1) m (wordPrefixSection (k + 1) m s cube tail) ≤
          density + gamma := himmediate tail
    have hbudget : ((2 * bound : ℕ) : ℚ) * (gamma + gamma) ≤ loss + gamma := by
      dsimp [loss]
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith
    obtain ⟨tail, hfull, hsectionDensity⟩ :=
      exists_lineRich_dense_wordPrefixSection
        k m s bound hm cube (fun line => by simpa only [cube] using hlines line)
        density gamma gamma loss hglobal hupper (by positivity) hbudget
    let selected := wordPrefixSection (k + 1) m s cube tail
    have hselectedFree : LineFree selected := by
      rw [show selected = subspacePullback (cylinder.toSubspace tail) words by
        simpa only [selected, cube] using wordPrefixSection_cylinderWords cylinder words tail]
      exact lineFree_subspacePullback _ words hfree
    have hfullFraction : missingFraction * (((k + 1) ^ m : ℕ) : ℚ) ≤
        ((fullLowerLines selected).card : ℚ) := by
      simpa only [missingFraction, selected] using
        lowerLines_have_uniform_fraction k m bound
          (fullLowerLines selected).card hm hbound hfull
    have hmissing : missingFraction * (((k + 1) ^ m : ℕ) : ℚ) ≤
        ((replacementIntersection selected \ selected).card : ℚ) := by
      exact hfullFraction.trans (by
        exact_mod_cast
          card_fullLowerLines_le_card_replacementIntersection_sdiff
            selected hselectedFree)
    have hinside : (k ^ m : ℚ) ≤
        insideFraction * (((k + 1) ^ m : ℕ) : ℚ) :=
      hbaseDimension m hmBase
    have hmarginArithmetic : loss + gamma + margin +
          (1 - (density + gamma)) * insideFraction ≤
        (density + gamma) * missingFraction := by
      have hthresholdLe : 1 - (density + gamma) ≤ 1 := by
        linarith
      have hinsideUpper :
          (1 - (density + gamma)) * insideFraction ≤ insideFraction := by
        apply mul_le_of_le_one_left hinsideFraction.le hthresholdLe
      have hcoefficient :
          (4 : ℚ) * bound + 1 + 4 * k ≤ 32 * bound * k := by
        have hboundRat : (1 : ℚ) ≤ bound := by exact_mod_cast hbound
        have hkRat : (2 : ℚ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hsmall : loss + gamma + margin ≤
          missingFraction / (4 * q : ℕ) := by
        rw [show loss + gamma + margin =
            missingFraction * ((4 : ℚ) * bound + 1 + 4 * k) /
              ((128 * q * bound * k : ℕ) : ℚ) by
          dsimp [loss, margin, gamma]
          ring]
        calc
          missingFraction * ((4 : ℚ) * bound + 1 + 4 * k) /
                ((128 * q * bound * k : ℕ) : ℚ) ≤
              missingFraction * (32 * bound * k) /
                ((128 * q * bound * k : ℕ) : ℚ) := by gcongr
          _ = missingFraction / (4 * q : ℕ) := by
            norm_num only [Nat.cast_mul, Nat.cast_ofNat]
            field_simp
            ring
      have hinsideSmall : insideFraction ≤
          missingFraction / (4 * q : ℕ) := by
        dsimp [insideFraction]
        norm_num only [Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        nlinarith
      have hrhs : missingFraction / q ≤
          (density + gamma) * missingFraction := by
        have hdensityGain : (1 : ℚ) / q ≤ density + gamma := by linarith
        have := mul_le_mul_of_nonneg_right hdensityGain hmissingFraction.le
        simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this
      calc
        loss + gamma + margin + (1 - (density + gamma)) * insideFraction ≤
            missingFraction / (4 * q : ℕ) +
              missingFraction / (4 * q : ℕ) :=
          add_le_add hsmall (hinsideUpper.trans hinsideSmall)
        _ ≤ missingFraction / q := by
          norm_num only [Nat.cast_mul, Nat.cast_ofNat]
          field_simp
          nlinarith [hmissingFraction]
        _ ≤ _ := hrhs
    have hcomplement := replacementComplement_has_fractional_margin
      selected hselectedFree density loss gamma missingFraction insideFraction margin
      hsectionDensity hmissing hinside hthresholdNonneg hthresholdOne hmarginArithmetic
    obtain ⟨pivot, hcellDensity, hcellCorrelation⟩ :=
      exists_replacementFailureCell_margin (by omega) selected selected
        (density + gamma) margin hthresholdNonneg (by
          dsimp [margin]
          positivity) hcomplement
    let subspace := cylinder.toSubspace tail
    let families : Fin k → Finset (Fin m → Fin (k + 1)) := fun index =>
      replacementFailureFactor pivot index selected
    refine ⟨m, hmMinimum, subspace, families, ?_⟩
    dsimp only
    have hpulled : subspacePullback subspace words = selected := by
      simpa only [subspace, selected, cube] using
        (wordPrefixSection_cylinderWords cylinder words tail).symm
    have hstructured : insensitiveIntersection Finset.univ families =
        replacementFailureCell pivot selected := rfl
    constructor
    · simpa only [hpulled] using hselectedFree
    constructor
    · intro index
      exact replacementFailureFactor_isInsensitive pivot index selected
    constructor
    · rw [hstructured]
      apply (le_wordDensity_iff_mul_pow_le_card (k + 1) m (by omega) _ gamma).2
      norm_num only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hpower : (0 : ℚ) < ((k + 1 : ℚ) ^ m) := by positivity
      have hkPos : (0 : ℚ) < k := by positivity
      have hcellDensity' :
          4 * (k : ℚ) * gamma * ((k + 1 : ℚ) ^ m) ≤
            (k : ℚ) * (replacementFailureCell pivot selected).card := by
        simpa only [margin, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
          Nat.cast_mul, Nat.cast_ofNat] using hcellDensity
      nlinarith
    · rw [hpulled, hstructured]
      exact (mul_wordDensity_lt_wordDensity_iff
        (k := k + 1) (n := m) (by omega) _ _ _).2 hcellCorrelation

theorem structuredInsensitiveCorrelation
    (k : ℕ) (hk : 2 ≤ k) (hDHJ : DensityHalesJewettFor k) :
    StructuredInsensitiveCorrelation k := by
  intro density hdensity
  obtain ⟨gamma, hgamma, hexact⟩ :=
    structuredInsensitiveCorrelationUniformExact k density hk hdensity hDHJ
  refine ⟨gamma, hgamma, fun minimum => ?_⟩
  obtain ⟨N, hN⟩ := hexact minimum
  refine ⟨N, fun n hn words hwords hfree => ?_⟩
  obtain ⟨suffixDimension, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨tail, htail⟩ :=
    exists_wordPrefixSection_density_ge (k + 1) N suffixDimension
      (by omega) words
  let outer : Subspace (Fin N) (Fin (k + 1)) (Fin (N + suffixDimension)) :=
    freePrefixSubspace tail
  have houter : subspacePullback outer words =
      wordPrefixSection (k + 1) N suffixDimension words tail := by
    ext parameters
    simp [outer, freePrefixSubspace_apply]
  have hsectionFree :
      LineFree (wordPrefixSection (k + 1) N suffixDimension words tail) := by
    rw [← houter]
    exact lineFree_subspacePullback outer words hfree
  let actualDensity := wordDensity (k + 1) (N + suffixDimension) words
  obtain ⟨m, hm, inner, families, hproperties⟩ :=
    hN actualDensity hwords
      (wordPrefixSection (k + 1) N suffixDimension words tail)
      htail hsectionFree
  refine ⟨m, hm, composeSubspace outer inner, families, ?_⟩
  dsimp only at hproperties ⊢
  rw [subspacePullback_composeSubspace, houter]
  exact hproperties

noncomputable def badBlockWordFamilies (k blocks blockSize : ℕ) :
    Finset (Fin (blocks * blockSize) → Fin (k + 1)) :=
  (Fintype.piFinset fun _ : Fin blocks => badBlockWords k blockSize).map
    (blockWordEquiv (Fin (k + 1)) blocks blockSize).symm.toEmbedding

@[simp] lemma mem_badBlockWordFamilies {k blocks blockSize : ℕ}
    {word : Fin (blocks * blockSize) → Fin (k + 1)} :
    word ∈ badBlockWordFamilies k blocks blockSize ↔
      ∀ block, ∃ coordinate,
        word (finProdFinEquiv (block, coordinate)) = Fin.last k := by
  simp [badBlockWordFamilies, mem_badBlockWords]

@[simp] lemma card_badBlockWordFamilies (k blocks blockSize : ℕ) :
    (badBlockWordFamilies k blocks blockSize).card =
      ((k + 1) ^ blockSize - k ^ blockSize) ^ blocks := by
  simp [badBlockWordFamilies]

noncomputable def wordsWithLowerBlock (k blocks blockSize : ℕ)
    (words : Finset (Fin (blocks * blockSize) → Fin (k + 1))) :
    Finset (Fin (blocks * blockSize) → Fin (k + 1)) :=
  words \ badBlockWordFamilies k blocks blockSize

@[simp] lemma mem_wordsWithLowerBlock {k blocks blockSize : ℕ}
    {words : Finset (Fin (blocks * blockSize) → Fin (k + 1))}
    {word : Fin (blocks * blockSize) → Fin (k + 1)} :
    word ∈ wordsWithLowerBlock k blocks blockSize words ↔
      word ∈ words ∧
        ∃ block, ∀ coordinate,
          word (finProdFinEquiv (block, coordinate)) ≠ Fin.last k := by
  simp only [wordsWithLowerBlock, Finset.mem_sdiff, mem_badBlockWordFamilies, not_forall]
  aesop

lemma card_wordsWithLowerBlock_add_le (k blocks blockSize : ℕ)
    (words : Finset (Fin (blocks * blockSize) → Fin (k + 1))) :
    words.card ≤ (wordsWithLowerBlock k blocks blockSize words).card +
      ((k + 1) ^ blockSize - k ^ blockSize) ^ blocks := by
  calc
    words.card = (wordsWithLowerBlock k blocks blockSize words).card +
        (words ∩ badBlockWordFamilies k blocks blockSize).card := by
      symm
      exact Finset.card_sdiff_add_card_inter words _
    _ ≤ (wordsWithLowerBlock k blocks blockSize words).card +
        (badBlockWordFamilies k blocks blockSize).card := by
      exact Nat.add_le_add_left
        (Finset.card_le_card
          (Finset.inter_subset_right :
            words ∩ badBlockWordFamilies k blocks blockSize ⊆
              badBlockWordFamilies k blocks blockSize)) _
    _ = _ := by rw [card_badBlockWordFamilies]

def HasLowerBlock (k blocks blockSize : ℕ)
    (word : Fin (blocks * blockSize) → Fin (k + 1)) : Prop :=
  ∃ block, ∀ coordinate,
    word (finProdFinEquiv (block, coordinate)) ≠ Fin.last k

noncomputable def selectedLowerBlock {k blocks blockSize : ℕ}
    (word : Fin (blocks * blockSize) → Fin (k + 1))
    (hword : HasLowerBlock k blocks blockSize word) : Fin blocks :=
  Classical.choose hword

lemma selectedLowerBlock_spec {k blocks blockSize : ℕ}
    (word : Fin (blocks * blockSize) → Fin (k + 1))
    (hword : HasLowerBlock k blocks blockSize word) (coordinate : Fin blockSize) :
    word (finProdFinEquiv (selectedLowerBlock word hword, coordinate)) ≠ Fin.last k :=
  Classical.choose_spec hword coordinate

abbrev LowerBlockBase (k blocks blockSize : ℕ) :=
  Σ block : Fin blocks,
    {other : Fin blocks // other ≠ block} → Fin blockSize → Fin (k + 1)

noncomputable def selectedLowerBlockBase {k blocks blockSize : ℕ}
    (word : Fin (blocks * blockSize) → Fin (k + 1))
    (hword : HasLowerBlock k blocks blockSize word) : LowerBlockBase k blocks blockSize :=
  ⟨selectedLowerBlock word hword, fun other coordinate =>
    word (finProdFinEquiv (other.1, coordinate))⟩

noncomputable def selectedLowerBlockWord {k blocks blockSize : ℕ}
    (word : Fin (blocks * blockSize) → Fin (k + 1))
    (hword : HasLowerBlock k blocks blockSize word) : Fin blockSize → Fin k :=
  fun coordinate =>
    (word (finProdFinEquiv (selectedLowerBlock word hword, coordinate))).castPred
      (selectedLowerBlock_spec word hword coordinate)

def assembleLowerBlock {k blocks blockSize : ℕ}
    (base : LowerBlockBase k blocks blockSize) (lower : Fin blockSize → Fin k) :
    Fin (blocks * blockSize) → Fin (k + 1) := fun position =>
  let blockCoordinate := finProdFinEquiv.symm position
  if hblock : blockCoordinate.1 = base.1 then
    (lower blockCoordinate.2).castSucc
  else
    base.2 ⟨blockCoordinate.1, hblock⟩ blockCoordinate.2

noncomputable def assembledLowerBlockSubspace {k blocks blockSize r : ℕ}
    (base : LowerBlockBase k blocks blockSize)
    (subspace : Subspace (Fin r) (Fin k) (Fin blockSize)) :
    Subspace (Fin r) (Fin (k + 1)) (Fin (blocks * blockSize)) where
  idxFun position :=
    let blockCoordinate := finProdFinEquiv.symm position
    if hblock : blockCoordinate.1 = base.1 then
      match subspace.idxFun blockCoordinate.2 with
      | Sum.inl value => Sum.inl value.castSucc
      | Sum.inr parameter => Sum.inr parameter
    else
      Sum.inl (base.2 ⟨blockCoordinate.1, hblock⟩ blockCoordinate.2)
  proper parameter := by
    obtain ⟨coordinate, hcoordinate⟩ := subspace.proper parameter
    refine ⟨finProdFinEquiv (base.1, coordinate), ?_⟩
    simp [hcoordinate]

@[simp] lemma assembledLowerBlockSubspace_apply {k blocks blockSize r : ℕ}
    (base : LowerBlockBase k blocks blockSize)
    (subspace : Subspace (Fin r) (Fin k) (Fin blockSize))
    (parameters : Fin r → Fin k) :
    assembledLowerBlockSubspace base subspace
        (fun parameter => (parameters parameter).castSucc) =
      assembleLowerBlock base (subspace parameters) := by
  funext position
  simp only [assembledLowerBlockSubspace, assembleLowerBlock, Subspace.coe_apply]
  split_ifs with hblock
  · cases hcoordinate : subspace.idxFun (finProdFinEquiv.symm position).2 <;>
      simp
  · rfl

lemma assemble_selectedLowerBlock {k blocks blockSize : ℕ}
    (word : Fin (blocks * blockSize) → Fin (k + 1))
    (hword : HasLowerBlock k blocks blockSize word) :
    assembleLowerBlock (selectedLowerBlockBase word hword)
        (selectedLowerBlockWord word hword) = word := by
  funext position
  let blockCoordinate := finProdFinEquiv.symm position
  have hposition : finProdFinEquiv blockCoordinate = position :=
    finProdFinEquiv.apply_symm_apply position
  by_cases hblock : blockCoordinate.1 = selectedLowerBlock word hword
  · change (if _h : blockCoordinate.1 = selectedLowerBlock word hword then
        ((selectedLowerBlockWord word hword) blockCoordinate.2).castSucc
      else
        (selectedLowerBlockBase word hword).2
          ⟨blockCoordinate.1, _h⟩ blockCoordinate.2) = word position
    rw [dif_pos hblock, ← hposition]
    subst blockCoordinate
    simp only [selectedLowerBlockWord, Fin.castSucc_castPred]
    apply congrArg word
    apply congrArg finProdFinEquiv
    exact Prod.ext hblock.symm rfl
  · change (if _h : blockCoordinate.1 = selectedLowerBlock word hword then
        ((selectedLowerBlockWord word hword) blockCoordinate.2).castSucc
      else
        (selectedLowerBlockBase word hword).2
          ⟨blockCoordinate.1, _h⟩ blockCoordinate.2) = word position
    rw [dif_neg hblock, ← hposition]
    rfl

noncomputable def selectedLowerBlockPair {k blocks blockSize : ℕ}
    (words : Finset (Fin (blocks * blockSize) → Fin (k + 1)))
    (word : wordsWithLowerBlock k blocks blockSize words) :
    LowerBlockBase k blocks blockSize × (Fin blockSize → Fin k) :=
  (selectedLowerBlockBase word.1 (mem_wordsWithLowerBlock.mp word.property).2,
    selectedLowerBlockWord word.1 (mem_wordsWithLowerBlock.mp word.property).2)

noncomputable def selectedLowerBlockEmbedding {k blocks blockSize : ℕ}
    (words : Finset (Fin (blocks * blockSize) → Fin (k + 1))) :
    wordsWithLowerBlock k blocks blockSize words ↪
      LowerBlockBase k blocks blockSize × (Fin blockSize → Fin k) where
  toFun := selectedLowerBlockPair words
  inj' := by
    intro first second heq
    apply Subtype.ext
    have hFirst : HasLowerBlock k blocks blockSize first.1 :=
      (mem_wordsWithLowerBlock.mp first.property).2
    have hSecond : HasLowerBlock k blocks blockSize second.1 :=
      (mem_wordsWithLowerBlock.mp second.property).2
    have heq' := congrArg
      (fun pair => assembleLowerBlock pair.1 pair.2) heq
    calc
      first.1 = assembleLowerBlock (selectedLowerBlockBase first.1 hFirst)
          (selectedLowerBlockWord first.1 hFirst) :=
        (assemble_selectedLowerBlock first.1 hFirst).symm
      _ = assembleLowerBlock (selectedLowerBlockBase second.1 hSecond)
          (selectedLowerBlockWord second.1 hSecond) := by
        simpa only [selectedLowerBlockPair] using heq'
      _ = second.1 := assemble_selectedLowerBlock second.1 hSecond

noncomputable def selectedLowerBlockPairs (k blocks blockSize : ℕ)
    (words : Finset (Fin (blocks * blockSize) → Fin (k + 1))) :
    Finset (LowerBlockBase k blocks blockSize × (Fin blockSize → Fin k)) :=
  (wordsWithLowerBlock k blocks blockSize words).attach.map
    (selectedLowerBlockEmbedding words)

@[simp] lemma card_selectedLowerBlockPairs (k blocks blockSize : ℕ)
    (words : Finset (Fin (blocks * blockSize) → Fin (k + 1))) :
    (selectedLowerBlockPairs k blocks blockSize words).card =
      (wordsWithLowerBlock k blocks blockSize words).card := by
  simp [selectedLowerBlockPairs]

lemma assemble_mem_of_mem_selectedLowerBlockPairs {k blocks blockSize : ℕ}
    {words : Finset (Fin (blocks * blockSize) → Fin (k + 1))}
    {pair : LowerBlockBase k blocks blockSize × (Fin blockSize → Fin k)}
    (hpair : pair ∈ selectedLowerBlockPairs k blocks blockSize words) :
    assembleLowerBlock pair.1 pair.2 ∈ words := by
  obtain ⟨word, _, hword⟩ := Finset.mem_map.mp hpair
  subst pair
  have hmember := (mem_wordsWithLowerBlock.mp word.property).1
  change assembleLowerBlock (selectedLowerBlockPair words word).1
      (selectedLowerBlockPair words word).2 ∈ words
  have hassemble :
      assembleLowerBlock (selectedLowerBlockPair words word).1
          (selectedLowerBlockPair words word).2 = word.1 := by
    simp only [selectedLowerBlockPair]
    exact assemble_selectedLowerBlock word.1 _
  rw [hassemble]
  exact hmember

@[simp] lemma card_lowerBlockBase (k blocks blockSize : ℕ) :
    Fintype.card (LowerBlockBase k blocks blockSize) =
      blocks * (k + 1) ^ (blockSize * (blocks - 1)) := by
  simp [LowerBlockBase, Fintype.card_sigma,
    Fintype.card_subtype_compl, pow_mul]

def lowerBlockCount (k q blockSize : ℕ) : ℕ :=
  (2 * q * (k + 1) ^ blockSize) / k ^ blockSize + 1

lemma lowerBlockCount_mul_lower_pow_bounds (k q blockSize : ℕ)
    (hk : 1 ≤ k) (hq : 1 ≤ q) :
    2 * q * (k + 1) ^ blockSize <
        lowerBlockCount k q blockSize * k ^ blockSize ∧
      lowerBlockCount k q blockSize * k ^ blockSize ≤
        3 * q * (k + 1) ^ blockSize := by
  let totalBlock := (k + 1) ^ blockSize
  let lowerBlock := k ^ blockSize
  have hlowerPos : 0 < lowerBlock := pow_pos hk blockSize
  have hlowerTotal : lowerBlock ≤ totalBlock :=
    Nat.pow_le_pow_left (by omega) blockSize
  constructor
  · simpa only [lowerBlockCount, totalBlock, lowerBlock, mul_comm] using
      Nat.lt_mul_div_succ (2 * q * totalBlock) hlowerPos
  · calc
      lowerBlockCount k q blockSize * lowerBlock =
          ((2 * q * totalBlock) / lowerBlock) * lowerBlock + lowerBlock := by
            simp only [lowerBlockCount, totalBlock, lowerBlock]
            ring
      _ ≤ 2 * q * totalBlock + lowerBlock := by
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ ≤ 2 * q * totalBlock + totalBlock := by omega
      _ ≤ 3 * q * totalBlock := by nlinarith

lemma badBlockWordFamilies_small (k q blockSize : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    2 * q * (badBlockWordFamilies k (lowerBlockCount k q blockSize) blockSize).card <
      (k + 1) ^ (lowerBlockCount k q blockSize * blockSize) := by
  let totalBlock := (k + 1) ^ blockSize
  let lowerBlock := k ^ blockSize
  let badBlock := totalBlock - lowerBlock
  let blocks := lowerBlockCount k q blockSize
  have htotalPos : 0 < totalBlock := pow_pos (by omega) blockSize
  have hlowerPos : 0 < lowerBlock := pow_pos hk blockSize
  have hlowerTotal : lowerBlock ≤ totalBlock :=
    Nat.pow_le_pow_left (by omega) blockSize
  have hbadTotal : badBlock + lowerBlock = totalBlock :=
    Nat.sub_add_cancel hlowerTotal
  have hblocksLower : 2 * q * totalBlock < blocks * lowerBlock := by
    simpa only [blocks, totalBlock, lowerBlock] using
      (lowerBlockCount_mul_lower_pow_bounds k q blockSize hk hq).1
  have hblocksPos : 0 < blocks := by
    dsimp [blocks, lowerBlockCount]
    exact Nat.zero_lt_succ _
  have htotalPower :
      (k + 1) ^ (blocks * blockSize) = totalBlock ^ blocks := by
    simp [totalBlock, pow_mul, mul_comm]
  by_cases hbadZero : badBlock = 0
  · rw [card_badBlockWordFamilies]
    change 2 * q * badBlock ^ blocks < (k + 1) ^ (blocks * blockSize)
    rw [hbadZero, zero_pow hblocksPos.ne', htotalPower]
    positivity
  · have hbadPos : 0 < badBlock := Nat.pos_of_ne_zero hbadZero
    have hfactor : 2 * q * badBlock < blocks * lowerBlock := by
      calc
        2 * q * badBlock ≤ 2 * q * totalBlock := by
          exact Nat.mul_le_mul_left (2 * q) (Nat.sub_le totalBlock lowerBlock)
        _ < blocks * lowerBlock := hblocksLower
    have hpower : badBlock ^ blocks = badBlock ^ (blocks - 1) * badBlock := by
      conv_lhs => rw [show blocks = blocks - 1 + 1 by omega, pow_succ]
    have hfactorPower :
        2 * q * badBlock ^ blocks <
          blocks * badBlock ^ (blocks - 1) * lowerBlock := by
      rw [hpower]
      calc
        2 * q * (badBlock ^ (blocks - 1) * badBlock) =
            (2 * q * badBlock) * badBlock ^ (blocks - 1) := by ring
        _ < (blocks * lowerBlock) * badBlock ^ (blocks - 1) := by
          exact Nat.mul_lt_mul_of_pos_right hfactor (pow_pos hbadPos _)
        _ = blocks * badBlock ^ (blocks - 1) * lowerBlock := by ring
    have hbernoulli :
        badBlock ^ blocks + blocks * badBlock ^ (blocks - 1) * lowerBlock ≤
          totalBlock ^ blocks := by
      rw [← hbadTotal]
      exact pow_add_mul_le_add_pow (by positivity) (by positivity) blocks
    have hsmall : 2 * q * badBlock ^ blocks < totalBlock ^ blocks := by
      calc
        2 * q * badBlock ^ blocks <
            badBlock ^ blocks + blocks * badBlock ^ (blocks - 1) * lowerBlock := by
          omega
        _ ≤ totalBlock ^ blocks := hbernoulli
    rw [card_badBlockWordFamilies]
    change 2 * q * badBlock ^ blocks < (k + 1) ^ (blocks * blockSize)
    rw [htotalPower]
    exact hsmall

lemma selectedLowerBlockPairs_dense (k q blockSize : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (words : Finset
      (Fin (lowerBlockCount k q blockSize * blockSize) → Fin (k + 1)))
    (hdense : (k + 1) ^ (lowerBlockCount k q blockSize * blockSize) ≤
      q * words.card) :
    Fintype.card (LowerBlockBase k (lowerBlockCount k q blockSize) blockSize) *
        Fintype.card (Fin blockSize → Fin k) ≤
      (6 * q ^ 2) *
        (selectedLowerBlockPairs k (lowerBlockCount k q blockSize) blockSize words).card := by
  let blocks := lowerBlockCount k q blockSize
  let totalBlock := (k + 1) ^ blockSize
  let lowerBlock := k ^ blockSize
  let total := (k + 1) ^ (blocks * blockSize)
  let good := (wordsWithLowerBlock k blocks blockSize words).card
  let bad := (badBlockWordFamilies k blocks blockSize).card
  have hwords : words.card ≤ good + bad := by
    simpa only [blocks, good, bad, card_badBlockWordFamilies] using
      card_wordsWithLowerBlock_add_le k blocks blockSize words
  have hbad : 2 * q * bad < total := by
    simpa only [blocks, bad, total] using badBlockWordFamilies_small k q blockSize hk hq
  have htotalWords : total ≤ q * words.card := by
    simpa only [blocks, total] using hdense
  have htotalGood : total ≤ 2 * q * good := by
    have hdouble : 2 * total < 2 * q * good + total := by
      calc
        2 * total ≤ 2 * (q * words.card) := Nat.mul_le_mul_left 2 htotalWords
        _ ≤ 2 * q * (good + bad) := by
          nlinarith
        _ = 2 * q * good + 2 * q * bad := by ring
        _ < 2 * q * good + total := Nat.add_lt_add_left hbad _
    omega
  have hblocksPos : 0 < blocks := by
    dsimp [blocks, lowerBlockCount]
    exact Nat.zero_lt_succ _
  have hblockBound : blocks * lowerBlock ≤ 3 * q * totalBlock := by
    simpa only [blocks, totalBlock, lowerBlock] using
      (lowerBlockCount_mul_lower_pow_bounds k q blockSize hk hq).2
  have htotalPower : totalBlock ^ blocks = total := by
    calc
      totalBlock ^ blocks = (k + 1) ^ (blockSize * blocks) := by
        exact (pow_mul (k + 1) blockSize blocks).symm
      _ = (k + 1) ^ (blocks * blockSize) := by rw [mul_comm]
      _ = total := rfl
  have hpow : totalBlock ^ (blocks - 1) * totalBlock = totalBlock ^ blocks := by
    rw [← pow_succ]
    congr 1
  have huniverse :
      blocks * totalBlock ^ (blocks - 1) * lowerBlock ≤ 6 * q ^ 2 * good := by
    calc
      blocks * totalBlock ^ (blocks - 1) * lowerBlock =
          (blocks * lowerBlock) * totalBlock ^ (blocks - 1) := by ring
      _ ≤ (3 * q * totalBlock) * totalBlock ^ (blocks - 1) := by
        exact Nat.mul_le_mul_right _ hblockBound
      _ = 3 * q * (totalBlock ^ (blocks - 1) * totalBlock) := by ring
      _ = 3 * q * totalBlock ^ blocks := by rw [hpow]
      _ = 3 * q * total := by rw [htotalPower]
      _ ≤ 3 * q * (2 * q * good) := Nat.mul_le_mul_left (3 * q) htotalGood
      _ = 6 * q ^ 2 * good := by ring
  simpa only [card_lowerBlockBase, Fintype.card_fun, Fintype.card_fin,
    card_selectedLowerBlockPairs, blocks, totalBlock, lowerBlock, good, pow_mul] using
    huniverse

def LowerAlphabetDensityHalesJewettAt (k q r n : ℕ) : Prop :=
  ∀ words : Finset (Fin n → Fin (k + 1)),
    (k + 1) ^ n ≤ q * words.card →
      ContainsLowerAlphabetSubspace k r n words

def LowerAlphabetDensityHalesJewett (k q r : ℕ) : Prop :=
  ∃ n : ℕ, LowerAlphabetDensityHalesJewettAt k q r n

lemma lowerAlphabetDensityHalesJewettAt_add_left {k q r n : ℕ} (hk : 1 ≤ k)
    (hn : LowerAlphabetDensityHalesJewettAt k q r n) (p : ℕ) :
    LowerAlphabetDensityHalesJewettAt k q r (p + n) := by
  intro words hdense
  obtain ⟨head, hhead⟩ :=
    exists_dense_wordSuffixFiber (k + 1) p n q (by omega) words hdense
  obtain ⟨subspace, hsubspace⟩ :=
    containsLowerAlphabetSubspace_iff.mp (hn (wordSuffixFiber (k + 1) p n words head) hhead)
  apply containsLowerAlphabetSubspace_iff.mpr
  refine ⟨fixedPrefixSubspace head subspace, fun parameters => ?_⟩
  rw [fixedPrefixSubspace_apply]
  exact mem_wordSuffixFiber.mp (hsubspace parameters)

theorem lowerAlphabetDensityHalesJewett (k q r : ℕ) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hDHJ : DensityHalesJewettFor k) :
    LowerAlphabetDensityHalesJewett k q r := by
  let fiberQ := 6 * q ^ 2
  have hfiberQ : 1 ≤ fiberQ := by
    dsimp [fiberQ]
    have hqpow : 1 ≤ q ^ 2 := one_le_pow₀ hq
    nlinarith
  obtain ⟨blockSize, hblockSize⟩ :=
    multidimensionalDensityHalesJewett k hk hDHJ fiberQ hfiberQ r
  let blocks := lowerBlockCount k q blockSize
  have hblocksPos : 0 < blocks := by
    dsimp [blocks, lowerBlockCount]
    exact Nat.zero_lt_succ _
  refine ⟨blocks * blockSize, fun words hdense => ?_⟩
  let pairs := selectedLowerBlockPairs k blocks blockSize words
  have hpairsDense :
      Fintype.card (LowerBlockBase k blocks blockSize) *
          Fintype.card (Fin blockSize → Fin k) ≤ fiberQ * pairs.card := by
    simpa only [blocks, fiberQ, pairs] using
      selectedLowerBlockPairs_dense k q blockSize (by omega) hq words hdense
  letI : Nonempty (LowerBlockBase k blocks blockSize) :=
    ⟨⟨⟨0, hblocksPos⟩, fun _ _ => ⟨0, by omega⟩⟩⟩
  obtain ⟨base, hbase⟩ := exists_dense_suffixFiber fiberQ pairs hpairsDense
  have hbaseDense :
      k ^ blockSize ≤ fiberQ * (suffixFiber pairs base).card := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hbase
  obtain ⟨lowerSubspace, hlowerSubspace⟩ :=
    hblockSize (suffixFiber pairs base) hbaseDense
  apply containsLowerAlphabetSubspace_iff.mpr
  refine ⟨assembledLowerBlockSubspace base lowerSubspace, fun parameters => ?_⟩
  rw [assembledLowerBlockSubspace_apply]
  apply assemble_mem_of_mem_selectedLowerBlockPairs
    (pair := (base, lowerSubspace parameters))
  simpa only [pairs] using mem_suffixFiber.mp (hlowerSubspace parameters)

end Submission.Helpers
