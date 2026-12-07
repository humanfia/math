import Submission.FinitarySzemeredi
import Submission.FiniteAverage

open scoped BigOperators

namespace Submission.Varnavides

open Finset
open Submission.FiniteAverage

def nontrivialProgressions {modulus : ℕ} [NeZero modulus] (length : ℕ)
    (set : Finset (ZMod modulus)) : Finset (ZMod modulus × ZMod modulus) :=
  Finset.univ.filter fun progression =>
    progression.2 ≠ 0 ∧
      ∀ index : Fin length,
        progression.1 + (index.val : ZMod modulus) * progression.2 ∈ set

def progressionCount {modulus : ℕ} [NeZero modulus] (length : ℕ)
    (set : Finset (ZMod modulus)) : ℕ :=
  (nontrivialProgressions length set).card

noncomputable def weightedProgressionCount {modulus : ℕ} (hModulus : 0 < modulus)
    (length : ℕ) (weight : ZMod modulus → ℝ) : ℝ :=
  zmodProductAverage hModulus fun start step =>
    ∏ index : Fin length, weight (start + (index.val : ZMod modulus) * step)

noncomputable def thresholdSet {modulus : ℕ} [NeZero modulus] (threshold : ℝ)
    (weight : ZMod modulus → ℝ) : Finset (ZMod modulus) :=
  Finset.univ.filter fun value => threshold ≤ weight value

@[simp] lemma mem_thresholdSet {modulus : ℕ} [NeZero modulus] {threshold : ℝ}
    {weight : ZMod modulus → ℝ} {value : ZMod modulus} :
    value ∈ thresholdSet threshold weight ↔ threshold ≤ weight value := by
  simp [thresholdSet]

def affineEmbeddings (modulus : ℕ) [NeZero modulus] :
    Finset (ZMod modulus × ZMod modulus) :=
  Finset.univ ×ˢ (Finset.univ.erase 0)

def restriction {modulus : ℕ} [NeZero modulus] (size : ℕ)
    (set : Finset (ZMod modulus)) (embedding : ZMod modulus × ZMod modulus) : Finset ℕ :=
  (Finset.range size).filter fun index =>
    embedding.1 + (index : ZMod modulus) * embedding.2 ∈ set

def goodEmbeddings {modulus : ℕ} [NeZero modulus] (q size : ℕ)
    (set : Finset (ZMod modulus)) : Finset (ZMod modulus × ZMod modulus) :=
  (affineEmbeddings modulus).filter fun embedding =>
    size ≤ q * (restriction size set embedding).card

abbrev ProgressionWitness (modulus size : ℕ) :=
  (ZMod modulus × ZMod modulus) × (Fin size × Fin size)

def progressionWitnesses {modulus : ℕ} [NeZero modulus] (q size length : ℕ)
    (set : Finset (ZMod modulus)) : Finset (ProgressionWitness modulus size) :=
  Finset.univ.filter fun witness =>
    witness.1 ∈ goodEmbeddings q size set ∧
      1 ≤ witness.2.2.val ∧
      witness.2.1.val + (length - 1) * witness.2.2.val < size ∧
      ∀ index : Fin length,
        witness.1.1 +
            (witness.2.1.val + index.val * witness.2.2.val : ℕ) * witness.1.2 ∈ set

def witnessProgression {modulus size : ℕ} (witness : ProgressionWitness modulus size) :
    ZMod modulus × ZMod modulus :=
  (witness.1.1 + witness.2.1.val * witness.1.2,
    witness.2.2.val * witness.1.2)

def witnessEncoding {modulus size : ℕ} (witness : ProgressionWitness modulus size) :
    (ZMod modulus × ZMod modulus) × (Fin size × Fin size) :=
  (witnessProgression witness, witness.2)

lemma restriction_subset_range {modulus : ℕ} [NeZero modulus] (size : ℕ)
    (set : Finset (ZMod modulus)) (embedding : ZMod modulus × ZMod modulus) :
    restriction size set embedding ⊆ Finset.range size := by
  intro index hIndex
  exact (Finset.mem_filter.mp hIndex).1

lemma card_restriction_le {modulus : ℕ} [NeZero modulus] (size : ℕ)
    (set : Finset (ZMod modulus)) (embedding : ZMod modulus × ZMod modulus) :
    (restriction size set embedding).card ≤ size := by
  simpa using Finset.card_le_card (restriction_subset_range size set embedding)

lemma mem_restriction {modulus : ℕ} [NeZero modulus] {size index : ℕ}
    {set : Finset (ZMod modulus)} {embedding : ZMod modulus × ZMod modulus} :
    index ∈ restriction size set embedding ↔
      index < size ∧ embedding.1 + (index : ZMod modulus) * embedding.2 ∈ set := by
  simp [restriction]

lemma mem_affineEmbeddings {modulus : ℕ} [NeZero modulus]
    {embedding : ZMod modulus × ZMod modulus} :
    embedding ∈ affineEmbeddings modulus ↔ embedding.2 ≠ 0 := by
  simp [affineEmbeddings]

lemma mem_goodEmbeddings {modulus : ℕ} [NeZero modulus] {q size : ℕ}
    {set : Finset (ZMod modulus)} {embedding : ZMod modulus × ZMod modulus} :
    embedding ∈ goodEmbeddings q size set ↔
      embedding.2 ≠ 0 ∧ size ≤ q * (restriction size set embedding).card := by
  simp [goodEmbeddings, mem_affineEmbeddings]

lemma mem_progressionWitnesses {modulus : ℕ} [NeZero modulus]
    {q size length : ℕ} {set : Finset (ZMod modulus)}
    {witness : ProgressionWitness modulus size} :
    witness ∈ progressionWitnesses q size length set ↔
      witness.1 ∈ goodEmbeddings q size set ∧
        1 ≤ witness.2.2.val ∧
        witness.2.1.val + (length - 1) * witness.2.2.val < size ∧
        ∀ index : Fin length,
          witness.1.1 +
              (witness.2.1.val + index.val * witness.2.2.val : ℕ) * witness.1.2 ∈ set := by
  simp [progressionWitnesses]

lemma card_affineEmbeddings {modulus : ℕ} [NeZero modulus] :
    (affineEmbeddings modulus).card = modulus * (modulus - 1) := by
  simp [affineEmbeddings, ZMod.card]

lemma card_filter_add_mem {modulus : ℕ} [NeZero modulus]
    (set : Finset (ZMod modulus)) (offset : ZMod modulus) :
    (Finset.univ.filter fun base => base + offset ∈ set).card = set.card := by
  let translate : ZMod modulus ≃ ZMod modulus := {
    toFun := fun base => base + offset
    invFun := fun value => value - offset
    left_inv := fun value => add_sub_cancel_right value offset
    right_inv := fun value => sub_add_cancel value offset }
  apply Finset.card_bijective translate translate.bijective
  intro base
  simp [translate]

lemma sum_base_card_restriction {modulus : ℕ} [NeZero modulus]
    (size : ℕ) (set : Finset (ZMod modulus)) (slope : ZMod modulus) :
    ∑ base : ZMod modulus, (restriction size set (base, slope)).card = size * set.card := by
  classical
  simp_rw [restriction, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ index ∈ Finset.range size,
        ∑ base : ZMod modulus, if base + index * slope ∈ set then 1 else 0) =
        ∑ _index ∈ Finset.range size, set.card := by
      apply Finset.sum_congr rfl
      intro index _hIndex
      rw [← Finset.card_filter]
      exact card_filter_add_mem set ((index : ZMod modulus) * slope)
    _ = size * set.card := by simp

lemma sum_card_restriction {modulus : ℕ} [NeZero modulus]
    (size : ℕ) (set : Finset (ZMod modulus)) :
    ∑ embedding ∈ affineEmbeddings modulus, (restriction size set embedding).card =
      (modulus - 1) * (size * set.card) := by
  classical
  rw [affineEmbeddings, Finset.sum_product_right]
  simp_rw [sum_base_card_restriction]
  simp [ZMod.card]

lemma goodEmbeddings_subset {modulus : ℕ} [NeZero modulus] (q size : ℕ)
    (set : Finset (ZMod modulus)) :
    goodEmbeddings q size set ⊆ affineEmbeddings modulus :=
  Finset.filter_subset _ _

lemma card_affineEmbeddings_le_q_mul_card_good {modulus : ℕ} [NeZero modulus]
    (q size : ℕ) (hSize : 0 < size) (set : Finset (ZMod modulus))
    (hDensity : 2 * modulus ≤ q * set.card) :
    (affineEmbeddings modulus).card ≤ q * (goodEmbeddings q size set).card := by
  classical
  let all := affineEmbeddings modulus
  let good := goodEmbeddings q size set
  let bad := all \ good
  let contribution := fun embedding : ZMod modulus × ZMod modulus =>
    q * (restriction size set embedding).card
  have hGoodSubset : good ⊆ all := goodEmbeddings_subset q size set
  have hBadBound : ∀ embedding ∈ bad, contribution embedding ≤ size := by
    intro embedding hEmbedding
    have hAll : embedding ∈ all := (Finset.mem_sdiff.mp hEmbedding).1
    have hNotGood : embedding ∉ good := (Finset.mem_sdiff.mp hEmbedding).2
    have hSlope : embedding.2 ≠ 0 := mem_affineEmbeddings.mp hAll
    have hNotDense : ¬size ≤ q * (restriction size set embedding).card := by
      intro hDense
      exact hNotGood (mem_goodEmbeddings.mpr ⟨hSlope, hDense⟩)
    exact (Nat.lt_of_not_ge hNotDense).le
  have hGoodBound : ∀ embedding ∈ good, contribution embedding ≤ q * size := by
    intro embedding _hEmbedding
    exact Nat.mul_le_mul_left q (card_restriction_le size set embedding)
  have hUpper :
      ∑ embedding ∈ all, contribution embedding ≤
        all.card * size + good.card * (q * size) := by
    have hBadSum := Finset.sum_le_card_nsmul bad contribution size hBadBound
    have hGoodSum := Finset.sum_le_card_nsmul good contribution (q * size) hGoodBound
    have hPartition := Finset.sum_sdiff hGoodSubset (f := contribution)
    calc
      ∑ embedding ∈ all, contribution embedding =
          (∑ embedding ∈ bad, contribution embedding) +
            ∑ embedding ∈ good, contribution embedding := by
              simpa [bad] using hPartition.symm
      _ ≤ bad.card * size + good.card * (q * size) := by
        simpa [nsmul_eq_mul] using Nat.add_le_add hBadSum hGoodSum
      _ ≤ all.card * size + good.card * (q * size) := by
        gcongr
        intro embedding hEmbedding
        exact (Finset.mem_sdiff.mp hEmbedding).1
  have hContribution :
      ∑ embedding ∈ all, contribution embedding =
        q * ((modulus - 1) * (size * set.card)) := by
    simp only [contribution, ← Finset.mul_sum]
    simpa [all] using congrArg (q * ·) (sum_card_restriction size set)
  have hAllCard : all.card = modulus * (modulus - 1) := by
    simpa [all] using (card_affineEmbeddings (modulus := modulus))
  have hLower : 2 * (all.card * size) ≤
      ∑ embedding ∈ all, contribution embedding := by
    have hScaled := Nat.mul_le_mul_left ((modulus - 1) * size) hDensity
    rw [hContribution, hAllCard]
    nlinarith
  rw [hContribution, hAllCard] at hUpper
  rw [hAllCard] at hLower ⊢
  dsimp [good] at hUpper ⊢
  nlinarith

lemma exists_progressionWitness_of_good {modulus q size length : ℕ} [NeZero modulus]
    (hLength : 2 ≤ length) (set : Finset (ZMod modulus))
    (hSzemeredi : ∀ subset : Finset ℕ,
      subset ⊆ Finset.range size →
        size ≤ q * subset.card →
          Submission.Helpers.ContainsProgression subset size (length - 1))
    {embedding : ZMod modulus × ZMod modulus}
    (hEmbedding : embedding ∈ goodEmbeddings q size set) :
    ∃ witness ∈ progressionWitnesses q size length set, witness.1 = embedding := by
  have hDense := (mem_goodEmbeddings.mp hEmbedding).2
  obtain ⟨offset, step, hStep, hBound, hProgression⟩ :=
    hSzemeredi (restriction size set embedding)
      (restriction_subset_range size set embedding) hDense
  have hOffsetSize : offset < size := by
    exact (Nat.le_add_right offset ((length - 1) * step)).trans_lt hBound
  have hStepLe : step ≤ (length - 1) * step :=
    Nat.le_mul_of_pos_left step (by omega)
  have hStepSize : step < size := by
    exact hStepLe.trans_lt ((Nat.le_add_left _ _).trans_lt hBound)
  let offsetFin : Fin size := ⟨offset, hOffsetSize⟩
  let stepFin : Fin size := ⟨step, hStepSize⟩
  let witness : ProgressionWitness modulus size := (embedding, offsetFin, stepFin)
  refine ⟨witness, ?_, rfl⟩
  rw [mem_progressionWitnesses]
  refine ⟨hEmbedding, hStep, hBound, ?_⟩
  intro index
  have hIndexIcc : index.val ∈ Finset.Icc 0 (length - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hMember := hProgression index.val hIndexIcc
  exact (mem_restriction.mp hMember).2

lemma card_goodEmbeddings_le_card_progressionWitnesses
    {modulus q size length : ℕ} [NeZero modulus]
    (hLength : 2 ≤ length) (set : Finset (ZMod modulus))
    (hSzemeredi : ∀ subset : Finset ℕ,
      subset ⊆ Finset.range size →
        size ≤ q * subset.card →
          Submission.Helpers.ContainsProgression subset size (length - 1)) :
    (goodEmbeddings q size set).card ≤ (progressionWitnesses q size length set).card := by
  let projection := fun witness : ProgressionWitness modulus size => witness.1
  have hSubset : goodEmbeddings q size set ⊆
      (progressionWitnesses q size length set).image projection := by
    intro embedding hEmbedding
    obtain ⟨witness, hWitness, hProjection⟩ :=
      exists_progressionWitness_of_good hLength set hSzemeredi hEmbedding
    exact Finset.mem_image.mpr ⟨witness, hWitness, hProjection⟩
  exact (Finset.card_le_card hSubset).trans (Finset.card_image_le)

lemma witness_step_cast_ne_zero {modulus q size length : ℕ} [NeZero modulus]
    (hSizeModulus : size ≤ modulus) {set : Finset (ZMod modulus)}
    {witness : ProgressionWitness modulus size}
    (hWitness : witness ∈ progressionWitnesses q size length set) :
    (witness.2.2.val : ZMod modulus) ≠ 0 := by
  intro hZero
  have hValue := congrArg ZMod.val hZero
  have hStepModulus : witness.2.2.val < modulus := witness.2.2.isLt.trans_le hSizeModulus
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hStepModulus, ZMod.val_zero] at hValue
  have hStepPositive := (mem_progressionWitnesses.mp hWitness).2.1
  omega

lemma witnessEncoding_injOn {modulus q size length : ℕ} [NeZero modulus]
    [Fact modulus.Prime] (hSizeModulus : size ≤ modulus)
    (set : Finset (ZMod modulus)) :
    Set.InjOn witnessEncoding
      (↑(progressionWitnesses q size length set) : Set (ProgressionWitness modulus size)) := by
  intro first hFirst second hSecond hEncoding
  have hProgression : witnessProgression first = witnessProgression second := by
    simpa [witnessEncoding] using
      congrArg (fun encoded => encoded.1) hEncoding
  have hPositions : first.2 = second.2 := by
    simpa [witnessEncoding] using
      congrArg (fun encoded => encoded.2) hEncoding
  have hStep : first.2.2 = second.2.2 := congrArg Prod.snd hPositions
  have hOffset : first.2.1 = second.2.1 := congrArg Prod.fst hPositions
  have hDifference := congrArg Prod.snd hProgression
  have hSlope : first.1.2 = second.1.2 := by
    dsimp [witnessProgression] at hDifference
    rw [← hStep] at hDifference
    exact mul_left_cancel₀ (witness_step_cast_ne_zero hSizeModulus hFirst) hDifference
  have hStart := congrArg Prod.fst hProgression
  have hBase : first.1.1 = second.1.1 := by
    dsimp [witnessProgression] at hStart
    rw [hOffset, hSlope] at hStart
    exact add_right_cancel hStart
  exact Prod.ext (Prod.ext hBase hSlope) hPositions

lemma witnessProgression_mem {modulus q size length : ℕ} [NeZero modulus]
    [Fact modulus.Prime]
    (hSizeModulus : size ≤ modulus)
    {set : Finset (ZMod modulus)} {witness : ProgressionWitness modulus size}
    (hWitness : witness ∈ progressionWitnesses q size length set) :
    witnessProgression witness ∈ nontrivialProgressions length set := by
  rw [nontrivialProgressions, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  ·
    have hEmbedding := (mem_progressionWitnesses.mp hWitness).1
    have hSlope := (mem_goodEmbeddings.mp hEmbedding).1
    exact mul_ne_zero (witness_step_cast_ne_zero hSizeModulus hWitness) hSlope
  · intro index
    have hMember := (mem_progressionWitnesses.mp hWitness).2.2.2 index
    dsimp [witnessProgression]
    convert hMember using 1
    push_cast
    ring

lemma card_progressionWitnesses_le {modulus q size length : ℕ} [NeZero modulus]
    [Fact modulus.Prime] (hSizeModulus : size ≤ modulus)
    (set : Finset (ZMod modulus)) :
    (progressionWitnesses q size length set).card ≤
      progressionCount length set * size ^ 2 := by
  let target := nontrivialProgressions length set ×ˢ
    (Finset.univ : Finset (Fin size × Fin size))
  have hImageSubset :
      (progressionWitnesses q size length set).image witnessEncoding ⊆ target := by
    intro encoded hEncoded
    obtain ⟨witness, hWitness, rfl⟩ := Finset.mem_image.mp hEncoded
    exact Finset.mem_product.mpr
      ⟨witnessProgression_mem hSizeModulus hWitness, Finset.mem_univ _⟩
  have hImageCard :
      ((progressionWitnesses q size length set).image witnessEncoding).card =
        (progressionWitnesses q size length set).card :=
    Finset.card_image_iff.mpr (witnessEncoding_injOn hSizeModulus set)
  calc
    (progressionWitnesses q size length set).card =
        ((progressionWitnesses q size length set).image witnessEncoding).card := hImageCard.symm
    _ ≤ target.card := Finset.card_le_card hImageSubset
    _ = progressionCount length set * size ^ 2 := by
      simp [target, progressionCount, pow_two]

theorem quantitative_varnavides {length q : ℕ} (hLength : 2 ≤ length) (hq : 1 ≤ q) :
    ∃ size : ℕ, 1 ≤ size ∧
      ∀ (modulus : ℕ) [NeZero modulus] [Fact modulus.Prime], size < modulus →
        ∀ set : Finset (ZMod modulus), 2 * modulus ≤ q * set.card →
          modulus ^ 2 ≤ 2 * q * size ^ 2 * progressionCount length set := by
  obtain ⟨size, hSize, hSzemeredi⟩ :=
    Submission.Helpers.finitarySzemeredi q (length - 1) hq (by omega)
  refine ⟨size, hSize, ?_⟩
  intro modulus _instNeZero _instPrime hSizeModulus set hDensity
  have hAffineGood :=
    card_affineEmbeddings_le_q_mul_card_good q size (by omega) set hDensity
  have hGoodWitness :=
    card_goodEmbeddings_le_card_progressionWitnesses hLength set hSzemeredi
  have hWitnessProgression :=
    card_progressionWitnesses_le (q := q) (length := length) hSizeModulus.le set
  have hAffineProgression :
      (affineEmbeddings modulus).card ≤
        q * (progressionCount length set * size ^ 2) :=
    hAffineGood.trans <| Nat.mul_le_mul_left q <|
      hGoodWitness.trans hWitnessProgression
  rw [card_affineEmbeddings] at hAffineProgression
  have hModulus : 2 ≤ modulus := (Fact.out : modulus.Prime).two_le
  have hPredecessor : modulus - 1 + 1 = modulus := by omega
  calc
    modulus ^ 2 ≤ 2 * (modulus * (modulus - 1)) := by nlinarith
    _ ≤ 2 * (q * (progressionCount length set * size ^ 2)) :=
      Nat.mul_le_mul_left 2 hAffineProgression
    _ = 2 * q * size ^ 2 * progressionCount length set := by ring

lemma card_thresholdSet_lower_bound {modulus : ℕ} [NeZero modulus]
    (hModulus : 0 < modulus) {density : ℝ} (hDensity : 0 ≤ density)
    (weight : ZMod modulus → ℝ) (hWeight : ∀ value, weight value ≤ 1)
    (hMean : density ≤ zmodAverage hModulus weight) :
    density / 2 * modulus ≤ ((thresholdSet (density / 2) weight).card : ℝ) := by
  classical
  let set := thresholdSet (density / 2) weight
  have hPointwise : ∀ value : ZMod modulus,
      weight value ≤ density / 2 + if value ∈ set then 1 else 0 := by
    intro value
    by_cases hValue : value ∈ set
    · rw [if_pos hValue]
      exact (hWeight value).trans (by linarith)
    · rw [if_neg hValue]
      have hBelow : weight value < density / 2 := by
        simpa [set] using hValue
      simpa using hBelow.le
  have hSum :
      (∑ value : ZMod modulus, weight value) ≤
        modulus * (density / 2) + set.card := by
    calc
      (∑ value : ZMod modulus, weight value) ≤
          ∑ value : ZMod modulus, (density / 2 + if value ∈ set then 1 else 0) :=
        Finset.sum_le_sum fun value _hValue => hPointwise value
      _ = modulus * (density / 2) + set.card := by
        rw [Finset.sum_add_distrib]
        simp [ZMod.card]
  have hScaledMean :
      (modulus : ℝ) * density ≤ ∑ value : ZMod modulus, weight value := by
    apply (le_inv_mul_iff₀ (Nat.cast_pos.mpr hModulus)).mp
    simpa [zmodAverage, typeAverage, ZMod.card] using hMean
  dsimp [set] at hSum ⊢
  nlinarith

lemma weightedProgressionCount_lower_bound {modulus length : ℕ} [NeZero modulus]
    (hModulus : 0 < modulus) (set : Finset (ZMod modulus)) {threshold : ℝ}
    (hThreshold : 0 ≤ threshold) (weight : ZMod modulus → ℝ)
    (hWeight : ∀ value, 0 ≤ weight value)
    (hOnSet : ∀ value ∈ set, threshold ≤ weight value) :
    (modulus : ℝ)⁻¹ ^ 2 * progressionCount length set * threshold ^ length ≤
      weightedProgressionCount hModulus length weight := by
  classical
  let indicator := fun start step : ZMod modulus =>
    if (start, step) ∈ nontrivialProgressions length set then threshold ^ length else 0
  have hPointwise : ∀ start step : ZMod modulus,
      indicator start step ≤
        ∏ index : Fin length, weight (start + (index.val : ZMod modulus) * step) := by
    intro start step
    by_cases hProgression : (start, step) ∈ nontrivialProgressions length set
    · rw [show indicator start step = threshold ^ length by simp [indicator, hProgression]]
      have hMembers := (Finset.mem_filter.mp hProgression).2.2
      simpa using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun _index _hIndex => hThreshold)
        (fun index _hIndex => hOnSet _ (hMembers index))
    · rw [show indicator start step = 0 by simp [indicator, hProgression]]
      exact Finset.prod_nonneg fun index _hIndex => hWeight _
  have hAverage := zmodAverage_mono hModulus fun start =>
    zmodAverage_mono hModulus fun step => hPointwise start step
  have hIndicatorSum :
      (∑ start : ZMod modulus, ∑ step : ZMod modulus, indicator start step) =
        progressionCount length set * threshold ^ length := by
    calc
      (∑ start : ZMod modulus, ∑ step : ZMod modulus, indicator start step) =
          ∑ pair : ZMod modulus × ZMod modulus, indicator pair.1 pair.2 :=
        (Fintype.sum_prod_type fun pair : ZMod modulus × ZMod modulus =>
          indicator pair.1 pair.2).symm
      _ = progressionCount length set * threshold ^ length := by
        simp only [indicator]
        rw [← Finset.sum_filter]
        simp [progressionCount]
  calc
    (modulus : ℝ)⁻¹ ^ 2 * progressionCount length set * threshold ^ length =
        zmodProductAverage hModulus indicator := by
          simp only [zmodProductAverage, zmodAverage, typeAverage, ZMod.card]
          rw [← Finset.mul_sum, hIndicatorSum]
          ring
    _ ≤ weightedProgressionCount hModulus length weight := hAverage

theorem bounded_weight_varnavides {length : ℕ} (hLength : 2 ≤ length)
    {density : ℝ} (hDensity : 0 < density) (_hDensityUpper : density ≤ 1) :
    ∃ modulusThreshold : ℕ, ∃ lowerBound : ℝ, 0 < lowerBound ∧
      ∀ (modulus : ℕ) [NeZero modulus] [Fact modulus.Prime],
        modulusThreshold < modulus →
          ∀ weight : ZMod modulus → ℝ,
            (∀ value, 0 ≤ weight value) →
              (∀ value, weight value ≤ 1) →
                density ≤ zmodAverage (Fact.out : modulus.Prime).pos weight →
                  lowerBound ≤
                    weightedProgressionCount (Fact.out : modulus.Prime).pos length weight := by
  let q := ⌈4 / density⌉₊
  have hq : 1 ≤ q := by
    have hPositive : 0 < (4 / density : ℝ) := div_pos (by norm_num) hDensity
    exact (Nat.ceil_pos.mpr hPositive)
  have hqDensity : 4 ≤ (q : ℝ) * density := by
    apply (div_le_iff₀ hDensity).mp
    exact Nat.le_ceil (4 / density)
  obtain ⟨size, hSize, hVarnavides⟩ := quantitative_varnavides hLength hq
  let lowerBound := ((2 * q * size ^ 2 : ℕ) : ℝ)⁻¹ * (density / 2) ^ length
  refine ⟨size, lowerBound, ?_, ?_⟩
  · dsimp [lowerBound]
    exact mul_pos (inv_pos.mpr (by positivity)) (pow_pos (by positivity) length)
  intro modulus _instNeZero _instPrime hSizeModulus weight hWeightNonneg hWeightUpper hMean
  let hModulus : 0 < modulus := (Fact.out : modulus.Prime).pos
  let set := thresholdSet (density / 2) weight
  have hSetCard :=
    card_thresholdSet_lower_bound hModulus hDensity.le weight hWeightUpper hMean
  have hSetDensity : 2 * modulus ≤ q * set.card := by
    have hScaledQ := mul_le_mul_of_nonneg_left hSetCard (Nat.cast_nonneg q)
    have hScaledDensity :=
      mul_le_mul_of_nonneg_right hqDensity (show 0 ≤ (modulus : ℝ) / 2 by positivity)
    exact_mod_cast (calc
      (2 * modulus : ℝ) = 4 * ((modulus : ℝ) / 2) := by ring
      _ ≤ ((q : ℝ) * density) * ((modulus : ℝ) / 2) := hScaledDensity
      _ = (q : ℝ) * (density / 2 * modulus) := by ring
      _ ≤ (q : ℝ) * set.card := hScaledQ
      _ = (q * set.card : ℕ) := by norm_num)
  have hCount := hVarnavides modulus hSizeModulus set hSetDensity
  have hCountReal :
      (modulus : ℝ) ^ 2 ≤
        ((2 * q * size ^ 2 : ℕ) : ℝ) * progressionCount length set := by
    exact_mod_cast hCount
  have hDenominator : 0 < ((2 * q * size ^ 2 : ℕ) : ℝ) := by positivity
  have hModulusSquare : 0 < (modulus : ℝ) ^ 2 := by positivity
  have hRatio :
      ((2 * q * size ^ 2 : ℕ) : ℝ)⁻¹ ≤
        (modulus : ℝ)⁻¹ ^ 2 * progressionCount length set := by
    have hNormalized :
        (1 : ℝ) ≤ ((modulus : ℝ) ^ 2)⁻¹ *
          (((2 * q * size ^ 2 : ℕ) : ℝ) * progressionCount length set) :=
      (le_inv_mul_iff₀ hModulusSquare).mpr (by simpa using hCountReal)
    have hRatioWithOne :
        ((2 * q * size ^ 2 : ℕ) : ℝ)⁻¹ * 1 ≤
          (modulus : ℝ)⁻¹ ^ 2 * progressionCount length set := by
      apply (inv_mul_le_iff₀ hDenominator).mpr
      calc
        (1 : ℝ) ≤ ((modulus : ℝ) ^ 2)⁻¹ *
            (((2 * q * size ^ 2 : ℕ) : ℝ) * progressionCount length set) := hNormalized
        _ = ((2 * q * size ^ 2 : ℕ) : ℝ) *
            ((modulus : ℝ)⁻¹ ^ 2 * progressionCount length set) := by
          rw [inv_pow]
          ring
    simpa using hRatioWithOne
  have hWeighted := weightedProgressionCount_lower_bound (length := length) hModulus set
    (show 0 ≤ density / 2 by positivity) weight hWeightNonneg
    (fun value hValue => by simpa [set] using (mem_thresholdSet.mp hValue))
  dsimp [lowerBound]
  exact (mul_le_mul_of_nonneg_right hRatio (pow_nonneg (by positivity) length)).trans hWeighted

end Submission.Varnavides
