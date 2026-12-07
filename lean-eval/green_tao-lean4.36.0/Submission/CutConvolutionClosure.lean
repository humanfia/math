import Submission.CutConvolution

noncomputable section

open scoped BigOperators

namespace Submission.CutConvolutionClosure

open Submission.FiniteAverage
open Submission.CutConvolution

def translatedProductFactors {rank modulus : ℕ}
    (first second : CutFactorFamily rank modulus)
    (shift : Fin rank → ZMod modulus) : CutFactorFamily rank modulus :=
  fun omitted point =>
    first omitted point * second omitted (fun index =>
      point index + deletePoint omitted (sumFiberPoint 0 shift) index)

lemma translatedProductFactors_mem {rank modulus : ℕ}
    {first second : CutFactorFamily rank modulus}
    (hFirst : first ∈ cutFactorBox rank modulus)
    (hSecond : second ∈ cutFactorBox rank modulus)
    (shift : Fin rank → ZMod modulus) :
    translatedProductFactors first second shift ∈ cutFactorBox rank modulus := by
  intro omitted point
  exact ⟨mul_nonneg (hFirst omitted point).1 (hSecond omitted _).1,
    mul_le_one₀ (hFirst omitted point).2 (hSecond omitted _).1
      (hSecond omitted _).2⟩

lemma sumFiberPoint_add_zero {rank modulus : ℕ} (value : ZMod modulus)
    (first second : Fin rank → ZMod modulus) :
    (fun index => sumFiberPoint value first index + sumFiberPoint 0 second index) =
      sumFiberPoint value (fun index => first index + second index) := by
  funext index
  refine Fin.lastCases ?_ (fun coordinate => ?_) index
  · simp only [sumFiberPoint_last, Finset.sum_add_distrib]
    abel
  · simp

lemma deletePoint_sumFiberPoint_add {rank modulus : ℕ}
    (omitted : Fin (rank + 1)) (value : ZMod modulus)
    (first second : Fin rank → ZMod modulus) :
    deletePoint omitted (sumFiberPoint value (fun index => first index + second index)) =
      fun index => deletePoint omitted (sumFiberPoint value first) index +
        deletePoint omitted (sumFiberPoint 0 second) index := by
  rw [← sumFiberPoint_add_zero]
  rfl

lemma configurationAverage_comm {rank modulus : ℕ} (hModulus : 0 < modulus)
    (function : (Fin rank → ZMod modulus) → (Fin rank → ZMod modulus) → ℝ) :
    configurationAverage hModulus (fun first =>
      configurationAverage hModulus (fun second => function first second)) =
    configurationAverage hModulus (fun second =>
      configurationAverage hModulus (fun first => function first second)) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  let hCard : 0 < Fintype.card (Fin rank → ZMod modulus) := Fintype.card_pos
  let hProduct : 0 < Fintype.card
      ((Fin rank → ZMod modulus) × (Fin rank → ZMod modulus)) := by
    simpa only [Fintype.card_prod] using Nat.mul_pos hCard hCard
  change typeAverage hCard (fun first =>
      typeAverage hCard (fun second => function first second)) =
    typeAverage hCard (fun second =>
      typeAverage hCard (fun first => function first second))
  rw [← typeAverage_product hCard hCard]
  rw [← typeAverage_product hCard hCard]
  symm
  exact typeAverage_equiv hProduct hProduct
    (Equiv.prodComm (Fin rank → ZMod modulus) (Fin rank → ZMod modulus))
    (fun point => function point.1 point.2)

lemma configurationAverage_mul_eq_translate {rank modulus : ℕ}
    (hModulus : 0 < modulus)
    (first second : (Fin rank → ZMod modulus) → ℝ) :
    configurationAverage hModulus first * configurationAverage hModulus second =
      configurationAverage hModulus (fun shift =>
        configurationAverage hModulus (fun point =>
          first point * second (fun index => point index + shift index))) := by
  rw [configurationAverage_comm]
  have hInner : ∀ point,
      configurationAverage hModulus (fun shift =>
        first point * second (fun index => point index + shift index)) =
        first point * configurationAverage hModulus second := by
    intro point
    rw [configurationAverage_smul]
    congr 1
    rw [show (fun shift : Fin rank → ZMod modulus =>
        second (fun index => point index + shift index)) =
        (fun shift => second (fun index => shift index + point index)) by
      funext shift
      congr 2
      funext index
      exact add_comm _ _]
    exact configurationAverage_translate hModulus point second
  simp_rw [hInner]
  rw [show (fun point => first point * configurationAverage hModulus second) =
      (fun point => configurationAverage hModulus second * first point) by
    funext point
    ring, configurationAverage_smul]
  ring

theorem generalizedConvolution_mul {rank modulus : ℕ} (hModulus : 0 < modulus)
    (first second : CutFactorFamily rank modulus) :
    (fun value => generalizedConvolution hModulus first value *
      generalizedConvolution hModulus second value) =
      fun value => configurationAverage hModulus (fun shift =>
        generalizedConvolution hModulus
          (translatedProductFactors first second shift) value) := by
  funext value
  change configurationAverage hModulus (fun point =>
      ∏ omitted, first omitted (deletePoint omitted (sumFiberPoint value point))) *
      configurationAverage hModulus (fun point =>
        ∏ omitted, second omitted (deletePoint omitted (sumFiberPoint value point))) = _
  rw [configurationAverage_mul_eq_translate]
  apply congrArg (configurationAverage hModulus)
  funext shift
  apply congrArg (configurationAverage hModulus)
  funext point
  simp only [translatedProductFactors]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro omitted _
  congr 2
  rw [deletePoint_sumFiberPoint_add]

def cutSignedGeneratorSet (rank modulus : ℕ) (hModulus : 0 < modulus) :
    Set (ZMod modulus → ℝ) :=
  cutGeneratorSet rank modulus hModulus ∪
    (fun test value => -test value) '' cutGeneratorSet rank modulus hModulus

def cutTestSet (rank modulus : ℕ) (hModulus : 0 < modulus) :
    Set (ZMod modulus → ℝ) :=
  closedConvexHull ℝ (cutSignedGeneratorSet rank modulus hModulus)

lemma isCompact_cutSignedGeneratorSet (rank modulus : ℕ) (hModulus : 0 < modulus) :
    IsCompact (cutSignedGeneratorSet rank modulus hModulus) := by
  apply (isCompact_cutGeneratorSet rank modulus hModulus).union
  exact (isCompact_cutGeneratorSet rank modulus hModulus).image (by fun_prop)

lemma convex_cutTestSet (rank modulus : ℕ) (hModulus : 0 < modulus) :
    Convex ℝ (cutTestSet rank modulus hModulus) :=
  convex_closedConvexHull

lemma isClosed_cutTestSet (rank modulus : ℕ) (hModulus : 0 < modulus) :
    IsClosed (cutTestSet rank modulus hModulus) :=
  isClosed_closedConvexHull

lemma isCompact_cutTestSet (rank modulus : ℕ) (hModulus : 0 < modulus) :
    IsCompact (cutTestSet rank modulus hModulus) := by
  rw [cutTestSet, closedConvexHull_eq_closure_convexHull]
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  exact ((totallyBounded_convexHull).2
    (isCompact_cutSignedGeneratorSet rank modulus hModulus).totallyBounded).closure

lemma cutSignedGeneratorSet_subset_cutTestSet (rank modulus : ℕ)
    (hModulus : 0 < modulus) :
    cutSignedGeneratorSet rank modulus hModulus ⊆ cutTestSet rank modulus hModulus :=
  subset_closedConvexHull

lemma cutGeneratorSet_subset_cutTestSet (rank modulus : ℕ)
    (hModulus : 0 < modulus) :
    cutGeneratorSet rank modulus hModulus ⊆ cutTestSet rank modulus hModulus := by
  intro test hTest
  exact cutSignedGeneratorSet_subset_cutTestSet rank modulus hModulus (Or.inl hTest)

lemma cutTestSet_one (rank modulus : ℕ) (hModulus : 0 < modulus) :
    (fun _ => 1) ∈ cutTestSet rank modulus hModulus := by
  apply cutGeneratorSet_subset_cutTestSet rank modulus hModulus
  let factors : CutFactorFamily rank modulus := fun _ _ => 1
  refine ⟨factors, ?_, ?_⟩
  · exact fun _ _ => Set.right_mem_Icc.mpr zero_le_one
  · funext value
    simp [generalizedConvolution, factors]

lemma cutTestSet_nonempty (rank modulus : ℕ) (hModulus : 0 < modulus) :
    (cutTestSet rank modulus hModulus).Nonempty :=
  ⟨fun _ => 1, cutTestSet_one rank modulus hModulus⟩

lemma cutTestSet_bounded {rank modulus : ℕ} (hModulus : 0 < modulus)
    {test : ZMod modulus → ℝ} (hTest : test ∈ cutTestSet rank modulus hModulus)
    (value : ZMod modulus) :
    |test value| ≤ 1 := by
  let admissible : Set (ZMod modulus → ℝ) :=
    {candidate | candidate value ∈ Set.Icc (-1) 1}
  have hBase : cutSignedGeneratorSet rank modulus hModulus ⊆ admissible := by
    rintro candidate (hPositive | ⟨positive, hPositive, rfl⟩)
    · have hBounds := cutGeneratorSet_bounded hModulus hPositive value
      exact ⟨by linarith, hBounds.2⟩
    · have hBounds := cutGeneratorSet_bounded hModulus hPositive value
      exact ⟨by linarith, by linarith⟩
  have hConvex : Convex ℝ admissible := by
    intro first hFirst second hSecond firstWeight secondWeight hFirstWeight hSecondWeight hWeights
    change firstWeight * first value + secondWeight * second value ∈ Set.Icc (-1 : ℝ) 1
    change first value ∈ Set.Icc (-1 : ℝ) 1 at hFirst
    change second value ∈ Set.Icc (-1 : ℝ) 1 at hSecond
    simpa only [smul_eq_mul] using
      (convex_Icc (-1 : ℝ) 1 hFirst hSecond hFirstWeight hSecondWeight hWeights)
  have hClosed : IsClosed admissible := by
    exact isClosed_Icc.preimage (continuous_apply value)
  exact abs_le.mpr (closedConvexHull_min hBase hConvex hClosed hTest)

lemma cutTestSet_neg {rank modulus : ℕ} (hModulus : 0 < modulus)
    {test : ZMod modulus → ℝ} (hTest : test ∈ cutTestSet rank modulus hModulus) :
    (fun value => -test value) ∈ cutTestSet rank modulus hModulus := by
  let admissible : Set (ZMod modulus → ℝ) :=
    {candidate | (fun value => -candidate value) ∈ cutTestSet rank modulus hModulus}
  have hBase : cutSignedGeneratorSet rank modulus hModulus ⊆ admissible := by
    rintro candidate (hPositive | ⟨positive, hPositive, rfl⟩)
    · exact cutSignedGeneratorSet_subset_cutTestSet rank modulus hModulus
        (Or.inr ⟨candidate, hPositive, rfl⟩)
    · change (fun value => - -positive value) ∈ cutTestSet rank modulus hModulus
      simpa only [neg_neg] using
        cutSignedGeneratorSet_subset_cutTestSet rank modulus hModulus (Or.inl hPositive)
  have hConvex : Convex ℝ admissible := by
    exact (convex_cutTestSet rank modulus hModulus).is_linear_preimage
      IsLinearMap.isLinearMap_neg
  have hClosed : IsClosed admissible := by
    exact (isClosed_cutTestSet rank modulus hModulus).preimage (by fun_prop)
  exact closedConvexHull_min hBase hConvex hClosed hTest

lemma generalizedConvolution_mul_mem_convexHull {rank modulus : ℕ}
    (hModulus : 0 < modulus)
    {first second : CutFactorFamily rank modulus}
    (hFirst : first ∈ cutFactorBox rank modulus)
    (hSecond : second ∈ cutFactorBox rank modulus) :
    (fun value => generalizedConvolution hModulus first value *
      generalizedConvolution hModulus second value) ∈
      convexHull ℝ (cutGeneratorSet rank modulus hModulus) := by
  letI : NeZero modulus := ⟨hModulus.ne'⟩
  let hCard : 0 < Fintype.card (Fin rank → ZMod modulus) := Fintype.card_pos
  let weight : ℝ := (Fintype.card (Fin rank → ZMod modulus) : ℝ)⁻¹
  let generator : (Fin rank → ZMod modulus) → ZMod modulus → ℝ := fun shift =>
    generalizedConvolution hModulus (translatedProductFactors first second shift)
  have hWeightNonnegative : 0 ≤ weight := by
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  have hWeightSum : ∑ _ : Fin rank → ZMod modulus, weight = 1 := by
    simp [weight]
  have hGenerator : ∀ shift, generator shift ∈
      convexHull ℝ (cutGeneratorSet rank modulus hModulus) := by
    intro shift
    apply subset_convexHull ℝ
    exact ⟨translatedProductFactors first second shift,
      translatedProductFactors_mem hFirst hSecond shift, rfl⟩
  have hAverage := (convex_convexHull ℝ
    (cutGeneratorSet rank modulus hModulus)).sum_mem
      (t := Finset.univ) (w := fun _ => weight) (z := generator)
      (fun _ _ => hWeightNonnegative) hWeightSum (fun shift _ => hGenerator shift)
  have hAverage' : (fun value => configurationAverage hModulus
      (fun shift => generator shift value)) ∈
      convexHull ℝ (cutGeneratorSet rank modulus hModulus) := by
    convert hAverage using 1
    funext value
    simp only [configurationAverage, typeAverage, generator, weight, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [generalizedConvolution_mul]
  exact hAverage'

lemma cutGenerator_mul_mem_cutTestSet {rank modulus : ℕ} (hModulus : 0 < modulus)
    {first second : ZMod modulus → ℝ}
    (hFirst : first ∈ cutGeneratorSet rank modulus hModulus)
    (hSecond : second ∈ cutGeneratorSet rank modulus hModulus) :
    (fun value => first value * second value) ∈ cutTestSet rank modulus hModulus := by
  obtain ⟨firstFactors, hFirstFactors, rfl⟩ := hFirst
  obtain ⟨secondFactors, hSecondFactors, rfl⟩ := hSecond
  apply convexHull_subset_closedConvexHull
  exact convexHull_mono (𝕜 := ℝ) (fun test hTest => Or.inl hTest)
    (generalizedConvolution_mul_mem_convexHull hModulus
      hFirstFactors hSecondFactors)

lemma cutSignedGenerator_mul_mem_cutTestSet {rank modulus : ℕ}
    (hModulus : 0 < modulus) {first second : ZMod modulus → ℝ}
    (hFirst : first ∈ cutSignedGeneratorSet rank modulus hModulus)
    (hSecond : second ∈ cutSignedGeneratorSet rank modulus hModulus) :
    (fun value => first value * second value) ∈ cutTestSet rank modulus hModulus := by
  rcases hFirst with hFirst | ⟨firstPositive, hFirstPositive, rfl⟩
  · rcases hSecond with hSecond | ⟨secondPositive, hSecondPositive, rfl⟩
    · exact cutGenerator_mul_mem_cutTestSet hModulus hFirst hSecond
    · have hProduct := cutGenerator_mul_mem_cutTestSet hModulus hFirst hSecondPositive
      have hNegative := cutTestSet_neg hModulus hProduct
      simpa only [mul_neg] using hNegative
  · rcases hSecond with hSecond | ⟨secondPositive, hSecondPositive, rfl⟩
    · have hProduct := cutGenerator_mul_mem_cutTestSet hModulus hFirstPositive hSecond
      have hNegative := cutTestSet_neg hModulus hProduct
      simpa only [neg_mul] using hNegative
    · simpa only [neg_mul, mul_neg, neg_neg] using
        cutGenerator_mul_mem_cutTestSet hModulus hFirstPositive hSecondPositive

def rightMultiplierPreimage {modulus : ℕ} (tests : Set (ZMod modulus → ℝ))
    (fixed : ZMod modulus → ℝ) : Set (ZMod modulus → ℝ) :=
  {candidate | (fun value => candidate value * fixed value) ∈ tests}

lemma convex_rightMultiplierPreimage {modulus : ℕ}
    {tests : Set (ZMod modulus → ℝ)} (hTests : Convex ℝ tests)
    (fixed : ZMod modulus → ℝ) :
    Convex ℝ (rightMultiplierPreimage tests fixed) := by
  intro first hFirst second hSecond firstWeight secondWeight hFirstWeight hSecondWeight hWeights
  change (fun value =>
    (firstWeight • first + secondWeight • second) value * fixed value) ∈ tests
  convert hTests hFirst hSecond hFirstWeight hSecondWeight hWeights using 1
  funext value
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma isClosed_rightMultiplierPreimage {modulus : ℕ}
    {tests : Set (ZMod modulus → ℝ)} (hTests : IsClosed tests)
    (fixed : ZMod modulus → ℝ) :
    IsClosed (rightMultiplierPreimage tests fixed) := by
  exact hTests.preimage (by fun_prop)

def leftMultiplierPreimage {modulus : ℕ} (tests : Set (ZMod modulus → ℝ))
    (fixed : ZMod modulus → ℝ) : Set (ZMod modulus → ℝ) :=
  {candidate | (fun value => fixed value * candidate value) ∈ tests}

lemma convex_leftMultiplierPreimage {modulus : ℕ}
    {tests : Set (ZMod modulus → ℝ)} (hTests : Convex ℝ tests)
    (fixed : ZMod modulus → ℝ) :
    Convex ℝ (leftMultiplierPreimage tests fixed) := by
  intro first hFirst second hSecond firstWeight secondWeight hFirstWeight hSecondWeight hWeights
  change (fun value => fixed value *
    (firstWeight • first + secondWeight • second) value) ∈ tests
  convert hTests hFirst hSecond hFirstWeight hSecondWeight hWeights using 1
  funext value
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma isClosed_leftMultiplierPreimage {modulus : ℕ}
    {tests : Set (ZMod modulus → ℝ)} (hTests : IsClosed tests)
    (fixed : ZMod modulus → ℝ) :
    IsClosed (leftMultiplierPreimage tests fixed) := by
  exact hTests.preimage (by fun_prop)

theorem cutTestSet_mul {rank modulus : ℕ} (hModulus : 0 < modulus)
    {first second : ZMod modulus → ℝ}
    (hFirst : first ∈ cutTestSet rank modulus hModulus)
    (hSecond : second ∈ cutTestSet rank modulus hModulus) :
    (fun value => first value * second value) ∈ cutTestSet rank modulus hModulus := by
  have hBaseRight : ∀ base ∈ cutSignedGeneratorSet rank modulus hModulus,
      second ∈ leftMultiplierPreimage (cutTestSet rank modulus hModulus) base := by
    intro base hBase
    apply closedConvexHull_min (𝕜 := ℝ)
      (s := cutSignedGeneratorSet rank modulus hModulus)
      (t := leftMultiplierPreimage (cutTestSet rank modulus hModulus) base)
    · intro other hOther
      exact cutSignedGenerator_mul_mem_cutTestSet hModulus hBase hOther
    · exact convex_leftMultiplierPreimage
        (convex_cutTestSet rank modulus hModulus) base
    · exact isClosed_leftMultiplierPreimage
        (isClosed_cutTestSet rank modulus hModulus) base
    · exact hSecond
  apply closedConvexHull_min (𝕜 := ℝ)
    (s := cutSignedGeneratorSet rank modulus hModulus)
    (t := rightMultiplierPreimage (cutTestSet rank modulus hModulus) second)
  · exact hBaseRight
  · exact convex_rightMultiplierPreimage
      (convex_cutTestSet rank modulus hModulus) second
  · exact isClosed_rightMultiplierPreimage
      (isClosed_cutTestSet rank modulus hModulus) second
  · exact hFirst

end Submission.CutConvolutionClosure
