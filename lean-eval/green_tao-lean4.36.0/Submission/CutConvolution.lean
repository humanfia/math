import Submission.ClosedTestPolynomialControl

noncomputable section

open scoped BigOperators

namespace Submission.CutConvolution

open Submission.FiniteAverage

abbrev CutFactorFamily (rank modulus : ℕ) :=
  Fin (rank + 1) → (Fin rank → ZMod modulus) → ℝ

def deletePoint {rank modulus : ℕ} (omitted : Fin (rank + 1))
    (point : Fin (rank + 1) → ZMod modulus) : Fin rank → ZMod modulus :=
  fun index => point (omitted.succAbove index)

def sumFiberPoint {rank modulus : ℕ} (value : ZMod modulus)
    (free : Fin rank → ZMod modulus) : Fin (rank + 1) → ZMod modulus :=
  Fin.lastCases (value - ∑ index, free index) free

@[simp] lemma sumFiberPoint_castSucc {rank modulus : ℕ} (value : ZMod modulus)
    (free : Fin rank → ZMod modulus) (index : Fin rank) :
    sumFiberPoint value free index.castSucc = free index := by
  simp [sumFiberPoint]

@[simp] lemma sumFiberPoint_last {rank modulus : ℕ} (value : ZMod modulus)
    (free : Fin rank → ZMod modulus) :
    sumFiberPoint value free (Fin.last rank) = value - ∑ index, free index := by
  simp [sumFiberPoint]

lemma sum_sumFiberPoint {rank modulus : ℕ} (value : ZMod modulus)
    (free : Fin rank → ZMod modulus) :
    ∑ index, sumFiberPoint value free index = value := by
  rw [Fin.sum_univ_castSucc]
  simp

noncomputable def generalizedConvolution {rank modulus : ℕ} (hModulus : 0 < modulus)
    (factors : CutFactorFamily rank modulus) : ZMod modulus → ℝ :=
  fun value => configurationAverage hModulus fun free : Fin rank → ZMod modulus =>
    ∏ omitted : Fin (rank + 1),
      factors omitted (deletePoint omitted (sumFiberPoint value free))

def cutFactorBox (rank modulus : ℕ) : Set (CutFactorFamily rank modulus) :=
  {factors | ∀ omitted point, factors omitted point ∈ Set.Icc 0 1}

lemma isCompact_cutFactorBox (rank modulus : ℕ) :
    IsCompact (cutFactorBox rank modulus) := by
  simpa only [cutFactorBox, Set.mem_setOf_eq] using
    (isCompact_pi_infinite fun _ : Fin (rank + 1) =>
      isCompact_pi_infinite fun _ : (Fin rank → ZMod modulus) => isCompact_Icc)

lemma generalizedConvolution_nonnegative {rank modulus : ℕ} (hModulus : 0 < modulus)
    {factors : CutFactorFamily rank modulus} (hFactors : factors ∈ cutFactorBox rank modulus)
    (value : ZMod modulus) :
    0 ≤ generalizedConvolution hModulus factors value := by
  apply configurationAverage_nonneg
  intro free
  exact Finset.prod_nonneg fun omitted _ => (hFactors omitted _).1

lemma generalizedConvolution_le_one {rank modulus : ℕ} (hModulus : 0 < modulus)
    {factors : CutFactorFamily rank modulus} (hFactors : factors ∈ cutFactorBox rank modulus)
    (value : ZMod modulus) :
    generalizedConvolution hModulus factors value ≤ 1 := by
  calc
    generalizedConvolution hModulus factors value ≤
        configurationAverage hModulus (fun _ : Fin rank → ZMod modulus => 1) := by
      apply configurationAverage_mono
      intro free
      exact Finset.prod_le_one₀ (fun omitted _ => (hFactors omitted _).1)
        (fun omitted _ => (hFactors omitted _).2)
    _ = 1 := configurationAverage_const hModulus 1

lemma abs_generalizedConvolution_le_one {rank modulus : ℕ} (hModulus : 0 < modulus)
    {factors : CutFactorFamily rank modulus} (hFactors : factors ∈ cutFactorBox rank modulus)
    (value : ZMod modulus) :
    |generalizedConvolution hModulus factors value| ≤ 1 := by
  rw [abs_of_nonneg (generalizedConvolution_nonnegative hModulus hFactors value)]
  exact generalizedConvolution_le_one hModulus hFactors value

lemma continuous_generalizedConvolution {rank modulus : ℕ} (hModulus : 0 < modulus) :
    Continuous (generalizedConvolution hModulus :
      CutFactorFamily rank modulus → ZMod modulus → ℝ) := by
  apply continuous_pi
  intro value
  simp only [generalizedConvolution, configurationAverage, typeAverage]
  fun_prop

noncomputable def cutGeneratorSet (rank modulus : ℕ) (hModulus : 0 < modulus) :
    Set (ZMod modulus → ℝ) :=
  generalizedConvolution hModulus '' cutFactorBox rank modulus

lemma isCompact_cutGeneratorSet (rank modulus : ℕ) (hModulus : 0 < modulus) :
    IsCompact (cutGeneratorSet rank modulus hModulus) := by
  exact (isCompact_cutFactorBox rank modulus).image
    (continuous_generalizedConvolution hModulus)

lemma cutGeneratorSet_bounded {rank modulus : ℕ} (hModulus : 0 < modulus)
    {test : ZMod modulus → ℝ} (hTest : test ∈ cutGeneratorSet rank modulus hModulus) :
    ∀ value, 0 ≤ test value ∧ test value ≤ 1 := by
  obtain ⟨factors, hFactors, rfl⟩ := hTest
  exact fun value => ⟨generalizedConvolution_nonnegative hModulus hFactors value,
    generalizedConvolution_le_one hModulus hFactors value⟩

end Submission.CutConvolution
