module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionSpectra
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/PhasePolynomial.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Set

namespace Erdos197

private abbrev PhaseInterval (bound : ℝ) := Icc (0 : ℝ) bound × PhaseProduct

private abbrev PhaseMode := (ℕ →₀ ℤ) × ℝ

private noncomputable def phaseMonomial (bound : ℝ) (mode : PhaseMode) :
    C(PhaseInterval bound, ℂ) :=
  ⟨fun point ↦ phaseFourierTest mode.1 mode.2 (point.1, point.2),
    (continuous_phaseFourierTest _ _).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)⟩

private theorem phaseMonomial_zero (bound : ℝ) : phaseMonomial bound 0 = 1 := by
  ext point
  simp [phaseMonomial, phaseFourierTest, phaseCharacter]

private theorem phaseMonomial_add (bound : ℝ) (left right : PhaseMode) :
    phaseMonomial bound (left + right) = phaseMonomial bound left * phaseMonomial bound right := by
  ext point
  change phaseFourierTest (left.1 + right.1) (left.2 + right.2) (point.1, point.2) =
    phaseFourierTest left.1 left.2 (point.1, point.2) *
      phaseFourierTest right.1 right.2 (point.1, point.2)
  unfold phaseFourierTest
  rw [phaseCharacter_add, add_mul, AddCircle.coe_add]
  rw [add_add_add_comm, neg_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem phaseMonomial_neg (bound : ℝ) (mode : PhaseMode) :
    phaseMonomial bound (-mode) = star (phaseMonomial bound mode) := by
  ext point
  change phaseFourierTest (-mode.1) (-mode.2) (point.1, point.2) =
    star (phaseFourierTest mode.1 mode.2 (point.1, point.2))
  unfold phaseFourierTest
  rw [phaseCharacter_neg, neg_mul, AddCircle.coe_neg, ← neg_add, AddCircle.toCircle_neg]
  exact Circle.coe_inv_eq_conj _

private noncomputable def phasePolynomial (bound : ℝ) :
    StarSubalgebra ℂ C(PhaseInterval bound, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range (phaseMonomial bound))
  star_mem' := by
    change Algebra.adjoin ℂ (range (phaseMonomial bound)) ≤
      star (Algebra.adjoin ℂ (range (phaseMonomial bound)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨mode, rfl⟩
    exact Algebra.subset_adjoin ⟨-mode, phaseMonomial_neg bound mode⟩

private theorem phasePolynomial_toSubmodule (bound : ℝ) :
    (phasePolynomial bound).toSubalgebra.toSubmodule =
      Submodule.span ℂ (range (phaseMonomial bound)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine subset_trans (fun value hvalue ↦ Submonoid.closure_induction (fun _ ↦ id)
    ⟨0, phaseMonomial_zero bound⟩ ?_ hvalue) Submodule.subset_span
  rintro _ _ _ _ ⟨left, rfl⟩ ⟨right, rfl⟩
  exact ⟨left + right, phaseMonomial_add bound left right⟩

private theorem phasePolynomial_separatesPoints {bound : ℝ} (hbound : 0 < bound) :
    (phasePolynomial bound).SeparatesPoints := by
  intro left right hne
  suffices ∃ mode, phaseMonomial bound mode left ≠ phaseMonomial bound mode right by
    obtain ⟨mode, hmode⟩ := this
    exact ⟨_, ⟨phaseMonomial bound mode, Algebra.subset_adjoin (show phaseMonomial bound mode ∈
      range (phaseMonomial bound) from ⟨mode, rfl⟩), rfl⟩, hmode⟩
  by_cases hphase : left.2 = right.2
  · have hreal : (left.1 : ℝ) ≠ right.1 := fun heq ↦ hne (Prod.ext (Subtype.ext heq) hphase)
    refine ⟨(0, (2 * bound)⁻¹), fun heq ↦ hreal ?_⟩
    have hc := AddCircle.injective_toCircle (show (1 : ℝ) ≠ 0 by norm_num)
      (Subtype.coe_injective heq)
    simp only [phaseCharacter, Finsupp.sum_zero_index, zero_add, neg_inj] at hc
    have hmem (point : Icc (0 : ℝ) bound) : (2 * bound)⁻¹ * (point : ℝ) ∈ Ico 0 1 := by
      rw [inv_mul_eq_div]
      exact ⟨div_nonneg point.property.1 (by positivity),
        (div_lt_one (by positivity)).mpr (by linarith [point.property.2])⟩
    have hinj := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simpa only [zero_add] using hmem left.1)
      (by simpa only [zero_add] using hmem right.1)).mp hc
    exact mul_left_cancel₀ (by positivity : (2 * bound)⁻¹ ≠ 0) hinj
  · obtain ⟨coordinate, hcoordinate⟩ := Function.ne_iff.mp hphase
    refine ⟨(Finsupp.single coordinate 1, 0), fun heq ↦ hcoordinate ?_⟩
    have hc := AddCircle.injective_toCircle (show (1 : ℝ) ≠ 0 by norm_num)
      (Subtype.coe_injective heq)
    simpa [phaseMonomial, phaseFourierTest, phaseCharacter_single] using hc

theorem exists_phaseFourierTest_sum_uniform {bound error : ℝ}
    (hbound : 0 < bound) (herror : 0 < error) {test : ℝ × PhaseProduct → ℂ}
    (htest : Continuous test) :
    ∃ coefficients : ((ℕ →₀ ℤ) × ℝ) →₀ ℂ, ∀ point : ℝ × PhaseProduct,
      point.1 ∈ Icc 0 bound →
      ‖test point - coefficients.sum (fun mode coeff ↦
        coeff * phaseFourierTest mode.1 mode.2 point)‖ < error := by
  classical
  let target : C(PhaseInterval bound, ℂ) :=
    ⟨fun point ↦ test (point.1, point.2), htest.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
  have hclosure := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (phasePolynomial_separatesPoints hbound)
  have hmem : target ∈ closure (phasePolynomial bound : Set C(PhaseInterval bound, ℂ)) := by
    change target ∈ (phasePolynomial bound).topologicalClosure
    rw [hclosure]
    trivial
  obtain ⟨approx, happrox, hdist⟩ := Metric.mem_closure_iff.mp hmem error herror
  have hspan : approx ∈ (phasePolynomial bound).toSubalgebra.toSubmodule := happrox
  rw [phasePolynomial_toSubmodule] at hspan
  obtain ⟨coefficients, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨coefficients, fun point hp ↦ ?_⟩
  have hpoint := ContinuousMap.norm_coe_le_norm
    (target - coefficients.sum (fun mode coeff ↦ coeff • phaseMonomial bound mode))
    (⟨point.1, hp⟩, point.2)
  refine lt_of_le_of_lt ?_ (by simpa only [dist_eq_norm] using hdist)
  simpa [target, phaseMonomial, Finsupp.sum, ContinuousMap.sum_apply, smul_eq_mul] using hpoint

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
