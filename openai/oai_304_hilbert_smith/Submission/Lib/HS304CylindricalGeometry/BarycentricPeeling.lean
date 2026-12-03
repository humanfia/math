-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.BarycentricFaces

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

noncomputable section

namespace BarycentricFaces

variable {n : ℕ}

/-- Subtract the least positive coordinate. Either the original point is the
barycentre of its support, or the normalized remainder lies in a proper face. -/
theorem simplex_peeling (x : StdSimplex ℝ (Fin n)) :
    x = center ⟨x.weights.support, x.support_weights_nonempty⟩ ∨
    ∃ (y : StdSimplex ℝ (Fin n)) (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1),
      y.weights.support ⊆ x.weights.support ∧
      y.weights.support.card < x.weights.support.card ∧
      blend y (center ⟨x.weights.support, x.support_weights_nonempty⟩) c hc₀ hc₁ = x := by
  classical
  let S := x.weights.support
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image x.weights x.support_weights_nonempty
  let e : ℝ := x.weights i
  let c : ℝ := (S.card : ℝ) * e
  have he : 0 ≤ e := x.weights_nonneg i
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast x.support_weights_nonempty.card_pos.ne'
  have hct : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) he
  have hsum : (∑ j ∈ S, x.weights j) = 1 := x.total
  have hsumconst : (∑ j ∈ S, e) = c := by simp [c, nsmul_eq_mul]
  have hcle : c ≤ 1 := by
    rw [← hsumconst, ← hsum]
    exact Finset.sum_le_sum (fun j hj => hmin j hj)
  by_cases hc : c = 1
  · left
    have heach : ∀ j ∈ S, e = x.weights j := by
      apply (Finset.sum_eq_sum_iff_of_le (fun j hj => hmin j hj)).mp
      rw [hsumconst, hc, hsum]
    have heinv : e = (S.card : ℝ)⁻¹ := by
      apply (mul_left_cancel₀ hcard)
      rw [mul_inv_cancel₀ hcard]
      exact hc
    apply StdSimplex.ext
    ext j
    rw [center_weights]
    change x.weights j = if j ∈ S then (S.card : ℝ)⁻¹ else 0
    by_cases hj : j ∈ S
    · simpa only [hj, ite_true] using (heach j hj).symm.trans heinv
    · simpa only [hj, ite_false] using Finsupp.notMem_support_iff.mp hj
  · have hclt : c < 1 := lt_of_le_of_ne hcle hc
    have hden : 1 - c ≠ 0 := (sub_pos.mpr hclt).ne'
    let y : StdSimplex ℝ (Fin n) :=
      { weights := Finsupp.equivFunOnFinite.symm
          (fun j => (x.weights j - if j ∈ S then e else 0) / (1 - c))
        nonneg j := by
          apply div_nonneg _ (sub_pos.mpr hclt).le
          by_cases hj : j ∈ S
          · simp only [hj, ite_true]
            exact sub_nonneg.mpr (hmin j hj)
          · simp only [hj, ite_false, sub_zero]
            exact x.weights_nonneg j
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp only [Finsupp.coe_equivFunOnFinite_symm]
          rw [← Finset.sum_div, Finset.sum_sub_distrib, x.total_of_fintype]
          have hh : (∑ j : Fin n, if j ∈ S then e else 0) = c := by
            simpa using hsumconst
          rw [hh, div_self hden] }
    have hyweights (j : Fin n) : y.weights j =
        (x.weights j - if j ∈ S then e else 0) / (1 - c) := rfl
    have hyS : y.weights.support ⊆ S := by
      intro j hj
      by_contra hjS
      have hz : y.weights j = 0 := by
        simp [hyweights, hjS, Finsupp.notMem_support_iff.mp hjS]
      exact (Finsupp.mem_support_iff.mp hj) hz
    have hiy : i ∉ y.weights.support := by
      simp [Finsupp.mem_support_iff, hyweights, hi, e]
    have hlt : y.weights.support.card < x.weights.support.card := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hyS, fun hh => hiy (hh.symm ▸ hi)⟩
    refine Or.inr ⟨y, c, hct, hcle, hyS, hlt, ?_⟩
    apply StdSimplex.ext
    ext j
    rw [blend_weights, hyweights]
    have hcenter : c * (center ⟨S, x.support_weights_nonempty⟩).weights j =
        if j ∈ S then e else 0 := by
      rw [center_weights]
      by_cases hj : j ∈ S
      · simp only [hj, ite_true, c]
        field_simp
      · simp [hj]
    rw [hcenter, mul_div_cancel₀ _ hden]
    ring

end BarycentricFaces

end

end Submission.Lib.HS304CylindricalGeometry
