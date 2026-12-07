import Submission.P2M.Context_7fe71f16136b4acf8c78068724a9050e
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip
                                                        

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

variable {O X : Plane}

private theorem flip_involutive
    (hX : X ∈ flipDomain O) :
    endpointFlip O (endpointFlip O X) = X := by
  rcases hX with ⟨hr0, hr1⟩
  let r : ℝ := ‖X - O‖
  have hr0' : 0 < r := hr0
  have hr1' : r < 1 := hr1
  have hrne : r ≠ 0 := hr0'.ne'
  have hcoef : 1 - r⁻¹ < 0 := by
    rw [sub_neg]
    exact (one_lt_inv₀ hr0').mpr hr1'
  have hdiff : endpointFlip O X - O =
      (1 - r⁻¹) • (X - O) := by
    dsimp only [endpointFlip, r]
    exact by module
  have hnorm : ‖endpointFlip O X - O‖ = 1 - r := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg hcoef]
    change -(1 - r⁻¹) * r = 1 - r
    field_simp
    ring
  have honeSub : 1 - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1')
  have hpoint : endpointFlip O X = O + (1 - r⁻¹) • (X - O) := by
    exact (sub_eq_iff_eq_add.mp hdiff).trans (add_comm _ _)
  rw [endpointFlip, hnorm, hdiff, smul_smul, hpoint]
  have hscalar :
      (1 - r⁻¹) - (1 - r)⁻¹ * (1 - r⁻¹) = 1 := by
    field_simp [hrne, honeSub]
    ring
  calc
    O + (1 - r⁻¹) • (X - O) -
          ((1 - r)⁻¹ * (1 - r⁻¹)) • (X - O) =
        O + ((1 - r⁻¹) - (1 - r)⁻¹ * (1 - r⁻¹)) •
          (X - O) := by module
    _ = O + (X - O) := by rw [hscalar, one_smul]
    _ = X := by module

theorem _root_.P2M_Sol_785fca327553428da808b76cf815ff86.solution {O X : Plane} (hX : X ∈ flipDomain O) :
    endpointFlip O X ∈ flipDomain O ∧
    dist (endpointFlip O X) X = 1 ∧
    endpointFlip O (endpointFlip O X) = X := by
  have hr0 : 0 < ‖X - O‖ := hX.1
  have hr1 : ‖X - O‖ < 1 := hX.2
  have hrne : ‖X - O‖ ≠ 0 := hr0.ne'
  have hcoef : 1 - ‖X - O‖⁻¹ < 0 := by
    rw [sub_neg]
    exact (one_lt_inv₀ hr0).mpr hr1
  have hdiff : endpointFlip O X - O =
      (1 - ‖X - O‖⁻¹) • (X - O) := by
    unfold endpointFlip
    exact by module
  have hnorm : ‖endpointFlip O X - O‖ = 1 - ‖X - O‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg hcoef]
    field_simp
    ring
  refine ⟨⟨?_, ?_⟩, ?_, flip_involutive hX⟩
  · rw [hnorm]
    exact sub_pos.mpr hr1
  · rw [hnorm]
    linarith
  · rw [dist_eq_norm, endpointFlip]
    have hsub : X - ‖X - O‖⁻¹ • (X - O) - X =
        -(‖X - O‖⁻¹ • (X - O)) := by module
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hr0, inv_mul_cancel₀ hrne]

