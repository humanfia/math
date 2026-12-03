import Mathlib
import Submission.Obl.br3_unit_shell_of_oscillatory.PhaseExtension

noncomputable section

namespace Submission.Obl.br3_convex_gevrey_extension

open Set Filter
open scoped Topology ContDiff
open Submission.Obl.br3_unit_shell_of_oscillatory

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The extended radial phase. -/
def phase (R : ℝ) (q : Plane) : ℝ := radialPrimitive R (‖q‖ ^ 2)

/-- Its gradient. -/
def field (R : ℝ) (q : Plane) : Plane := (2 * radialSlope R (‖q‖ ^ 2)) • q

lemma slope_contDiffAt (R : ℝ) {u : ℝ} (hu : -1 < u) :
    ContDiffAt ℝ ∞ (radialSlope R) u :=
  (radialSlope_contDiffOn R u hu).contDiffAt (Ioi_mem_nhds hu)

lemma slope_differentiableAt (R : ℝ) {u : ℝ} (hu : -1 < u) :
    DifferentiableAt ℝ (radialSlope R) u :=
  (slope_contDiffAt R hu).differentiableAt (by simp)

lemma field_contDiff (R : ℝ) : ContDiff ℝ ∞ (field R) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  have hs : ContDiffAt ℝ ∞ (fun p : Plane => radialSlope R (‖p‖ ^ 2)) q :=
    (slope_contDiffAt R (by linarith [sq_nonneg ‖q‖])).comp q
      (contDiff_id.norm_sq (𝕜 := ℝ) : ContDiff ℝ ∞ (fun p : Plane => ‖p‖ ^ 2)).contDiffAt
  exact (contDiffAt_const.mul hs).smul contDiffAt_id

lemma phase_gradient (R : ℝ) (q : Plane) : HasGradientAt (phase R) (field R q) q := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (radialPrimitive_hasDerivAt R (by linarith [sq_nonneg ‖q‖] : -1 < ‖q‖ ^ 2)).comp_hasFDerivAt q
    (hasStrictFDerivAt_norm_sq q).hasFDerivAt
  convert! h using 1
  ext u
  simp [field, mul_assoc, mul_left_comm, mul_comm]

lemma phase_eq_sqrt (R : ℝ) {q : Plane} (_hR : 0 < R) (hq : ‖q‖ ≤ R) :
    phase R q = Real.sqrt (1 + ‖q‖ ^ 2) :=
  radialPrimitive_eq_sqrt R (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hq 2)

/-- The Hessian in rank-one form. -/
def hessian (R : ℝ) (q : Plane) : Plane →L[ℝ] Plane :=
  (2 * radialSlope R (‖q‖ ^ 2)) • ContinuousLinearMap.id ℝ Plane +
    (4 * deriv (radialSlope R) (‖q‖ ^ 2)) • (innerSL ℝ q).smulRight q

lemma field_hasFDerivAt (R : ℝ) (q : Plane) :
    HasFDerivAt (field R) (hessian R q) q := by
  have h := ((slope_differentiableAt R (by linarith [sq_nonneg ‖q‖] : -1 < ‖q‖ ^ 2)).hasDerivAt
    |>.comp_hasFDerivAt q (hasStrictFDerivAt_norm_sq q).hasFDerivAt).const_mul 2
  have hd := h.smul (hasFDerivAt_id (𝕜 := ℝ) q)
  have he : (2 * radialSlope R (‖q‖ ^ 2)) • ContinuousLinearMap.id ℝ Plane +
      ((2 : ℝ) • deriv (radialSlope R) (‖q‖ ^ 2) • (2 : ℕ) • innerSL ℝ q).smulRight q =
      hessian R q := by
    ext u
    simp [hessian, smul_smul, mul_assoc, mul_left_comm, mul_comm]
    ring
  dsimp only [Function.comp_apply, id_eq] at hd
  rw [he] at hd
  exact hd

lemma field_fderiv (R : ℝ) (q : Plane) : fderiv ℝ (field R) q = hessian R q :=
  (field_hasFDerivAt R q).fderiv

lemma hessian_apply (R : ℝ) (q u : Plane) :
    hessian R q u = (2 * radialSlope R (‖q‖ ^ 2)) • u +
      (4 * deriv (radialSlope R) (‖q‖ ^ 2) * inner ℝ q u) • q := by
  simp [hessian, smul_smul]

lemma hessian_symmetric (R : ℝ) (q u w : Plane) :
    inner ℝ (fderiv ℝ (field R) q u) w = inner ℝ u (fderiv ℝ (field R) q w) := by
  simp only [field_fderiv, hessian_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm u q]
  ring

lemma hessian_quadratic (R : ℝ) (q u : Plane) :
    inner ℝ (fderiv ℝ (field R) q u) u =
      2 * radialSlope R (‖q‖ ^ 2) * ‖u‖ ^ 2 +
        4 * deriv (radialSlope R) (‖q‖ ^ 2) * (inner ℝ q u) ^ 2 := by
  simp only [field_fderiv, hessian_apply, inner_add_left, inner_smul_left,
    conj_trivial, real_inner_self_eq_norm_sq]
  ring

lemma field_eq_id_eventually (R : ℝ) {q : Plane} (hq : R ^ 2 + 2 < ‖q‖ ^ 2) :
    field R =ᶠ[𝓝 q] id := by
  filter_upwards [(continuous_norm.pow 2).continuousAt.eventually (lt_mem_nhds hq)] with p hp
  change R ^ 2 + 2 < ‖p‖ ^ 2 at hp
  simp [field, radialSlope_eq_half hp.le]

end Submission.Obl.br3_convex_gevrey_extension
