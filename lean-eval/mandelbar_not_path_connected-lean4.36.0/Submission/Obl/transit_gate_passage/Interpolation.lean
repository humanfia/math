import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.Residues
import Submission.Obl.normalized_fatou_coordinates_five.Basic

/-!
# Uniform interpolation bounds

Two Cauchy estimates control the second divided difference of an analytic
function on a smaller disc. In particular the constants do not deteriorate
when the interpolation points coalesce.
-/

open Complex Metric Set Topology

namespace Submission.Obl.transit_gate_passage

/-- A bound on the derivative controls divided differences, including the diagonal. -/
theorem norm_dslope_le_of_deriv_bound {f : ℂ → ℂ} {S : Set ℂ} {M : ℝ}
    (hS : Convex ℝ S) (hf : ∀ v ∈ S, DifferentiableAt ℂ f v)
    (hM : ∀ v ∈ S, ‖deriv f v‖ ≤ M) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    ‖dslope f x y‖ ≤ M := by
  by_cases hxy : y = x
  · subst y
    simpa using hM x hx
  · have h := hS.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) hf hM hx hy
    have heq := congrArg (fun z : ℂ => ‖z‖) (sub_smul_dslope f x y)
    rw [norm_smul] at heq
    have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    nlinarith

/-- Exact interpolation error, expressed without a quotient by the root separation. -/
theorem sub_reciprocalInterpolant_eq (f : ℂ → ℂ) {s t : ℂ} (hst : s ≠ t) (w : ℂ) :
    f w - reciprocalInterpolant (f s) (f t) s t w =
      (w - s) * (w - t) * dslope (dslope f s) t w := by
  have hw := sub_smul_dslope f s w
  have ht := sub_smul_dslope f s t
  have hd := sub_smul_dslope (dslope f s) t w
  simp only [smul_eq_mul] at hw ht hd
  have hne := sub_ne_zero.mpr hst
  unfold reciprocalInterpolant
  field_simp
  linear_combination -(s - t) * hw - (w - s) * ht - (s - t) * (w - s) * hd

/-- The affine interpolation error is quadratic, with the second divided difference as constant. -/
theorem norm_interpolation_error_le {f : ℂ → ℂ} {s t w : ℂ} {M : ℝ}
    (hst : s ≠ t) (hM : ‖dslope (dslope f s) t w‖ ≤ M) :
    ‖f w - reciprocalInterpolant (f s) (f t) s t w‖ ≤ M * ‖w - s‖ * ‖w - t‖ := by
  rw [sub_reciprocalInterpolant_eq f hst w, norm_mul, norm_mul]
  calc _ ≤ (‖w - s‖ * ‖w - t‖) * M :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = M * ‖w - s‖ * ‖w - t‖ := by ring

private theorem closedBall_add_radius {z w : ℂ} {r R : ℝ}
    (hw : w ∈ closedBall z R) : closedBall w r ⊆ closedBall z (R + r) := by
  intro v hv
  rw [mem_closedBall] at hw hv ⊢
  calc dist v z ≤ dist v w + dist w z := dist_triangle _ _ _
    _ ≤ r + R := add_le_add hv hw
    _ = R + r := by ring

/-- First and second divided differences on an inner disc from one outer supremum bound. -/
theorem divided_difference_bounds {f : ℂ → ℂ} {z : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : ∀ v ∈ closedBall z (4 * r), DifferentiableAt ℂ f v)
    (hM : ∀ v ∈ closedBall z (4 * r), ‖f v‖ ≤ M)
    {s t w : ℂ} (hs : s ∈ closedBall z r) (ht : t ∈ closedBall z r)
    (hw : w ∈ closedBall z r) :
    ‖dslope f s t‖ ≤ M / r ∧ ‖dslope (dslope f s) t w‖ ≤ M / r ^ 2 := by
  have hderiv : ∀ v ∈ closedBall z (3 * r), ‖deriv f v‖ ≤ M / r := by
    intro v hv
    have hsub : closedBall v r ⊆ closedBall z (4 * r) := by
      simpa only [show 3 * r + r = 4 * r by ring] using closedBall_add_radius (r := r) hv
    exact Submission.Obl.normalized_fatou_coordinates_five.norm_deriv_le_of_closedBall hr
      (fun x hx => hf x (hsub hx)) (fun x hx => hM x (hsub hx))
  have h13 : closedBall z r ⊆ closedBall z (3 * r) :=
    closedBall_subset_closedBall (by linarith)
  have h34 : closedBall z (3 * r) ⊆ closedBall z (4 * r) :=
    closedBall_subset_closedBall (by linarith)
  have hfirst : ∀ v ∈ closedBall z (3 * r), ‖dslope f s v‖ ≤ M / r := by
    intro v hv
    exact norm_dslope_le_of_deriv_bound (convex_closedBall z (3 * r))
      (fun x hx => hf x (h34 hx)) hderiv (h13 hs) hv
  refine ⟨hfirst t (h13 ht), ?_⟩
  have hso : s ∈ ball z (4 * r) := by
    rw [mem_ball]
    have := mem_closedBall.mp hs
    linarith
  have hdiff : DifferentiableOn ℂ (dslope f s) (ball z (4 * r)) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hso)).mpr
      (fun x hx => (hf x (ball_subset_closedBall hx)).differentiableWithinAt)
  have hdiff' : ∀ v ∈ closedBall z (3 * r), DifferentiableAt ℂ (dslope f s) v := by
    intro v hv
    have hvo : v ∈ ball z (4 * r) := by
      rw [mem_ball]
      have := mem_closedBall.mp hv
      linarith
    exact hdiff.differentiableAt (isOpen_ball.mem_nhds hvo)
  have hsecond : ∀ v ∈ closedBall z (2 * r), ‖deriv (dslope f s) v‖ ≤ M / r ^ 2 := by
    intro v hv
    have hsub : closedBall v r ⊆ closedBall z (3 * r) := by
      simpa only [show 2 * r + r = 3 * r by ring] using closedBall_add_radius (r := r) hv
    have hb := Submission.Obl.normalized_fatou_coordinates_five.norm_deriv_le_of_closedBall hr
      (fun x hx => hdiff' x (hsub hx)) (fun x hx => hfirst x (hsub hx))
    convert hb using 1
    ring
  have h12 : closedBall z r ⊆ closedBall z (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  have h23 : closedBall z (2 * r) ⊆ closedBall z (3 * r) :=
    closedBall_subset_closedBall (by linarith)
  exact norm_dslope_le_of_deriv_bound (convex_closedBall z (2 * r))
    (fun x hx => hdiff' x (h23 hx)) hsecond (h12 ht) (h12 hw)

/-- A bounded analytic reciprocal unit has uniformly bounded interpolation data. -/
theorem reciprocal_interpolation_bounds {Q : ℂ → ℂ} {z : ℂ} {r M : ℝ} (hr : 0 < r)
    (hQ : ∀ v ∈ closedBall z (4 * r), DifferentiableAt ℂ (fun x => (Q x)⁻¹) v)
    (hM : ∀ v ∈ closedBall z (4 * r), ‖(Q v)⁻¹‖ ≤ M)
    {s t w : ℂ} (hs : s ∈ closedBall z r) (ht : t ∈ closedBall z r)
    (hw : w ∈ closedBall z r) (hst : s ≠ t) (hqw : Q w ≠ 0) :
    ‖((Q s)⁻¹ - (Q t)⁻¹) / (s - t)‖ ≤ M / r ∧
      ‖Q w * reciprocalInterpolant (Q s)⁻¹ (Q t)⁻¹ s t w - 1‖ ≤
        ‖Q w‖ * (M / r ^ 2) * ‖w - s‖ * ‖w - t‖ := by
  obtain ⟨hfirst, hsecond⟩ := divided_difference_bounds hr hQ hM hs ht hw
  refine ⟨?_, ?_⟩
  · rw [dslope_of_ne _ hst.symm, slope_comm, slope_def_field] at hfirst
    exact hfirst
  · have he := norm_interpolation_error_le hst hsecond
    have hid : Q w * reciprocalInterpolant (Q s)⁻¹ (Q t)⁻¹ s t w - 1 =
        -(Q w * ((Q w)⁻¹ - reciprocalInterpolant (Q s)⁻¹ (Q t)⁻¹ s t w)) := by
      rw [mul_sub, mul_inv_cancel₀ hqw]
      ring
    rw [hid, norm_neg, norm_mul]
    calc _ ≤ ‖Q w‖ * ((M / r ^ 2) * ‖w - s‖ * ‖w - t‖) :=
        mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = ‖Q w‖ * (M / r ^ 2) * ‖w - s‖ * ‖w - t‖ := by ring

end Submission.Obl.transit_gate_passage
