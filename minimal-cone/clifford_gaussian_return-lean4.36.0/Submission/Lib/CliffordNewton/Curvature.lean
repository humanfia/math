import Submission.Lib.CliffordNewton.Symbol

/-! # Quadratic error bounds on bounded jets, uniform up to the degenerate faces -/
open Set
open scoped ContDiff
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordProfile (scale scale_pos)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNewton

theorem quadratic_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K : Set E} {x y : E} {C : ℝ} (hc : 0 ≤ C)
    (cv : Convex ℝ K) (sm : ∀ z ∈ K, ContDiffAt ℝ ∞ f z)
    (bd : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) (hx : x ∈ K) (hy : y ∈ K) :
    |f y - f x - fderiv ℝ f x (y-x)| ≤ C*‖y-x‖^2 := by
  have h (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖y-x‖ := by
    have h₁ := cv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f)
      (fun p hp => ((sm p hp).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      bd hx (cv.segment_subset hx hy hz)
    have h₂ := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ hz)
    rw [dist_comm x,dist_eq_norm,dist_eq_norm] at h₂
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hc)
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  exact (convex_segment _ _).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (sm z (cv.segment_subset hx hy hz)).differentiableAt (by simp)) h
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)

def jac (p : Triple) (w : Vec) : Vec →L[ℝ] ℝ :=
  (fderiv ℝ (Function.uncurry symbol) (p,w)).comp (ContinuousLinearMap.inr ℝ Triple Vec)

def box : Set Triple := Icc (0,0,-1) (1,1,1)

def region (M : ℝ) : Set Args := box ×ˢ Metric.closedBall 0 M

def curvature (M C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x ∈ region M, ‖fderiv ℝ (fderiv ℝ (Function.uncurry symbol)) x‖ ≤ C

theorem exists_curvature (M : ℝ) : ∃ C, curvature M C := by
  have comp : IsCompact (region M) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have sm : ContinuousOn (fderiv ℝ (fderiv ℝ (Function.uncurry symbol))) (region M) :=
    fun x hx => (((symbol_smooth x hx.1.1.2.1).fderiv_right (m := ∞)
      (by simp)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C,h⟩ := comp.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ (Function.uncurry symbol))) sm
  exact ⟨max 0 C,le_max_left _ _,fun x hx => (h x hx).trans (le_max_right _ _)⟩

theorem curvature.bound {M C : ℝ} (h : curvature M C) {p : Triple} {w v : Vec}
    (hp : p ∈ box) (hw : ‖w‖ ≤ M) (hv : ‖w + v‖ ≤ M) :
    |symbol p (w+v) - symbol p w - jac p w v| ≤ C * ‖v‖^2 := by
  have cv : Convex ℝ (region M) := (convex_Icc _ _).prod (convex_closedBall _ _)
  have bd := quadratic_estimate (x := (p,w)) (y := (p,w+v)) h.1 cv
    (fun z hz => symbol_smooth z hz.1.1.2.1) h.2
    ⟨hp,by simpa only [Metric.mem_closedBall,dist_zero_right] using hw⟩
    ⟨hp,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv⟩
  rw [show (p,w+v) - (p,w) = ((0 : Triple),v) by simp,
    show ‖((0 : Triple),v)‖ = ‖v‖ by simp [Prod.norm_def]] at bd
  exact bd

variable {N : ℕ}

def point (i : Sample N) : Triple := (scale i.k,i.z)

theorem in_box (hN : 2 ≤ N) (i : Sample N) : point i ∈ box := by
  have hk := hN.trans i.large
  have hz := abs_le.mp (i.width.trans i.top)
  have hu : scale i.k ≤ 1 := by
    have h : (2 : ℝ) ≤ i.k := by exact_mod_cast hk
    delta scale
    apply inv_le_one_of_one_le₀
    linarith
  exact ⟨⟨(scale_pos hk).le,i.pos.le,hz.1⟩,hu,i.top,hz.2⟩

end Submission.Lib.CliffordNewton
