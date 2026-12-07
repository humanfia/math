-- Adapted from this LOT tree, o070/x0171 at deb4397, RadialFlow.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, RadialFlow.lean.
-- Adapted from this LOT tree, o060/x0156 at f0b88a6, RadialFlow.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! # Radially cut off continuation on a finite Coulomb window -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow

open Set Filter Metric
open scoped Topology NNReal ContDiff

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private def radialBump (R : ℝ) (hR : 0 ≤ R) : ContDiffBump (0 : ℝ) where
  rIn := (R+1)^2
  rOut := (R+2)^2
  rIn_pos := by positivity
  rIn_lt_rOut := by nlinarith

def cutoff (R : ℝ) (hR : 0 ≤ R) (x : V) : ℝ := radialBump R hR (‖x‖^2)

theorem smooth_cutoff {R : ℝ} (hR : 0 ≤ R) : ContDiff ℝ ∞ (cutoff (V := V) R hR) :=
  (radialBump R hR).contDiff.comp (contDiff_norm_sq ℝ)

theorem cutoff_one {R : ℝ} (hR : 0 ≤ R) {x : V} (hx : ‖x‖ ≤ R) : cutoff R hR x = 1 := by
  apply (radialBump R hR).one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖x‖ ≤ R+1) 2

theorem cutoff_zero {R : ℝ} (hR : 0 ≤ R) {x : V} (hx : R+2 ≤ ‖x‖) : cutoff R hR x = 0 := by
  apply (radialBump R hR).zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by positivity) hx 2

def truncated (f : P × V → V) (R : ℝ) (hR : 0 ≤ R) (p : P × V) : V := cutoff R hR p.2 • f p

theorem smooth_truncated {f : P × V → V} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 ≤ R) :
    ContDiff ℝ ∞ (truncated f R hR) := ((smooth_cutoff hR).comp contDiff_snd).smul hf

/-- One Lipschitz constant and one speed bound work for all initial data and every
coupling in the prescribed compact parameter set. -/
theorem truncated_bounds {f : P × V → V} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 ≤ R)
    {S : Set P} (hs : IsCompact S) :
    ∃ K B : ℝ≥0, ∀ p ∈ S, LipschitzWith K (fun x => truncated f R hR (p,x)) ∧
      ∀ x, ‖truncated f R hR (p,x)‖ ≤ B := by
  let H := truncated f R hR
  let D (q : P × V) := fderiv ℝ (fun x => H (q.1,x)) q.2
  have ch : ContDiff ℝ ∞ H := smooth_truncated hf hR
  have partial_eq (q : P × V) : D q = (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ P V) := by
    have ins : HasFDerivAt (fun x => (q.1,x)) (ContinuousLinearMap.inr ℝ P V) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    exact (((ch.differentiable (by simp)) q).hasFDerivAt.comp q.2 ins).fderiv
  have cd : Continuous D := by
    simp_rw [show D = fun q => (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ P V) from funext partial_eq]
    exact (ch.fderiv_right (m := 0) (by simp)).continuous.clm_comp continuous_const
  let C := closedBall (0:V) (R+2)
  have hc := hs.prod (isCompact_closedBall (0:V) (R+2))
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn cd.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn ch.continuous.continuousOn
  have zero (p : P) {x : V} (hx : R+2 ≤ ‖x‖) : H (p,x) = 0 := by
    change cutoff R hR x • _ = _
    rw [cutoff_zero hR hx,zero_smul]
  refine ⟨K.toNNReal,B.toNNReal,fun p hp => ⟨?_,?_⟩⟩
  · apply lipschitzWith_of_nnNorm_fderiv_le
      ((ch.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    intro x
    change ‖D (p,x)‖ ≤ (K.toNNReal:ℝ)
    by_cases h : ‖x‖ ≤ R+2
    · exact (hK (p,x) ⟨hp,by simpa only [mem_closedBall,dist_zero_right] using h⟩).trans (Real.le_coe_toNNReal _)
    · have he : (fun y => H (p,y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(continuous_norm.tendsto x).eventually_const_lt (lt_of_not_ge h)] with y hy
        exact zero p hy.le
      change ‖fderiv ℝ (fun y => H (p,y)) x‖ ≤ _
      rw [he.fderiv_eq]
      change ‖fderiv ℝ (Function.const V (0:V)) x‖ ≤ _
      simp
  · intro x
    by_cases h : ‖x‖ ≤ R+2
    · exact (hB (p,x) ⟨hp,by simpa only [mem_closedBall,dist_zero_right] using h⟩).trans (Real.le_coe_toNNReal _)
    · change ‖H (p,x)‖ ≤ _
      rw [zero p (le_of_not_ge h),norm_zero]
      exact NNReal.coe_nonneg _

/-- A smooth family of finite vector fields therefore gives a complete evolution
whose derivative is the original vector field throughout the requested ball. -/
theorem cutoff_evolution {f : P × V → V} (hf : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 ≤ R)
    {S : Set P} (hs : IsCompact S) (ρ : ℝ → P) (cρ : Continuous ρ) (range : ∀ t, ρ t ∈ S) :
    ∃ u : Evolution (fun t x => truncated f R hR (ρ t,x)),
      ∀ s x t, ‖u.path s x t‖ ≤ R → HasDerivAt (u.path s x) (f (ρ t,u.path s x t)) t := by
  obtain ⟨K,B,hb⟩ := truncated_bounds hf hR hs
  obtain ⟨u⟩ := exists_evolution (fun t x => truncated f R hR (ρ t,x)) K B
    (fun t => (hb _ (range t)).1) (fun x => (smooth_truncated hf hR).continuous.comp
      (cρ.prodMk continuous_const)) (fun t => (hb _ (range t)).2)
  refine ⟨u,fun s x t ht => (u.derivative s x t).congr_deriv ?_⟩
  change cutoff R hR (u.path s x t) • _ = _
  rw [cutoff_one hR ht,one_smul]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.RegularizedFlow
