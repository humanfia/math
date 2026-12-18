-- Adapted from o046, x0120 c95f367, Clifford__stripDescent/Complex/Inverse.lean.
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Submission.Obl.Clifford__trialComplexBound.Radius
import Submission.Obl.Clifford__trialComplexBound.Continuation

/-! ## Analyticity of the prescribed amplitude on the image of the open band -/
open Real Filter Set Submission.Lib.CliffordTrialChart
open Submission.Lib.CliffordJetTransport (band gauge_band)
open Submission.Lib.CliffordEllipse.Ellipse
open scoped ContDiff Topology
open Submission.Obl.Clifford__trialGrowth
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialComplexBound
open Repair
open ExtensionBound (Agrees triangle)

theorem analytic_deg {n : ℕ} {u : Plane → ℝ} (hu : Deg n u) (p : Plane) : AnalyticAt ℝ u p := by
  induction hu with
  | const => exact analyticAt_const
  | fst => exact analyticAt_fst
  | snd => exact analyticAt_snd
  | add _ _ h k => exact h.fun_add k
  | mul _ _ h k => exact h.fun_mul k
  | mono _ _ h => exact h

namespace RadialChart

variable {p : Plane} {u a : Plane → ℝ} {n : ℕ}

theorem analytic_X (hp : p ∈ band) : AnalyticAt ℝ X p := by
  have hK := (k_analytic (q_pos hp)).fun_comp (analyticAt_fst (p := p))
  exact (analyticAt_fst.fun_div hK (K_pos hp).ne').prod
    (analyticAt_snd.fun_div hK (K_pos hp).ne')

theorem analytic_root (hp : p ∈ band) : AnalyticAt ℝ (fun x : Plane => √(K x.1)) p := by
  have hK := (k_analytic (q_pos hp)).fun_comp (analyticAt_fst (p := p))
  refine (((analyticAt_log (K_pos hp)).fun_comp (f := fun v : Plane => K v.1) hK).fun_div (analyticAt_const (v := (2:ℝ))) (by norm_num)).rexp'.congr ?_
  filter_upwards [hK.continuousAt (Ioi_mem_nhds (K_pos hp))] with x hx
  exact (exp_half _).trans (congrArg Real.sqrt (exp_log hx))

theorem analytic_inverse (hp : p ∈ band) :
    ∃ Y : Plane → Plane, AnalyticAt ℝ Y (X p) ∧ Y (X p) = p ∧
      ∀ᶠ v in 𝓝 (X p), X (Y v) = v := by
  have h := analytic hp
  have h' := radius_regular hp
  let r := h.hasStrictDerivAt.localInverse _ _ _ h'
  have hr : AnalyticAt ℝ r (radius p.1) := h.analyticAt_localInverse h'
  have he : r (radius p.1) = p.1 := HasStrictFDerivAt.localInverse_apply_image ..
  let Y (v : Plane) := (r v.1,v.2*K (r v.1))
  have hr' : AnalyticAt ℝ (fun v : Plane => r v.1) (X p) :=
    hr.fun_comp (f := fun v : Plane => v.1) (analyticAt_fst (p := X p))
  have hK : AnalyticAt ℝ K (r (radius p.1)) := he.symm ▸ k_analytic (q_pos hp)
  have hk := hK.fun_comp (f := fun v : Plane => r v.1) hr'
  refine ⟨Y,hr'.prod (analyticAt_snd.fun_mul hk),?_,?_⟩
  · change (r (radius p.1),p.2/K p.1*K (r (radius p.1))) = p
    rw [he,div_mul_cancel₀ _ (K_pos hp).ne']
  · have hpos : 0 < K (r (radius p.1)) := he.symm ▸ K_pos hp
    have hi := h.hasStrictDerivAt.eventually_right_inverse h'
    filter_upwards [continuousAt_fst (p := X p) hi,hk.continuousAt (Ioi_mem_nhds hpos)]
      with v hv hv'
    change (radius (r v.1),v.2*K (r v.1)/K (r v.1)) = v
    exact Prod.ext hv (mul_div_cancel_right₀ _ (show 0 < K (r v.1) from hv').ne')

theorem analytic_amplitude (hu : Deg n u) (ha : Model u a) (hp : p ∈ interior band) :
    AnalyticAt ℝ a (X p) := by
  obtain ⟨Y,hY,eY,hX⟩ := analytic_inverse (interior_subset hp)
  have hg : AnalyticAt ℝ (triangle u) p := (analytic_deg hu (p.1,p.2^2)).fun_comp (f := fun v : Plane => (v.1,v.2^2))
    (analyticAt_fst.prod (analyticAt_snd.pow 2))
  have hh : AnalyticAt ℝ (fun x : Plane => √(K x.1)*triangle u x) (Y (X p)) := by
    rw [eY]
    exact (analytic_root (interior_subset hp)).fun_mul hg
  refine (hh.fun_comp hY).congr ?_
  have hy : band ∈ 𝓝 (Y (X p)) := eY.symm ▸ mem_interior_iff_mem_nhds.mp hp
  filter_upwards [hX,hY.continuousAt hy] with v hv h
  exact (ha.value (Y v) h).symm.trans (congrArg a hv)

theorem denom_nonzero (ha : Model u a) (hp : p ∈ band)
    {G : Space → ℂ} (he : Agrees G (triangle u))
    (hb : ∀ z ∈ tube (7/20), ‖G z‖ ≤ 32) : 1 + (X p).1 * a (X p)^2 ≠ 0 := by
  have ht : emb p ∈ tube (7/20) := by
    change gauge (emb p) ≤ cosh (7/20)
    linarith only [gauge_band hp,cosh_lower (show (0:ℝ) ≤ 7/20 by norm_num)]
  have h := hb _ ht
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  have hh : (triangle u p)^2 ≤ 32^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [ha.value _ hp,mul_pow,sq_sqrt (K_pos hp).le]
  change 1 + p.1 / K p.1 * (K p.1 * (triangle u p)^2) ≠ 0
  rw [← mul_assoc,div_mul_cancel₀ _ (K_pos hp).ne']
  have hm := mul_le_mul_of_nonneg_right (range_band hp).1 (sq_nonneg (triangle u p))
  exact ne_of_gt (by linarith only [hm,hh])

end RadialChart
end Submission.Obl.Clifford__trialComplexBound
