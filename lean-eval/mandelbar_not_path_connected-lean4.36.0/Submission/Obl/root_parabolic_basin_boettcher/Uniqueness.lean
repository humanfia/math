import Submission.Port.RealIrreducible
import Submission.Obl.root_parabolic_basin_boettcher.Exhaustion

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.root_parabolic_basin_boettcher

lemma disc_automorphism_rotation {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hfm : MapsTo f (ball 0 1) (ball 0 1))
    (hgm : MapsTo g (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hgf : ∀ w ∈ ball (0 : ℂ) 1, g (f w) = w) :
    ∃ δ : ℂ, ‖δ‖ = 1 ∧ EqOn f (fun w => δ * w) (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hfd := hf.differentiableAt (isOpen_ball.mem_nhds h0)
  have hgd := hg.differentiableAt (isOpen_ball.mem_nhds h0)
  have hfn : ‖deriv f 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hf
      (by rw [hf0]; exact fun w hw => ball_subset_closedBall (hfm hw)) zero_lt_one
  have hgn : ‖deriv g 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hg
      (by rw [hg0]; exact fun w hw => ball_subset_closedBall (hgm hw)) zero_lt_one
  have hc : HasDerivAt (g ∘ f) (deriv g 0 * deriv f 0) 0 := by
    have hgd' : HasDerivAt g (deriv g 0) (f 0) := by simpa only [hf0] using hgd.hasDerivAt
    exact hgd'.comp 0 hfd.hasDerivAt
  have he : g ∘ f =ᶠ[𝓝 0] id := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw
    exact hgf w hw
  have hprod : deriv g 0 * deriv f 0 = 1 :=
    (hc.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id 0)
  have hnprod : ‖deriv g 0‖ * ‖deriv f 0‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm hprod
  have hn : ‖deriv f 0‖ = 1 := by
    nlinarith [norm_nonneg (deriv f 0), norm_nonneg (deriv g 0)]
  refine ⟨deriv f 0, hn, ?_⟩
  have ha := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf
    (show MapsTo f (ball 0 1) (closedBall (f 0) 1) by
      rw [hf0]; exact fun w hw => ball_subset_closedBall (hfm hw)) h0
    (by simpa only [dslope_same, div_one] using hn)
  intro w hw
  simpa only [hf0, sub_zero, dslope_same, smul_eq_mul, zero_add, mul_comm] using ha hw

/-- Two marked disc charts differ by a rotation. -/
lemma disc_chart_comparison {U : Set ℂ} {a b : OpenPartialHomeomorph ℂ ℂ}
    (haS : a.source = U) (hbS : b.source = U)
    (haT : a.target = ball 0 1) (hbT : b.target = ball 0 1)
    (ha : AnalyticOnNhd ℂ (fun w => a w) a.source)
    (hai : AnalyticOnNhd ℂ (fun w => a.symm w) a.target)
    (hb : AnalyticOnNhd ℂ (fun w => b w) b.source)
    (hbi : AnalyticOnNhd ℂ (fun w => b.symm w) b.target)
    (h0 : (0 : ℂ) ∈ U) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    ∃ δ : ℂ, ‖δ‖ = 1 ∧ EqOn (fun w => a w) (fun w => δ * b w) U := by
  have hai0 : a.symm 0 = 0 := by
    calc a.symm 0 = a.symm (a 0) := by rw [ha0]
         _ = 0 := a.left_inv (haS.symm ▸ h0)
  have hbi0 : b.symm 0 = 0 := by
    calc b.symm 0 = b.symm (b 0) := by rw [hb0]
         _ = 0 := b.left_inv (hbS.symm ▸ h0)
  let f : ℂ → ℂ := fun w => a (b.symm w)
  let g : ℂ → ℂ := fun w => b (a.symm w)
  have hf : DifferentiableOn ℂ f (ball 0 1) := by
    apply ha.differentiableOn.comp (hbT ▸ hbi.differentiableOn)
    intro w hw
    rw [haS, ← hbS]
    exact b.map_target (hbT.symm ▸ hw)
  have hg : DifferentiableOn ℂ g (ball 0 1) := by
    apply hb.differentiableOn.comp (haT ▸ hai.differentiableOn)
    intro w hw
    rw [hbS, ← haS]
    exact a.map_target (haT.symm ▸ hw)
  have hfm : MapsTo f (ball 0 1) (ball 0 1) := by
    intro w hw
    apply haT ▸ a.map_source
    rw [haS, ← hbS]
    exact b.map_target (hbT.symm ▸ hw)
  have hgm : MapsTo g (ball 0 1) (ball 0 1) := by
    intro w hw
    apply hbT ▸ b.map_source
    rw [hbS, ← haS]
    exact a.map_target (haT.symm ▸ hw)
  obtain ⟨δ, hδ, he⟩ := disc_automorphism_rotation hf hg hfm hgm
    (by simp only [f, hbi0, ha0]) (by simp only [g, hai0, hb0]) (by
      intro w hw
      have hbs : b.symm w ∈ b.source := b.map_target (hbT.symm ▸ hw)
      have has : b.symm w ∈ a.source := by rwa [haS, ← hbS]
      dsimp only [g, f]
      rw [a.left_inv has, b.right_inv (hbT.symm ▸ hw)])
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have hws : w ∈ b.source := hbS.symm ▸ hw
  have h := he (hbT ▸ b.map_source hws)
  simpa only [f, b.left_inv hws] using h

end Submission.Obl.root_parabolic_basin_boettcher
