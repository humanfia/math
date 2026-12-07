import Submission.Port.RealIrreducible
import Submission.Obl.root_parabolic_basin_boettcher.RootLift

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_parabolic_basin_boettcher

open characteristic_basin_antiquadratic_cover

lemma deriv_eq_of_rotation {U : Set ℂ} {a b : ℂ → ℂ} {δ : ℂ}
    (hU : U ∈ 𝓝 (0 : ℂ)) (he : EqOn a (fun u => δ * b u) U) :
    deriv a 0 = δ * deriv b 0 := by
  have h : a =ᶠ[𝓝 0] (fun u => δ * b u) := by
    filter_upwards [hU] with u hu
    exact he hu
  rw [h.deriv_eq, deriv_const_mul_field]

lemma reciprocal_chart_norm_deriv {c : ℂ} (hc : c ∈ Mandelbar)
    (hDo : IsOpen (reciprocalBasin c)) (hDsc : IsSimplyConnected (reciprocalBasin c))
    (b : OpenPartialHomeomorph ℂ ℂ)
    (hbS : b.source = reciprocalBasin c) (hbT : b.target = ball 0 1)
    (hb : AnalyticOnNhd ℂ (fun u => b u) b.source)
    (hbi : AnalyticOnNhd ℂ (fun u => b.symm u) b.target) (hb0 : b 0 = 0) :
    ‖deriv (fun u => b u) 0‖ = 1 := by
  obtain ⟨a, haS, haT, ha, hai, ha0, hder, _⟩ :=
    reciprocal_chart_lift hc hDo hDsc b hbS hbT hb hb0
  have h0 := zero_mem_reciprocalBasin c
  obtain ⟨δ, hδ, he⟩ := disc_chart_comparison haS hbS haT hbT ha hai hb hbi h0 ha0 hb0
  have hd := deriv_eq_of_rotation (hDo.mem_nhds h0) he
  have hn : ‖deriv (fun u => a u) 0‖ = ‖deriv (fun u => b u) 0‖ := by
    rw [hd, norm_mul, hδ, one_mul]
  have hn2 : ‖deriv (fun u => a u) 0‖ ^ 2 = ‖deriv (fun u => b u) 0‖ := by
    simpa only [norm_pow, Complex.norm_conj] using congrArg norm hder
  have hbn : deriv (fun u => b u) 0 ≠ 0 :=
    deriv_ne_zero_of_inj hDo (hbS ▸ hb.differentiableOn) (hbS ▸ b.injOn) h0
  rw [hn] at hn2
  have hp := norm_pos_iff.mpr hbn
  nlinarith

lemma reciprocal_normalized_chart {c : ℂ} (hc : c ∈ Mandelbar) (hcn : c ≠ 0) :
    ∃ b : OpenPartialHomeomorph ℂ ℂ,
      b.source = reciprocalBasin c ∧ b.target = ball 0 1 ∧
      AnalyticOnNhd ℂ (fun u => b u) b.source ∧
      AnalyticOnNhd ℂ (fun u => b.symm u) b.target ∧ b 0 = 0 ∧
      deriv (fun u => b u) 0 = 1 := by
  obtain ⟨ho, hsc⟩ := reciprocalBasin_open_simplyConnected hc hcn
  have h0 := zero_mem_reciprocalBasin c
  obtain ⟨e, heS, heT, he, hei, he0⟩ := normalized_analytic_disc_chart ho hsc
    (reciprocalBasin_ne_univ hc hcn) h0
  let d := deriv (fun u => e u) 0
  have hd : ‖d‖ = 1 := reciprocal_chart_norm_deriv hc ho hsc e heS heT he hei he0
  have hdn : d ≠ 0 := by intro h; simp [h] at hd
  let f : ℂ → ℂ := fun u => e u / d
  have hfd : DifferentiableOn ℂ f (reciprocalBasin c) :=
    (heS ▸ he.differentiableOn).div_const d
  have hfi : InjOn f (reciprocalBasin c) := by
    intro u hu v hv huv
    exact e.injOn (heS.symm ▸ hu) (heS.symm ▸ hv) ((div_left_inj' hdn).mp huv)
  have hfm : MapsTo f (reciprocalBasin c) (ball 0 1) := by
    intro u hu
    have h := heT ▸ e.map_source (heS.symm ▸ hu)
    simpa only [mem_ball_zero_iff, f, norm_div, hd, div_one] using h
  have hfs : SurjOn f (reciprocalBasin c) (ball 0 1) := by
    intro y hy
    have hdy : d * y ∈ e.target := by
      rw [heT, mem_ball_zero_iff, norm_mul, hd, one_mul]
      exact mem_ball_zero_iff.mp hy
    refine ⟨e.symm (d * y), heS ▸ e.map_target hdy, ?_⟩
    dsimp only [f]
    rw [e.right_inv hdy, mul_div_cancel_left₀ _ hdn]
  obtain ⟨b, hbS, hbT, hbf, hb, hbi⟩ := analytic_chart_of_injOn ho hfd hfi
  refine ⟨b, hbS, hbT.trans (hfs.image_eq_of_mapsTo hfm), hb, hbi, ?_, ?_⟩
  · rw [hbf]
    simp only [f, he0, zero_div]
  · rw [show (fun u => b u) = f from funext hbf]
    dsimp only [f]
    rw [deriv_div_const]
    exact div_self hdn

lemma reciprocal_normalized_conjugacy {c : ℂ} (hc : c ∈ Mandelbar) (hcn : c ≠ 0) :
    ∃ b : OpenPartialHomeomorph ℂ ℂ,
      b.source = reciprocalBasin c ∧ b.target = ball 0 1 ∧
      AnalyticOnNhd ℂ (fun u => b u) b.source ∧
      AnalyticOnNhd ℂ (fun u => b.symm u) b.target ∧ b 0 = 0 ∧
      deriv (fun u => b u) 0 = 1 ∧
      ∀ u ∈ reciprocalBasin c, b (reciprocalMap c u) = (conj (b u)) ^ 2 := by
  obtain ⟨ho, hsc⟩ := reciprocalBasin_open_simplyConnected hc hcn
  have h0 := zero_mem_reciprocalBasin c
  obtain ⟨b, hbS, hbT, hb, hbi, hb0, hbd⟩ := reciprocal_normalized_chart hc hcn
  obtain ⟨a, haS, haT, ha, hai, ha0, hder, hA2⟩ :=
    reciprocal_chart_lift hc ho hsc b hbS hbT hb hb0
  obtain ⟨δ, _, he⟩ := disc_chart_comparison haS hbS haT hbT ha hai hb hbi h0 ha0 hb0
  have hd := deriv_eq_of_rotation (ho.mem_nhds h0) he
  rw [hbd, mul_one] at hd
  have hδ2 : δ ^ 2 = 1 := by simpa only [hd, hbd, map_one] using hder
  refine ⟨b, hbS, hbT, hb, hbi, hb0, hbd, fun u hu => ?_⟩
  have h := hA2 u hu
  have hau : a u = δ * b u := he hu
  rw [hau, mul_pow, hδ2, one_mul] at h
  have hh := congrArg (starRingEnd ℂ) h
  simpa only [map_pow, Complex.conj_conj] using hh.symm

end Submission.Obl.root_parabolic_basin_boettcher
