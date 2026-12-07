import Submission.Port.RealIrreducible
import Submission.Obl.root_parabolic_basin_boettcher.Normalization

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_parabolic_basin_boettcher

open characteristic_basin_antiquadratic_cover

lemma isOpen_escapes (c : ℂ) : IsOpen {w | Escapes c w} := by
  have he : {w | Escapes c w} = ⋃ n : ℕ, {w | ‖c‖ + 3 < ‖(Tantibar c)^[n] w‖} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, escapes_iff_exists_large]
  rw [he]
  apply isOpen_iUnion
  intro n
  exact isOpen_lt continuous_const
    (((Complex.continuous_conj.pow 2).add continuous_const).iterate n).norm

lemma inverse_chart_ratio_limit {B : ℂ → ℂ} (hB0 : B 0 = 0) (hB : HasDerivAt B 1 0) :
    Tendsto (fun w : ℂ => (B w⁻¹)⁻¹ / w) (cocompact ℂ) (𝓝 1) := by
  have hq : Tendsto (fun u : ℂ => B u / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_add, hB0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using hB.tendsto_slope_zero
  have hi : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have h := (hq.inv₀ (by norm_num : (1 : ℂ) ≠ 0)).comp hi
  simpa only [Function.comp_def, Pi.inv_apply, inv_div, div_eq_mul_inv, mul_inv_rev, inv_inv, inv_one, mul_comm] using h

/-- A bounded critical orbit gives the normalized exterior coordinate. -/
theorem exterior_boettcher {c : ℂ} (hc : c ∈ Mandelbar) (hcn : c ≠ 0) :
    ∃ b : OpenPartialHomeomorph ℂ ℂ,
      b.source = {w | Escapes c w} ∧ b.target = {w : ℂ | 1 < ‖w‖} ∧
      AnalyticOnNhd ℂ (fun w => b w) b.source ∧
      AnalyticOnNhd ℂ (fun w => b.symm w) b.target ∧
      (∀ w ∈ b.source, b (Tantibar c w) = (conj (b w)) ^ 2) ∧
      Tendsto (fun w : ℂ => b w / w) (cocompact ℂ) (𝓝 1) := by
  obtain ⟨B, hBS, hBT, hB, hBi, hB0, hBd, hBeq⟩ := reciprocal_normalized_conjugacy hc hcn
  have h0 := zero_mem_reciprocalBasin c
  have hbn : ∀ u ∈ reciprocalBasin c, u ≠ 0 → B u ≠ 0 := by
    intro u hu hun he
    apply hun
    apply B.injOn (hBS.symm ▸ hu) (hBS.symm ▸ h0)
    exact he.trans hB0.symm
  have hiD : ∀ w, Escapes c w → w⁻¹ ∈ reciprocalBasin c := fun w hw =>
    (inv_mem_reciprocalBasin_iff (escapes_ne_zero hc hw)).mpr hw
  let f : ℂ → ℂ := fun w => (B w⁻¹)⁻¹
  have hfd : DifferentiableOn ℂ f {w | Escapes c w} := by
    intro w hw
    have hwne := escapes_ne_zero hc hw
    have hn := hbn _ (hiD w hw) (inv_ne_zero hwne)
    exact (((hB _ (hBS.symm ▸ hiD w hw)).differentiableAt.comp w
      (differentiableAt_inv hwne)).inv hn).differentiableWithinAt
  have hfi : InjOn f {w | Escapes c w} := by
    intro u hu v hv he
    apply inv_injective
    apply B.injOn (hBS.symm ▸ hiD u hu) (hBS.symm ▸ hiD v hv)
    exact inv_injective he
  have hfm : MapsTo f {w | Escapes c w} {w : ℂ | 1 < ‖w‖} := by
    intro w hw
    have hn := hbn _ (hiD w hw) (inv_ne_zero (escapes_ne_zero hc hw))
    have hmem : B w⁻¹ ∈ ball (0 : ℂ) 1 := hBT ▸ B.map_source (hBS.symm ▸ hiD w hw)
    have hlt := mem_ball_zero_iff.mp hmem
    have h := (inv_lt_inv₀ zero_lt_one (norm_pos_iff.mpr hn)).mpr hlt
    simpa only [f, mem_ofPred_eq, norm_inv, inv_one] using h
  have hfs : SurjOn f {w | Escapes c w} {w : ℂ | 1 < ‖w‖} := by
    intro y hy
    have hypos : 0 < ‖y‖ := zero_lt_one.trans hy
    have hyn : y ≠ 0 := norm_pos_iff.mp hypos
    have hyi : y⁻¹ ∈ B.target := by
      rw [hBT, mem_ball_zero_iff, norm_inv]
      simpa only [inv_one] using (inv_lt_inv₀ hypos zero_lt_one).mpr hy
    let u := B.symm y⁻¹
    have hu : u ∈ reciprocalBasin c := hBS ▸ B.map_target hyi
    have hBu : B u = y⁻¹ := B.right_inv hyi
    have hun : u ≠ 0 := by
      intro he
      rw [he, hB0] at hBu
      exact inv_ne_zero hyn hBu.symm
    have hw : Escapes c u⁻¹ := (hu.resolve_left hun).2
    refine ⟨u⁻¹, hw, ?_⟩
    simp only [f, inv_inv, hBu]
  obtain ⟨b, hbS, hbT, hbf, hb, hbi⟩ := analytic_chart_of_injOn (isOpen_escapes c) hfd hfi
  refine ⟨b, hbS, hbT.trans (hfs.image_eq_of_mapsTo hfm), hb, hbi, ?_, ?_⟩
  · intro w hw
    have hwe : Escapes c w := (show w ∈ {w | Escapes c w} from hbS ▸ hw)
    have he : reciprocalMap c w⁻¹ = (Tantibar c w)⁻¹ := by
      simpa only [inv_inv] using reciprocalMap_eq_inv (c := c) (inv_ne_zero (escapes_ne_zero hc hwe))
    have hh := hBeq w⁻¹ (hiD w hwe)
    rw [he] at hh
    simp only [hbf, f, hh, map_inv₀, inv_pow]
  · have hder : HasDerivAt (fun u => B u) 1 0 := by
      rw [← hBd]
      exact (hB 0 (hBS.symm ▸ h0)).differentiableAt.hasDerivAt
    have hlim := inverse_chart_ratio_limit hB0 hder
    simpa only [hbf, f] using hlim

end Submission.Obl.root_parabolic_basin_boettcher
