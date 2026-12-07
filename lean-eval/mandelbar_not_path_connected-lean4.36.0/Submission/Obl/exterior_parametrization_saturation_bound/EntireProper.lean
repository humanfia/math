import Submission.Port.RealIrreducible
import Submission.Obl.exterior_parametrization_saturation_bound.ExteriorEscape

open Set Filter Topology Function

namespace Submission.Obl.exterior_parametrization_saturation_bound

/-- A nonconstant entire function that omits one fixed disk near infinity
is proper. Apply the removable singularity theorem to the reciprocal after
inverting the source coordinate. -/
theorem entire_proper_of_eventually_avoids_disk {p : ℂ → ℂ} {a : ℂ} {ε : ℝ}
    (hp : Differentiable ℂ p) (hne : ∃ w, p w ≠ p 0) (hε : 0 < ε)
    (havoid : ∀ᶠ w in cocompact ℂ, ε ≤ ‖p w - a‖) :
    Tendsto p (cocompact ℂ) (cocompact ℂ) := by
  let f : ℂ → ℂ := fun w => (p w⁻¹ - a)⁻¹
  have hi₀ : Tendsto (fun w : ℂ => w⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  have hiInf : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have he : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ε ≤ ‖p w⁻¹ - a‖ := hi₀.eventually havoid
  have hd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ f w := by
    filter_upwards [he, self_mem_nhdsWithin] with w hw hwn
    exact (((hp _).comp w (differentiableAt_inv hwn)).sub_const a).inv
      (norm_pos_iff.mp (hε.trans_le hw))
  have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) (fun w => ‖f w - f 0‖) := by
    refine ⟨ε⁻¹ + ‖f 0‖, ?_⟩
    change ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖f w - f 0‖ ≤ ε⁻¹ + ‖f 0‖
    filter_upwards [he] with w hw
    apply (norm_sub_le _ _).trans
    refine add_le_add ?_ le_rfl
    dsimp only [f]
    rw [norm_inv]
    exact inv_anti₀ hε hw
  have hl := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb
  let L := limUnder (𝓝[≠] (0 : ℂ)) f
  have hinv : Tendsto (fun w : ℂ => (p w - a)⁻¹) (cocompact ℂ) (𝓝 L) := by
    simpa only [f, L, Function.comp_def, inv_inv] using hl.comp hiInf
  have hL : L = 0 := by
    by_contra hLn
    have hlim : Tendsto p (cocompact ℂ) (𝓝 (L⁻¹ + a)) := by
      simpa only [inv_inv, sub_add_cancel] using (hinv.inv₀ hLn).add_const a
    have hconst := hp.eq_const_of_tendsto_cocompact hlim
    obtain ⟨w, hw⟩ := hne
    exact hw (by rw [hconst]; rfl)
  rw [hL] at hinv
  have hinvn : Tendsto (fun w : ℂ => (p w - a)⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hinv, ?_⟩
    filter_upwards [havoid] with w hw
    exact inv_ne_zero (norm_pos_iff.mp (hε.trans_le hw))
  have hsub : Tendsto (fun w : ℂ => p w - a) (cocompact ℂ) (Bornology.cobounded ℂ) := by
    simpa only [Function.comp_def, inv_inv] using tendsto_inv₀_nhdsNE_zero.comp hinvn
  suffices ht : Tendsto p (cocompact ℂ) (Bornology.cobounded ℂ) by
    simpa only [Metric.cobounded_eq_cocompact] using ht
  apply tendsto_norm_atTop_iff_cobounded.mp
  have hn := tendsto_norm_cobounded_atTop.comp hsub
  apply tendsto_atTop_mono (fun w => ?_) (tendsto_atTop_add_const_right _ (-‖a‖) hn)
  change ‖p w - a‖ + -‖a‖ ≤ ‖p w‖
  have hh := norm_sub_le (p w) a
  linarith

/-- Consequently the inverse image of the filled Julia set under an
entire parametrization is bounded whenever it has an invariant exterior
chart of degree at least two. The original basin supplies the omitted disk. -/
theorem entire_proper_of_exterior_chart {p b g : ℂ → ℂ} {c a : ℂ} {ε : ℝ}
    {d : ℕ} {D R : ℝ} (hd : 2 ≤ d) (hD : D ≠ 0) (hR : 1 ≤ R)
    (hp : Differentiable ℂ p) (hne : ∃ w, p w ≠ p 0)
    (hg : DifferentiableOn ℂ g {w : ℂ | R < ‖w‖})
    (hb : Tendsto (fun w => ‖b w‖) (cocompact ℂ) atTop)
    (heq : ∀ᶠ w in cocompact ℂ, g (b w) = p w)
    (hq : ∀ w : ℂ, R < ‖w‖ →
      escapeRate c (g (w ^ d)) = D * escapeRate c (g w))
    (hε : 0 < ε) (hball : ∀ v : ℂ, ‖v - a‖ < ε → escapeRate c v = 0) :
    Tendsto p (cocompact ℂ) (cocompact ℂ) := by
  apply entire_proper_of_eventually_avoids_disk hp hne hε
  have hpos := escapeRate_pos_in_exterior_chart hd hD hR hp hne hg hb heq hq
  filter_upwards [hb.eventually (eventually_gt_atTop R), heq] with w hw he
  by_contra ha
  have hz := hball (p w) (not_le.mp ha)
  have hh := hpos (b w) hw
  rw [he, hz] at hh
  exact lt_irrefl _ hh

end Submission.Obl.exterior_parametrization_saturation_bound
