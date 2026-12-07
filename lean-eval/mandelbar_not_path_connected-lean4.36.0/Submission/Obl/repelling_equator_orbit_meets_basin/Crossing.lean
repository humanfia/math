import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.Curve
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open normalized_fatou_coordinates_five

lemma rho_real_mul (t : ℝ) (ht : 0 ≤ t) (w : ℂ) : rho ((t : ℂ) * w) = t * rho w := by
  simp only [rho, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
    _root_.abs_mul, abs_of_nonneg ht]
  ring

/-- On a regular real arc, the reciprocal coordinate has the expected first-order pole. -/
lemma reciprocal_curve_limit {E : ℂ → ℂ} {a z s d : ℂ}
    (_ha : a ≠ 0) (hE : HasDerivAt E d 0) (h0 : E 0 = z) (hd : d ≠ 0) :
    Tendsto (fun t : ℝ => (t : ℂ) * (kap a z (E t) - s)) (𝓝[>] (0 : ℝ))
      (𝓝 (-1 / (a * d))) := by
  have hreal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · exact continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using (ne_of_gt ht : t ≠ 0)
  have hslope := hE.tendsto_slope_zero.comp hreal
  simp only [zero_add, h0, smul_eq_mul] at hslope
  have hi := hslope.inv₀ hd
  have hzero : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (hi.const_mul (-1 / a)).sub (hzero.mul_const s)
  convert hlim using 1
  · funext t
    simp only [Function.comp_apply, kap, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  · simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

lemma positive_rho_direction {v : ℂ} (hv : v ≠ 0) : 0 < rho v ∨ 0 < rho (-v) := by
  by_cases hre : 0 ≤ v.re
  · exact Or.inl ((norm_pos_iff.mpr hv).trans_le (norm_le_rho hre))
  · exact Or.inr (by
      apply lt_of_lt_of_le _ (re_le_rho (-v))
      simpa only [neg_re] using neg_pos.mpr (lt_of_not_ge hre))

/-- A nonzero tangent enters one of the two opposite reciprocal petal directions. -/
lemma regular_real_curve_hits_petal {E : ℂ → ℂ} {a z s d : ℂ} {t : ℝ} (R : ℝ)
    (ha : a ≠ 0) (hE : HasDerivAt E d (t : ℂ)) (ht : E t = z) (hd : d ≠ 0)
    (hR : rho (-s) ≤ R) :
    ∃ x : ℝ, E x ≠ z ∧ kap a z (E x) - s ∈ petal R := by
  have hv : (-1 / (a * d) : ℂ) ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero ha hd)
  have hdir : ∃ ε : ℝ, ε ≠ 0 ∧ 0 < rho (-1 / (a * (d * (ε : ℂ)))) := by
    rcases positive_rho_direction hv with h | h
    · exact ⟨1, one_ne_zero, by simpa using h⟩
    · refine ⟨-1, by norm_num, ?_⟩
      simpa only [ofReal_neg, ofReal_one, mul_neg, mul_one, neg_div, div_neg, neg_neg] using h
  obtain ⟨ε, hε, hεdir⟩ := hdir
  let L : ℂ → ℂ := fun w => E ((t : ℂ) + (ε : ℂ) * w)
  have hL : HasDerivAt L (d * (ε : ℂ)) 0 := by
    have harg : HasDerivAt (fun w : ℂ => (t : ℂ) + (ε : ℂ) * w) (ε : ℂ) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (ε : ℂ)).const_add (t : ℂ))
    have hE' : HasDerivAt E d ((t : ℂ) + (ε : ℂ) * 0) := by simpa using hE
    exact hE'.comp 0 harg
  have hL0 : L 0 = z := by simpa [L] using ht
  have hdε : d * (ε : ℂ) ≠ 0 := mul_ne_zero hd (by exact_mod_cast hε)
  have hpole := reciprocal_curve_limit (s := s) ha hL hL0 hdε
  have hrho : Tendsto (fun r : ℝ => r * rho (kap a z (L r) - s)) (𝓝[>] (0 : ℝ))
      (𝓝 (rho (-1 / (a * (d * (ε : ℂ)))))) := by
    apply ((continuous_rho.tendsto _).comp hpole).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact rho_real_mul r (le_of_lt hr) _
  have hzero : Tendsto (fun r : ℝ => r * R) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul_const R :
      Tendsto (fun r : ℝ => r * R) (𝓝[>] (0 : ℝ)) (𝓝 (0 * R)))
  have hpositive : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      0 < r * rho (kap a z (L r) - s) - r * R := by
    apply (hrho.sub hzero).eventually
    change Ioi 0 ∈ 𝓝 (rho (-1 / (a * (d * (ε : ℂ)))) - 0)
    simpa only [sub_zero] using (isOpen_Ioi.mem_nhds hεdir)
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hpos⟩ := (hrpos.and hpositive).exists
  have hpetal : R < rho (kap a z (L r) - s) := by nlinarith
  refine ⟨t + ε * r, ?_, ?_⟩
  · intro heq
    have heq' : L r = z := by simpa [L] using heq
    rw [heq', kap_self, zero_sub] at hpetal
    exact (not_lt_of_ge hR) hpetal
  · simpa only [mem_petal, L, ofReal_add, ofReal_mul] using hpetal

end Submission.Obl.repelling_equator_orbit_meets_basin
