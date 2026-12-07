import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherUnique

/-!
# The parameter map is tangent to the identity at infinity

`ppar c / c = (rkappa c c⁻¹)⁻¹`. For `‖c‖ ≥ 8` the segment `[0, c⁻¹]` lies in `rdom c`, the
reciprocal coordinate agrees with the product formula on `ball 0 (rrad c)`, and the functional
equation gives `‖rkappa c (s/c) ^ 2 - 1‖ ≤ 2 / ‖c‖` along the segment; continuity from the
value `1` at `0` selects the root near `1`.
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.root_parabolic_basin_boettcher (reciprocalMap reciprocalMap_eq_inv)

namespace Submission.Obl.attachment_periodic_access_height

lemma green_zero_le_large {c : ℂ} (hc : 8 ≤ ‖c‖) :
    green c 0 ≤ (Real.log (2 * ‖c‖ ^ 2) + 1) / 4 := by
  have hT : Tantibar c (Tantibar c 0) = conj c ^ 2 + c := by simp [Tantibar]
  have h4 : green c (conj c ^ 2 + c) = 4 * green c 0 := by
    rw [← hT, green_tantibar, green_tantibar]; ring
  have hnorm_ge : ‖c‖ ^ 2 - ‖c‖ ≤ ‖conj c ^ 2 + c‖ := by
    have := norm_sq_sub_norm_le_norm_tantibar c c
    simpa [Tantibar] using this
  have hnorm_le : ‖conj c ^ 2 + c‖ ≤ 2 * ‖c‖ ^ 2 := by
    have := norm_tantibar_le c c
    simp only [Tantibar] at this
    nlinarith
  have hesc : escR c ≤ ‖conj c ^ 2 + c‖ := by
    unfold escR; nlinarith
  have habs := abs_green_sub_log_le hesc
  rw [abs_le] at habs
  have hpos : 0 < ‖conj c ^ 2 + c‖ := by linarith [escR_pos c]
  have hlog : Real.log ‖conj c ^ 2 + c‖ ≤ Real.log (2 * ‖c‖ ^ 2) :=
    Real.log_le_log hpos hnorm_le
  linarith [habs.2]

lemma green_large_lower {c w : ℂ} (hc : 8 ≤ ‖c‖) (hw : ‖c‖ ≤ ‖w‖) :
    (Real.log (‖c‖ ^ 2 - ‖c‖) - 1) / 2 ≤ green c w := by
  have h2 : green c (Tantibar c w) = 2 * green c w := green_tantibar c w
  have hge : ‖c‖ ^ 2 - ‖c‖ ≤ ‖Tantibar c w‖ := by
    have := norm_sq_sub_norm_le_norm_tantibar c w
    nlinarith
  have hesc : escR c ≤ ‖Tantibar c w‖ := by unfold escR; nlinarith
  have habs := abs_green_sub_log_le hesc
  rw [abs_le] at habs
  have hpos : 0 < ‖c‖ ^ 2 - ‖c‖ := by nlinarith
  have hlog := Real.log_le_log hpos hge
  linarith [habs.1]

lemma large_mem_rdom {c u : ℂ} (hc : 8 ≤ ‖c‖) (hu : ‖u‖ ≤ ‖c‖⁻¹) : u ∈ rdom c := by
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  have hc0 : 0 < ‖c‖ := by linarith
  have hw : ‖c‖ ≤ ‖u⁻¹‖ := by
    rw [norm_inv]; exact (le_inv_comm₀ hc0 (norm_pos_iff.mpr hu0)).mpr hu
  refine Or.inr ⟨hu0, ?_⟩
  have h1 := green_large_lower hc hw
  have h2 := green_zero_le_large hc
  -- `(log(|c|²-|c|) - 1)/2 > (log(2|c|²) + 1)/4`
  have key : Real.log (2 * ‖c‖ ^ 2) + 3 < 2 * Real.log (‖c‖ ^ 2 - ‖c‖) := by
    have hpos : 0 < ‖c‖ ^ 2 - ‖c‖ := by nlinarith
    rw [← Real.log_rpow hpos, show ((‖c‖ ^ 2 - ‖c‖) ^ (2 : ℝ)) = (‖c‖ ^ 2 - ‖c‖) ^ 2 by
      norm_cast]
    have he3 : Real.exp 3 < 21 := by
      have h1 : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc Real.exp 1 ^ 3 < 2.72 ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < 21 := by norm_num
    have hlhs : Real.log (2 * ‖c‖ ^ 2) + 3 = Real.log (2 * ‖c‖ ^ 2 * Real.exp 3) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 3).ne', Real.log_exp]
    rw [hlhs]
    apply Real.log_lt_log (by positivity)
    have h42 : 2 * ‖c‖ ^ 2 * Real.exp 3 < 42 * ‖c‖ ^ 2 := by nlinarith
    have hsq : 49 ≤ (‖c‖ - 1) ^ 2 := by nlinarith
    have hfac : (‖c‖ ^ 2 - ‖c‖) ^ 2 = ‖c‖ ^ 2 * (‖c‖ - 1) ^ 2 := by ring
    rw [hfac]
    nlinarith
  linarith

lemma ball_rrad_subset_rdom {c : ℂ} (hc : 8 ≤ ‖c‖) : ball (0 : ℂ) (rrad c) ⊆ rdom c := by
  intro u hu
  apply large_mem_rdom hc
  have := mem_ball_zero_iff.mp hu
  unfold rrad escR at this
  have hc0 : 0 < ‖c‖ := by linarith
  refine this.le.trans ?_
  rw [inv_le_inv₀ (by positivity) hc0]
  linarith

lemma rkappa_eq_on_ball {c : ℂ} (hc : 8 ≤ ‖c‖) :
    EqOn (rkappa c) (fun u => Complex.exp (- rsum c u)) (ball 0 (rrad c)) := by
  have hb : Real.exp (-(-Real.log (rrad c))) = rrad c := by
    rw [neg_neg, Real.exp_log (rrad_pos c)]
  have h1 := rbase (c := c) (t := -Real.log (rrad c)) (by rw [hb])
  rw [hb] at h1
  exact ((rbott_rkappa c).mono (ball_rrad_subset_rdom hc) isOpen_ball
    (convex_ball _ _).isPreconnected (mem_ball_self (rrad_pos c))).eqOn h1

lemma norm_cexp_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  have := Complex.norm_exp_sub_one_le (x := z) hz
  linarith

/-- Along the segment the square of `rkappa` is close to `1`. -/
lemma norm_rkappa_sq_sub_one {c : ℂ} (hc : 8 ≤ ‖c‖) {u : ℂ} (hu : ‖u‖ ≤ ‖c‖⁻¹) :
    ‖rkappa c u ^ 2 - 1‖ ≤ 2 / ‖c‖ := by
  have hc0 : 0 < ‖c‖ := by linarith
  have hud : u ∈ rdom c := large_mem_rdom hc hu
  have hfeq := (rbott_rkappa c).feq u hud (reciprocalMap_mem_rdom hud)
  have hd := rdom_one_add_conj_ne_zero hud
  -- size of `c̄ u²`
  have hcu : ‖conj c * u ^ 2‖ ≤ ‖c‖⁻¹ := by
    rw [norm_mul, Complex.norm_conj, norm_pow]
    have : ‖u‖ ^ 2 ≤ ‖c‖⁻¹ ^ 2 := by
      have := norm_nonneg u; nlinarith
    calc ‖c‖ * ‖u‖ ^ 2 ≤ ‖c‖ * ‖c‖⁻¹ ^ 2 := by gcongr
      _ = ‖c‖⁻¹ := by field_simp
  have hcu8 : ‖c‖⁻¹ ≤ 1 / 8 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hc
  -- the image point lies in the product-formula disc
  set v := reciprocalMap c u
  have hv : ‖v‖ ≤ 2 * ‖c‖⁻¹ ^ 2 := by
    have hden : 7 / 8 ≤ ‖1 + c * conj u ^ 2‖ := by
      have h1 : ‖c * conj u ^ 2‖ ≤ 1 / 8 := by
        rw [norm_mul, norm_pow, Complex.norm_conj]
        rw [norm_mul, Complex.norm_conj, norm_pow] at hcu
        linarith
      have := norm_sub_norm_le (1 : ℂ) (-(c * conj u ^ 2))
      simp only [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    show ‖conj u ^ 2 / (1 + c * conj u ^ 2)‖ ≤ 2 * ‖c‖⁻¹ ^ 2
    rw [norm_div, norm_pow, Complex.norm_conj, div_le_iff₀ (by linarith)]
    have : ‖u‖ ^ 2 ≤ ‖c‖⁻¹ ^ 2 := by have := norm_nonneg u; nlinarith
    nlinarith [sq_nonneg ‖c‖⁻¹]
  have hvrad : v ∈ ball (0 : ℂ) (rrad c) := by
    rw [mem_ball_zero_iff]
    refine hv.trans_lt ?_
    unfold rrad escR
    rw [inv_pow]
    rw [show 2 * (‖c‖ ^ 2)⁻¹ = 2 / ‖c‖ ^ 2 by ring, div_lt_iff₀ (by positivity)]
    rw [inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    nlinarith
  have hkv := rkappa_eq_on_ball hc hvrad
  -- `rsum` at `v` is small
  have hvr : ‖v‖ ≤ rrad c := le_of_lt (mem_ball_zero_iff.mp hvrad)
  have hrs : ‖rsum c v‖ ≤ 8 * ‖c‖⁻¹ ^ 3 := by
    refine (norm_rsum_le hvr).trans ?_
    have : ‖v‖ ^ 2 ≤ (2 * ‖c‖⁻¹ ^ 2) ^ 2 := by have := norm_nonneg v; nlinarith
    calc 2 * (‖c‖ * ‖v‖ ^ 2) ≤ 2 * (‖c‖ * (2 * ‖c‖⁻¹ ^ 2) ^ 2) := by gcongr
      _ = 8 * ‖c‖⁻¹ ^ 3 := by field_simp; ring
  have hsmall : 8 * ‖c‖⁻¹ ^ 3 ≤ ‖c‖⁻¹ / 8 := by
    have h1 : ‖c‖⁻¹ ^ 2 ≤ (1 / 8) ^ 2 := by
      have := inv_nonneg.mpr hc0.le; nlinarith
    have h0 : 0 ≤ ‖c‖⁻¹ := inv_nonneg.mpr hc0.le
    nlinarith
  have hk1 : ‖rkappa c v - 1‖ ≤ ‖c‖⁻¹ / 4 := by
    rw [hkv]
    have h := norm_cexp_sub_one_le (z := -rsum c v)
      (by rw [norm_neg]; linarith)
    rw [norm_neg] at h
    linarith
  -- the functional equation
  have hk2 : rkappa c u ^ 2 = conj (rkappa c v) / (1 + conj c * u ^ 2) := by
    rw [hfeq]; field_simp
  rw [hk2]
  have hden : 7 / 8 ≤ ‖1 + conj c * u ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(conj c * u ^ 2))
    simp only [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have heq : conj (rkappa c v) / (1 + conj c * u ^ 2) - 1 =
      (conj (rkappa c v - 1) - conj c * u ^ 2) / (1 + conj c * u ^ 2) := by
    field_simp; simp [map_sub]; ring
  rw [heq, norm_div, div_le_iff₀ (by linarith)]
  have hnum : ‖conj (rkappa c v - 1) - conj c * u ^ 2‖ ≤ ‖c‖⁻¹ / 4 + ‖c‖⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]; linarith
  have : 2 / ‖c‖ = 2 * ‖c‖⁻¹ := by ring
  rw [this]
  have h0 : 0 ≤ ‖c‖⁻¹ := inv_nonneg.mpr hc0.le
  nlinarith

/-- Uniform reciprocal-coordinate estimate outside the parameter radius. -/
lemma norm_rkappa_sub_one_of_large {c u : ℂ} (hc : 8 ≤ ‖c‖)
    (hu : ‖u‖ ≤ ‖c‖⁻¹) : ‖rkappa c u - 1‖ ≤ 2 / ‖c‖ := by
  have hc0 : 0 < ‖c‖ := by linarith
  have hcne : c ≠ 0 := norm_pos_iff.mp hc0
  -- the segment `s ↦ rkappa c (s * u)`
  set g : ℝ → ℂ := fun s => rkappa c ((s : ℂ) * u)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((s : ℂ) * u) ∈ rdom c := by
    intro s hs
    apply large_mem_rdom hc
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖u‖ ≤ 1 * ‖c‖⁻¹ := mul_le_mul hs.2 hu (norm_nonneg _) zero_le_one
      _ = ‖c‖⁻¹ := one_mul _
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ‖g s ^ 2 - 1‖ ≤ 2 / ‖c‖ := by
    intro s hs
    apply norm_rkappa_sq_sub_one hc
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖u‖ ≤ 1 * ‖c‖⁻¹ := mul_le_mul hs.2 hu (norm_nonneg _) zero_le_one
      _ = ‖c‖⁻¹ := one_mul _
  have h2c : 2 / ‖c‖ ≤ 1 / 4 := by rw [div_le_div_iff₀ hc0 (by norm_num)]; linarith
  have hcont : ContinuousOn (fun s => (g s).re) (Icc (0 : ℝ) 1) := by
    have hk : ContinuousOn (rkappa c) (rdom c) := (rbott_rkappa c).diff.continuousOn
    refine Complex.continuous_re.comp_continuousOn (hk.comp ?_ hmem)
    exact (continuous_ofReal.mul continuous_const).continuousOn
  have hre : 0 < (g 1).re := by
    by_contra hle
    push Not at hle
    have h0 : (g 0).re = 1 := by simp [g, (rbott_rkappa c).at_zero]
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le_one) hcont
      ⟨hle, by rw [h0]; norm_num⟩
    have hb := hsq s hs
    have hgs : g s ^ 2 - 1 = -((g s).im ^ 2 + 1) := by
      apply Complex.ext <;> simp [sq, hs0] <;> ring
    rw [hgs, norm_neg] at hb
    have : ((g s).im ^ 2 + 1 : ℂ) = (((g s).im ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb
    nlinarith [sq_nonneg (g s).im]
  have h1 : g 1 = rkappa c u := by simp [g]
  rw [← h1]
  have hb := hsq 1 ⟨zero_le_one, le_rfl⟩
  have hfac : g 1 ^ 2 - 1 = (g 1 - 1) * (g 1 + 1) := by ring
  rw [hfac, norm_mul] at hb
  have hplus : 1 ≤ ‖g 1 + 1‖ := by
    have := Complex.re_le_norm (g 1 + 1)
    simp only [add_re, one_re] at this
    linarith
  have h0' := norm_nonneg (g 1 - 1)
  calc ‖g 1 - 1‖ = ‖g 1 - 1‖ * 1 := (mul_one _).symm
    _ ≤ ‖g 1 - 1‖ * ‖g 1 + 1‖ := by gcongr
    _ ≤ 2 / ‖c‖ := hb

/-- The estimate at the marked critical value. -/
lemma norm_rkappa_inv_sub_one {c : ℂ} (hc : 8 ≤ ‖c‖) : ‖rkappa c c⁻¹ - 1‖ ≤ 2 / ‖c‖ :=
  norm_rkappa_sub_one_of_large hc (by rw [norm_inv])

/-- The parameter map is tangent to the identity at infinity. -/
theorem tendsto_ppar_div : Tendsto (fun c => ppar c / c) (cocompact ℂ) (𝓝 1) := by
  have hlarge : ∀ᶠ c in cocompact ℂ, 8 ≤ ‖c‖ := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_cobounded_atTop.eventually_ge_atTop 8
  have hk : Tendsto (fun c => rkappa c c⁻¹) (cocompact ℂ) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun c : ℂ => 2 / ‖c‖) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      have := (tendsto_norm_cobounded_atTop (E := ℂ)).inv_tendsto_atTop.const_mul 2
      rw [mul_zero] at this
      exact this.congr fun c => by simp [div_eq_mul_inv]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    exact hlarge.mono fun c hc => norm_rkappa_inv_sub_one hc
  have hinv := hk.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [hlarge] with c hc
  have hcne : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; linarith
  simp only [ppar, bott, rpsi]
  by_cases hk0 : rkappa c c⁻¹ = 0
  · simp [hk0]
  · field_simp

end Submission.Obl.attachment_periodic_access_height
