import Mathlib

/-!
# Restricted type implies strong type for integral operators with bounded kernels

Abstract part of the last paragraph of the proof of Theorem 12.1 of the paper: an integral
operator with a bounded, measurable kernel supported in a set of finite measure, which obeys a
restricted-type `L³` bound `‖T h‖₃ ≤ R |F|^{1/3}` for `|h| ≤ 1_F`, obeys the strong-type bound
with a loss of `4 N R` plus tail terms `O(2^{-N})`, for every number `N` of dyadic levels.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Submission.Obl.br3_strong_of_restricted_measurable

section KernelOperator

set_option linter.unusedSectionVars false

variable {Q V : Type*} [MeasurableSpace Q] [MeasurableSpace V]

/-- The integral operator with kernel `K`: `kerOp μ K h q = ∫ v, K q v * h v ∂μ`. -/
noncomputable def kerOp (μ : Measure V) (K : Q → V → ℂ) (h : V → ℂ) (q : Q) : ℂ :=
  ∫ v, K q v * h v ∂μ

variable {μ : Measure V} {μQ : Measure Q} {K : Q → V → ℂ}

theorem stronglyMeasurable_kerOp [SFinite μ] (hK : StronglyMeasurable (Function.uncurry K))
    {h : V → ℂ} (hh : StronglyMeasurable h) : StronglyMeasurable (kerOp μ K h) := by
  unfold kerOp
  apply StronglyMeasurable.integral_prod_right (f := fun q v => K q v * h v)
  exact hK.mul (hh.comp_measurable measurable_snd)

theorem kerOp_congr_ae {h₁ h₂ : V → ℂ} (h : h₁ =ᵐ[μ] h₂) : kerOp μ K h₁ = kerOp μ K h₂ := by
  funext q
  unfold kerOp
  exact integral_congr_ae (h.mono fun v hv => by simp only [hv])

theorem integrable_kerOp_integrand (hK : StronglyMeasurable (Function.uncurry K)) {Kmax : ℝ}
    (hKmax : ∀ q v, ‖K q v‖ ≤ Kmax) {h : V → ℂ} (hh : Integrable h μ) (q : Q) :
    Integrable (fun v => K q v * h v) μ := by
  refine Integrable.mono' (hh.norm.const_mul Kmax) ?_ ?_
  · exact (hK.comp_measurable measurable_prodMk_left).aestronglyMeasurable.mul
      hh.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hKmax q v) (norm_nonneg _)

theorem kerOp_add (hK : StronglyMeasurable (Function.uncurry K)) {Kmax : ℝ}
    (hKmax : ∀ q v, ‖K q v‖ ≤ Kmax) {h₁ h₂ : V → ℂ} (h1 : Integrable h₁ μ)
    (h2 : Integrable h₂ μ) : kerOp μ K (h₁ + h₂) = kerOp μ K h₁ + kerOp μ K h₂ := by
  funext q
  simp only [kerOp, Pi.add_apply, mul_add]
  exact integral_add (integrable_kerOp_integrand hK hKmax h1 q)
    (integrable_kerOp_integrand hK hKmax h2 q)

theorem kerOp_sum (hK : StronglyMeasurable (Function.uncurry K)) {Kmax : ℝ}
    (hKmax : ∀ q v, ‖K q v‖ ≤ Kmax) {ι : Type*} (s : Finset ι) {h : ι → V → ℂ}
    (hi : ∀ i ∈ s, Integrable (h i) μ) :
    kerOp μ K (∑ i ∈ s, h i) = ∑ i ∈ s, kerOp μ K (h i) := by
  funext q
  simp only [kerOp, Finset.sum_apply, Finset.mul_sum]
  exact integral_finsetSum s (fun i hi' => integrable_kerOp_integrand hK hKmax (hi i hi') q)

theorem kerOp_const_mul (c : ℂ) (h : V → ℂ) :
    kerOp μ K (fun v => c * h v) = fun q => c * kerOp μ K h q := by
  funext q
  simp only [kerOp]
  rw [← integral_const_mul]
  congr 1
  funext v
  ring

/-- The trivial `L¹ → Lᵖ` bound for a bounded kernel supported in `S × V`. -/
theorem eLpNorm_kerOp_le_trivial [SFinite μ] (hK : StronglyMeasurable (Function.uncurry K))
    {Kmax : ℝ} (hKmax : ∀ q v, ‖K q v‖ ≤ Kmax) {S : Set Q} (hS : MeasurableSet S)
    (hKS : ∀ q v, K q v ≠ 0 → q ∈ S) {h : V → ℂ} (hh : StronglyMeasurable h)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    eLpNorm (kerOp μ K h) p μQ ≤
      ENNReal.ofReal Kmax * (∫⁻ v, ‖h v‖ₑ ∂μ) * μQ S ^ (1 / p.toReal) := by
  have hpt : ∀ q, ‖kerOp μ K h q‖ₑ ≤
      ‖S.indicator (fun _ => ENNReal.ofReal Kmax * ∫⁻ v, ‖h v‖ₑ ∂μ) q‖ₑ := by
    intro q
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq, enorm_eq_self]
      calc ‖kerOp μ K h q‖ₑ ≤ ∫⁻ v, ‖K q v * h v‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ v, ENNReal.ofReal Kmax * ‖h v‖ₑ ∂μ := by
            refine lintegral_mono fun v => ?_
            rw [enorm_mul, ← ofReal_norm]
            gcongr
            exact hKmax q v
        _ = ENNReal.ofReal Kmax * ∫⁻ v, ‖h v‖ₑ ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    · have h0 : kerOp μ K h q = 0 := by
        have hz : ∀ v, K q v = 0 := fun v => by
          by_contra hne
          exact hq (hKS q v hne)
        simp [kerOp, hz]
      simp [h0]
  refine (eLpNorm_mono_enorm (stronglyMeasurable_kerOp hK hh).aestronglyMeasurable hpt).trans ?_
  rw [eLpNorm_indicator_const hS.nullMeasurableSet hp hp', enorm_eq_self]

/-- A function vanishing off `Kv` has a strongly measurable representative vanishing off `Kv`. -/
theorem exists_stronglyMeasurable_ae_eq_vanishing {f : V → ℂ} (hf : AEStronglyMeasurable f μ)
    {Kv : Set V} (hfK : ∀ v, v ∉ Kv → f v = 0) :
    ∃ g : V → ℂ, StronglyMeasurable g ∧ g =ᵐ[μ] f ∧ ∀ v, v ∉ Kv → g v = 0 := by
  set g₀ := hf.mk f
  have hg₀ : StronglyMeasurable g₀ := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g₀ := hf.ae_eq_mk
  set Bd := toMeasurable μ {v | f v ≠ g₀ v}
  have hBd : MeasurableSet Bd := measurableSet_toMeasurable _ _
  have hBd0 : μ Bd = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hfg
  refine ⟨Bdᶜ.indicator g₀, hg₀.indicator hBd.compl, ?_, ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hBd0, hfg] with v hv hv'
    rw [indicator_of_mem (show v ∈ Bdᶜ from hv), hv']
  · intro v hv
    by_cases hb : v ∈ Bd
    · exact indicator_of_notMem (by simpa using hb) _
    · rw [indicator_of_mem (show v ∈ Bdᶜ from hb)]
      have hfv : f v = g₀ v := by
        by_contra hne
        exact hb (subset_toMeasurable _ _ hne)
      rw [← hfv, hfK v hv]

/-- Chebyshev's inequality in the form used for the dyadic level sets:
`a · μ{a ≤ ‖f‖}^{1/3} ≤ ‖f‖₃`. -/
theorem mul_meas_rpow_le_eLpNorm (f : V → ℂ) (a : ℝ≥0∞) :
    a * μ {v | a ≤ ‖f v‖ₑ} ^ ((1 : ℝ) / 3) ≤ eLpNorm f 3 μ := by
  have h := mul_meas_ge_le_pow_eLpNorm' μ (p := 3) (by norm_num) (by norm_num) (f := f) a
  have h3 : ((3 : ℝ≥0∞)).toReal = (3 : ℝ) := by norm_num
  rw [h3] at h
  have hpos : (0 : ℝ) < 3 := by norm_num
  rw [← ENNReal.rpow_le_rpow_iff hpos]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le, ← ENNReal.rpow_mul,
    show (1 : ℝ) / 3 * 3 = 1 by norm_num, ENNReal.rpow_one]
  exact h


/-- The dyadic truncations `lev g τ j = g · 1_{‖g‖ ≤ 2^j τ}`. -/
noncomputable def lev (g : V → ℂ) (τ : ℝ) (j : ℤ) : V → ℂ :=
  {v | ‖g v‖ ≤ (2 : ℝ) ^ j * τ}.indicator g

theorem measurableSet_lev {g : V → ℂ} (hg : StronglyMeasurable g) (τ : ℝ) (j : ℤ) :
    MeasurableSet {v | ‖g v‖ ≤ (2 : ℝ) ^ j * τ} :=
  measurableSet_le hg.norm.measurable measurable_const

theorem lev_apply (g : V → ℂ) (τ : ℝ) (j : ℤ) (v : V) :
    lev g τ j v = if ‖g v‖ ≤ (2 : ℝ) ^ j * τ then g v else 0 := by
  unfold lev
  by_cases h : ‖g v‖ ≤ (2 : ℝ) ^ j * τ
  · rw [indicator_of_mem (show v ∈ {v | ‖g v‖ ≤ (2 : ℝ) ^ j * τ} from h)]
    simp [h]
  · rw [indicator_of_notMem (show v ∉ {v | ‖g v‖ ≤ (2 : ℝ) ^ j * τ} from h)]
    simp [h]

/-- **Restricted type implies strong type** (abstract form, the last paragraph of the proof
of Theorem 12.1): for every `N`, the strong-type bound holds with constant
`4 N R + Kmax |S|^{1/3} (|Kv| + 1) 2^{-N}`. -/
theorem eLpNorm_kerOp_le_of_restricted [SFinite μ]
    (hK : StronglyMeasurable (Function.uncurry K)) {Kmax : ℝ} (hKmax : ∀ q v, ‖K q v‖ ≤ Kmax)
    {S : Set Q} (hS : MeasurableSet S) (hKS : ∀ q v, K q v ≠ 0 → q ∈ S)
    {Kv : Set V} (hKv : μ Kv ≠ ∞) {R : ℝ≥0∞}
    (hR : ∀ F : Set V, MeasurableSet F → F ⊆ Kv → ∀ h : V → ℂ, Measurable h →
      (∀ v, ‖h v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v) →
      eLpNorm (kerOp μ K h) 3 μQ ≤ R * μ F ^ ((1 : ℝ) / 3))
    {f : V → ℂ} (hf : MemLp f 3 μ) (hfK : ∀ v, v ∉ Kv → f v = 0) (N : ℕ) :
    eLpNorm (kerOp μ K f) 3 μQ ≤
      (4 * N * R + ENNReal.ofReal Kmax * μQ S ^ ((1 : ℝ) / 3) * (μ Kv + 1) *
        ENNReal.ofReal (((2 : ℝ) ^ N)⁻¹)) * eLpNorm f 3 μ := by
  obtain ⟨g, hgm, hgf, hgK⟩ := exists_stronglyMeasurable_ae_eq_vanishing hf.aestronglyMeasurable hfK
  rw [kerOp_congr_ae hgf.symm, eLpNorm_congr_ae hgf.symm]
  have hg3 : MemLp g 3 μ := hf.ae_eq hgf.symm
  set t := eLpNorm g 3 μ with ht
  have ht_top : t ≠ ∞ := hg3.eLpNorm_lt_top.ne
  -- a measurable superset of `Kv` with the same measure
  set T := toMeasurable μ Kv with hTdef
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hμT : μ T = μ Kv := measure_toMeasurable _
  have hgT : ∀ v, v ∉ T → g v = 0 := fun v hv => hgK v (fun h => hv (subset_toMeasurable _ _ h))
  have hgi : Integrable g μ := by
    have hgTi : g = T.indicator g := by
      funext v
      by_cases hv : v ∈ T
      · rw [indicator_of_mem hv]
      · rw [indicator_of_notMem hv, hgT v hv]
    rw [hgTi, integrable_indicator_iff hT]
    have : IsFiniteMeasure (μ.restrict T) :=
      ⟨by rw [Measure.restrict_apply_univ, hμT]; exact lt_top_iff_ne_top.mpr hKv⟩
    exact memLp_one_iff_integrable.mp ((hg3.restrict T).mono_exponent (by norm_num))
  by_cases ht0 : t = 0
  · have hg0 : g =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp ht0
    rw [kerOp_congr_ae hg0]
    have h0 : kerOp μ K (0 : V → ℂ) = 0 := by
      funext q
      simp [kerOp]
    rw [h0, eLpNorm_zero]
    exact zero_le
  set τ := t.toReal with hτ
  have hτpos : 0 < τ := ENNReal.toReal_pos ht0 ht_top
  have htτ : ENNReal.ofReal τ = t := ENNReal.ofReal_toReal ht_top
  -- the dyadic decomposition
  set L : ℤ → V → ℂ := fun j => lev g τ j with hL
  set mid : ℕ → V → ℂ := fun i => L ((i : ℤ) - N + 1) - L ((i : ℤ) - N) with hmid
  have hLm : ∀ j, StronglyMeasurable (L j) := fun j => hgm.indicator (measurableSet_lev hgm τ j)
  have hLi : ∀ j, Integrable (L j) μ := fun j => hgi.indicator (measurableSet_lev hgm τ j)
  have hmidi : ∀ i, Integrable (mid i) μ := fun i => (hLi _).sub (hLi _)
  have hlargei : Integrable (g - L N) μ := hgi.sub (hLi _)
  have hsumi : Integrable (∑ i ∈ Finset.range (2 * N), mid i) μ := by
    have := integrable_finsetSum (Finset.range (2 * N)) (fun i _ => hmidi i)
    convert this using 1
    funext v
    simp [Finset.sum_apply]
  have htel : ∑ i ∈ Finset.range (2 * N), mid i = L N - L (-(N : ℤ)) := by
    have hmid' : ∀ i : ℕ, mid i = L (((i + 1 : ℕ) : ℤ) - N) - L ((i : ℤ) - N) := by
      intro i
      simp only [hmid]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun i _ => hmid' i),
      Finset.sum_range_sub (fun i : ℕ => L ((i : ℤ) - N))]
    rw [show ((2 * N : ℕ) : ℤ) - N = N by push_cast; ring,
      show ((0 : ℕ) : ℤ) - N = -(N : ℤ) by simp]
  have hdec : g = L (-(N : ℤ)) + (∑ i ∈ Finset.range (2 * N), mid i) + (g - L N) := by
    rw [htel]
    abel
  have hkdec : kerOp μ K g = kerOp μ K (L (-(N : ℤ))) +
      (∑ i ∈ Finset.range (2 * N), kerOp μ K (mid i)) + kerOp μ K (g - L N) := by
    conv_lhs => rw [hdec]
    rw [kerOp_add hK hKmax ((hLi _).add hsumi) hlargei, kerOp_add hK hKmax (hLi _) hsumi,
      kerOp_sum hK hKmax _ (fun i _ => hmidi i)]
  rw [hkdec]
  have h3ne : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3top : (3 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h3real : ((3 : ℝ≥0∞)).toReal = 3 := by norm_num
  set Cs := ENNReal.ofReal Kmax * μQ S ^ ((1 : ℝ) / 3) with hCs
  set e := ENNReal.ofReal (((2 : ℝ) ^ N)⁻¹) with he
  -- the small tail: `‖g‖ ≤ 2^{-N} τ` on `T`
  have hsmall : eLpNorm (kerOp μ K (L (-(N : ℤ)))) 3 μQ ≤ Cs * (e * t * μ Kv) := by
    refine (eLpNorm_kerOp_le_trivial hK hKmax hS hKS (hLm _) h3ne h3top).trans ?_
    rw [h3real]
    have hint : ∫⁻ v, ‖L (-(N : ℤ)) v‖ₑ ∂μ ≤ e * t * μ Kv := by
      calc ∫⁻ v, ‖L (-(N : ℤ)) v‖ₑ ∂μ ≤ ∫⁻ v, T.indicator (fun _ => e * t) v ∂μ := by
            refine lintegral_mono fun v => ?_
            by_cases hv : v ∈ T
            · rw [indicator_of_mem hv]
              simp only [hL, lev_apply]
              split_ifs with h
              · rw [← ofReal_norm, he, ← htτ, ← ENNReal.ofReal_mul (by positivity)]
                apply ENNReal.ofReal_le_ofReal
                calc ‖g v‖ ≤ (2 : ℝ) ^ (-(N : ℤ)) * τ := h
                  _ = ((2 : ℝ) ^ N)⁻¹ * τ := by rw [zpow_neg, zpow_natCast]
              · simp
            · rw [indicator_of_notMem hv]
              simp [hL, lev_apply, hgT v hv]
        _ = e * t * μ Kv := by rw [lintegral_indicator_const hT, hμT]
    calc ENNReal.ofReal Kmax * (∫⁻ v, ‖L (-(N : ℤ)) v‖ₑ ∂μ) * μQ S ^ (1 / (3 : ℝ))
        ≤ ENNReal.ofReal Kmax * (e * t * μ Kv) * μQ S ^ (1 / (3 : ℝ)) := by gcongr
      _ = Cs * (e * t * μ Kv) := by rw [hCs]; ring
  -- the large tail: `‖g‖ > 2^N τ`, where `‖g‖ ≤ ‖g‖³ / (2^N τ)²`
  have hlarge : eLpNorm (kerOp μ K (g - L N)) 3 μQ ≤ Cs * (e * t) := by
    refine (eLpNorm_kerOp_le_trivial hK hKmax hS hKS (hgm.sub (hLm _)) h3ne h3top).trans ?_
    rw [h3real]
    set α := (2 : ℝ) ^ N * τ with hα
    have hαpos : 0 < α := by positivity
    have hint3 : ∫⁻ v, ‖g v‖ₑ ^ (3 : ℝ) ∂μ = ENNReal.ofReal (τ ^ 3) := by
      have h1 := eLpNorm_eq_lintegral_rpow_enorm_toReal h3ne h3top hgm.aestronglyMeasurable
        (μ := μ)
      rw [h3real] at h1
      have h' : t ^ (3 : ℝ) = ∫⁻ v, ‖g v‖ₑ ^ (3 : ℝ) ∂μ := by
        rw [ht, h1, ← ENNReal.rpow_mul]
        norm_num
      rw [← h', ← htτ, ENNReal.ofReal_rpow_of_nonneg hτpos.le (by norm_num)]
      norm_cast
    have hint : ∫⁻ v, ‖(g - L N) v‖ₑ ∂μ ≤ e * t := by
      calc ∫⁻ v, ‖(g - L N) v‖ₑ ∂μ
          ≤ ∫⁻ v, ENNReal.ofReal ((α ^ 2)⁻¹) * ‖g v‖ₑ ^ (3 : ℝ) ∂μ := by
            refine lintegral_mono fun v => ?_
            simp only [Pi.sub_apply, hL, lev_apply]
            split_ifs with h
            · simp
            · rw [sub_zero, ← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
                ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              have hx : α < ‖g v‖ := by
                rw [hα]
                simpa [zpow_natCast] using h
              have hx2 : α ^ 2 ≤ ‖g v‖ ^ 2 := pow_le_pow_left₀ hαpos.le hx.le 2
              rw [show ‖g v‖ ^ (3 : ℝ) = ‖g v‖ ^ 3 by norm_cast, inv_mul_eq_div,
                le_div_iff₀ (by positivity)]
              calc ‖g v‖ * α ^ 2 ≤ ‖g v‖ * ‖g v‖ ^ 2 :=
                    mul_le_mul_of_nonneg_left hx2 (norm_nonneg _)
                _ = ‖g v‖ ^ 3 := by ring
        _ = ENNReal.ofReal ((α ^ 2)⁻¹) * ENNReal.ofReal (τ ^ 3) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint3]
        _ = ENNReal.ofReal ((α ^ 2)⁻¹ * τ ^ 3) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ e * t := by
            rw [he, ← htτ, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
            have h2Ninv : ((2 : ℝ) ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2N
            calc (α ^ 2)⁻¹ * τ ^ 3 = ((2 : ℝ) ^ N)⁻¹ * (((2 : ℝ) ^ N)⁻¹ * τ) := by
                  rw [hα]
                  field_simp
              _ ≤ ((2 : ℝ) ^ N)⁻¹ * τ := mul_le_of_le_one_left (by positivity) h2Ninv
    calc ENNReal.ofReal Kmax * (∫⁻ v, ‖(g - L N) v‖ₑ ∂μ) * μQ S ^ (1 / (3 : ℝ))
        ≤ ENNReal.ofReal Kmax * (e * t) * μQ S ^ (1 / (3 : ℝ)) := by gcongr
      _ = Cs * (e * t) := by rw [hCs]; ring
  -- the dyadic levels, by the restricted-type hypothesis
  have hmidb : ∀ i ∈ Finset.range (2 * N), eLpNorm (kerOp μ K (mid i)) 3 μQ ≤ 2 * R * t := by
    intro i _
    set k : ℤ := (i : ℤ) - N with hk
    set a : ℝ := (2 : ℝ) ^ k * τ with ha
    have hapos : 0 < a := by positivity
    set c : ℝ := (2 : ℝ) ^ (k + 1) * τ with hc
    have hcpos : 0 < c := by positivity
    have hca : c = 2 * a := by
      rw [hc, ha, zpow_add_one₀ two_ne_zero]
      ring
    set F := {v | a < ‖g v‖} ∩ {v | ‖g v‖ ≤ c} with hF
    have hFm : MeasurableSet F :=
      (measurableSet_lt measurable_const hgm.norm.measurable).inter
        (measurableSet_le hgm.norm.measurable measurable_const)
    have hFK : F ⊆ Kv := by
      intro v hv
      by_contra hvK
      have h1 := hv.1
      simp only [mem_ofPred_eq, hgK v hvK, norm_zero] at h1
      linarith
    have hmidF : ∀ v, mid i v = F.indicator g v := by
      intro v
      simp only [hmid, hL, Pi.sub_apply, lev_apply, ← hk]
      by_cases h1 : ‖g v‖ ≤ (2 : ℝ) ^ k * τ
      · have h2 : ‖g v‖ ≤ (2 : ℝ) ^ (k + 1) * τ := by
          refine h1.trans ?_
          rw [zpow_add_one₀ two_ne_zero]
          nlinarith
        have hnot : v ∉ F := fun hv => absurd hv.1 (not_lt.mpr h1)
        simp [h1, h2, indicator_of_notMem hnot]
      · by_cases h2 : ‖g v‖ ≤ (2 : ℝ) ^ (k + 1) * τ
        · have hin : v ∈ F := ⟨lt_of_not_ge h1, h2⟩
          simp [h1, h2, indicator_of_mem hin]
        · have hnot : v ∉ F := fun hv => h2 hv.2
          simp [h1, h2, indicator_of_notMem hnot]
    set h : V → ℂ := fun v => ((c : ℂ)⁻¹) * mid i v with hh
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
    have hmid_eq : mid i = fun v => (c : ℂ) * h v := by
      funext v
      simp only [hh]
      field_simp
    have hhm : Measurable h := (((hLm _).sub (hLm _)).measurable).const_mul _
    have hh1 : ∀ v, ‖h v‖ ≤ F.indicator (fun _ => (1 : ℝ)) v := by
      intro v
      simp only [hh]
      by_cases hv : v ∈ F
      · rw [indicator_of_mem hv, hmidF, indicator_of_mem hv, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg hcpos.le, inv_mul_le_iff₀ hcpos, mul_one]
        exact hv.2
      · rw [indicator_of_notMem hv, hmidF, indicator_of_notMem hv, mul_zero, norm_zero]
    have hRF := hR F hFm hFK h hhm hh1
    have hcheb : ENNReal.ofReal a * μ F ^ ((1 : ℝ) / 3) ≤ t := by
      refine le_trans ?_ (mul_meas_rpow_le_eLpNorm g (ENNReal.ofReal a))
      gcongr
      intro v hv
      simp only [mem_ofPred_eq]
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hv.1.le
    rw [hmid_eq, kerOp_const_mul,
      show (fun q => (c : ℂ) * kerOp μ K h q) = (c : ℂ) • kerOp μ K h from rfl,
      eLpNorm_const_smul]
    calc ‖(c : ℂ)‖ₑ * eLpNorm (kerOp μ K h) 3 μQ
        ≤ ENNReal.ofReal c * (R * μ F ^ ((1 : ℝ) / 3)) := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
          gcongr
      _ = 2 * R * (ENNReal.ofReal a * μ F ^ ((1 : ℝ) / 3)) := by
          rw [hca, ENNReal.ofReal_mul (by norm_num)]
          simp only [ENNReal.ofReal_ofNat]
          ring
      _ ≤ 2 * R * t := by gcongr
  calc eLpNorm (kerOp μ K (L (-(N : ℤ))) + (∑ i ∈ Finset.range (2 * N), kerOp μ K (mid i)) +
        kerOp μ K (g - L N)) 3 μQ
      ≤ eLpNorm (kerOp μ K (L (-(N : ℤ)))) 3 μQ +
          eLpNorm (∑ i ∈ Finset.range (2 * N), kerOp μ K (mid i)) 3 μQ +
          eLpNorm (kerOp μ K (g - L N)) 3 μQ := by
        refine (eLpNorm_add_le (by norm_num)).trans ?_
        gcongr
        exact eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm (kerOp μ K (L (-(N : ℤ)))) 3 μQ +
          (∑ i ∈ Finset.range (2 * N), eLpNorm (kerOp μ K (mid i)) 3 μQ) +
          eLpNorm (kerOp μ K (g - L N)) 3 μQ := by
        gcongr
        exact eLpNorm_sum_le (by norm_num)
    _ ≤ Cs * (e * t * μ Kv) + (∑ i ∈ Finset.range (2 * N), 2 * R * t) + Cs * (e * t) := by
        gcongr with i hi
        exact hmidb i hi
    _ = (4 * N * R + Cs * (μ Kv + 1) * e) * t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end KernelOperator

end Submission.Obl.br3_strong_of_restricted_measurable
