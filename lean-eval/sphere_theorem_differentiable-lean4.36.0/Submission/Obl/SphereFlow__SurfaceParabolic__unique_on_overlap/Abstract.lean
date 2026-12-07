import Mathlib

/-!
# The abstract uniqueness argument for `unique_on_overlap`

Pure analysis on `[0,T] × M` with `M` compact: a maximum principle for the time-integrated
difference `∫ₛᵗ e^{-2kτ}(w₁ - w₂)`, then the limit `s → 0`.

`KeyProp k u v T` is what the geometry provides: at a spatial maximum `x₀` of
`y ↦ ∫ τ in s..t, e^{-2kτ} (u τ y - v τ y)`, the quantity
`e^{-2kτ} (e^{2u} - e^{2v})` at `x₀` has not increased between `s` and `t`.
-/

open Set Filter Topology MeasureTheory

namespace Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

/-- What the geometry supplies (see the module docstring). -/
def KeyProp {M : Type*} (k : ℝ) (u v : ℝ → M → ℝ) (T : ℝ) : Prop :=
  ∀ s t : ℝ, ∀ x₀ : M, 0 < s → s < t → t ≤ T →
    (∀ y : M, ∫ τ in s..t, Real.exp (-2 * k * τ) * (u τ y - v τ y) ≤
      ∫ τ in s..t, Real.exp (-2 * k * τ) * (u τ x₀ - v τ x₀)) →
    Real.exp (-2 * k * t) * (Real.exp (2 * u t x₀) - Real.exp (2 * v t x₀)) ≤
      Real.exp (-2 * k * s) * (Real.exp (2 * u s x₀) - Real.exp (2 * v s x₀))

/-- `KeyProp` only depends on the values of the functions on `[0,T]`. -/
theorem keyProp_congr {M : Type*} {k T : ℝ} {u v u' v' : ℝ → M → ℝ}
    (hu : ∀ τ ∈ Icc 0 T, ∀ x, u τ x = u' τ x) (hv : ∀ τ ∈ Icc 0 T, ∀ x, v τ x = v' τ x)
    (H : KeyProp k u v T) : KeyProp k u' v' T := by
  intro s t x₀ hs hst htT hmax
  have hsub : ∀ τ ∈ uIcc s t, τ ∈ Icc 0 T := by
    intro τ hτ
    rw [uIcc_of_le hst.le] at hτ
    exact ⟨hs.le.trans hτ.1, hτ.2.trans htT⟩
  have hint : ∀ y, ∫ τ in s..t, Real.exp (-2 * k * τ) * (u τ y - v τ y) =
      ∫ τ in s..t, Real.exp (-2 * k * τ) * (u' τ y - v' τ y) := by
    intro y
    apply intervalIntegral.integral_congr
    intro τ hτ
    simp only [hu τ (hsub τ hτ) y, hv τ (hsub τ hτ) y]
  have hsT : s ∈ Icc 0 T := ⟨hs.le, hst.le.trans htT⟩
  have htT' : t ∈ Icc 0 T := ⟨hs.le.trans hst.le, htT⟩
  have := H s t x₀ hs hst htT (fun y => by rw [hint, hint]; exact hmax y)
  rwa [hu s hsT, hv s hsT, hu t htT', hv t htT'] at this

/-- Extension of a function continuous on `[0,T] × M` to a function continuous on `ℝ × M`,
by composing with the projection of `ℝ` onto `[0,T]`. -/
theorem exists_extension {M : Type*} [TopologicalSpace M] {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → M → ℝ} (hc : ContinuousOn (fun p : ℝ × M => w p.1 p.2) (Icc 0 T ×ˢ univ)) :
    ∃ u : ℝ → M → ℝ, Continuous (fun p : ℝ × M => u p.1 p.2) ∧
      (∀ τ ∈ Icc 0 T, ∀ x, w τ x = u τ x) ∧ (∀ τ x, ∃ τ' ∈ Icc 0 T, u τ x = w τ' x) := by
  have hmem : ∀ τ : ℝ, max 0 (min T τ) ∈ Icc 0 T :=
    fun τ => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  refine ⟨fun τ x => w (max 0 (min T τ)) x, ?_, ?_, ?_⟩
  · exact hc.comp_continuous (f := fun p : ℝ × M => (max 0 (min T p.1), p.2))
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
      (fun p => ⟨hmem p.1, mem_univ _⟩)
  · intro τ hτ x
    simp only [min_eq_right hτ.2, max_eq_right hτ.1]
  · intro τ x
    exact ⟨_, hmem τ, rfl⟩

/-- The pointwise inequality: a bound on `e^{-2kτ}(e^{2u} - e^{2v})` gives a bound on
`e^{-2kτ}(u - v)`. -/
theorem pointwise_bound {k τ u v B δ : ℝ} (hv : -B ≤ v) (hδ : 0 ≤ δ)
    (ha : Real.exp (-2 * k * τ) * (Real.exp (2 * u) - Real.exp (2 * v)) ≤ δ) :
    Real.exp (-2 * k * τ) * (u - v) ≤ Real.exp (2 * B) / 2 * δ := by
  have hE : 0 < Real.exp (-2 * k * τ) := Real.exp_pos _
  have hV : 0 < Real.exp (2 * v) := Real.exp_pos _
  have h1 : Real.exp (2 * v) * (2 * (u - v) + 1) ≤ Real.exp (2 * u) := by
    have h := Real.add_one_le_exp (2 * (u - v))
    have h' : Real.exp (2 * u) = Real.exp (2 * v) * Real.exp (2 * (u - v)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h']
    exact mul_le_mul_of_nonneg_left h hV.le
  have h2 : 2 * Real.exp (2 * v) * (Real.exp (-2 * k * τ) * (u - v)) ≤ δ := by
    have : Real.exp (-2 * k * τ) * (Real.exp (2 * v) * (2 * (u - v) + 1) - Real.exp (2 * v)) ≤
        Real.exp (-2 * k * τ) * (Real.exp (2 * u) - Real.exp (2 * v)) :=
      mul_le_mul_of_nonneg_left (by linarith) hE.le
    linarith
  have h3 : 1 ≤ Real.exp (2 * B) * Real.exp (2 * v) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  by_cases hb : Real.exp (-2 * k * τ) * (u - v) ≤ 0
  · have : 0 ≤ Real.exp (2 * B) / 2 * δ := mul_nonneg (by positivity) hδ
    linarith
  · rw [not_le] at hb
    calc Real.exp (-2 * k * τ) * (u - v)
        ≤ Real.exp (2 * B) * Real.exp (2 * v) * (Real.exp (-2 * k * τ) * (u - v)) :=
          le_mul_of_one_le_left hb.le h3
      _ = Real.exp (2 * B) / 2 * (2 * Real.exp (2 * v) * (Real.exp (-2 * k * τ) * (u - v))) := by
          ring
      _ ≤ Real.exp (2 * B) / 2 * δ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The maximum principle for the time-integrated difference. -/
theorem max_principle {M : Type*} [TopologicalSpace M] [CompactSpace M] {k T B : ℝ}
    {u v : ℝ → M → ℝ} (hu : Continuous (fun p : ℝ × M => u p.1 p.2))
    (hv : Continuous (fun p : ℝ × M => v p.1 p.2)) (hB : ∀ τ x, -B ≤ v τ x)
    (hK : KeyProp k u v T) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (ha : ∀ y, Real.exp (-2 * k * s) * (Real.exp (2 * u s y) - Real.exp (2 * v s y)) ≤ δ) :
    ∀ t ∈ Icc s T, ∀ x, ∫ τ in s..t, Real.exp (-2 * k * τ) * (u τ x - v τ x) ≤
      (Real.exp (2 * B) / 2 + 1) * δ * (t - s) := by
  intro t ht x
  have hb : Continuous (fun p : ℝ × M => Real.exp (-2 * k * p.1) * (u p.1 p.2 - v p.1 p.2)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (hu.sub hv)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × M → ℝ, ∀ t' y, Φ (t', y) =
      (∫ τ in s..t', Real.exp (-2 * k * τ) * (u τ y - v τ y)) -
        (Real.exp (2 * B) / 2 + 1) * δ * (t' - s) :=
    ⟨fun p => (∫ τ in s..p.1, Real.exp (-2 * k * τ) * (u τ p.2 - v τ p.2)) -
        (Real.exp (2 * B) / 2 + 1) * δ * (p.1 - s), fun _ _ => rfl⟩
  have hΦc : Continuous Φ := by
    have : Φ = fun p => (∫ τ in s..p.1, Real.exp (-2 * k * τ) * (u τ p.2 - v τ p.2)) -
        (Real.exp (2 * B) / 2 + 1) * δ * (p.1 - s) := funext fun p => hΦ p.1 p.2
    rw [this]
    refine Continuous.sub ?_ (continuous_const.mul (continuous_fst.sub continuous_const))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × M) (τ : ℝ) => Real.exp (-2 * k * τ) * (u τ p.2 - v τ p.2))
      (by simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
        hb.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst
  have hKc : IsCompact (Icc s T ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨⟨t₀, x₀⟩, ht₀', hmax⟩ := hKc.exists_isMaxOn ⟨(t, x), ht, mem_univ _⟩ hΦc.continuousOn
  have ht₀ : t₀ ∈ Icc s T := ht₀'.1
  have hmax' : ∀ t' ∈ Icc s T, ∀ y, Φ (t', y) ≤ Φ (t₀, x₀) :=
    fun t' ht' y => isMaxOn_iff.mp hmax (t', y) ⟨ht', mem_univ y⟩
  suffices hle : Φ (t₀, x₀) ≤ 0 by
    have := (hmax' t ht x).trans hle
    rw [hΦ] at this
    linarith
  by_contra hpos
  rw [not_le] at hpos
  have hst₀ : s < t₀ := by
    rcases eq_or_lt_of_le ht₀.1 with h | h
    · exfalso
      rw [← h, hΦ] at hpos
      simp at hpos
    · exact h
  have hspatial : ∀ y : M, ∫ τ in s..t₀, Real.exp (-2 * k * τ) * (u τ y - v τ y) ≤
      ∫ τ in s..t₀, Real.exp (-2 * k * τ) * (u τ x₀ - v τ x₀) := by
    intro y
    have := hmax' t₀ ht₀ y
    rw [hΦ, hΦ] at this
    linarith
  have hkey := hK s t₀ x₀ hs hst₀ ht₀.2 hspatial
  have hbt₀ : Real.exp (-2 * k * t₀) * (u t₀ x₀ - v t₀ x₀) ≤ Real.exp (2 * B) / 2 * δ :=
    pointwise_bound (hB t₀ x₀) hδ.le (hkey.trans (ha x₀))
  have hderiv : HasDerivAt (fun t' => Φ (t', x₀))
      (Real.exp (-2 * k * t₀) * (u t₀ x₀ - v t₀ x₀) - (Real.exp (2 * B) / 2 + 1) * δ) t₀ := by
    have heq : (fun t' => Φ (t', x₀)) = fun t' =>
        (∫ τ in s..t', Real.exp (-2 * k * τ) * (u τ x₀ - v τ x₀)) -
          (Real.exp (2 * B) / 2 + 1) * δ * (t' - s) := funext fun t' => hΦ t' x₀
    rw [heq]
    have h1 : HasDerivAt (fun t' => ∫ τ in s..t', Real.exp (-2 * k * τ) * (u τ x₀ - v τ x₀))
        (Real.exp (-2 * k * t₀) * (u t₀ x₀ - v t₀ x₀)) t₀ :=
      (Continuous.integral_hasStrictDerivAt
        (f := fun τ => Real.exp (-2 * k * τ) * (u τ x₀ - v τ x₀))
        (by simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
        hb.comp (continuous_id.prodMk continuous_const)) s t₀).hasDerivAt
    have h2 : HasDerivAt (fun t' : ℝ => (Real.exp (2 * B) / 2 + 1) * δ * (t' - s))
        ((Real.exp (2 * B) / 2 + 1) * δ) t₀ := by
      simpa using ((hasDerivAt_id t₀).sub_const s).const_mul ((Real.exp (2 * B) / 2 + 1) * δ)
    exact h1.sub h2
  have hlocmax : IsLocalMaxOn (fun t' => Φ (t', x₀)) (Icc s T) t₀ :=
    IsMaxOn.isLocalMaxOn (isMaxOn_iff.mpr fun t' ht' => hmax' t' ht' x₀)
  have hcone : s - t₀ ∈ posTangentConeAt (Icc s T) t₀ :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc s T).segment_subset ht₀ ⟨le_rfl, hst₀.le.trans ht₀.2⟩)
  have hnp := hlocmax.hasFDerivWithinAt_nonpos hderiv.hasDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hnp
  have hd : Real.exp (-2 * k * t₀) * (u t₀ x₀ - v t₀ x₀) - (Real.exp (2 * B) / 2 + 1) * δ < 0 := by
    linarith
  nlinarith

/-- The core of the argument, for functions continuous on all of `ℝ × M`. -/
theorem core {M : Type*} [TopologicalSpace M] [CompactSpace M] (k : ℝ)
    {u₁ u₂ : ℝ → M → ℝ} {T B : ℝ} (hT : 0 < T)
    (hc₁ : Continuous (fun p : ℝ × M => u₁ p.1 p.2))
    (hc₂ : Continuous (fun p : ℝ × M => u₂ p.1 p.2))
    (hb₁ : ∀ τ x, -B ≤ u₁ τ x) (hb₂ : ∀ τ x, -B ≤ u₂ τ x)
    (h0 : ∀ x, u₁ 0 x = u₂ 0 x)
    (H₁₂ : KeyProp k u₁ u₂ T) (H₂₁ : KeyProp k u₂ u₁ T) :
    ∀ t ∈ Ico 0 T, ∀ x, u₁ t x = u₂ t x := by
  have ha_cont : Continuous (fun p : ℝ × M => Real.exp (-2 * k * p.1) *
      (Real.exp (2 * u₁ p.1 p.2) - Real.exp (2 * u₂ p.1 p.2))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((Real.continuous_exp.comp (continuous_const.mul hc₁)).sub
        (Real.continuous_exp.comp (continuous_const.mul hc₂)))
  have hb_cont : Continuous
      (fun p : ℝ × M => Real.exp (-2 * k * p.1) * (u₁ p.1 p.2 - u₂ p.1 p.2)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul (hc₁.sub hc₂)
  -- uniform smallness of `a` near `s = 0`
  have hsmall : ∀ δ > 0, ∀ᶠ s in 𝓝 (0:ℝ), ∀ y : M,
      |Real.exp (-2 * k * s) * (Real.exp (2 * u₁ s y) - Real.exp (2 * u₂ s y))| < δ := by
    intro δ hδ
    have key := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
      (P := fun s y =>
        |Real.exp (-2 * k * s) * (Real.exp (2 * u₁ s y) - Real.exp (2 * u₂ s y))| < δ)
      (fun y _ => by
        have h := ha_cont.tendsto ((0:ℝ), y)
        simp only [h0 y, sub_self, mul_zero] at h
        exact (h.eventually (Ioo_mem_nhds (by linarith) hδ)).mono fun z hz => abs_lt.mpr hz)
    exact key.mono fun s hs y => hs y (mem_univ y)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.exp (2 * B) / 2 + 1 := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; positivity
  have hint0 : ∀ t ∈ Ioo 0 T, ∀ x,
      ∫ τ in (0:ℝ)..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x) = 0 := by
    intro t ht x
    have hbx : Continuous (fun τ => Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)) :=
      by simpa only [Function.comp_def, id_eq] using hb_cont.comp (continuous_id.prodMk continuous_const)
    have hF : Continuous (fun s => ∫ τ in s..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)) := by
      have h1 : Continuous (fun s => ∫ τ in t..s, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
          (f := fun (_ : ℝ) (τ : ℝ) => Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x))
          (hbx.comp continuous_snd) continuous_id
      have h2 : (fun s => ∫ τ in s..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)) =
          fun s => -∫ τ in t..s, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x) :=
        funext fun s => intervalIntegral.integral_symm _ _
      rw [h2]
      exact h1.neg
    have hbd : ∀ δ > 0,
        |∫ τ in (0:ℝ)..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)| ≤ D * δ * T := by
      intro δ hδ
      have hev : ∀ᶠ s in 𝓝[>] (0:ℝ),
          |∫ τ in s..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)| ≤ D * δ * T := by
        filter_upwards [(hsmall δ hδ).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT ht.1]
          with s hs1 hs2
        have hup := max_principle hc₁ hc₂ hb₂ H₁₂ hs2.1 hδ
          (fun y => (le_abs_self _).trans (hs1 y).le) t ⟨hs2.2.le, ht.2.le⟩ x
        have hdown := max_principle hc₂ hc₁ hb₁ H₂₁ hs2.1 hδ
          (fun y => by
            have h1 := neg_abs_le
              (Real.exp (-2 * k * s) * (Real.exp (2 * u₁ s y) - Real.exp (2 * u₂ s y)))
            have h2 := hs1 y
            nlinarith) t ⟨hs2.2.le, ht.2.le⟩ x
        have hneg : ∫ τ in s..t, Real.exp (-2 * k * τ) * (u₂ τ x - u₁ τ x) =
            -∫ τ in s..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x) := by
          rw [← intervalIntegral.integral_neg]
          congr 1
          ext τ
          ring
        rw [hneg] at hdown
        rw [← hD] at hup hdown
        have hts : D * δ * (t - s) ≤ D * δ * T :=
          mul_le_mul_of_nonneg_left (by linarith [hs2.1, ht.2]) (mul_pos hDpos hδ).le
        rw [abs_le]
        constructor <;> linarith
      have hlim : Tendsto (fun s => |∫ τ in s..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)|)
          (𝓝[>] 0) (𝓝 |∫ τ in (0:ℝ)..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)|) :=
        ((continuous_abs.comp hF).tendsto 0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim hev
    by_contra hne
    have hpos : 0 < |∫ τ in (0:ℝ)..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)| :=
      abs_pos.mpr hne
    have := hbd (|∫ τ in (0:ℝ)..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)| / (2 * D * T))
      (div_pos hpos (by positivity))
    rw [show D * (|∫ τ in (0:ℝ)..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)| / (2 * D * T)) * T
        = |∫ τ in (0:ℝ)..t, Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)| / 2 by
          field_simp] at this
    linarith
  intro t ht x
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h]; exact h0 x
  · have hbx : Continuous (fun τ => Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)) :=
      by simpa only [Function.comp_def, id_eq] using hb_cont.comp (continuous_id.prodMk continuous_const)
    have hderiv : HasDerivAt
        (fun t' => ∫ τ in (0:ℝ)..t', Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x))
        (Real.exp (-2 * k * t) * (u₁ t x - u₂ t x)) t :=
      (hbx.integral_hasStrictDerivAt 0 t).hasDerivAt
    have hev : (fun t' => ∫ τ in (0:ℝ)..t', Real.exp (-2 * k * τ) * (u₁ τ x - u₂ τ x)) =ᶠ[𝓝 t]
        fun _ => (0:ℝ) := by
      filter_upwards [Ioo_mem_nhds h ht.2] with t' ht'
      exact hint0 t' ht' x
    have hzero := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hev
    have heq := hderiv.unique hzero
    have hexp := Real.exp_pos (-2 * k * t)
    rcases mul_eq_zero.mp heq with h1 | h1
    · linarith
    · linarith

/-- Abstract uniqueness: two functions continuous on `[0,T] × M` (`M` compact), equal at time
`0`, satisfying `KeyProp` in both orders, agree on `[0,T) × M`. -/
theorem abstract_unique {M : Type*} [TopologicalSpace M] [CompactSpace M] (k : ℝ)
    {w₁ w₂ : ℝ → M → ℝ} {T : ℝ} (hT : 0 < T)
    (hc₁ : ContinuousOn (fun p : ℝ × M => w₁ p.1 p.2) (Icc 0 T ×ˢ univ))
    (hc₂ : ContinuousOn (fun p : ℝ × M => w₂ p.1 p.2) (Icc 0 T ×ˢ univ))
    (h0 : ∀ x, w₁ 0 x = w₂ 0 x)
    (H₁₂ : KeyProp k w₁ w₂ T) (H₂₁ : KeyProp k w₂ w₁ T) :
    ∀ t ∈ Ico 0 T, ∀ x, w₁ t x = w₂ t x := by
  obtain ⟨u₁, hu₁c, hu₁e, hu₁r⟩ := exists_extension hT.le hc₁
  obtain ⟨u₂, hu₂c, hu₂e, hu₂r⟩ := exists_extension hT.le hc₂
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc₁
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc₂
  have hlow₁ : ∀ τ x, -max B₁ B₂ ≤ u₁ τ x := by
    intro τ x
    obtain ⟨τ', hτ', h⟩ := hu₁r τ x
    have h1 : |w₁ τ' x| ≤ B₁ := by
      simpa [Real.norm_eq_abs] using hB₁ (τ', x) ⟨hτ', mem_univ _⟩
    rw [h]
    linarith [neg_abs_le (w₁ τ' x), le_max_left B₁ B₂]
  have hlow₂ : ∀ τ x, -max B₁ B₂ ≤ u₂ τ x := by
    intro τ x
    obtain ⟨τ', hτ', h⟩ := hu₂r τ x
    have h1 : |w₂ τ' x| ≤ B₂ := by
      simpa [Real.norm_eq_abs] using hB₂ (τ', x) ⟨hτ', mem_univ _⟩
    rw [h]
    linarith [neg_abs_le (w₂ τ' x), le_max_right B₁ B₂]
  have h0' : ∀ x, u₁ 0 x = u₂ 0 x := fun x => by
    rw [← hu₁e 0 ⟨le_rfl, hT.le⟩, ← hu₂e 0 ⟨le_rfl, hT.le⟩, h0]
  have K₁₂ : KeyProp k u₁ u₂ T := keyProp_congr hu₁e hu₂e H₁₂
  have K₂₁ : KeyProp k u₂ u₁ T := keyProp_congr hu₂e hu₁e H₂₁
  intro t ht x
  rw [hu₁e t (Ico_subset_Icc_self ht), hu₂e t (Ico_subset_Icc_self ht)]
  exact core k hT hu₁c hu₂c hlow₁ hlow₂ h0' K₁₂ K₂₁ t ht x

end Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
