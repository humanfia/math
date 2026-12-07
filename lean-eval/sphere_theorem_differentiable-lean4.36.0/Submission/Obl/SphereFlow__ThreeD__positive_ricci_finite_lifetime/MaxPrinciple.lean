import Mathlib

/-!
# The scalar maximum principle, abstractly

A function `S : ℝ → M → ℝ` on a compact space, continuous on `[0, ∞) × M`, positive at time `0`,
whose time derivative at every spatial minimum point (at positive times) is at least
`c * S²` with `c > 0`, cannot exist: comparison with the solution of `ψ' = (c/2) ψ²` forces
`S` to blow up in finite time.
-/

open Set

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

theorem maxPrinciple_contradiction {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    (S : ℝ → M → ℝ) (c : ℝ) (hc : 0 < c)
    (hcont : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (Ici 0 ×ˢ univ))
    (hpos : ∀ x, 0 < S 0 x)
    (hmin : ∀ t, 0 < t → ∀ x, (∀ y, S t x ≤ S t y) →
      ∃ d, HasDerivAt (fun s => S s x) d t ∧ c * S t x ^ 2 ≤ d) :
    False := by
  -- continuity of `S` in time at positive times
  have hcontAt : ∀ t, 0 < t → ∀ x, ContinuousAt (fun s => S s x) t := by
    intro t ht x
    have h1 : ContinuousAt (fun p : ℝ × M => S p.1 p.2) (t, x) :=
      hcont.continuousAt (prod_mem_nhds (Ici_mem_nhds ht) Filter.univ_mem)
    exact h1.comp (f := fun s : ℝ => (s, x)) (continuous_id.prodMk continuous_const).continuousAt
  -- the minimum of `S 0`
  have hcont0 : Continuous (fun x => S 0 x) :=
    hcont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨le_refl (0 : ℝ), mem_univ _⟩)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont0.continuousOn
  have hm₀pos : 0 < S 0 x₀ := hpos x₀
  have hm₀le : ∀ x, S 0 x₀ ≤ S 0 x := fun x => (isMinOn_iff.mp hx₀) x (mem_univ x)
  -- the comparison function `ψ t = 1 / (a - c/2 t)`, `a = 2 / m₀`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 / S 0 x₀ := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have ha_inv : a⁻¹ < S 0 x₀ := by rw [ha, inv_div]; linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 * a / c := ⟨_, rfl⟩
  have hsub : ∀ t₁ : ℝ, Icc 0 t₁ ×ˢ (univ : Set M) ⊆ Ici 0 ×ˢ univ :=
    fun t₁ => prod_mono Icc_subset_Ici_self subset_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hcont.mono (hsub T))
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (2 / a + |B|) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδa : δ < a := by
    rw [hδ, div_lt_iff₀ (by positivity)]
    have : a * (2 / a + |B|) = 2 + a * |B| := by field_simp
    rw [this]
    nlinarith [abs_nonneg B, hapos]
  have hδB : B < δ⁻¹ := by
    rw [hδ, one_div, inv_inv]
    have := le_abs_self B
    have : 0 < 2 / a := by positivity
    linarith
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, t₁ = 2 * (a - δ) / c := ⟨_, rfl⟩
  have ht₁pos : 0 < t₁ := by
    rw [ht₁]; apply div_pos _ hc; linarith
  have ht₁T : t₁ ≤ T := by
    rw [ht₁, hT]; apply div_le_div_of_nonneg_right _ hc.le; linarith
  have hden₁ : a - c / 2 * t₁ = δ := by rw [ht₁]; field_simp; ring
  have hden : ∀ t, t ≤ t₁ → δ ≤ a - c / 2 * t := by
    intro t ht
    have : c / 2 * t ≤ c / 2 * t₁ := by apply mul_le_mul_of_nonneg_left ht; positivity
    linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun t => (a - c / 2 * t)⁻¹ := ⟨_, rfl⟩
  have hψ0 : ψ 0 = a⁻¹ := by rw [hψ]; simp
  have hψt₁ : ψ t₁ = δ⁻¹ := by rw [hψ]; simp only; rw [hden₁]
  have hψpos : ∀ t, t ≤ t₁ → 0 < ψ t := fun t ht => by
    rw [hψ]; exact inv_pos.mpr (lt_of_lt_of_le hδpos (hden t ht))
  have hψderiv : ∀ t, t ≤ t₁ → HasDerivAt ψ (c / 2 * ψ t ^ 2) t := by
    intro t ht
    have hne : a - c / 2 * t ≠ 0 := (lt_of_lt_of_le hδpos (hden t ht)).ne'
    have h1 : HasDerivAt (fun s => a - c / 2 * s) (-(c / 2 * 1)) t :=
      ((hasDerivAt_id t).const_mul (c / 2)).const_sub a
    rw [hψ]
    refine (h1.inv hne).congr_deriv ?_
    simp only [neg_neg, mul_one, inv_pow, div_eq_mul_inv]
  -- the set of times where `S` is below `ψ`
  have hK : IsCompact (Icc 0 t₁ ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hψcont : ContinuousOn (fun p : ℝ × M => ψ p.1) (Icc 0 t₁ ×ˢ univ) := by
    intro p hp
    exact ((hψderiv p.1 hp.1.2).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have hfcont : ContinuousOn (fun p : ℝ × M => S p.1 p.2 - ψ p.1) (Icc 0 t₁ ×ˢ univ) :=
    (hcont.mono (hsub t₁)).sub hψcont
  have hAclosed : IsClosed (Icc 0 t₁ ×ˢ univ ∩ (fun p : ℝ × M => S p.1 p.2 - ψ p.1) ⁻¹' Iic 0) :=
    hfcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Iic
  have hAcpt := hK.of_isClosed_subset hAclosed inter_subset_left
  obtain ⟨x₁⟩ := ‹Nonempty M›
  have hAne : (Icc 0 t₁ ×ˢ univ ∩ (fun p : ℝ × M => S p.1 p.2 - ψ p.1) ⁻¹' Iic 0).Nonempty := by
    refine ⟨(t₁, x₁), ⟨⟨ht₁pos.le, le_rfl⟩, mem_univ _⟩, ?_⟩
    have h1 := hB (t₁, x₁) ⟨⟨ht₁pos.le, ht₁T⟩, mem_univ _⟩
    rw [Real.norm_eq_abs] at h1
    simp only [mem_preimage, mem_Iic, sub_nonpos]
    rw [hψt₁]
    linarith [le_abs_self (S t₁ x₁)]
  obtain ⟨⟨t, x⟩, hpA, hpmin⟩ := hAcpt.exists_isMinOn hAne continuous_fst.continuousOn
  rw [isMinOn_iff] at hpmin
  obtain ⟨⟨⟨ht0, htt₁⟩, -⟩, hpS⟩ := hpA
  simp only [mem_preimage, mem_Iic, sub_nonpos] at hpS
  -- `t > 0`
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      rw [hψ0] at hpS
      linarith [hm₀le x]
  -- before `t`, `S` is above `ψ`
  have hbelow : ∀ s ∈ Ioo 0 t, ∀ y, ψ s < S s y := by
    intro s hs y
    by_contra hcon
    push Not at hcon
    have := hpmin (s, y) ⟨⟨⟨hs.1.le, hs.2.le.trans htt₁⟩, mem_univ _⟩, by
      simp only [mem_preimage, mem_Iic, sub_nonpos]; exact hcon⟩
    simp only at this
    linarith [hs.2]
  -- at `t`, `S` is above `ψ` everywhere
  have hψcontAt : ContinuousAt ψ t := (hψderiv t htt₁).continuousAt
  have hge : ∀ y, ψ t ≤ S t y := by
    intro y
    have h1 : Filter.Tendsto ψ (nhdsWithin t (Iio t)) (nhds (ψ t)) :=
      hψcontAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun s => S s y) (nhdsWithin t (Iio t)) (nhds (S t y)) :=
      (hcontAt t htpos y).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [Ioo_mem_nhdsLT htpos] with s hs
    exact (hbelow s hs y).le
  have hxmin : ∀ y, S t x ≤ S t y := fun y => hpS.trans (hge y)
  have heq : S t x = ψ t := le_antisymm hpS (hge x)
  obtain ⟨d, hd, hcd⟩ := hmin t htpos x hxmin
  have hf : HasDerivAt (fun s => S s x - ψ s) (d - c / 2 * ψ t ^ 2) t := hd.sub (hψderiv t htt₁)
  have hψtpos := hψpos t htt₁
  have hDpos : 0 < d - c / 2 * ψ t ^ 2 := by
    rw [heq] at hcd
    have : 0 < c / 2 * ψ t ^ 2 := by positivity
    linarith
  have hsl := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  have hev := (hsl.eventually (lt_mem_nhds hDpos)).and (Ioo_mem_nhdsLT htpos)
  obtain ⟨s, hs1, hs2⟩ := hev.exists
  rw [slope_def_field] at hs1
  have h3 : 0 < S s x - ψ s := sub_pos.mpr (hbelow s hs2 x)
  have h4 : s - t < 0 := by linarith [hs2.2]
  have h5 : 0 < S s x - ψ s - (S t x - ψ t) := by rw [heq]; linarith
  have := div_neg_of_pos_of_neg h5 h4
  linarith

end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
