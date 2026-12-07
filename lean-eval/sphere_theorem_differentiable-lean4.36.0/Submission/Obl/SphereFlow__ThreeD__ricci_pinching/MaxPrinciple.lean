import Mathlib

/-!
# Maximum principles on `[0, T) × K`, abstractly

`K` is a compact space and `u : ℝ → K → ℝ` is continuous on `[0, T) × K`.

* `max_principle`: if at every spatial maximum point (at a positive time) where `u` exceeds `C`
  the time derivative exists and is `≤ 0`, and `u ≤ C` at time `0`, then `u ≤ C` on `[0, T) × K`.
* `min_principle`: the same for minima.
* `min_principle_barrier`: a version for a (possibly non-differentiable) `u`, where at a spatial
  minimum with small negative value an upper barrier with controlled derivative is given; it
  gives `u ≥ 0` if `u > 0` at time `0`. The constant `κ` may depend on the time horizon `t₁`.

The proofs are the usual first-time arguments, after a perturbation (`- η t`, resp. `+ η e^{κ t}`).
-/

open Set

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

/-- If `f` has derivative `f'` at `t` and `f s ≤ f t` for `s` in a left neighbourhood of `t`,
then `0 ≤ f'`. -/
private theorem nonneg_of_hasDerivAt_of_le_left {f : ℝ → ℝ} {f' t a : ℝ}
    (hf : HasDerivAt f f' t) (hat : a < t) (h : ∀ s ∈ Ioo a t, f s ≤ f t) : 0 ≤ f' := by
  by_contra hneg
  push Not at hneg
  have hsl := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  have hev := (hsl.eventually (gt_mem_nhds hneg)).and (Ioo_mem_nhdsLT hat)
  obtain ⟨s, hs1, hs2⟩ := hev.exists
  rw [slope_def_field] at hs1
  have h3 := h s hs2
  have h4 : s - t < 0 := by linarith [hs2.2]
  have : 0 ≤ (f s - f t) / (s - t) := div_nonneg_of_nonpos (by linarith) h4.le
  linarith

/-- Continuity in time at interior times. -/
private theorem continuousAt_time {K : Type*} [TopologicalSpace K] {T : ℝ} {u : ℝ → K → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Ico 0 T ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Ioo 0 T) (x : K) : ContinuousAt (fun s => u s x) t := by
  have h1 : ContinuousAt (fun p : ℝ × K => u p.1 p.2) (t, x) :=
    hcont.continuousAt (prod_mem_nhds (Ico_mem_nhds_iff.mpr ht) Filter.univ_mem)
  exact h1.comp (f := fun s : ℝ => (s, x)) (continuous_id.prodMk continuous_const).continuousAt

theorem max_principle {K : Type*} [TopologicalSpace K] [CompactSpace K] (T : ℝ)
    (u : ℝ → K → ℝ)
    (hcont : ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Ico 0 T ×ˢ univ))
    (C : ℝ) (h0 : ∀ x, u 0 x ≤ C)
    (hmax : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, u t y ≤ u t x) → C < u t x →
      ∃ d, HasDerivAt (fun s => u s x) d t ∧ d ≤ 0) :
    ∀ t ∈ Ico 0 T, ∀ x, u t x ≤ C := by
  intro t₁ ht₁ x₁
  by_contra hcon
  push Not at hcon
  have ht₁pos : 0 < t₁ := by
    rcases ht₁.1.lt_or_eq with h | h
    · exact h
    · subst h; linarith [h0 x₁]
  -- the perturbation `- η t`
  obtain ⟨η, hηpos, hηC⟩ : ∃ η : ℝ, 0 < η ∧ C < u t₁ x₁ - η * t₁ := by
    refine ⟨(u t₁ x₁ - C) / (2 * t₁), by have := sub_pos.mpr hcon; positivity, ?_⟩
    have : (u t₁ x₁ - C) / (2 * t₁) * t₁ = (u t₁ x₁ - C) / 2 := by field_simp
    rw [this]; linarith
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = u t₁ x₁ - η * t₁ := ⟨_, rfl⟩
  rw [← hC'] at hηC
  have hsub : Icc 0 t₁ ×ˢ (univ : Set K) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono (Icc_subset_Ico_right ht₁.2) subset_rfl
  have hK : IsCompact (Icc 0 t₁ ×ˢ (univ : Set K)) := isCompact_Icc.prod isCompact_univ
  have hfcont : ContinuousOn (fun p : ℝ × K => u p.1 p.2 - η * p.1) (Icc 0 t₁ ×ˢ univ) :=
    (hcont.mono hsub).sub (continuousOn_const.mul continuous_fst.continuousOn)
  have hAclosed : IsClosed (Icc 0 t₁ ×ˢ univ ∩
      (fun p : ℝ × K => u p.1 p.2 - η * p.1) ⁻¹' Ici C') :=
    hfcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Ici
  have hAcpt := hK.of_isClosed_subset hAclosed inter_subset_left
  have hAne : (Icc 0 t₁ ×ˢ univ ∩
      (fun p : ℝ × K => u p.1 p.2 - η * p.1) ⁻¹' Ici C').Nonempty :=
    ⟨(t₁, x₁), ⟨⟨ht₁pos.le, le_rfl⟩, mem_univ _⟩, by simp [hC']⟩
  obtain ⟨⟨t, x⟩, hpA, hpmin⟩ := hAcpt.exists_isMinOn hAne continuous_fst.continuousOn
  rw [isMinOn_iff] at hpmin
  obtain ⟨⟨⟨ht0, htt₁⟩, -⟩, hpu⟩ := hpA
  simp only [mem_preimage, mem_Ici] at hpu
  -- `t > 0`
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have := h0 x
      simp only [mul_zero, sub_zero] at hpu
      linarith
  have htT : t ∈ Ioo 0 T := ⟨htpos, lt_of_le_of_lt htt₁ ht₁.2⟩
  -- before `t`, `u - η t` is below `C'`
  have hbelow : ∀ s ∈ Ico 0 t, ∀ y, u s y - η * s < C' := by
    intro s hs y
    by_contra hcon'
    push Not at hcon'
    have := hpmin (s, y) ⟨⟨⟨hs.1, hs.2.le.trans htt₁⟩, mem_univ _⟩, by
      simp only [mem_preimage, mem_Ici]; exact hcon'⟩
    simp only at this
    linarith [hs.2]
  -- at `t`, `u - η t ≤ C'` everywhere
  have hle : ∀ y, u t y - η * t ≤ C' := by
    intro y
    have hc : ContinuousAt (fun s => u s y - η * s) t :=
      (continuousAt_time hcont htT y).sub (continuousAt_const.mul continuousAt_id)
    refine le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
    filter_upwards [Ioo_mem_nhdsLT htpos] with s hs
    exact (hbelow s ⟨hs.1.le, hs.2⟩ y).le
  have heq : u t x - η * t = C' := le_antisymm (hle x) hpu
  have hxmax : ∀ y, u t y ≤ u t x := fun y => by linarith [hle y]
  have hCx : C < u t x := by nlinarith
  obtain ⟨d, hd, hd0⟩ := hmax t htT x hxmax hCx
  have hf : HasDerivAt (fun s => u s x - η * s) (d - η * 1) t :=
    hd.sub ((hasDerivAt_id t).const_mul η)
  have := nonneg_of_hasDerivAt_of_le_left hf htpos fun s hs => by
    rw [heq]
    exact (hbelow s ⟨hs.1.le, hs.2⟩ x).le
  linarith

theorem min_principle {K : Type*} [TopologicalSpace K] [CompactSpace K] (T : ℝ)
    (u : ℝ → K → ℝ)
    (hcont : ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Ico 0 T ×ˢ univ))
    (C : ℝ) (h0 : ∀ x, C ≤ u 0 x)
    (hmin : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, u t x ≤ u t y) → u t x < C →
      ∃ d, HasDerivAt (fun s => u s x) d t ∧ 0 ≤ d) :
    ∀ t ∈ Ico 0 T, ∀ x, C ≤ u t x := by
  have h := max_principle T (fun t x => -u t x) hcont.neg (-C) (fun x => neg_le_neg (h0 x))
    (fun t ht x hx hC => by
      obtain ⟨d, hd, hd0⟩ := hmin t ht x (fun y => neg_le_neg_iff.mp (hx y))
        (neg_lt_neg_iff.mp hC)
      exact ⟨-d, hd.neg, neg_nonpos.mpr hd0⟩)
  intro t ht x
  exact neg_le_neg_iff.mp (h t ht x)

theorem min_principle_barrier {K : Type*} [TopologicalSpace K] [CompactSpace K] (T : ℝ)
    (u : ℝ → K → ℝ)
    (hcont : ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Ico 0 T ×ˢ univ))
    (h0 : ∀ x, 0 < u 0 x)
    (hmin : ∀ t₁ ∈ Ioo 0 T, ∃ κ : ℝ, ∀ t ∈ Ioc 0 t₁, ∀ x, (∀ y, u t x ≤ u t y) →
      u t x < 0 → -1 ≤ u t x →
      ∃ φ : ℝ → ℝ, ∃ d : ℝ, (∀ s ∈ Ico 0 t, u s x ≤ φ s) ∧ φ t = u t x ∧
        HasDerivAt φ d t ∧ κ * u t x < d) :
    ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ u t x := by
  intro t₁ ht₁ x₁
  by_contra hcon
  push Not at hcon
  have ht₁pos : 0 < t₁ := by
    rcases ht₁.1.lt_or_eq with h | h
    · exact h
    · subst h; linarith [h0 x₁]
  obtain ⟨κ, hκ⟩ := hmin t₁ ⟨ht₁pos, ht₁.2⟩
  -- the barrier `- η e^{a t}`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = |κ| + 1 := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have haκ : κ < a := by rw [ha]; linarith [le_abs_self κ]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (-u t₁ x₁) 1 / 2 := ⟨_, rfl⟩
  have hmpos : 0 < m := by
    rw [hm]; have := lt_min (neg_pos.mpr hcon) one_pos; positivity
  have hmu : m < -u t₁ x₁ := by
    rw [hm]; have := min_le_left (-u t₁ x₁) 1; linarith [neg_pos.mpr hcon]
  have hm1 : m ≤ 1 := by
    rw [hm]; have := min_le_right (-u t₁ x₁) 1; linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = m / Real.exp (a * t₁) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  have hηt₁ : η * Real.exp (a * t₁) = m := by rw [hη]; field_simp
  have hηle : ∀ s ≤ t₁, η * Real.exp (a * s) ≤ m := by
    intro s hs
    rw [← hηt₁]
    gcongr
  have hsub : Icc 0 t₁ ×ˢ (univ : Set K) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono (Icc_subset_Ico_right ht₁.2) subset_rfl
  have hK : IsCompact (Icc 0 t₁ ×ˢ (univ : Set K)) := isCompact_Icc.prod isCompact_univ
  have hfcont : ContinuousOn (fun p : ℝ × K => u p.1 p.2 + η * Real.exp (a * p.1))
      (Icc 0 t₁ ×ˢ univ) := by
    refine (hcont.mono hsub).add (Continuous.continuousOn ?_)
    fun_prop
  have hAclosed : IsClosed (Icc 0 t₁ ×ˢ univ ∩
      (fun p : ℝ × K => u p.1 p.2 + η * Real.exp (a * p.1)) ⁻¹' Iic 0) :=
    hfcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Iic
  have hAcpt := hK.of_isClosed_subset hAclosed inter_subset_left
  have hAne : (Icc 0 t₁ ×ˢ univ ∩
      (fun p : ℝ × K => u p.1 p.2 + η * Real.exp (a * p.1)) ⁻¹' Iic 0).Nonempty := by
    refine ⟨(t₁, x₁), ⟨⟨ht₁pos.le, le_rfl⟩, mem_univ _⟩, ?_⟩
    simp only [mem_preimage, mem_Iic]
    rw [hηt₁]; linarith
  obtain ⟨⟨t, x⟩, hpA, hpmin⟩ := hAcpt.exists_isMinOn hAne continuous_fst.continuousOn
  rw [isMinOn_iff] at hpmin
  obtain ⟨⟨⟨ht0, htt₁⟩, -⟩, hpu⟩ := hpA
  simp only [mem_preimage, mem_Iic] at hpu
  -- `t > 0`
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have := h0 x
      have : 0 < η * Real.exp (a * 0) := by positivity
      linarith
  have htT : t ∈ Ioo 0 T := ⟨htpos, lt_of_le_of_lt htt₁ ht₁.2⟩
  -- before `t`, `u + η e^{a t}` is positive
  have habove : ∀ s ∈ Ico 0 t, ∀ y, 0 < u s y + η * Real.exp (a * s) := by
    intro s hs y
    by_contra hcon'
    push Not at hcon'
    have := hpmin (s, y) ⟨⟨⟨hs.1, hs.2.le.trans htt₁⟩, mem_univ _⟩, by
      simp only [mem_preimage, mem_Iic]; exact hcon'⟩
    simp only at this
    linarith [hs.2]
  -- at `t`, `u + η e^{a t} ≥ 0` everywhere
  have hge : ∀ y, 0 ≤ u t y + η * Real.exp (a * t) := by
    intro y
    have hc : ContinuousAt (fun s => u s y + η * Real.exp (a * s)) t :=
      (continuousAt_time hcont htT y).add (by fun_prop)
    refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
    filter_upwards [Ioo_mem_nhdsLT htpos] with s hs
    exact (habove s ⟨hs.1.le, hs.2⟩ y).le
  have heq : u t x = -(η * Real.exp (a * t)) := by linarith [hge x]
  have hxmin : ∀ y, u t x ≤ u t y := fun y => by linarith [hge y]
  have hexp : 0 < η * Real.exp (a * t) := by positivity
  have hneg : u t x < 0 := by linarith
  have hge1 : -1 ≤ u t x := by linarith [hηle t htt₁]
  obtain ⟨φ, d, hφle, hφt, hφd, hκd⟩ := hκ t ⟨htpos, htt₁⟩ x hxmin hneg hge1
  -- `ψ = φ + η e^{a s}` vanishes at `t` and is positive before
  have hψ : HasDerivAt (fun s => -(φ s + η * Real.exp (a * s)))
      (-(d + η * (Real.exp (a * t) * (a * 1)))) t :=
    (hφd.add (((hasDerivAt_id t).const_mul a).exp.const_mul η)).neg
  have h1 := nonneg_of_hasDerivAt_of_le_left hψ htpos fun s hs => by
    have h2 := hφle s ⟨hs.1.le, hs.2⟩
    have h3 := habove s ⟨hs.1.le, hs.2⟩ x
    rw [hφt, heq]
    linarith
  -- `d ≤ a u < κ u < d`
  have h4 : d ≤ a * u t x := by rw [heq]; nlinarith
  have h5 : a * u t x < κ * u t x := by nlinarith
  linarith

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
