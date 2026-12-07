import Mathlib

/-!
# Barrier arguments for spatial extrema of a function on `[a, b] × M`, `M` compact
-/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

theorem lower_barrier {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (S : ℝ → M → ℝ) (ψ ψ' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hS : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (Icc a b ×ˢ univ))
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (h0 : ∀ x, ψ a < S a x)
    (htouch : ∀ t ∈ Ioc a b, ∀ x, (∀ y, S t x ≤ S t y) → S t x = ψ t →
      ∃ d, HasDerivAt (fun s => S s x) d t ∧ ψ' t < d) :
    ∀ t ∈ Icc a b, ∀ x, ψ t < S t x := by
  -- (`a ≤ b` is not needed: otherwise `Icc a b` is empty)
  have _ : a ≤ b := hab
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, ht₀, x₀, hx₀⟩ := hcon
  -- the set where `S` is below `ψ`
  have hK : IsCompact (Icc a b ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hψcont : ContinuousOn (fun p : ℝ × M => ψ p.1) (Icc a b ×ˢ univ) := by
    intro p hp
    exact ((hψ p.1 hp.1).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have hfcont : ContinuousOn (fun p : ℝ × M => S p.1 p.2 - ψ p.1) (Icc a b ×ˢ univ) :=
    hS.sub hψcont
  have hAclosed : IsClosed (Icc a b ×ˢ univ ∩ (fun p : ℝ × M => S p.1 p.2 - ψ p.1) ⁻¹' Iic 0) :=
    hfcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_univ) isClosed_Iic
  have hAcpt := hK.of_isClosed_subset hAclosed inter_subset_left
  have hAne : (Icc a b ×ˢ univ ∩ (fun p : ℝ × M => S p.1 p.2 - ψ p.1) ⁻¹' Iic 0).Nonempty := by
    refine ⟨(t₀, x₀), ⟨ht₀, mem_univ _⟩, ?_⟩
    simp only [mem_preimage, mem_Iic, sub_nonpos]
    exact hx₀
  -- its first time
  obtain ⟨⟨t, x⟩, hpA, hpmin⟩ := hAcpt.exists_isMinOn hAne continuous_fst.continuousOn
  rw [isMinOn_iff] at hpmin
  obtain ⟨⟨⟨hat, htb⟩, -⟩, hpS⟩ := hpA
  simp only [mem_preimage, mem_Iic, sub_nonpos] at hpS
  have hat' : a < t := by
    rcases hat.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      linarith [h0 x]
  -- before `t`, `S` is above `ψ`
  have hbelow : ∀ s ∈ Ico a t, ∀ y, ψ s < S s y := by
    intro s hs y
    by_contra hcon
    push Not at hcon
    have := hpmin (s, y) ⟨⟨⟨hs.1, hs.2.le.trans htb⟩, mem_univ _⟩, by
      simp only [mem_preimage, mem_Iic, sub_nonpos]; exact hcon⟩
    simp only at this
    linarith [hs.2]
  -- at `t`, `S` is above `ψ` everywhere
  have hmem : Icc a b ∈ 𝓝[<] t :=
    mem_of_superset (Ioo_mem_nhdsLT hat') (fun s hs => ⟨hs.1.le, hs.2.le.trans htb⟩)
  have hcontAt : ∀ y, ContinuousWithinAt (fun s => S s y) (Icc a b) t := by
    intro y
    have h1 : ContinuousWithinAt (fun p : ℝ × M => S p.1 p.2) (Icc a b ×ˢ univ) (t, y) :=
      hS (t, y) ⟨⟨hat, htb⟩, mem_univ _⟩
    exact h1.comp (f := fun s : ℝ => (s, y))
      (continuous_id.prodMk continuous_const).continuousWithinAt
      (fun s hs => ⟨hs, mem_univ _⟩)
  have hψcontAt : ContinuousAt ψ t := (hψ t ⟨hat, htb⟩).continuousAt
  have hge : ∀ y, ψ t ≤ S t y := by
    intro y
    have h1 : Tendsto ψ (𝓝[<] t) (𝓝 (ψ t)) :=
      hψcontAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => S s y) (𝓝[<] t) (𝓝 (S t y)) :=
      ((hcontAt y).mono_of_mem_nhdsWithin hmem).tendsto
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [Ioo_mem_nhdsLT hat'] with s hs
    exact (hbelow s ⟨hs.1.le, hs.2⟩ y).le
  have hxmin : ∀ y, S t x ≤ S t y := fun y => hpS.trans (hge y)
  have heq : S t x = ψ t := le_antisymm hpS (hge x)
  obtain ⟨d, hd, hcd⟩ := htouch t ⟨hat', htb⟩ x hxmin heq
  -- the left difference quotients of `S · x - ψ` contradict the positive derivative
  have hf : HasDerivAt (fun s => S s x - ψ s) (d - ψ' t) t := hd.sub (hψ t ⟨hat, htb⟩)
  have hDpos : 0 < d - ψ' t := by linarith
  have hsl := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  have hev := (hsl.eventually (lt_mem_nhds hDpos)).and (Ioo_mem_nhdsLT hat')
  obtain ⟨s, hs1, hs2⟩ := hev.exists
  rw [slope_def_field] at hs1
  have h3 : 0 < S s x - ψ s := sub_pos.mpr (hbelow s ⟨hs2.1.le, hs2.2⟩ x)
  have h4 : s - t < 0 := by linarith [hs2.2]
  have h5 : 0 < S s x - ψ s - (S t x - ψ t) := by rw [heq]; linarith
  have := div_neg_of_pos_of_neg h5 h4
  linarith

theorem upper_barrier {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (S : ℝ → M → ℝ) (ψ ψ' : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hS : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (Icc a b ×ˢ univ))
    (hψ : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (h0 : ∀ x, S a x < ψ a)
    (htouch : ∀ t ∈ Ioc a b, ∀ x, (∀ y, S t y ≤ S t x) → S t x = ψ t →
      ∃ d, HasDerivAt (fun s => S s x) d t ∧ d < ψ' t) :
    ∀ t ∈ Icc a b, ∀ x, S t x < ψ t := by
  intro t ht x
  have key := lower_barrier (fun t x => -S t x) (fun t => -ψ t) (fun t => -ψ' t) hab
    hS.neg (fun t ht => (hψ t ht).neg) (fun x => neg_lt_neg (h0 x))
    (by
      intro t ht x hmin heq
      obtain ⟨d, hd, hlt⟩ := htouch t ht x (fun y => neg_le_neg_iff.mp (hmin y))
        (neg_inj.mp heq)
      exact ⟨-d, hd.neg, neg_lt_neg hlt⟩) t ht x
  exact neg_lt_neg_iff.mp key

theorem exists_le_extinction_of_min_evolution {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [Nonempty M] (S : ℝ → M → ℝ) {T : ℝ}
    (hS : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (Ico 0 T ×ˢ univ))
    (hmin : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, S t x ≤ S t y) →
      ∃ d, HasDerivAt (fun s => S s x) d t ∧ (2 / 3 : ℝ) * S t x ^ 2 ≤ d) :
    ∀ t ∈ Ioo 0 T, ∃ x, S t x ≤ 3 / (2 * (T - t)) := by
  intro t₁ ht₁
  by_contra hcon
  push Not at hcon
  have hD : 0 < T - t₁ := sub_pos.mpr ht₁.2
  -- the spatial minimum at time `t₁`
  have hcont₁ : Continuous (fun x => S t₁ x) :=
    hS.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨ht₁.1.le, ht₁.2⟩, mem_univ _⟩)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont₁.continuousOn
  have hm_le : ∀ x, S t₁ x₀ ≤ S t₁ x := fun x => (isMinOn_iff.mp hx₀) x (mem_univ x)
  obtain ⟨m, hm⟩ : ∃ m, m = S t₁ x₀ := ⟨_, rfl⟩
  have hm32 : 3 / 2 < m * (T - t₁) := by
    have h := hcon x₀
    rw [← hm, div_lt_iff₀ (by positivity)] at h
    linarith
  have hmpos : 0 < m := by
    by_contra h
    push Not at h
    nlinarith
  -- the parameters of the barrier
  obtain ⟨q, hq⟩ : ∃ q, q = m * (T - t₁) := ⟨_, rfl⟩
  have hq32 : 3 / 2 < q := hq ▸ hm32
  have hqpos : 0 < q := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / (2 * q) + 1 / 3 := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have ha23 : a < 2 / 3 := by
    have : 1 / (2 * q) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [ha]; linarith
  have haq : 1 < a * q := by
    have : a * q = 1 / 2 + q / 3 := by rw [ha]; field_simp
    rw [this]; linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (1 / (a * m) + (T - t₁)) / 2 := ⟨_, rfl⟩
  have ham : 0 < 1 / (a * m) := by positivity
  have hepos : 0 < e := by rw [he]; linarith
  have heD : e < T - t₁ := by
    have : 1 / (a * m) < T - t₁ := by
      rw [div_lt_iff₀ (by positivity)]
      calc 1 < a * q := haq
        _ = (T - t₁) * (a * m) := by rw [hq]; ring
    rw [he]; linarith
  have haem : 1 < a * e * m := by
    have : a * e * m = (1 + a * q) / 2 := by
      rw [he, hq]; field_simp
    rw [this]; linarith
  -- the barrier `ψ t = 1 / (a (t₁ + e - t))`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun t => (a * (t₁ + e - t))⁻¹ := ⟨_, rfl⟩
  have hψpos : ∀ t, t < t₁ + e → 0 < ψ t := by
    intro t ht
    rw [hψ]
    have : 0 < t₁ + e - t := by linarith
    positivity
  have hψderiv : ∀ t, t < t₁ + e → HasDerivAt ψ (a * ψ t ^ 2) t := by
    intro t ht
    have hne : a * (t₁ + e - t) ≠ 0 := by
      have : 0 < t₁ + e - t := by linarith
      positivity
    have h1 : HasDerivAt (fun s => a * (t₁ + e - s)) (a * (-1)) t :=
      ((hasDerivAt_id' t).const_sub (t₁ + e)).const_mul a
    rw [hψ]
    refine (h1.inv hne).congr_deriv ?_
    rw [inv_pow]
    ring
  have hψt₁ : ψ t₁ < m := by
    have h1 : ψ t₁ = 1 / (a * e) := by rw [hψ, one_div]; ring_nf
    rw [h1, div_lt_iff₀ (by positivity)]
    linarith
  -- a bound for `S` on `[t₁, t₁ + e] × M`
  have hsub : ∀ b, b ≤ t₁ + e → Icc t₁ b ×ˢ (univ : Set M) ⊆ Ico 0 T ×ˢ univ := by
    intro b hb p hp
    exact ⟨⟨ht₁.1.le.trans hp.1.1, by linarith [hp.1.2]⟩, mem_univ _⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (hS.mono (hsub (t₁ + e) le_rfl))
  -- the time `b` where `ψ` exceeds the bound
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (e / 2) (1 / (a * (|B| + 1))) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]; exact lt_min (by linarith) (by positivity)
  have hδe : δ ≤ e / 2 := hδ ▸ min_le_left _ _
  have hδB : δ ≤ 1 / (a * (|B| + 1)) := hδ ▸ min_le_right _ _
  have hb₁ : t₁ ≤ t₁ + e - δ := by linarith
  have hb₂ : t₁ + e - δ < t₁ + e := by linarith
  have hψb : |B| + 1 ≤ ψ (t₁ + e - δ) := by
    have h1 : ψ (t₁ + e - δ) = (a * δ)⁻¹ := by rw [hψ]; ring_nf
    rw [h1, le_inv_comm₀ (by positivity) (by positivity)]
    calc a * δ ≤ a * (1 / (a * (|B| + 1))) := mul_le_mul_of_nonneg_left hδB hapos.le
      _ = (|B| + 1)⁻¹ := by field_simp
  -- the barrier argument on `[t₁, t₁ + e - δ]`
  have key := lower_barrier S ψ (fun t => a * ψ t ^ 2) hb₁
    (hS.mono (hsub _ hb₂.le))
    (fun t ht => hψderiv t (lt_of_le_of_lt ht.2 hb₂))
    (fun x => lt_of_lt_of_le hψt₁ (hm ▸ hm_le x))
    (by
      intro t ht x hxmin heq
      have htT : t ∈ Ioo 0 T := ⟨by linarith [ht₁.1, ht.1], by linarith [ht.2]⟩
      obtain ⟨d, hd, hdle⟩ := hmin t htT x hxmin
      refine ⟨d, hd, ?_⟩
      have hψp := hψpos t (by linarith [ht.2])
      rw [heq] at hdle
      have : a * ψ t ^ 2 < 2 / 3 * ψ t ^ 2 := mul_lt_mul_of_pos_right ha23 (by positivity)
      show a * ψ t ^ 2 < d
      linarith)
    (t₁ + e - δ) ⟨hb₁, le_rfl⟩ x₀
  have hBb := hB (t₁ + e - δ, x₀) ⟨⟨hb₁, hb₂.le⟩, mem_univ _⟩
  simp only [Real.norm_eq_abs] at hBb
  linarith [le_abs_self (S (t₁ + e - δ) x₀), le_abs_self B]

theorem exists_ge_of_max_evolution {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [Nonempty M] (S : ℝ → M → ℝ) {T t₀ K α : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ < T)
    (hK : 0 ≤ K) (hα : 0 < α)
    (hS : ContinuousOn (fun p : ℝ × M => S p.1 p.2) (Ico 0 T ×ˢ univ))
    (hmax : ∀ t ∈ Ioo t₀ T, ∀ x, (∀ y, S t y ≤ S t x) →
      ∃ d, HasDerivAt (fun s => S s x) d t ∧ d ≤ (2 / 3 + K * (T - t) ^ α) * S t x ^ 2)
    (hblow : ∀ B : ℝ, ∃ t' ∈ Ico 0 T, ∀ t ∈ Ico t' T, ∀ x, B < S t x) :
    ∀ t ∈ Ioo t₀ T, ∃ x,
      1 / ((2 / 3) * (T - t) + (K / (1 + α) + 1) * (T - t) ^ (1 + α)) ≤ S t x := by
  -- (`t₀ < T` is not needed: it follows from `t ∈ Ioo t₀ T`)
  have _ : t₀ < T := ht₀T
  intro t₁ ht₁
  by_contra hcon
  push Not at hcon
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = K / (1 + α) + 1 := ⟨_, rfl⟩
  rw [← hκ] at hcon
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hκα : κ * (1 + α) = K + (1 + α) := by
    rw [hκ]; field_simp
  have hD : 0 < T - t₁ := sub_pos.mpr ht₁.2
  have ht₁0 : 0 ≤ t₁ := ht₀.trans ht₁.1.le
  -- the spatial maximum at time `t₁`
  have hcont₁ : Continuous (fun x => S t₁ x) :=
    hS.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨ht₁0, ht₁.2⟩, mem_univ _⟩)
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont₁.continuousOn
  have hMx : ∀ x, S t₁ x ≤ S t₁ x₁ := fun x => (isMaxOn_iff.mp hx₁) x (mem_univ x)
  -- the shift `c > 0`
  have hcontc : Continuous
      (fun c : ℝ => (2 / 3) * (T + c - t₁) + κ * (T + c - t₁) ^ (1 + α)) := by
    have hr := Real.continuous_rpow_const (q := 1 + α) (by linarith)
    have hv : Continuous (fun c : ℝ => T + c - t₁) :=
      (continuous_const.add continuous_id).sub continuous_const
    exact (continuous_const.mul hv).add (continuous_const.mul (hr.comp hv))
  have hu0 : 0 < (2 / 3) * (T - t₁) + κ * (T - t₁) ^ (1 + α) := by
    have := Real.rpow_pos_of_pos hD (1 + α)
    positivity
  have hlim : Tendsto (fun c : ℝ => 1 / ((2 / 3) * (T + c - t₁) + κ * (T + c - t₁) ^ (1 + α)))
      (𝓝[>] 0) (𝓝 (1 / ((2 / 3) * (T - t₁) + κ * (T - t₁) ^ (1 + α)))) := by
    have h1 : ContinuousAt
        (fun c : ℝ => 1 / ((2 / 3) * (T + c - t₁) + κ * (T + c - t₁) ^ (1 + α))) 0 :=
      continuousAt_const.div
        (g := fun c : ℝ => (2 / 3) * (T + c - t₁) + κ * (T + c - t₁) ^ (1 + α))
        hcontc.continuousAt (by simpa using hu0.ne')
    have h2 := h1.tendsto
    simp only [add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨c, hc1, hc⟩ := ((hlim.eventually (lt_mem_nhds (hcon x₁))).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hc : 0 < c := hc
  -- the barrier `ψ t = 1 / ((2/3) (T + c - t) + κ (T + c - t) ^ (1 + α))`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ,
      ψ = fun t => ((2 / 3) * (T + c - t) + κ * (T + c - t) ^ (1 + α))⁻¹ := ⟨_, rfl⟩
  have hu_lb : ∀ t, t ≤ T → (2 / 3) * c ≤ (2 / 3) * (T + c - t) + κ * (T + c - t) ^ (1 + α) := by
    intro t ht
    have h1 : 0 ≤ κ * (T + c - t) ^ (1 + α) :=
      mul_nonneg hκpos.le (Real.rpow_nonneg (by linarith) _)
    nlinarith
  have hψpos : ∀ t, t ≤ T → 0 < ψ t := by
    intro t ht
    rw [hψ]
    have := hu_lb t ht
    have : 0 < (2 / 3) * c := by positivity
    exact inv_pos.mpr (by linarith)
  have hψle : ∀ t, t ≤ T → ψ t ≤ ((2 / 3) * c)⁻¹ := by
    intro t ht
    rw [hψ]
    exact inv_anti₀ (by positivity) (hu_lb t ht)
  have hψderiv : ∀ t, t ≤ T →
      HasDerivAt ψ ((2 / 3 + κ * (1 + α) * (T + c - t) ^ α) * ψ t ^ 2) t := by
    intro t ht
    have hv : 0 < T + c - t := by linarith
    have hne : (2 / 3) * (T + c - t) + κ * (T + c - t) ^ (1 + α) ≠ 0 := by
      have := hu_lb t ht
      have : 0 < (2 / 3) * c := by positivity
      linarith
    have h1 : HasDerivAt (fun s => T + c - s) (-1) t := (hasDerivAt_id' t).const_sub (T + c)
    have h2 : HasDerivAt (fun s => (2 / 3) * (T + c - s) + κ * (T + c - s) ^ (1 + α))
        ((2 / 3) * (-1) + κ * ((-1) * (1 + α) * (T + c - t) ^ (1 + α - 1))) t :=
      (h1.const_mul (2 / 3)).add ((h1.rpow_const (Or.inl hv.ne')).const_mul κ)
    rw [hψ]
    refine (h2.inv hne).congr_deriv ?_
    rw [add_sub_cancel_left, inv_pow]
    ring
  -- below the barrier up to every time `t < T`
  have hbelow : ∀ t ∈ Ico t₁ T, ∀ x, S t x < ψ t := by
    intro t ht x
    refine upper_barrier S ψ (fun s => (2 / 3 + κ * (1 + α) * (T + c - s) ^ α) * ψ s ^ 2) ht.1
      (hS.mono ?_) (fun s hs => hψderiv s (by linarith [hs.2, ht.2])) ?_ ?_ t ⟨ht.1, le_rfl⟩ x
    · intro p hp
      exact ⟨⟨ht₁0.trans hp.1.1, lt_of_le_of_lt hp.1.2 ht.2⟩, mem_univ _⟩
    · intro y
      have h1 : ψ t₁ = 1 / ((2 / 3) * (T + c - t₁) + κ * (T + c - t₁) ^ (1 + α)) := by
        rw [hψ, one_div]
      rw [h1]
      exact lt_of_le_of_lt (hMx y) hc1
    · intro s hs y hymax heq
      have hsT : s ∈ Ioo t₀ T := ⟨by linarith [ht₁.1, hs.1], by linarith [hs.2, ht.2]⟩
      obtain ⟨d, hd, hdle⟩ := hmax s hsT y hymax
      refine ⟨d, hd, ?_⟩
      have hψp := hψpos s (by linarith [hs.2, ht.2])
      rw [heq] at hdle
      have hTs : 0 ≤ T - s := by linarith [hs.2, ht.2]
      have h1 : (T - s) ^ α ≤ (T + c - s) ^ α := Real.rpow_le_rpow hTs (by linarith) hα.le
      have h2 : 0 < (T + c - s) ^ α := Real.rpow_pos_of_pos (by linarith) _
      have h3 : 2 / 3 + K * (T - s) ^ α < 2 / 3 + κ * (1 + α) * (T + c - s) ^ α := by
        rw [hκα]
        have := mul_le_mul_of_nonneg_left h1 hK
        nlinarith
      have h4 := mul_lt_mul_of_pos_right h3 (by positivity : 0 < ψ s ^ 2)
      show d < (2 / 3 + κ * (1 + α) * (T + c - s) ^ α) * ψ s ^ 2
      linarith
  -- contradiction with the blow-up
  obtain ⟨t', ht', hbl⟩ := hblow ((2 / 3) * c)⁻¹
  obtain ⟨x⟩ := ‹Nonempty M›
  have htT : max t₁ t' < T := max_lt ht₁.2 ht'.2
  have h1 := hbl (max t₁ t') ⟨le_max_right _ _, htT⟩ x
  have h2 := hbelow (max t₁ t') ⟨le_max_left _ _, htT⟩ x
  have h3 := hψle (max t₁ t') htT.le
  linarith

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
