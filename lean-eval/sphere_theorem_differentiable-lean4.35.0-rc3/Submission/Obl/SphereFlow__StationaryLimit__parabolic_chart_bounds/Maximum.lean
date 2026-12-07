import Mathlib

/-!
# Compact maximum arguments for Bernstein estimates

The constants in these lemmas do not depend on the length or location of the
time interval. The spatial differential inequality is an explicit hypothesis
at spatial maxima; the lemmas here only perform the time maximum argument.
-/

open Set Filter Topology

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

/-- At a maximum on a closed time interval, after its left endpoint, the
time derivative is nonnegative. This includes a maximum at the right endpoint. -/
theorem time_deriv_nonneg_at_max {f : ℝ → ℝ} {a b t v : ℝ}
    (ht : t ∈ Ioc a b) (hmax : IsMaxOn f (Icc a b) t)
    (hder : HasDerivAt f v t) : 0 ≤ v := by
  have hcone : a - t ∈ posTangentConeAt (Icc a b) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset ⟨ht.1.le, ht.2⟩ ⟨le_rfl, ht.1.le.trans ht.2⟩)
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hder.hasDerivWithinAt hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  nlinarith [ht.1]

/-- A compact maximum principle phrased directly in terms of strict negativity
of the time derivative at a spatial maximum above a barrier. -/
theorem compact_maximum_barrier {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {u : ℝ → X → ℝ} {a b R : ℝ}
    (hc : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc a b ×ˢ K))
    (hi : ∀ x ∈ K, u a x ≤ R)
    (hneg : ∀ t ∈ Ioc a b, ∀ x ∈ K, IsMaxOn (u t) K x → R < u t x →
      ∃ v, HasDerivAt (fun s => u s x) v t ∧ v < 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ K, u t x ≤ R := by
  intro t ht x hx
  obtain ⟨⟨s, y⟩, hsy, hmax⟩ :=
    (isCompact_Icc.prod hK).exists_isMaxOn ⟨(t, x), ht, hx⟩ hc
  have hbound : ∀ τ ∈ Icc a b, ∀ z ∈ K, u τ z ≤ u s y :=
    fun τ hτ z hz => isMaxOn_iff.mp hmax (τ, z) ⟨hτ, hz⟩
  refine (hbound t ht x hx).trans ?_
  by_contra h
  have hR : R < u s y := lt_of_not_ge h
  have ha : a < s := by
    rcases eq_or_lt_of_le hsy.1.1 with he | he
    · have := hi y hsy.2
      rw [he] at this
      exact False.elim (not_lt_of_ge this hR)
    · exact he
  have hsp : IsMaxOn (u s) K y :=
    isMaxOn_iff.mpr fun z hz => hbound s hsy.1 z hz
  obtain ⟨v, hv, hvneg⟩ := hneg s ⟨ha, hsy.1.2⟩ y hsy.2 hsp hR
  have htm : IsMaxOn (fun τ => u τ y) (Icc a b) s :=
    isMaxOn_iff.mpr fun τ hτ => hbound τ hτ y hsy.2
  exact not_lt_of_ge (time_deriv_nonneg_at_max ⟨ha, hsy.1.2⟩ htm hv) hvneg

/-- A convenient constant barrier for a negative quadratic reaction term. -/
theorem quadratic_negative {A B c r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hr : max 1 ((A + B + 1) / c) < r) : A + B * r - c * r ^ 2 < 0 := by
  have hr1 : 1 < r := (le_max_left _ _).trans_lt hr
  have hrc : A + B + 1 < c * r := by
    have := (le_max_right 1 ((A + B + 1) / c)).trans_lt hr
    exact (div_lt_iff₀ hc).mp this |>.trans_eq (mul_comm r c)
  have hm := mul_lt_mul_of_pos_right hrc (by linarith : 0 < r)
  nlinarith [mul_nonneg hA (show 0 ≤ r - 1 by linarith)]

/-- Quadratic damping at spatial maxima gives a bound throughout a compact
cylinder, independent of the cylinder's duration. -/
theorem compact_quadratic_bound {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {u : ℝ → X → ℝ} {a b A B c : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc a b ×ˢ K))
    (hi : ∀ x ∈ K, u a x ≤ max 1 ((A + B + 1) / c))
    (hevol : ∀ t ∈ Ioc a b, ∀ x ∈ K, IsMaxOn (u t) K x → 0 < u t x →
      ∃ v, HasDerivAt (fun s => u s x) v t ∧ v ≤ A + B * u t x - c * (u t x) ^ 2) :
    ∀ t ∈ Icc a b, ∀ x ∈ K, u t x ≤ max 1 ((A + B + 1) / c) := by
  apply compact_maximum_barrier hK hu hi
  intro t ht x hx hmax hR
  have hpos : 0 < u t x := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hR)
  obtain ⟨v, hv, hvle⟩ := hevol t ht x hx hmax hpos
  exact ⟨v, hv, hvle.trans_lt (quadratic_negative hA hB hc hR)⟩


/-- A time weight removes dependence on the initial value. The spatial weight
`η` allows the inequality arising from a cutoff to be used without division
at its zero set. -/
theorem compact_bernstein_smoothing {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {u : ℝ → X → ℝ} {η : X → ℝ}
    {a b A B c : ℝ} (hab : b ≤ a + 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hη : ∀ x ∈ K, 0 ≤ η x ∧ η x ≤ 1)
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc a b ×ˢ K))
    (hevol : ∀ t ∈ Ioc a b, ∀ x ∈ K, IsMaxOn (u t) K x → 0 < u t x →
      ∃ v, HasDerivAt (fun s => u s x) v t ∧
        η x * v ≤ A + B * u t x - c * (u t x) ^ 2) :
    ∀ t ∈ Icc a b, ∀ x ∈ K,
      (t - a) * u t x ≤ max 1 ((A + (B + 1) + 1) / c) := by
  let R := max 1 ((A + (B + 1) + 1) / c)
  apply compact_maximum_barrier hK
    (((continuous_fst.sub continuous_const).continuousOn).mul hu)
  · intro x hx
    simpa only [sub_self, zero_mul] using
      (show (0 : ℝ) ≤ R from zero_le_one.trans (le_max_left _ _))
  · intro t ht x hx hmax hR
    have hτ : 0 < t - a := sub_pos.mpr ht.1
    have hτ1 : t - a ≤ 1 := by linarith [ht.2]
    have hu0 : 0 < u t x := by
      have hr0 : 0 < (t - a) * u t x :=
        lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR.le)
      exact (mul_pos_iff.mp hr0).resolve_right (by intro h; linarith [h.1]) |>.2
    have hsp : IsMaxOn (u t) K x := by
      apply isMaxOn_iff.mpr
      intro y hy
      exact (mul_le_mul_iff_right₀ hτ).mp (isMaxOn_iff.mp hmax y hy)
    obtain ⟨v, hv, hve⟩ := hevol t ht x hx hsp hu0
    let V := u t x + (t - a) * v
    have hV : HasDerivAt (fun s => (s - a) * u s x) V t := by
      convert! (((hasDerivAt_id t).sub_const a).mul hv) using 1 <;> simp [V]
    refine ⟨V, hV, ?_⟩
    have hneg := quadratic_negative hA (show 0 ≤ B + 1 by linarith) hc hR
    have hbound : (t - a) * η x * V ≤
        A + (B + 1) * ((t - a) * u t x) - c * ((t - a) * u t x) ^ 2 := by
      have hscaled := mul_le_mul_of_nonneg_left hve (sq_nonneg (t - a))
      have ha2 : (t - a) ^ 2 * A ≤ A := by
        nlinarith [mul_nonneg hA (show 0 ≤ 1 - (t - a) ^ 2 by nlinarith)]
      have hb2 : (t - a) ^ 2 * B * u t x ≤ B * ((t - a) * u t x) := by
        have hmul := mul_nonneg (show 0 ≤ (t - a) * B * u t x by positivity)
          (show 0 ≤ 1 - (t - a) by linarith)
        nlinarith
      have heta : η x * ((t - a) * u t x) ≤ (t - a) * u t x := by
        exact mul_le_of_le_one_left (by positivity) (hη x hx).2
      dsimp [V]
      nlinarith
    have hproduct : (t - a) * η x * V < 0 := hbound.trans_lt hneg
    by_contra h
    have hV0 : 0 ≤ V := le_of_not_gt h
    have : 0 ≤ (t - a) * η x * V := mul_nonneg
      (mul_nonneg hτ.le (hη x hx).1) hV0
    linarith

/-- Sliding a half-unit time interval yields an estimate uniform for all
`t ≥ 1`, without a bound on `u` near the initial time. -/
theorem uniform_bernstein_bound {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {u : ℝ → X → ℝ} {η : X → ℝ}
    {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (hη : ∀ x ∈ K, 0 ≤ η x ∧ η x ≤ 1)
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Ioi 0 ×ˢ K))
    (hevol : ∀ t : ℝ, 0 < t → ∀ x ∈ K, IsMaxOn (u t) K x → 0 < u t x →
      ∃ v, HasDerivAt (fun s => u s x) v t ∧
        η x * v ≤ A + B * u t x - c * (u t x) ^ 2) :
    ∀ t : ℝ, 1 ≤ t → ∀ x ∈ K,
      u t x ≤ 2 * max 1 ((A + (B + 1) + 1) / c) := by
  intro t ht x hx
  have htime : ∀ s ∈ Icc (t - 1 / 2) t, 0 < s := by
    intro s hs
    linarith [hs.1]
  have hcont : ContinuousOn (fun p : ℝ × X => u p.1 p.2)
      (Icc (t - 1 / 2) t ×ˢ K) :=
    hu.mono fun p hp => ⟨htime p.1 hp.1, hp.2⟩
  have h := compact_bernstein_smoothing hK (a := t - 1 / 2) (b := t)
    (by linarith) hA hB hc hη hcont
    (fun s hs y hy hm hp => hevol s (htime s ⟨hs.1.le, hs.2⟩) y hy hm hp)
    t ⟨by linarith, le_rfl⟩ x hx
  nlinarith

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
