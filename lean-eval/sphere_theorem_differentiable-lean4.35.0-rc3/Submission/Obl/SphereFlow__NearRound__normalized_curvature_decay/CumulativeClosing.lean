import Mathlib

/-! Relocated from the same-tree o083/x0300 development. -/

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
open Set
/-- A gradient bound closes the spatial scalar ratio if every initial segment satisfies
Myers' bound whenever its scalar curvature stays above a positive threshold. -/
theorem scalar_close_of_cumulative_comparison
    {κ θ C : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ (A : ℝ) (u l : ℝ → ℝ),
      0 < A → ContinuousOn l (Icc 0 1) → MonotoneOn l (Icc 0 1) → l 0 = 0 →
      (∀ s ∈ Icc 0 1, |u s - A| ≤ η * A * Real.sqrt A * l s) →
      (∀ t ∈ Ioc 0 1, ∀ r : ℝ, 0 < r →
        (∀ s ∈ Icc 0 t, r ≤ κ * u s) → r * (l t) ^ 2 ≤ C) →
      (1 - θ) * A ≤ u 1 := by
  let τ : ℝ := min θ 1
  have hτ : 0 < τ := lt_min hθ zero_lt_one
  have hτ1 : τ ≤ 1 := min_le_right _ _
  have hτθ : τ ≤ θ := min_le_left _ _
  let d := Real.sqrt (C + 1)
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hd2 : d ^ 2 = C + 1 := Real.sq_sqrt (by linarith)
  have hk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hk2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  let η := τ * Real.sqrt κ / (4 * d)
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro A u l hA hlcont hlmono hl0 hgrad hmy
  have ha : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have ha2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  let L := 2 * d / (Real.sqrt κ * Real.sqrt A)
  have hL : 0 < L := by dsimp [L]; positivity
  have hprod : η * A * Real.sqrt A * L = τ / 2 * A := by
    dsimp [η, L]
    field_simp
    ring
  have hLsq : κ * A * L ^ 2 = 4 * (C + 1) := by
    dsimp [L]
    simp only [div_pow, mul_pow, hk2, ha2, hd2]
    field_simp
    ring
  have hlL : l 1 < L := by
    by_contra hn
    have hLL : L ≤ l 1 := le_of_not_gt hn
    obtain ⟨t, ht, hlt⟩ := intermediate_value_Icc zero_le_one hlcont
      (show L ∈ Icc (l 0) (l 1) by rw [hl0]; exact ⟨hL.le, hLL⟩)
    have ht0 : 0 < t := by
      by_contra ht0
      have : t = 0 := le_antisymm (le_of_not_gt ht0) ht.1
      rw [this, hl0] at hlt
      linarith
    have hhalf : 0 < 1 - τ / 2 := by linarith
    have hr : 0 < κ * (1 - τ / 2) * A := by positivity
    have hb : ∀ s ∈ Icc 0 t, κ * (1 - τ / 2) * A ≤ κ * u s := by
      intro s hs
      have hs1 : s ∈ Icc 0 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hg := (abs_le.mp (hgrad s hs1)).1
      have hlen : l s ≤ L := (hlmono hs1 ht hs.2).trans hlt.le
      have hp : η * A * Real.sqrt A * l s ≤ τ / 2 * A := by
        rw [← hprod]
        exact mul_le_mul_of_nonneg_left hlen (by positivity)
      nlinarith [mul_nonneg hκ.le (show 0 ≤ u s - (1 - τ / 2) * A by linarith)]
    have hm := hmy t ⟨ht0, ht.2⟩ (κ * (1 - τ / 2) * A) hr hb
    rw [hlt] at hm
    have hm' : (1 - τ / 2) * (4 * (C + 1)) ≤ C := by
      nlinarith [hLsq]
    nlinarith
  have hg := (abs_le.mp (hgrad 1 ⟨zero_le_one, le_rfl⟩)).1
  have hp : η * A * Real.sqrt A * l 1 ≤ τ / 2 * A := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hlL.le (by positivity)
  nlinarith
/-- A gradient bound closes the spatial scalar ratio if every initial segment satisfies
Myers' bound whenever its scalar curvature stays above a positive threshold. -/
theorem scalar_close_of_threshold_comparison
    {κ θ C : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ (A : ℝ) (u l : ℝ → ℝ),
      0 < A → ContinuousOn l (Icc 0 1) → MonotoneOn l (Icc 0 1) → l 0 = 0 →
      (∀ s ∈ Icc 0 1, |u s - A| ≤ η * A * Real.sqrt A * l s) →
      (∀ t ∈ Ioc 0 1,
        (∀ s ∈ Icc 0 t, (1 - θ) * A ≤ u s) → κ * A * (l t) ^ 2 ≤ C) →
      (1 - θ) * A ≤ u 1 := by
  let τ : ℝ := min θ 1
  have hτ : 0 < τ := lt_min hθ zero_lt_one
  have hτ1 : τ ≤ 1 := min_le_right _ _
  have hτθ : τ ≤ θ := min_le_left _ _
  let d := Real.sqrt (C + 1)
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hd2 : d ^ 2 = C + 1 := Real.sq_sqrt (by linarith)
  have hk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hk2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  let η := τ * Real.sqrt κ / (4 * d)
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, hη, ?_⟩
  intro A u l hA hlcont hlmono hl0 hgrad hmy
  have ha : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have ha2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  let L := 2 * d / (Real.sqrt κ * Real.sqrt A)
  have hL : 0 < L := by dsimp [L]; positivity
  have hprod : η * A * Real.sqrt A * L = τ / 2 * A := by
    dsimp [η, L]
    field_simp
    ring
  have hLsq : κ * A * L ^ 2 = 4 * (C + 1) := by
    dsimp [L]
    simp only [div_pow, mul_pow, hk2, ha2, hd2]
    field_simp
    ring
  have hlL : l 1 < L := by
    by_contra hn
    have hLL : L ≤ l 1 := le_of_not_gt hn
    obtain ⟨t, ht, hlt⟩ := intermediate_value_Icc zero_le_one hlcont
      (show L ∈ Icc (l 0) (l 1) by rw [hl0]; exact ⟨hL.le, hLL⟩)
    have ht0 : 0 < t := by
      by_contra ht0
      have : t = 0 := le_antisymm (le_of_not_gt ht0) ht.1
      rw [this, hl0] at hlt
      linarith
    have hb : ∀ s ∈ Icc 0 t, (1 - θ) * A ≤ u s := by
      intro s hs
      have hs1 : s ∈ Icc 0 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hg := (abs_le.mp (hgrad s hs1)).1
      have hlen : l s ≤ L := (hlmono hs1 ht hs.2).trans hlt.le
      have hp : η * A * Real.sqrt A * l s ≤ τ / 2 * A := by
        rw [← hprod]
        exact mul_le_mul_of_nonneg_left hlen (by positivity)
      nlinarith
    have hm := hmy t ⟨ht0, ht.2⟩ hb
    rw [hlt, hLsq] at hm
    linarith
  have hg := (abs_le.mp (hgrad 1 ⟨zero_le_one, le_rfl⟩)).1
  have hp : η * A * Real.sqrt A * l 1 ≤ τ / 2 * A := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hlL.le (by positivity)
  nlinarith

/-- The threshold comparison in an arclength parameter on an arbitrary interval. -/
theorem scalar_close_of_arclength_comparison
    {κ θ C : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ (A L : ℝ) (u : ℝ → ℝ),
      0 < A → 0 < L →
      (∀ s ∈ Icc 0 L, |u s - A| ≤ η * A * Real.sqrt A * s) →
      (∀ t ∈ Ioc 0 L,
        (∀ s ∈ Icc 0 t, (1 - θ) * A ≤ u s) → κ * A * t ^ 2 ≤ C) →
      (1 - θ) * A ≤ u L := by
  obtain ⟨η, hη, hclose⟩ := scalar_close_of_threshold_comparison hκ hθ hC
  refine ⟨η, hη, ?_⟩
  intro A L u hA hL hgrad hmy
  have hmap : MapsTo (fun s : ℝ => L * s) (Icc 0 1) (Icc 0 L) := by
    intro s hs
    exact ⟨mul_nonneg hL.le hs.1, by nlinarith [hs.2]⟩
  have hc := hclose A (fun s => u (L * s)) (fun s => L * s) hA
    (continuous_const.mul continuous_id).continuousOn
    ((monotone_id.const_mul hL.le).monotoneOn _) (by simp)
    (fun s hs => hgrad (L * s) (hmap hs)) ?_
  · simpa only [mul_one] using hc
  intro t ht hregion
  apply hmy (L * t) ⟨mul_pos hL ht.1, by nlinarith [ht.2]⟩
  intro s hs
  have hst : s / L ∈ Icc 0 t :=
    ⟨div_nonneg hs.1 hL.le, (div_le_iff₀ hL).mpr (by nlinarith [hs.2])⟩
  simpa only [mul_div_cancel₀ _ hL.ne'] using hregion (s / L) hst

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
