import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CurveGradient
namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set
/-- The numerical closing argument for an arclength curve with a Myers bound on every
initial segment. The constant in that bound is arbitrary. -/
theorem scalar_close_of_segment_comparison
    {κ θ C : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ (A L : ℝ) (u : ℝ → ℝ),
      0 < A → 0 ≤ L →
      (∀ s ∈ Icc 0 L, |u s - A| ≤ η * A * Real.sqrt A * s) →
      (∀ l : ℝ, 0 < l → l ≤ L → ∀ r : ℝ, 0 < r →
        (∀ s ∈ Icc 0 l, r ≤ κ * u s) → r * l ^ 2 ≤ C) →
      (1 - θ) * A ≤ u L := by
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
  intro A L u hA hL hgrad hmy
  have ha : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have ha2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  let l := 2 * d / (Real.sqrt κ * Real.sqrt A)
  have hl : 0 < l := by dsimp [l]; positivity
  have hprod : η * A * Real.sqrt A * l = τ / 2 * A := by
    dsimp [η, l]
    field_simp
    ring
  have hlsq : κ * A * l ^ 2 = 4 * (C + 1) := by
    dsimp [l]
    simp only [div_pow, mul_pow, hk2, ha2, hd2]
    field_simp
    ring
  have hlL : L < l := by
    by_contra hn
    have hlL : l ≤ L := le_of_not_gt hn
    have hhalf : 0 < 1 - τ / 2 := by linarith
    have hr : 0 < κ * (1 - τ / 2) * A := by positivity
    have hb : ∀ s ∈ Icc 0 l, κ * (1 - τ / 2) * A ≤ κ * u s := by
      intro s hs
      have hg := (abs_le.mp (hgrad s ⟨hs.1, hs.2.trans hlL⟩)).1
      have hp : η * A * Real.sqrt A * s ≤ τ / 2 * A := by
        rw [← hprod]
        exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
      nlinarith [mul_nonneg hκ.le (show 0 ≤ u s - (1 - τ / 2) * A by linarith)]
    have hm := hmy l hl hlL (κ * (1 - τ / 2) * A) hr hb
    have hm' : (1 - τ / 2) * (4 * (C + 1)) ≤ C := by
      nlinarith [hlsq]
    nlinarith
  have hg := (abs_le.mp (hgrad L ⟨hL, le_rfl⟩)).1
  have hp : η * A * Real.sqrt A * L ≤ τ / 2 * A := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left hlL.le (by positivity)
  nlinarith
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
