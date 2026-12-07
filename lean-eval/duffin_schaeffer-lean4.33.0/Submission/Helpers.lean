import Submission.Truncation
import Mathlib.NumberTheory.WellApproximable

open Set Filter Function Metric MeasureTheory

open scoped MeasureTheory Topology Pointwise ENNReal

namespace Submission.Helpers

def approximationEvent (δ : ℕ → ℝ) (n : ℕ) : Set UnitAddCircle :=
  if 0 < n then approxAddOrderOf UnitAddCircle n (δ n) else ∅

lemma volume_approxAddOrderOf_le (δ : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    volume (approxAddOrderOf UnitAddCircle n (δ n)) ≤
      ENNReal.ofReal (2 * (n.totient * δ n)) := by
  rw [approxAddOrderOf, thickening_eq_biUnion_ball, biUnion_eq_iUnion]
  letI : Fintype {y : UnitAddCircle // addOrderOf y = n} :=
    (AddCircle.finite_setOf_addOrderOf_eq (1 : ℝ) hn).fintype
  calc
    volume (⋃ y : {y : UnitAddCircle // addOrderOf y = n},
        ball (y : UnitAddCircle) (δ n)) ≤
        ∑ y : {y : UnitAddCircle // addOrderOf y = n},
          volume (ball (y : UnitAddCircle) (δ n)) :=
      measure_iUnion_fintype_le volume _
    _ ≤ ∑ _y : {y : UnitAddCircle // addOrderOf y = n},
        ENNReal.ofReal (min 1 (2 * δ n)) := by
      apply Finset.sum_le_sum
      intro y hy
      rw [← AddCircle.volume_closedBall]
      exact measure_mono ball_subset_closedBall
    _ ≤ ∑ _y : {y : UnitAddCircle // addOrderOf y = n},
        ENNReal.ofReal (2 * δ n) := by
      gcongr
      exact min_le_right _ _
    _ = n.totient * ENNReal.ofReal (2 * δ n) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        AddCircle.card_addOrderOf_eq_totient]
    _ = ENNReal.ofReal (2 * (n.totient * δ n)) := by
      rw [show 2 * ((n.totient : ℝ) * δ n) = (n.totient : ℝ) * (2 * δ n) by ring,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ n.totient), ENNReal.ofReal_natCast]

lemma volume_approximationEvent_le (δ : ℕ → ℝ) (n : ℕ) :
    volume (approximationEvent δ n) ≤ ENNReal.ofReal (2 * (n.totient * δ n)) := by
  by_cases hn : 0 < n
  · simp only [approximationEvent, if_pos hn]
    exact volume_approxAddOrderOf_le δ n hn
  · have : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp [approximationEvent]

lemma tsum_volume_approximationEvent_ne_top (δ : ℕ → ℝ)
    (hs : Summable fun n : ℕ => n.totient * δ n) :
    ∑' n, volume (approximationEvent δ n) ≠ ∞ := by
  have hsum : Summable fun n : ℕ => 2 * (n.totient * δ n) := Summable.mul_left 2 hs
  exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum (volume_approximationEvent_le δ))

lemma addWellApproximable_eq_limsup_approximationEvent (δ : ℕ → ℝ) :
    addWellApproximable UnitAddCircle δ = limsup (approximationEvent δ) atTop := by
  rw [addWellApproximable, blimsup_eq_limsup]
  have hp : {n : ℕ | 0 < n} ∈ atTop := eventually_gt_atTop 0
  rw [inf_eq_left.mpr (le_principal_iff.mpr hp)]
  apply limsup_congr
  filter_upwards [show ∀ᶠ n : ℕ in atTop, 0 < n from hp] with n hn
  simp [approximationEvent, hn]

lemma volume_addWellApproximable_eq_zero (δ : ℕ → ℝ)
    (hs : Summable fun n : ℕ => n.totient * δ n) :
    volume (addWellApproximable UnitAddCircle δ) = 0 := by
  rw [addWellApproximable_eq_limsup_approximationEvent]
  exact measure_limsup_atTop_eq_zero (tsum_volume_approximationEvent_ne_top δ hs)

lemma volume_addWellApproximable_ne_one_of_summable (δ : ℕ → ℝ)
    (hs : Summable fun n : ℕ => n.totient * δ n) :
    volume (addWellApproximable UnitAddCircle δ) ≠ 1 := by
  rw [volume_addWellApproximable_eq_zero δ hs]
  norm_num

lemma addWellApproximable_mono {ε δ : ℕ → ℝ} (hεδ : ∀ n, ε n ≤ δ n) :
    addWellApproximable UnitAddCircle ε ⊆ addWellApproximable UnitAddCircle δ := by
  unfold addWellApproximable
  exact mono_blimsup fun n _ => thickening_mono (hεδ n) _

lemma volume_addWellApproximable_eq_one_of_ae {δ : ℕ → ℝ}
    (hδ : ∀ᵐ x : UnitAddCircle, x ∈ addWellApproximable UnitAddCircle δ) :
    volume (addWellApproximable UnitAddCircle δ) = 1 := by
  calc
    volume (addWellApproximable UnitAddCircle δ) = volume (Set.univ : Set UnitAddCircle) := by
      apply measure_congr
      filter_upwards [hδ] with x hx
      apply propext
      exact ⟨fun _ => Set.mem_univ x, fun _ => hx⟩
    _ = 1 := by rw [AddCircle.measure_univ]; norm_num

lemma volume_addWellApproximable_eq_one_of_mono_ae {ε δ : ℕ → ℝ}
    (hεδ : ∀ n, ε n ≤ δ n)
    (hε : ∀ᵐ x : UnitAddCircle, x ∈ addWellApproximable UnitAddCircle ε) :
    volume (addWellApproximable UnitAddCircle δ) = 1 := by
  exact volume_addWellApproximable_eq_one_of_ae
    (hε.mono fun _ hx => addWellApproximable_mono hεδ hx)

lemma ae_addWellApproximable_of_tendsto_of_volume_pos {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hpos : 0 < volume (addWellApproximable UnitAddCircle δ)) :
    ∀ᵐ x : UnitAddCircle, x ∈ addWellApproximable UnitAddCircle δ := by
  rcases AddCircle.addWellApproximable_ae_empty_or_univ (T := 1) δ hδ with hempty | hfull
  · exfalso
    have hzero : volume (addWellApproximable (AddCircle (1 : ℝ)) δ) = 0 := by
      rw [MeasureTheory.ae_iff] at hempty
      simp only [not_not] at hempty
      change volume (addWellApproximable (AddCircle (1 : ℝ)) δ) = 0 at hempty
      exact hempty
    exact hpos.ne' hzero
  · exact hfull

end Submission.Helpers
