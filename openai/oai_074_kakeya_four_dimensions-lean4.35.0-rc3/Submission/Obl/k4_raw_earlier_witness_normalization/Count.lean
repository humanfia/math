import Mathlib

/-!
# Counting earlier tags in a scalar window

The raw mass packing clause gives, for every family `I` of tags met in a window,
a floor `v > 0` below every full earlier mass of `I` and the bound
`∑_{e ∈ I} M e ≤ v * K`. Hence `card I * v ≤ v * K`, and `card I ≤ K`.
-/

namespace Submission.Obl.k4_raw_earlier_witness_normalization

open scoped ENNReal

/-- A family of masses with a common positive floor `v` and total at most `v * K`
has at most `K` members. -/
theorem card_le_of_floor {ι : Type*} (M : ι → ℝ≥0∞) (I : Finset ι) (K : ℝ) (hK : 0 ≤ K)
    (v : ℝ) (hv : 0 < v) (hfloor : ∀ e ∈ I, ENNReal.ofReal v ≤ M e)
    (hsum : (∑ e ∈ I, M e) ≤ ENNReal.ofReal (v * K)) :
    (I.card : ℝ) ≤ K := by
  have h1 : ((I.card : ℝ≥0∞) * ENNReal.ofReal v) ≤ ENNReal.ofReal (v * K) := by
    calc (I.card : ℝ≥0∞) * ENNReal.ofReal v = ∑ _e ∈ I, ENNReal.ofReal v := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ I, M e := Finset.sum_le_sum hfloor
      _ ≤ ENNReal.ofReal (v * K) := hsum
  have h2 : ENNReal.ofReal ((I.card : ℝ) * v) ≤ ENNReal.ofReal (v * K) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact h1
  rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hv.le hK)] at h2
  nlinarith

/-- The tag count of the normalized certificate from the raw packing clause, in
the form of the frozen statement. -/
theorem tag_card_le {J : ℕ} (M : Fin J → ℝ≥0∞) (Pr : Fin J → Prop) (K : ℝ) (hK : 0 ≤ K)
    (hpack : ∀ I : Finset (Fin J), (∀ e ∈ I, Pr e) → ∃ v : ℝ, 0 < v ∧
      (∀ e ∈ I, ENNReal.ofReal v ≤ M e) ∧ (∑ e ∈ I, M e) ≤ ENNReal.ofReal (v * K)) :
    ((@Finset.filter (Fin J) Pr (fun _e => Classical.propDecidable _)
      (Finset.univ : Finset (Fin J))).card : ℝ) ≤ K := by
  classical
  obtain ⟨v, hv, hfloor, hsum⟩ := hpack _ (fun e he => (Finset.mem_filter.mp he).2)
  exact card_le_of_floor M _ K hK v hv hfloor hsum

end Submission.Obl.k4_raw_earlier_witness_normalization
