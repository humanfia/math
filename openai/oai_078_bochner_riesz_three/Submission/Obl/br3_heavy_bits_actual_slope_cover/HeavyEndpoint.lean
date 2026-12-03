import Submission.Lib.BR3SpatialTrees

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open Submission.Lib.BR3ABCEnergy Submission.Lib.BR3SpatialTrees

/-- Complete heavy blocks control every prefix, including the last partial block. -/
theorem heavyProfile_bit_prefix_lower_total (f : ℕ → ℝ) (N r : ℕ) (hr : 0 < r)
    {β b E : ℝ} (hβ : 0 ≤ β) (hb : b ≤ 1)
    (hcap : ∀ j < N / r, f j ≤ r)
    (hprefix : ∀ k ≤ N / r, b * r * k - E ≤ ∑ j ∈ Finset.range k, f j) :
    ∀ t : ℕ, t ≤ N → (b - β) * t - E - 2 * r - 1 ≤
      ((positivePrefix (blockBits r (heavyProfile f (N / r) r β)) t).card : ℝ) := by
  have hbase := heavyProfile_bit_prefix_lower f (N / r) r hr hβ hb hcap hprefix
  intro t ht
  by_cases htr : t ≤ r * (N / r)
  · have h := hbase t htr
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have h := hbase (r * (N / r)) le_rfl
  have hs : positivePrefix (blockBits r (heavyProfile f (N / r) r β)) (r * (N / r)) ⊆
      positivePrefix (blockBits r (heavyProfile f (N / r) r β)) t := by
    intro x hx
    obtain ⟨hx, hx0, hxn⟩ := mem_positivePrefix.mp hx
    exact mem_positivePrefix.mpr ⟨hx, hx0, by omega⟩
  have hc : ((positivePrefix (blockBits r (heavyProfile f (N / r) r β)) (r * (N / r))).card : ℝ) ≤
      ((positivePrefix (blockBits r (heavyProfile f (N / r) r β)) t).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hs)
  have hrem : N < r * (N / r) + r := by
    have hh := Nat.mod_lt N hr
    have he := Nat.mod_add_div N r
    nlinarith
  have hremR : (t : ℝ) < (r : ℝ) * (N / r : ℕ) + r := by
    exact_mod_cast (lt_of_le_of_lt ht hrem)
  have htrR : (r : ℝ) * (N / r : ℕ) ≤ t := by exact_mod_cast (le_of_not_ge htr)
  have hcoef := mul_le_mul_of_nonneg_right (show b - β ≤ 1 by linarith)
    (show (0 : ℝ) ≤ (t : ℝ) - (r : ℝ) * (N / r : ℕ) by linarith)
  push_cast at h
  nlinarith

end Submission.Obl.br3_heavy_bits_actual_slope_cover
