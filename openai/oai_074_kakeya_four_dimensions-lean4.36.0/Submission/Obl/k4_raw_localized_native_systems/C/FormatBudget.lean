import Mathlib

namespace Submission.Obl.k4_raw_localized_native_systems.C

/-- One polynomial format works for all late native samples. Its exponent
depends on the source format, the original prior format and the fixed binning
constant, and is independent of the later requested slack. -/
theorem exists_native_format_budget (Ms Mb CB : ℕ) :
    ∃ M : ℕ, Ms ≤ M ∧ Mb ≤ M ∧ ∀ (N κ ρ g β count worlds : ℝ),
      2 ≤ N → 0 ≤ κ → κ ≤ N → ρ ≤ 1 → 0 ≤ g → g ≤ 1 → g⁻¹ ≤ N ^ (2 * Ms) →
      count ≤ N ^ Ms → worlds ≤ N ^ Mb → 0 ≤ β → β ≤ N ^ (2 * Ms) → (CB : ℝ) ≤ N →
      2 * (κ + ρ) ≤ N ^ M ∧
      2 * (2 + g * κ + g⁻¹) ≤ N ^ M ∧
      2 * count * N ^ Ms + 88 ≤ N ^ M ∧ N ^ Ms ≤ N ^ M ∧
      worlds * ((CB : ℝ) * β) ^ CB ≤ N ^ M := by
  let M := Mb + (2 * Ms + 1) * CB + 2 * Ms + 10
  refine ⟨M, by dsimp [M]; omega, by dsimp [M]; omega, ?_⟩
  intro N κ ρ g β count worlds hN hκ0 hκN hρ hg0 hg1 hginv hcount hworlds hβ0 hβ hCB
  have hN0 : 0 ≤ N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hA : 1 ≤ N ^ (2 * Ms) := one_le_pow₀ hN1
  have hA0 : 0 ≤ N ^ (2 * Ms) := by positivity
  have hN2 : 4 ≤ N ^ 2 := by nlinarith only [hN]
  have hN4 : 4 * N ≤ N ^ 3 := by
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right hN2 hN0
  have hN8 : 8 ≤ N ^ 3 := by linarith only [hN, hN4]
  have hN8mul : 8 * N ≤ N ^ 4 := by
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right hN8 hN0
  have hN90 : 90 ≤ N ^ 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 7
    norm_num at h
    linarith only [h]
  have hfirst : 2 * (κ + ρ) ≤ N ^ M := by
    calc
      _ ≤ 4 * N := by linarith only [hκN, hρ, hN]
      _ ≤ N ^ 3 := hN4
      _ ≤ N ^ M := pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  have hsecond : 2 * (2 + g * κ + g⁻¹) ≤ N ^ M := by
    have hgκ : g * κ ≤ N := by
      calc
        _ ≤ 1 * N := mul_le_mul hg1 hκN hκ0 (by norm_num)
        _ = _ := one_mul N
    have hNA : N ≤ N * N ^ (2 * Ms) := le_mul_of_one_le_right hN0 hA
    have hAN : N ^ (2 * Ms) ≤ N * N ^ (2 * Ms) := le_mul_of_one_le_left hA0 hN1
    have htwo : 2 ≤ N * N ^ (2 * Ms) := hN.trans hNA
    calc
      _ ≤ 8 * N * N ^ (2 * Ms) := by linarith only [hgκ, hginv, hNA, hAN, htwo]
      _ ≤ N ^ 4 * N ^ (2 * Ms) := mul_le_mul_of_nonneg_right hN8mul hA0
      _ = N ^ (2 * Ms + 4) := by rw [← pow_add]; congr 1; omega
      _ ≤ N ^ M := pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  have hthird : 2 * count * N ^ Ms + 88 ≤ N ^ M := by
    calc
      _ ≤ 2 * N ^ (2 * Ms) + 88 := by
        rw [show N ^ (2 * Ms) = N ^ Ms * N ^ Ms by rw [← pow_add]; congr 1; omega]
        have hm := mul_le_mul_of_nonneg_right hcount (show 0 ≤ N ^ Ms by positivity)
        nlinarith only [hm]
      _ ≤ 90 * N ^ (2 * Ms) := by linarith only [hA]
      _ ≤ N ^ 7 * N ^ (2 * Ms) := mul_le_mul_of_nonneg_right hN90 hA0
      _ = N ^ (2 * Ms + 7) := by rw [← pow_add]; congr 1; omega
      _ ≤ N ^ M := pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  have hcountBase : (CB : ℝ) * β ≤ N ^ (2 * Ms + 1) := by
    calc
      _ ≤ N * N ^ (2 * Ms) := mul_le_mul hCB hβ hβ0 hN0
      _ = _ := by rw [pow_succ]; ring
  have hcountBase0 : 0 ≤ (CB : ℝ) * β := mul_nonneg (Nat.cast_nonneg _) hβ0
  have hlast : worlds * ((CB : ℝ) * β) ^ CB ≤ N ^ M := by
    calc
      _ ≤ N ^ Mb * ((CB : ℝ) * β) ^ CB :=
        mul_le_mul_of_nonneg_right hworlds (pow_nonneg hcountBase0 _)
      _ ≤ N ^ Mb * (N ^ (2 * Ms + 1)) ^ CB :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcountBase0 hcountBase CB) (by positivity)
      _ = N ^ (Mb + (2 * Ms + 1) * CB) := by rw [← pow_mul, ← pow_add]
      _ ≤ N ^ M := pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  exact ⟨hfirst, hsecond, hthird,
    pow_le_pow_right₀ hN1 (by dsimp [M]; omega), hlast⟩

end Submission.Obl.k4_raw_localized_native_systems.C
