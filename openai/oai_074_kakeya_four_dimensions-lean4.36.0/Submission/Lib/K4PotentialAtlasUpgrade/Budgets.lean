/- Adapted from: here:o289
   Session x1051, checked commits 45170c911 and b7d45ad82.
   Source: Submission/Obl/k4_profile_adapted_potential_completion/.
   Only the geometric atlas upgrade is exported; no completion theorem is assumed. -/
import Submission.Lib.K4PotentialAtlasUpgrade.Base
/-! A fixed output exponent pays for a single coherent strip per old
chart. Only the actual chart and list slack is chosen after output tau. -/

namespace Submission.Lib.K4PotentialAtlasUpgrade.CoherentStripAtlas

/- power_absorbs_constant is adapted from this tree's o151/x0508,
   commit274d45f, LiftBounds.lean, re-exported through o181. -/
theorem power_absorbs_constant {N C : ℝ} (hN : 2 ≤ N) (m s : ℕ) (hC : C ≤ (2 : ℝ) ^ s) :
    C * N ^ m ≤ N ^ (m + s) := by
  rw [pow_add]
  have hs : C ≤ N ^ s := hC.trans (pow_le_pow_left₀ (by norm_num) hN s)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ N ^ m)


def outputExponent (M U : ℕ) : ℕ := max (2 * M + 9) (M + U + 5)

theorem single_strip_power_budgets {N κ r τ : ℝ}
    (hN : 2 ≤ N) (hκ : 1 ≤ κ) (hκN : κ ≤ N) (hr : 0 < r) (hr1 : r ≤ 1)
    (M U : ℕ) (hrinv : r⁻¹ ≤ N ^ U) (hslack : 16 * κ ^ 2 ≤ N ^ τ) :
    M ≤ outputExponent M U ∧ κ ≤ N ^ τ ∧ 4 ≤ N ^ τ ∧ 3 * κ ≤ N ^ τ ∧
    4 * (N ^ (M + 1)) ^ 2 * (12 * κ) ≤ N ^ outputExponent M U ∧
    N ^ M * (2 * (κ + 2 * r + κ⁻¹ + (2 * r)⁻¹)) ≤ N ^ outputExponent M U ∧
    κ * (2 * (κ + 2 * r)) ≤ N ^ τ ∧
    2 * N ^ M + 4 ≤ N ^ outputExponent M U ∧
    N ^ M * (2 * (⌈κ / r⌉₊ : ℝ) + 1) ≤ N ^ outputExponent M U := by
  have hN1 : 1 ≤ N := by linarith
  have hκ0 : 0 < κ := by linarith
  have hM : M ≤ outputExponent M U := (by omega : M ≤ 2 * M + 9).trans (le_max_left _ _)
  have hleft : 2 * M + 9 ≤ outputExponent M U := le_max_left _ _
  have hright : M + U + 5 ≤ outputExponent M U := le_max_right _ _
  have hpow {i j : ℕ} (hij : i ≤ j) : N ^ i ≤ N ^ j := pow_le_pow_right₀ hN1 hij
  have hU : 1 ≤ N ^ U := one_le_pow₀ hN1
  have hκinv : κ⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hκ
  have hrinv2 : (2 * r)⁻¹ ≤ N ^ U := by
    have hh : r ≤ 2 * r := by linarith
    have hi : (2 * r)⁻¹ ≤ r⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hr hh
    exact hi.trans hrinv
  have hframe : 2 * (κ + 2 * r + κ⁻¹ + (2 * r)⁻¹) ≤ 10 * N * N ^ U := by
    have hNU : N ≤ N * N ^ U := by nlinarith
    have hUN : N ^ U ≤ N * N ^ U := by nlinarith
    have hOne : 1 ≤ N * N ^ U := by nlinarith
    nlinarith
  have hceil : (⌈κ / r⌉₊ : ℝ) ≤ κ / r + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hκ0.le hr.le)).le
  have hratio : 1 ≤ κ / r := (le_div_iff₀ hr).mpr (by simpa using hr1.trans hκ)
  have hbins : 2 * (⌈κ / r⌉₊ : ℝ) + 1 ≤ 5 * N * N ^ U := by
    calc
      _ ≤ 5 * (κ / r) := by linarith
      _ = 5 * κ * r⁻¹ := by ring
      _ ≤ _ := by gcongr
  refine ⟨hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · calc
      _ ≤ 48 * (N ^ (M + 1)) ^ 2 * N := by nlinarith [sq_nonneg (N ^ (M + 1))]
      _ = 48 * N ^ (2 * M + 3) := by simp only [pow_add, pow_mul, pow_one]; ring
      _ ≤ N ^ (2 * M + 9) := by
        simpa only [show 2 * M + 3 + 6 = 2 * M + 9 by omega] using
          power_absorbs_constant hN (2 * M + 3) 6 (by norm_num : (48 : ℝ) ≤ 2 ^ 6)
      _ ≤ _ := hpow hleft
  · calc
      _ ≤ N ^ M * (10 * N * N ^ U) := mul_le_mul_of_nonneg_left hframe (by positivity)
      _ = 10 * N ^ (M + U + 1) := by simp only [pow_add, pow_one]; ring
      _ ≤ N ^ (M + U + 5) := by
        simpa only [show M + U + 1 + 4 = M + U + 5 by omega] using
          power_absorbs_constant hN (M + U + 1) 4 (by norm_num : (10 : ℝ) ≤ 2 ^ 4)
      _ ≤ _ := hpow hright
  · have hsize : κ * (2 * (κ + 2 * r)) ≤ 6 * κ ^ 2 := by nlinarith
    exact hsize.trans (by nlinarith [sq_nonneg κ])
  · calc
      _ ≤ 6 * N ^ M := by nlinarith [one_le_pow₀ hN1 (n := M)]
      _ ≤ N ^ (M + 3) := power_absorbs_constant hN M 3 (by norm_num)
      _ ≤ _ := hpow ((by omega : M + 3 ≤ M + U + 5).trans hright)
  · calc
      _ ≤ N ^ M * (5 * N * N ^ U) := mul_le_mul_of_nonneg_left hbins (by positivity)
      _ = 5 * N ^ (M + U + 1) := by simp only [pow_add, pow_one]; ring
      _ ≤ N ^ (M + U + 4) := by
        simpa only [show M + U + 1 + 3 = M + U + 4 by omega] using
          power_absorbs_constant hN (M + U + 1) 3 (by norm_num : (5 : ℝ) ≤ 2 ^ 3)
      _ ≤ _ := hpow ((by omega : M + U + 4 ≤ M + U + 5).trans hright)

theorem full_gain_radius_budgets {N κ g : ℝ}
    (hN : 2 ≤ N) (hκ : 1 ≤ κ) (hκN : κ ≤ N) (hg : 0 ≤ g) :
    let r := N ^ (-g) / (2 * κ)
    0 < r ∧ r ≤ 1 ∧ r⁻¹ ≤ N ^ (⌈g⌉₊ + 2) ∧ 2 * κ * r = N ^ (-g) := by
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hκpos : 0 < κ := by linarith
  have hNg : 0 < N ^ (-g) := Real.rpow_pos_of_pos hNpos _
  dsimp only
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · apply (div_le_one (by positivity : 0 < 2 * κ)).mpr
    have hh : N ^ (-g) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN1 (neg_nonpos.mpr hg)
    linarith
  · have hid : (N ^ (-g) / (2 * κ))⁻¹ = 2 * κ * N ^ g := by
      rw [Real.rpow_neg hNpos.le]
      field_simp
    rw [hid]
    calc
      _ ≤ 2 * N * N ^ (⌈g⌉₊ : ℝ) := by
        gcongr
        exact Nat.le_ceil _
      _ = 2 * N ^ (⌈g⌉₊ + 1) := by rw [Real.rpow_natCast, pow_add, pow_one]; ring
      _ ≤ _ := by
        simpa only [show ⌈g⌉₊ + 1 + 1 = ⌈g⌉₊ + 2 by omega] using
          power_absorbs_constant hN (⌈g⌉₊ + 1) 1 (by norm_num : (2 : ℝ) ≤ 2 ^ 1)
  · field_simp

end Submission.Lib.K4PotentialAtlasUpgrade.CoherentStripAtlas
