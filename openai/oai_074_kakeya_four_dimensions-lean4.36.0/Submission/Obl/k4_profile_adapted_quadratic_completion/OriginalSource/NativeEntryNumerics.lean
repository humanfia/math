/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeEntryNumerics.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeEntryNumerics.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreparedNativeEntry
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuarterCoreMass

/-! Fixed-power budgets for actual safe native entries. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem densityFloorCutoff_real {N κ α : ℝ} {m : ℕ}
    (hN : 0 < N) (hκ : 0 < κ) (hm : 0 < m) :
    densityFloorCutoff N κ α m =
      ENNReal.ofReal (1/(64*(m:ℝ)*κ*(N^α)^2)) := by
  rw [densityFloorCutoff,← ENNReal.ofReal_mul (Real.rpow_nonneg hN.le _),
    ← ENNReal.ofReal_div_of_pos (mul_pos (Real.rpow_pos_of_pos hN _) (by exact_mod_cast hm)),
    Real.rpow_neg hN.le]
  congr 1
  field_simp

theorem densityFloorCutoff_envelope {N κ α H : ℝ} {m : ℕ}
    (hN : 0 < N) (hκ : 0 < κ) (hm : 0 < m) (hH : 1 ≤ H)
    (hmH : 64*(m:ℝ) ≤ H) (hκH : κ ≤ H) (hαH : N^α ≤ H) :
    ENNReal.ofReal ((H^4)⁻¹) ≤ densityFloorCutoff N κ α m := by
  rw [densityFloorCutoff_real hN hκ hm]
  apply ENNReal.ofReal_le_ofReal
  have hden : 64*(m:ℝ)*κ*(N^α)^2 ≤ H^4 := by
    calc
      _ ≤ H*H*H^2 := by gcongr
      _ = _ := by ring
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity :
    0 < 64*(m:ℝ)*κ*(N^α)^2) hden

theorem unitPacketBaseFactor_envelope {N loss τ κ H : ℝ}
    (hN : 0 < N) (hκ : 1 ≤ κ) (hH : 256 ≤ H)
    (hκH : κ ≤ H) (hloss : N^loss ≤ H) (hτ : N^τ ≤ H) :
    unitPacketBaseFactor N loss τ κ ≤ ENNReal.ofReal (H^9) := by
  have hκ0 : 0 ≤ κ := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hκ2 : 1 ≤ κ^2 := one_le_pow₀ hκ
  unfold unitPacketBaseFactor packetBaseFactor
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_add hN]
  calc
    _ ≤ (H*H) * (16*(2*H^2)) * H * (2*H)^3 := by
      gcongr
      nlinarith [pow_le_pow_left₀ hκ0 hκH 2]
    _ = 256*H^8 := by ring
    _ ≤ H*H^8 := by gcongr
    _ = H^9 := by ring

theorem nativeEntry_volume_budget {N loss τ κ α H : ℝ} {m : ℕ}
    (hN : 0 < N) (hκ : 1 ≤ κ) (hm : 0 < m) (hH : 256 ≤ H)
    (hmH : 64*(m:ℝ) ≤ H) (hκH : κ ≤ H) (hαH : N^α ≤ H)
    (hloss : N^loss ≤ H) (hτ : N^τ ≤ H) :
    ENNReal.ofReal ((H^14)⁻¹) * unitPacketBaseFactor N loss τ κ ≤
      densityFloorCutoff N κ α m := by
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  calc
    _ ≤ ENNReal.ofReal ((H^14)⁻¹) * ENNReal.ofReal (H^9) :=
      mul_le_mul' le_rfl (unitPacketBaseFactor_envelope hN hκ hH hκH hloss hτ)
    _ = ENNReal.ofReal ((H^5)⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ ≤ ENNReal.ofReal ((H^4)⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hH1 (by omega : 4 ≤ 5))
    _ ≤ _ := densityFloorCutoff_envelope hN (zero_lt_one.trans_le hκ) hm hH1 hmH hκH hαH

theorem nativeEntry_discriminant_height {C H κ : ℝ}
    (_hC : 0 ≤ C) (hH : 1 ≤ H) (hκ : 0 ≤ κ) (hκH : κ ≤ H)
    (hCH : 3*C*96^6 ≤ H) :
    C * (96 / ((H^14)⁻¹))^6 * (3*κ^2) ≤ H^90 := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  calc
    _ = (3*C*96^6)*H^84*κ^2 := by rw [div_inv_eq_mul]; ring
    _ ≤ H*H^84*H^2 := by gcongr
    _ = H^87 := by ring
    _ ≤ H^90 := pow_le_pow_right₀ hH (by omega)

theorem nativeEntry_radius_budget {C H κ : ℝ}
    (_hC : 0 < C) (hH : 32 ≤ H) (hκ : 0 < κ) (hκH : κ ≤ H)
    (hCH : 18*C ≤ H) :
    0 < (H^100)⁻¹ ∧ (H^100)⁻¹ ≤ 1/32 ∧
      18*C*H^90*(H^100)⁻¹ < 1/(2*κ^2) := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hHbig : 1 < H := by linarith
  refine ⟨by positivity,?_,?_⟩
  · have hpow : 32 ≤ H^100 := hH.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hH1 (by omega : 1 ≤ 100))
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hpow
  · calc
      18*C*H^90*(H^100)⁻¹ ≤ H*H^90*(H^100)⁻¹ := by gcongr
      _ = (H^9)⁻¹ := by field_simp
      _ < (H^3)⁻¹ := inv_strictAnti₀ (by positivity)
        (pow_lt_pow_right₀ hHbig (by omega : 3 < 9))
      _ ≤ 1/(2*κ^2) := by
        have hden : 2*κ^2 ≤ H^3 := by
          calc
            2*κ^2 ≤ H*H^2 := by gcongr; linarith
            _ = H^3 := by ring
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hden

theorem nativeEntry_core_count_envelope {H : ℝ} (hH : 729 ≤ H) :
    (4/((H^100)⁻¹)+5)^3 ≤ H^301 := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hpow : 1 ≤ H^100 := one_le_pow₀ hH1
  rw [div_inv_eq_mul]
  calc
    (4*H^100+5)^3 ≤ (9*H^100)^3 := by gcongr; linarith
    _ = 729*H^300 := by ring
    _ ≤ H*H^300 := by gcongr
    _ = H^301 := by ring

set_option maxRecDepth 4096 in
theorem nativeEntry_time_budget {H : ℝ} (hH : 729 ≤ H) :
    ENNReal.ofReal ((H^310)⁻¹) + ENNReal.ofReal ((H^310)⁻¹) ≤
      ENNReal.ofReal (1/(2*(4/((H^100)⁻¹)+5)^3)) * ENNReal.ofReal ((H^4)⁻¹) := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  let Z := (4/((H^100)⁻¹)+5)^3
  have hZ0 : 0 < Z := by dsimp only [Z]; positivity
  have hZ : Z ≤ H^301 := nativeEntry_core_count_envelope hH
  have hfive : 4 ≤ H^5 := by
    apply (by linarith : (4:ℝ) ≤ H).trans
    simpa only [pow_one] using pow_le_pow_right₀ hH1 (by omega : 1 ≤ 5)
  have hden : 4*Z*H^4 ≤ H^310 := by
    calc
      _ ≤ 4*H^301*H^4 := by gcongr
      _ = 4*H^305 := by ring
      _ ≤ H^5*H^305 := by gcongr
      _ = H^310 := by ring
  have hθ : (H^310)⁻¹ ≤ (4*Z*H^4)⁻¹ := inv_anti₀ (by positivity) hden
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change (H^310)⁻¹+(H^310)⁻¹ ≤ 1/(2*Z)*(H^4)⁻¹
  calc
    _ = 2*(H^310)⁻¹ := by ring
    _ ≤ 2*(4*Z*H^4)⁻¹ := by gcongr
    _ = _ := by field_simp; norm_num

theorem nativeEntry_normalized_time_scale {H κ : ℝ}
    (hH : 8 ≤ H) (_hκ : 0 < κ) (hκH : κ ≤ H) :
    8*κ*(H^100)⁻¹ ≤ 1 := by
  have hH0 : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hden : 8*κ ≤ H^100 := by
    calc
      8*κ ≤ H*H := by gcongr
      _ = H^2 := by ring
      _ ≤ H^100 := pow_le_pow_right₀ hH1 (by omega)
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr hden

set_option maxRecDepth 4096 in
/-- At the chosen radius the exact core Jacobian pays the entire unit
base ceiling. A subsequent retained source has cap at most its full
original reference times ordinary comparison volume. -/
theorem quarterPacketBaseFactor_envelope {N loss τ κ H : ℝ}
    (hN : 0 < N) (hκ : 1 ≤ κ) (hH : 256 ≤ H)
    (hκH : κ ≤ H) (hloss : N^loss ≤ H) (hτ : N^τ ≤ H) :
    quarterPacketBaseFactor N loss τ κ ((H^100)⁻¹) ≤ 1 := by
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  unfold quarterPacketBaseFactor
  calc
    _ ≤ ENNReal.ofReal (H^9) * ENNReal.ofReal ((4*(H^100)⁻¹)^3) :=
      mul_le_mul' (unitPacketBaseFactor_envelope hN hκ hH hκH hloss hτ) le_rfl
    _ = ENNReal.ofReal (64*(H^291)⁻¹) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      <;> norm_num
    _ ≤ 1 := by
      apply ENNReal.ofReal_le_one.mpr
      rw [← div_eq_mul_inv]
      apply (div_le_one (by positivity)).mpr
      apply (by linarith : (64:ℝ) ≤ H).trans
      simpa only [pow_one] using pow_le_pow_right₀ hH1 (by omega : 1 ≤ 291)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
