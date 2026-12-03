import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PacketClassCellCap

/-! Polynomial bounds for the ACTUAL S2 constants. The unavoidable profile
error is kept separate from adjustable source tolerances, so its coefficient
does not depend on prior format or on the later fine averaging mesh. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
noncomputable section

theorem originalCoarseCellRadius_bound {N δ₀ L κ K T : ℝ}
    (hT : 1 ≤ T) (hκ0 : 0 ≤ κ) (hκ : κ ≤ T) (hK0 : 0 ≤ K) (hK : K ≤ T)
    (hG : 1 ≤ N ^ (2 * δ₀ * L)) :
    originalCoarseCellRadius N δ₀ L κ K ≤ 20 * N ^ (2 * δ₀ * L) * T ^ 4 := by
  let G := N ^ (2 * δ₀ * L)
  have hG1 : 1 ≤ G := hG
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hT4 : 1 ≤ T ^ 4 := one_le_pow₀ hT
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hκ2 : κ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hκ0 hκ 2
  have hsum : K + 4 * κ ^ 2 + 1 ≤ 6 * T ^ 2 := by linarith
  have hsum' : 2 + K + 2 * κ ^ 2 ≤ 5 * T ^ 2 := by linarith
  have hinner : 1 + G / 4 * (2 + K + 2 * κ ^ 2) ≤ 3 * G * T ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hsum' (by positivity : 0 ≤ G / 4)
    have hunit : 1 ≤ G * T ^ 2 := one_le_mul_of_one_le_of_one_le hG1 hT2
    nlinarith
  have hprod := mul_le_mul hsum hinner
    (by positivity : 0 ≤ 1 + G / 4 * (2 + K + 2 * κ ^ 2)) (by positivity : 0 ≤ 6 * T ^ 2)
  change 1 + (K + 4 * κ ^ 2 + 1) * (1 + G / 4 * (2 + K + 2 * κ ^ 2)) ≤ 20 * G * T ^ 4
  have hunit : 1 ≤ G * T ^ 4 := one_le_mul_of_one_le_of_one_le hG1 hT4
  nlinarith

theorem originalCoarseCellVolumeFactor_bound {N δ₀ L κ K T : ℝ}
    (hT : 1 ≤ T) (hκ0 : 0 ≤ κ) (hκ : κ ≤ T) (hK0 : 0 ≤ K) (hK : K ≤ T)
    (hG : 1 ≤ N ^ (2 * δ₀ * L)) :
    originalCoarseCellVolumeFactor N δ₀ L κ K ≤
      1024000 * T ^ 14 * (N ^ (2 * δ₀ * L)) ^ 4 := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hG0 : 0 ≤ N ^ (2 * δ₀ * L) := zero_le_one.trans hG
  have hr := originalCoarseCellRadius_bound hT hκ0 hκ hK0 hK hG
  have hr0 : 0 ≤ originalCoarseCellRadius N δ₀ L κ K := by
    unfold originalCoarseCellRadius
    positivity
  unfold originalCoarseCellVolumeFactor
  calc
    _ ≤ 16 * T ^ 2 * N ^ (2 * δ₀ * L) * (2 * (20 * N ^ (2 * δ₀ * L) * T ^ 4)) ^ 3 := by
      gcongr
    _ = _ := by ring

theorem sameAmplitudeCellCountConstant_bound {W : ℕ} (p : OriginalPath W)
    {N δ₀ L Kworld K θ T : ℝ} (hT : 1 ≤ T) (hκ0 : 0 ≤ p.κ) (hκ : p.κ ≤ T)
    (hKworld0 : 0 ≤ Kworld) (hKworld : Kworld ≤ T) (hK0 : 0 ≤ K) (hK : K ≤ T)
    (hθ : 0 < θ) (hθinv : θ⁻¹ ≤ T) (hG : 1 ≤ N ^ (2 * δ₀ * L)) :
    sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ ≤
      65536000 * T ^ 19 * (N ^ (2 * δ₀ * L)) ^ 4 := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hG0 : 0 ≤ N ^ (2 * δ₀ * L) := zero_le_one.trans hG
  have hvol := originalCoarseCellVolumeFactor_bound hT hκ0 hκ hK0 hK hG
  have hvol0 : 0 ≤ originalCoarseCellVolumeFactor N δ₀ L p.κ K := by
    unfold originalCoarseCellVolumeFactor originalCoarseCellRadius
    positivity
  unfold sameAmplitudeCellCountConstant
  rw [div_eq_mul_inv]
  calc
    _ ≤ (64 * T ^ 2 * T ^ 2 * (1024000 * T ^ 14 * (N ^ (2 * δ₀ * L)) ^ 4)) * T := by
      gcongr
    _ = _ := by ring

def cellBandPolynomialConstant : ℝ := 1 + 35651584 * (Narrow.spatialBandMultiplicity 2 : ℝ)

theorem classBandMassConstant_bound {W : ℕ} (p : OriginalPath W)
    {N α Uclass A base T : ℝ} (hN : 0 < N) (hT : 1 ≤ T)
    (hκ1 : 1 ≤ p.κ) (hκ : p.κ ≤ T) (hα : N ^ α ≤ T)
    (hU0 : 0 ≤ Uclass) (hU : Uclass ≤ T) (hA0 : 0 ≤ A) (hA : A ≤ T) (hbase : N ^ base ≤ T) :
    classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ N α Uclass)
      (A * N ^ base) (1 / (2 * p.κ)) ≤ cellBandPolynomialConstant * T ^ 14 := by
  have hκ0 : 0 < p.κ := zero_lt_one.trans_le hκ1
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hTT5 : T ≤ T ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hT (show 1 ≤ 5 by decide)
  have hTT14 : T ≤ T ^ 14 := by
    simpa only [pow_one] using pow_le_pow_right₀ hT (show 1 ≤ 14 by decide)
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hU2 : Uclass ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hU0 hU 2
  have hUterm : 1 + Uclass ^ 2 ≤ 2 * T ^ 2 := by linarith
  have hE : packetCoreError p.κ N α Uclass ≤ 17 * T ^ 5 := by
    unfold packetCoreError
    calc
      _ ≤ 16 * T * T ^ 4 + T ^ 5 := by
        gcongr
        exact hU.trans hTT5
      _ = _ := by ring
  have hE0 : 0 ≤ packetCoreError p.κ N α Uclass := by unfold packetCoreError; positivity
  have heq : 16 * (1 + Uclass ^ 2) * regularCoreSlabConstant p.κ (2 * p.κ)
      (packetCoreError p.κ N α Uclass) (A * N ^ base) (1 / (2 * p.κ)) =
        1048576 * (Narrow.spatialBandMultiplicity 2 : ℝ) * p.κ ^ 5 *
          (1 + Uclass ^ 2) * packetCoreError p.κ N α Uclass * A * N ^ base := by
    unfold regularCoreSlabConstant
    field_simp
    <;> ring
  unfold classBandMassConstant
  rw [heq]
  apply max_le
  · have hconst : 1 ≤ cellBandPolynomialConstant := by
      unfold cellBandPolynomialConstant
      have hh : 0 ≤ (Narrow.spatialBandMultiplicity 2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hconst (pow_nonneg hT0 14)
    exact (hκ.trans hTT14).trans (by simpa only [one_mul] using hmul)
  · calc
      _ ≤ 1048576 * (Narrow.spatialBandMultiplicity 2 : ℝ) * T ^ 5 *
          (2 * T ^ 2) * (17 * T ^ 5) * T * T := by gcongr
      _ = 35651584 * (Narrow.spatialBandMultiplicity 2 : ℝ) * T ^ 14 := by ring
      _ ≤ _ := by unfold cellBandPolynomialConstant; nlinarith [pow_nonneg hT0 14]

def packetCellPolynomialConstant : ℝ := 65536000 * cellBandPolynomialConstant

theorem packet_cell_coefficient_bound {W : ℕ} (p : OriginalPath W)
    {N δ₀ L Kworld K θ α Uclass A base T : ℝ} (hN : 0 < N) (hT : 1 ≤ T)
    (hκ1 : 1 ≤ p.κ) (hκ : p.κ ≤ T)
    (hKworld0 : 0 ≤ Kworld) (hKworld : Kworld ≤ T) (hK0 : 0 ≤ K) (hK : K ≤ T)
    (hθ : 0 < θ) (hθinv : θ⁻¹ ≤ T) (hG : 1 ≤ N ^ (2 * δ₀ * L))
    (hα : N ^ α ≤ T) (hU0 : 0 ≤ Uclass) (hU : Uclass ≤ T)
    (hA0 : 0 ≤ A) (hA : A ≤ T) (hbase : N ^ base ≤ T) :
    sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ *
      classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ N α Uclass)
        (A * N ^ base) (1 / (2 * p.κ)) ≤
          packetCellPolynomialConstant * T ^ 33 * (N ^ (2 * δ₀ * L)) ^ 4 := by
  have hκ0 : 0 ≤ p.κ := zero_le_one.trans hκ1
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hc := sameAmplitudeCellCountConstant_bound p hT hκ0 hκ hKworld0 hKworld hK0 hK hθ hθinv hG
  have hb := classBandMassConstant_bound p hN hT hκ1 hκ hα hU0 hU hA0 hA hbase
  have hb0 : 0 ≤ classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ N α Uclass)
      (A * N ^ base) (1 / (2 * p.κ)) := hκ0.trans (le_max_left _ _)
  apply (mul_le_mul hc hb hb0 (by positivity)).trans_eq
  unfold packetCellPolynomialConstant
  ring

theorem cell_adjustable_profile_error {d τ pad loss ε : ℝ} (hd : d ≤ 1)
    (hpad0 : 0 ≤ pad) (hloss0 : 0 ≤ loss) (hτ : τ ≤ ε) (hpad : pad ≤ ε) (hloss : loss ≤ ε) :
    2 * τ + d * (pad + 2 * loss) ≤ 5 * ε := by
  have hh := mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ pad + 2 * loss)
  nlinarith

/-- All non-profile factors cost 38 adjustable powers. The coefficient
16 of the fixed profile error is independent of every format and mesh. -/
theorem packet_cell_profile_power_bound {N ε δ₀ L d τ pad loss gain fclass : ℝ}
    (hN : 1 ≤ N) (hd : d ≤ 1) (hpad0 : 0 ≤ pad) (hloss0 : 0 ≤ loss)
    (hτ : τ ≤ ε) (hpad : pad ≤ ε) (hloss : loss ≤ ε) :
    (N ^ ε) ^ 33 * (N ^ (2 * δ₀ * L)) ^ 4 * N ^ (-fclass + τ + d * loss + 4 * δ₀ * L) *
      N ^ (τ + 4 * δ₀ * L + d * (pad + loss) - gain / 2) ≤
        N ^ (-fclass + 16 * δ₀ * L + 38 * ε - gain / 2) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hT : (N ^ ε) ^ 33 = N ^ (33 * ε) := by
    rw [← Real.rpow_natCast (N ^ ε) 33, ← Real.rpow_mul hN0.le]
    congr 1
    norm_num
    ring
  have hG : (N ^ (2 * δ₀ * L)) ^ 4 = N ^ (8 * δ₀ * L) := by
    rw [← Real.rpow_natCast (N ^ (2 * δ₀ * L)) 4, ← Real.rpow_mul hN0.le]
    congr 1
    norm_num
    ring
  rw [hT, hG, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN
  have hh := cell_adjustable_profile_error hd hpad0 hloss0 hτ hpad hloss
  nlinarith

theorem packet_cell_gain_budget {δL ε gain : ℝ} (hδ : δL ≤ gain / 1000)
    (hε : ε ≤ gain / 1000) (hgain : 0 ≤ gain) :
    16 * δL + 38 * ε ≤ gain / 4 := by linarith

/-- The complete actual S2 scalar factor: all format-independent profile
losses are displayed, including the genuine infinite amplitude sum. -/
theorem packet_cell_total_factor_bound {W : ℕ} (p : OriginalPath W)
    {N δ₀ L Kworld K θ α Uclass A base ε d τ pad loss gain fclass : ℝ}
    (hN : 1 ≤ N) (hε : 0 ≤ ε) (hδ : 0 ≤ δ₀ * L)
    (hκ1 : 1 ≤ p.κ) (hκ : p.κ ≤ N ^ ε)
    (hKworld0 : 0 ≤ Kworld) (hKworld : Kworld ≤ N ^ ε) (hK0 : 0 ≤ K) (hK : K ≤ N ^ ε)
    (hθ : 0 < θ) (hθinv : θ⁻¹ ≤ N ^ ε)
    (hα : N ^ α ≤ N ^ ε) (hU0 : 0 ≤ Uclass) (hU : Uclass ≤ N ^ ε)
    (hA0 : 0 ≤ A) (hA : A ≤ N ^ ε) (hbase : N ^ base ≤ N ^ ε)
    (hd : d < 1) (hpad0 : 0 ≤ pad) (hloss0 : 0 ≤ loss)
    (hτ : τ ≤ ε) (hpad : pad ≤ ε) (hloss : loss ≤ ε) :
    N ^ (-fclass + τ + d * loss + 4 * δ₀ * L) *
      ((sameAmplitudeCellCountConstant p N δ₀ L Kworld K θ *
        classBandMassConstant p Uclass (2 * p.κ) (packetCoreError p.κ N α Uclass)
          (A * N ^ base) (1 / (2 * p.κ)) *
            N ^ (τ + 4 * δ₀ * L + d * (pad + loss) - gain / 2)) /
              (1 - (2 : ℝ) ^ (-((1 - d) / 2)))) ≤
      (packetCellPolynomialConstant / (1 - (2 : ℝ) ^ (-((1 - d) / 2)))) *
        N ^ (-fclass + 16 * δ₀ * L + 38 * ε - gain / 2) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hT : 1 ≤ N ^ ε := Real.one_le_rpow hN hε
  have hG : 1 ≤ N ^ (2 * δ₀ * L) := Real.one_le_rpow hN (by nlinarith)
  have hcoeff := packet_cell_coefficient_bound p hN0 hT hκ1 hκ hKworld0 hKworld hK0 hK
    hθ hθinv hG hα hU0 hU hA0 hA hbase
  have hpower := packet_cell_profile_power_bound (δ₀ := δ₀) (L := L) (fclass := fclass) (gain := gain)
    hN hd.le hpad0 hloss0 hτ hpad hloss
  have hden : 0 < 1 - (2 : ℝ) ^ (-((1 - d) / 2)) := by
    have hh := (amplitude_decay_ratio_lt_one (show 0 < (1 - d) / 2 by linarith)).2
    linarith
  have hconst : 0 ≤ packetCellPolynomialConstant := by
    unfold packetCellPolynomialConstant cellBandPolynomialConstant
    positivity
  calc
    _ ≤ (packetCellPolynomialConstant / (1 - (2 : ℝ) ^ (-((1 - d) / 2)))) *
        ((N ^ ε) ^ 33 * (N ^ (2 * δ₀ * L)) ^ 4 *
          N ^ (-fclass + τ + d * loss + 4 * δ₀ * L) *
            N ^ (τ + 4 * δ₀ * L + d * (pad + loss) - gain / 2)) := by
      have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoeff hden.le)
        (by positivity : 0 ≤ N ^ (-fclass + τ + d * loss + 4 * δ₀ * L) *
          N ^ (τ + 4 * δ₀ * L + d * (pad + loss) - gain / 2))
      convert hh using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower (div_nonneg hconst hden.le)

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
