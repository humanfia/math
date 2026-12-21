import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CellCoefficientBounds
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NarrowClassScales

/-! Fixed-source S2 constants fit in one adjustable power envelope. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

def preclassS2EnvelopePower (J : ℕ) : ℕ := preclassMarkedPower J * (J + 1) + 20
def preclassS2Cost (J : ℕ) : ℕ := 38 * preclassS2EnvelopePower J + 1000 * (J + 1) + 2

def preclassAmplitudeConstant (d₁ : ℝ) : ℝ :=
  packetCellPolynomialConstant / (1 - (2 : ℝ) ^ (-((1 - d₁) / 2)))

theorem preclassS2_power_bounds (J : ℕ) :
    1 ≤ preclassS2EnvelopePower J ∧ 3 ≤ preclassS2EnvelopePower J ∧
    12 ≤ preclassS2EnvelopePower J ∧ preclassMarkedPower J ≤ preclassS2EnvelopePower J ∧
    preclassMarkedPower J * J + 1 ≤ preclassS2EnvelopePower J := by
  unfold preclassS2EnvelopePower
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · have hh : preclassMarkedPower J ≤ preclassMarkedPower J * (J + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · rw [Nat.mul_add]
    omega

theorem preclassAmplitudeConstant_nonneg {d₁ : ℝ} (hd₁ : d₁ < 1) :
    0 ≤ preclassAmplitudeConstant d₁ := by
  have hden : 0 < 1 - (2 : ℝ) ^ (-((1 - d₁) / 2)) := by
    have hh := (amplitude_decay_ratio_lt_one (show 0 < (1 - d₁) / 2 by linarith)).2
    linarith
  unfold preclassAmplitudeConstant packetCellPolynomialConstant cellBandPolynomialConstant
  positivity

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- Every norming, discriminant-core and source-floor factor of the actual
cell coefficient lies below this one power. The coefficient of the fixed
profile error is independent of that power and of the final fine mesh. -/
theorem preclass_s2_envelope {W : ℕ} (p : OriginalPath W)
    {N lam δ₀ L Kworld K α d₁ prep pad loss gain fclass : ℝ} (J : ℕ)
    (hN : 1 ≤ N) (hlam : 0 ≤ lam) (hH : 1936 ≤ N ^ lam)
    (hκ : 1 ≤ p.κ) (hκH : p.κ ≤ N ^ lam)
    (hKw0 : 0 ≤ Kworld) (hKw : Kworld ≤ N ^ lam)
    (hK0 : 0 ≤ K) (hK : K ≤ N ^ lam) (hα : N ^ α ≤ N ^ lam)
    (hδ : 0 ≤ δ₀ * L) (hd₁ : d₁ < 1)
    (hconst : preclassAmplitudeConstant d₁ ≤ N ^ lam)
    (hpad0 : 0 ≤ pad) (hloss0 : 0 ≤ loss)
    (hprep : prep ≤ lam) (hpad : pad ≤ lam) (hloss : loss ≤ lam) :
    (2 * (Fintype.card (RefinedMark (((N ^ lam) ^ 100)⁻¹) (preclassRefineMesh (N ^ lam) J)) : ℝ)) *
      (N ^ (-fclass + prep + d₁ * loss + 4 * δ₀ * L) *
        ((sameAmplitudeCellCountConstant p N δ₀ L Kworld K (((N ^ lam) ^ preclassMarkedPower J)⁻¹) *
          classBandMassConstant p (narrowClassCeiling N α) (2 * p.κ)
            (packetCoreError p.κ N α (narrowClassCeiling N α))
            ((2 * ((N ^ lam) ^ preclassMarkedPower J) ^ J) * N ^ (12 * lam)) (1 / (2 * p.κ)) *
          N ^ (prep + 4 * δ₀ * L + d₁ * (pad + loss) - gain / 2)) /
            (1 - (2 : ℝ) ^ (-((1 - d₁) / 2))))) ≤
      N ^ (-fclass + 16 * δ₀ * L + (preclassS2Cost J : ℝ) * lam - gain / 2) := by
  let H := N ^ lam
  let P := preclassS2EnvelopePower J
  let eps := (P : ℝ) * lam
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hH0 : 0 < H := Real.rpow_pos_of_pos hN0 _
  have hH1 : 1 ≤ H := by dsimp only [H]; linarith
  have hP := preclassS2_power_bounds J
  have hpow (n : ℕ) : H ^ n = N ^ ((n : ℝ) * lam) := by
    dsimp only [H]
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    ring
  have hT : H ^ P = N ^ eps := hpow P
  have hHH : H ≤ N ^ eps := by
    rw [← hT]
    simpa only [pow_one] using pow_le_pow_right₀ hH1 hP.1
  have hleps : lam ≤ eps := by
    have hPr : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP.1
    dsimp only [eps]
    nlinarith only [hlam,hPr]
  have hU0 : 0 ≤ narrowClassCeiling N α := by unfold narrowClassCeiling; positivity
  have hUH : narrowClassCeiling N α ≤ H ^ 3 := by
    have hα2 : N ^ (2 * α) ≤ H ^ 2 := by
      rw [mul_comm 2 α,Real.rpow_mul hN0.le]
      norm_num
      exact pow_le_pow_left₀ (Real.rpow_nonneg hN0.le _) hα 2
    unfold narrowClassCeiling
    calc 4 * N ^ (2 * α) ≤ H * H ^ 2 := by gcongr; dsimp only [H]; linarith
         _ = _ := by ring
  have hθ : 0 < (H ^ preclassMarkedPower J)⁻¹ := by positivity
  have hθinv : ((H ^ preclassMarkedPower J)⁻¹)⁻¹ ≤ N ^ eps := by
    rw [inv_inv,← hT]
    exact pow_le_pow_right₀ hH1 hP.2.2.2.1
  have hA0 : 0 ≤ 2 * (H ^ preclassMarkedPower J) ^ J := by positivity
  have hA : 2 * (H ^ preclassMarkedPower J) ^ J ≤ N ^ eps := by
    rw [← hT]
    have scale (m : ℕ) (hm : m * J + 1 ≤ P) : 2 * (H ^ m) ^ J ≤ H ^ P := by
      have h2 : 2 ≤ H := by dsimp only [H]; linarith only [hH]
      refine le_trans ?_ (pow_le_pow_right₀ hH1 hm)
      rw [pow_succ, pow_mul, mul_comm _ H]
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (pow_nonneg hH0.le m) J)
    exact scale (preclassMarkedPower J) hP.2.2.2.2
  have hbase : N ^ (12 * lam) ≤ N ^ eps := by
    have hh := hpow 12
    norm_num only [Nat.cast_ofNat] at hh
    rw [← hh,← hT]
    exact pow_le_pow_right₀ hH1 hP.2.2.1
  have hcoeff := packet_cell_total_factor_bound p
    (θ := (H ^ preclassMarkedPower J)⁻¹) (A := 2 * (H ^ preclassMarkedPower J) ^ J)
    hN (hlam.trans hleps) hδ hκ
    (hκH.trans hHH) hKw0 (hKw.trans hHH) hK0 (hK.trans hHH) hθ hθinv
    (hα.trans hHH) hU0 (hUH.trans (by rw [← hT]; exact pow_le_pow_right₀ hH1 hP.2.1))
    hA0 hA hbase hd₁ hpad0 hloss0 (hprep.trans hleps) (hpad.trans hleps) (hloss.trans hleps)
    (gain := gain) (fclass := fclass)
  have hcard := preclass_refined_count (show 729 ≤ H by dsimp only [H]; linarith) J
  have hmark : 2 * (Fintype.card (RefinedMark ((H ^ 100)⁻¹) (preclassRefineMesh H J)) : ℝ) ≤
      H ^ (1000 * (J + 1) + 1) := by
    calc _ ≤ H * H ^ (1000 * (J + 1)) := by gcongr; dsimp only [H]; linarith
         _ = _ := by rw [pow_succ]; ring
  have hconst0 := preclassAmplitudeConstant_nonneg hd₁
  calc _ ≤ (2 * (Fintype.card (RefinedMark ((H ^ 100)⁻¹) (preclassRefineMesh H J)) : ℝ)) *
          (preclassAmplitudeConstant d₁ * N ^ (-fclass + 16 * δ₀ * L + 38 * eps - gain / 2)) :=
         mul_le_mul_of_nonneg_left hcoeff (by positivity)
       _ ≤ H ^ (1000 * (J + 1) + 1) *
          (preclassAmplitudeConstant d₁ * N ^ (-fclass + 16 * δ₀ * L + 38 * eps - gain / 2)) :=
         mul_le_mul_of_nonneg_right hmark (mul_nonneg hconst0 (Real.rpow_nonneg hN0.le _))
       _ ≤ H ^ (1000 * (J + 1) + 1) *
          (H * N ^ (-fclass + 16 * δ₀ * L + 38 * eps - gain / 2)) := by gcongr
       _ = H ^ (1000 * (J + 1) + 2) *
          N ^ (-fclass + 16 * δ₀ * L + 38 * eps - gain / 2) := by rw [pow_succ]; ring
       _ = _ := by
         rw [hpow,← Real.rpow_add hN0]
         congr 1
         dsimp only [eps,P,preclassS2Cost]
         push_cast
         ring

/-- The fixed profile tolerance and one adjustable envelope pay only a
quarter of the genuine gain, leaving the strict T1 sparse comparison. -/
theorem preclass_s2_gain_budget {δL cost gain : ℝ}
    (hδ : δL ≤ gain / 1000) (hcost : cost ≤ gain / 1000) (hgain : 0 ≤ gain) :
    16 * δL + cost - gain / 2 ≤ -gain / 4 := by linarith
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
