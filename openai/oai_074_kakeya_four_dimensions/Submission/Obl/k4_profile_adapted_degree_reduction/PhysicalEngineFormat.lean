import Submission.Obl.k4_profile_adapted_degree_reduction.ActualEngineFormat
import Submission.Obl.k4_profile_adapted_degree_reduction.CoefficientBudget
import Submission.Obl.k4_clean_cover_graph_atlas.SampleParams

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def engineLiftPower (L : ℝ) (MB Mf Mt : ℕ) : ℕ :=
  MB+⌈L⌉₊+2*max Mf Mt+5

def enginePhysicalFormatPower (Ceng : ℝ) (MA MK ML : ℕ) : ℕ :=
  ⌈((MA+MK : ℕ) : ℝ)*Ceng⌉₊+2*ML+8

def physicalCoefficientBudget (Fr : Frame) (delta B K Ceng A Kc : ℝ) : ℝ :=
  |delta| * (81*(Ceng*(A*Kc)^Ceng)*liftBound Fr delta B K^2)

/-- Lifting the engine's two quadratic tests has one fixed integer
coefficient format, independent of the later slack. -/
theorem physicalCoefficientBudget_power {N Ceng A Kc delta B K : ℝ}
    {MA MK ML : ℕ} (Fr : Frame) (hN : 2 ≤ N) (hC0 : 0 ≤ Ceng) (hC : Ceng ≤ N)
    (hA0 : 0 ≤ A) (hK0 : 0 ≤ Kc) (hA : A ≤ N^MA) (hK : Kc ≤ N^MK)
    (hdelta : |delta| ≤ 1) (hLift : liftBound Fr delta B K ≤ N^ML) :
    physicalCoefficientBudget Fr delta B K Ceng A Kc ≤ N^(enginePhysicalFormatPower Ceng MA MK ML) := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNpos : ∀ j : ℕ, 0 < N^j := fun j => pow_pos hN0 j
  have hbase : A*Kc ≤ N^(MA+MK) := by
    rw [pow_add]
    exact mul_le_mul hA hK hK0 (hNpos MA).le
  have hpower : (A*Kc)^Ceng ≤ N^⌈((MA+MK : ℕ) : ℝ)*Ceng⌉₊ := by
    calc
      _ ≤ (N^(MA+MK))^Ceng := Real.rpow_le_rpow (mul_nonneg hA0 hK0) hbase hC0
      _ = N^(((MA+MK : ℕ) : ℝ)*Ceng) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul hN0.le]
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (Nat.le_ceil _)
  have h81 : 81 ≤ N^7 := (by norm_num : (81 : ℝ) ≤ (2 : ℝ)^7).trans
    (pow_le_pow_left₀ (by norm_num) hN 7)
  have hLift0 : 0 ≤ liftBound Fr delta B K := zero_le_one.trans (one_le_liftBound Fr delta B K)
  have hLift2 := pow_le_pow_left₀ hLift0 hLift 2
  unfold physicalCoefficientBudget
  calc
    _ ≤ 1*(81*(Ceng*(A*Kc)^Ceng)*liftBound Fr delta B K^2) :=
      mul_le_mul_of_nonneg_right hdelta (by positivity)
    _ ≤ N^7*(N*N^⌈((MA+MK : ℕ) : ℝ)*Ceng⌉₊)*(N^ML)^2 := by
      simp only [one_mul]
      exact mul_le_mul
        (mul_le_mul h81 (mul_le_mul hC hpower (by positivity) hN0.le) (by positivity) (by positivity))
        hLift2 (by positivity) (by positivity)
    _ = N^(7+1+⌈((MA+MK : ℕ) : ℝ)*Ceng⌉₊+ML*2) := by
      simp only [pow_add,pow_mul,pow_one]
      ring
    _ = _ := by
      congr 1
      dsimp only [enginePhysicalFormatPower]
      omega

/-- The literal lifted quadratic inherits the fixed physical format. -/
theorem engine_lift_coefficients {N Ceng A Kc delta B K : ℝ}
    {MA MK ML : ℕ} (Fr : Frame) (hN : 2 ≤ N) (hC0 : 0 ≤ Ceng) (hC : Ceng ≤ N)
    (hA0 : 0 ≤ A) (hK0 : 0 ≤ Kc) (hA : A ≤ N^MA) (hK : Kc ≤ N^MK)
    (hdelta : |delta| ≤ 1) (hLift : liftBound Fr delta B K ≤ N^ML)
    (T : MvPolynomial (Fin 4) ℝ) (hT : T.totalDegree ≤ 2)
    (hcoef : ∀ d, |T.coeff d| ≤ Ceng*(A*Kc)^Ceng) (d : Fin 4 →₀ ℕ) :
    |(liftOrig Fr delta B K T).coeff d| ≤ N^(enginePhysicalFormatPower Ceng MA MK ML) := by
  have hh := abs_coeff_liftOrig_le_of_coeff Fr delta B K T hT hcoef d
  norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.cast_ofNat] at hh
  exact hh.trans (physicalCoefficientBudget_power Fr hN hC0 hC hA0 hK0 hA hK hdelta hLift)

end
end ConicEngine

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open ConicEngine

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The actual original atlas controls the entire physical lifting map,
using only fixed problem, atlas and clock exponents. -/
theorem AtlasData.Valid.engine_liftBound_power
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 2 ≤ Nk) (hα : 0 ≤ α) {MB Mt : ℕ} (hB : ∀ w, 0 ≤ B w)
    (hBpow : ∀ w, B w ≤ Nk^MB) (hrL : r d.i ≤ L)
    (hT : (2 : ℝ)^T d.i ≤ Nk^Mt) (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) :
    liftBound (d.frameOf T j a) (δ Nk (r d.i)) (B (γ (d.Χ a))) (4*Nk^α) ≤
      Nk^(engineLiftPower L MB Mf Mt) := by
  let Fr := d.frameOf T j a
  let delta := δ Nk (r d.i)
  let MS := MB+⌈L⌉₊+1
  have hN1 : 1 ≤ Nk := by linarith
  have hN0 : 0 < Nk := by linarith
  have hδ0 : 0 < delta := by dsimp [delta,δ]; positivity
  have hBδ0 : 0 ≤ B (γ (d.Χ a))/delta := div_nonneg (hB _) hδ0.le
  have hBδ : B (γ (d.Χ a))/delta ≤ Nk^MS := by
    have hh := native_height_power_bound (Mf := 0) hN (hB (γ (d.Χ a))) (hBpow (γ (d.Χ a))) hrL
    simp only [pow_zero,mul_one,Nat.add_zero] at hh
    change (B (γ (d.Χ a))/delta)*2 ≤ Nk^MS at hh
    linarith only [hh,hBδ0]
  have hK : 1 ≤ 6*(4*Nk^α) := by
    have hh := Real.one_le_rpow hN1 hα
    nlinarith only [hh]
  have hInv : |(6*(4*Nk^α))⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hK))]
    exact inv_le_one_of_one_le₀ hK
  have hcu b := (hd.2.2.2.2.2.2.2.2.1 b).2.1.2.1
  have hQQ b := (hd.2.2.2.2.2.2.2.2.1 b).2.1.2.2.1
  have hS : Fr.substBound ≤ 5*Nk^(2*max Mf Mt) :=
    d.frameOf_substBound_le T γ j R hN hT hj hcu hQQ a
  have hS0 : 0 ≤ Fr.substBound := zero_le_one.trans Fr.one_le_substBound
  have hNS : 1 ≤ Nk^MS := one_le_pow₀ hN1
  have hbracket : 1+|(6*(4*Nk^α))⁻¹|+|B (γ (d.Χ a))/delta| ≤ 3*Nk^MS := by
    rw [abs_of_nonneg hBδ0]
    linarith only [hInv,hBδ,hNS]
  have h15 : 15 ≤ Nk^4 := (by norm_num : (15 : ℝ) ≤ (2 : ℝ)^4).trans
    (pow_le_pow_left₀ (by norm_num) hN 4)
  change (1+|(6*(4*Nk^α))⁻¹|+|B (γ (d.Χ a))/delta|)*Fr.substBound ≤ _
  calc
    _ ≤ (3*Nk^MS)*(5*Nk^(2*max Mf Mt)) := mul_le_mul hbracket hS hS0 (by positivity)
    _ = 15*Nk^(MS+2*max Mf Mt) := by rw [pow_add]; ring
    _ ≤ Nk^4*Nk^(MS+2*max Mf Mt) := mul_le_mul_of_nonneg_right h15 (by positivity)
    _ = _ := by
      rw [← pow_add]
      congr 1
      dsimp only [MS,engineLiftPower]
      omega

end
end Submission.Obl.k4_profile_adapted_degree_reduction
