import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeAtlasFrames
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeRowGeometry

/-!
Use the ORIGINAL parent frame for the final plank cover. Enlarging that frame
by four times its original slack bounds all assigned starts and velocities.
Original isotropic deep packets consequently stay in bounded enlargements of
the same coarse cells, even when the atlas fragment is already narrow.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting

noncomputable section

def originalPlankFrame {W : ℕ} (p : OriginalPath W) (b : Fin p.C) : Frame where
  t₀ := originalClockStart p b
  q := originalClockLength p b
  c := p.center b
  u := p.velocity b
  D := (4 * p.κ) • p.frame b

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
theorem originalPlankFrame_sizes (hN : 2 ≤ N) (hσ : σ ≤ 1)
    {MT : ℕ} (b : Fin p.C) (hT : (2 : ℝ) ^ p.T (p.lev b) ≤ N ^ MT) :
    let F := originalPlankFrame p b
    let M := Mp + MT + 3
    0 < F.q ∧ IsUnit F.D.det ∧
      F.normBound ≤ N ^ (7 * M + 4) ∧ |F.normMatrix.det|⁻¹ ≤ N ^ (7 * M + 4) := by
  let M := Mp + MT + 3
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hκ1 : 1 ≤ p.κ := hp.one_le_slack
  have hκN : p.κ ≤ N := hp.slack_le.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hσ)
  have hk : 0 < 4 * p.κ := by linarith
  have hk1 : 1 ≤ 4 * p.κ := by linarith
  have hkinv : (4 * p.κ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hkpow : 4 * p.κ ≤ N ^ 3 := by
    have hsq : 4 ≤ N ^ 2 := by nlinarith
    calc
      4 * p.κ ≤ 4 * N := mul_le_mul_of_nonneg_left hκN (by norm_num)
      _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_right hsq hN0.le
      _ = N ^ 3 := by ring
  have hc := hp.chart b
  have hdet : IsUnit (p.frame b).det := isUnit_iff_ne_zero.mpr hc.1
  have hinv := real_smul_matrix_inv (4 * p.κ) hk.ne' (p.frame b) hdet
  have hdet' : IsUnit (((4 * p.κ) • p.frame b).det) := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hk.ne') hdet.ne_zero
  have hsum0 : 0 ≤ ∑ i : Fin 2, ∑ k : Fin 2, |p.frame b i k| := by positivity
  have hsumi0 : 0 ≤ ∑ i : Fin 2, ∑ k : Fin 2, |(p.frame b)⁻¹ i k| := by positivity
  have hsumbudget :
      (∑ i : Fin 2, ∑ k : Fin 2, |p.frame b i k|) +
        (∑ i : Fin 2, ∑ k : Fin 2, |(p.frame b)⁻¹ i k|) ≤ N ^ Mp := by
    simpa only [Finset.sum_add_distrib] using hc.2.2.1
  have hDi : (∑ i : Fin 2, ∑ k : Fin 2, |((4 * p.κ) • p.frame b)⁻¹ i k|) ≤ N ^ M := by
    rw [hinv]
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul,
      abs_inv, abs_of_pos hk, ← Finset.mul_sum]
    exact (mul_le_of_le_one_left hsumi0 hkinv).trans
      ((by linarith : (∑ i : Fin 2, ∑ k : Fin 2, |(p.frame b)⁻¹ i k|) ≤ N ^ Mp).trans
        (pow_le_pow_right₀ hN1 (by dsimp [M]; omega)))
  have hDs : (∑ i : Fin 2, ∑ k : Fin 2, |((4 * p.κ) • p.frame b) i k|) ≤ N ^ M := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hk, ← Finset.mul_sum]
    calc
      _ ≤ N ^ 3 * N ^ Mp := mul_le_mul hkpow (by linarith) hsum0 (by positivity)
      _ = N ^ (Mp + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ N ^ M := pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  have hsize := dyadicFrame_sizes (N := N) (M := M) ⟨p.bin b, hp.label_bin b⟩
    (p.center b) (p.velocity b) ((4 * p.κ) • p.frame b) hN1 hdet'
    (hc.2.1.trans (pow_le_pow_right₀ hN1 (by dsimp [M]; omega))) hDi hDs
    (hT.trans (pow_le_pow_right₀ hN1 (by dsimp [M]; omega)))
  have hF : originalPlankFrame p b = dyadicFrame (p.T (p.lev b))
      ⟨p.bin b, hp.label_bin b⟩ (p.center b) (p.velocity b) ((4 * p.κ) • p.frame b) := by
    simp [originalPlankFrame, dyadicFrame, originalClockStart, originalClockLength, one_div]
  rw [← hF] at hsize
  refine ⟨originalClockLength_pos p b, hdet', ?_, ?_⟩
  · apply hsize.1.trans
    calc
      16 * N ^ (2 * M) ≤ N ^ 4 * N ^ (2 * M) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (N ^ 2 - 4)]) (by positivity)
      _ = N ^ (2 * M + 4) := by rw [← pow_add]; congr 1; omega
      _ ≤ N ^ (7 * M + 4) := pow_le_pow_right₀ hN1 (by omega)
  · exact hsize.2.trans (pow_le_pow_right₀ hN1 (show 7 * M ≤ 7 * M + 4 by omega))

include hp in
/-- Whole-block fit in the ORIGINAL parent frame yields the actual bounded
line universe for T1. It is independent of every later class/H selection. -/
theorem originalPlankFrame_lines (b : Fin p.C) (l : Trajectory)
    (hl : l ∈ p.assigned b) :
    (∀ τ ∈ Icc (0 : ℝ) 1,
      ‖planarPoint ((originalPlankFrame p b).normTraj l) τ‖ ≤ 1 / 4) ∧
      ‖Submission.Lib.K4ChartLifting.velocity ((originalPlankFrame p b).normTraj l)‖ ≤ 1 / 2 := by
  let F := originalPlankFrame p b
  have hc := hp.chart b
  have hdet : IsUnit (p.frame b).det := isUnit_iff_ne_zero.mpr hc.1
  have hk : 0 < 4 * p.κ := by linarith [hp.one_le_slack]
  have hκ0 : p.κ ≠ 0 := ne_of_gt (by linarith [hp.one_le_slack])
  have hinv := real_smul_matrix_inv (4 * p.κ) hk.ne' (p.frame b) hdet
  have hq : 0 < F.q := originalClockLength_pos p b
  have hend : F.t₀ + F.q = ((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b) := by
    dsimp [F, originalPlankFrame, originalClockStart, originalClockLength]
    ring
  have hfit : ∀ t ∈ Icc F.t₀ (F.t₀ + F.q),
      ‖Matrix.toEuclideanLin F.D⁻¹ (planarPoint l t - F.c - t • F.u)‖ ≤ 1 / 4 := by
    intro t ht
    rw [hend] at ht
    have hh := (((hc.2.2.2.2.2.2.2.2.2.1 l hl).2.2 t ht).1)
    change ‖Matrix.toEuclideanLin (p.frame b)⁻¹
      (planarPoint l t - p.center b - t • p.velocity b)‖ ≤ p.κ at hh
    change ‖Matrix.toEuclideanLin ((4 * p.κ) • p.frame b)⁻¹
      (planarPoint l t - p.center b - t • p.velocity b)‖ ≤ _
    simp only [hinv, map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hk)]
    calc
      _ ≤ (4 * p.κ)⁻¹ * p.κ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 1 / 4 := by field_simp [hκ0]
  have hnorm (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖planarPoint (F.normTraj l) τ‖ ≤ 1 / 4 :=
    F.norm_planar_normTraj_le hq l hfit τ hτ
  refine ⟨hnorm, ?_⟩
  rw [velocity_eq_sub]
  have hzero : ‖Submission.Lib.K4ChartLifting.planarPoint
      ((originalPlankFrame p b).normTraj l) 0‖ ≤ 1 / 4 := hnorm 0 ⟨le_rfl, zero_le_one⟩
  have hone : ‖Submission.Lib.K4ChartLifting.planarPoint
      ((originalPlankFrame p b).normTraj l) 1‖ ≤ 1 / 4 := hnorm 1 ⟨zero_le_one, le_rfl⟩
  exact (norm_sub_le _ _).trans (by linarith only [hzero, hone])

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
