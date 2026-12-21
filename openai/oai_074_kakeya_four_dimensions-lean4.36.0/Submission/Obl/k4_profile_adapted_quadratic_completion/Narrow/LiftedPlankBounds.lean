import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeOriginalFrames
import Submission.Obl.k4_native_finite_terminal_atlas_lift.FrameComposition

/-! Fixed polynomial budgets and actual determinant gain of the lifted plank frames. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open Set
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource (OriginalPath originalPlankFrame)

noncomputable section

/-- The accepted affine composition estimate gives a fixed power for the SAME lifted
center and velocity used by the output chart. -/
theorem lifted_plank_center_bound (F : Frame) {N : ℝ} {M : ℕ} (hN : 2 ≤ N)
    (ht : |F.t₀| ≤ 1) (hq : |F.q⁻¹| ≤ N ^ M)
    (hcu : ‖F.c‖ + ‖F.u‖ ≤ N ^ M)
    (hD : (∑ i : Fin 2, ∑ j : Fin 2, |F.D i j|) ≤ N ^ M)
    (c u : Plane) (hcu' : ‖c‖ + ‖u‖ ≤ 2) :
    ‖F.liftCenter c u‖ + ‖F.liftSpeed u‖ ≤ N ^ (2 * M + 3) := by
  have hN1 : 1 ≤ N := by linarith
  have hh := Submission.Obl.k4_native_finite_terminal_atlas_lift.composite_center_velocity_bound
    (H := N ^ M) (H' := 2) (one_le_pow₀ hN1) (by norm_num) ht hq hcu hcu' hD
  change ‖F.liftCenter c u‖ + ‖F.liftSpeed u‖ ≤ 4 * (N ^ M) ^ 2 * 2 at hh
  apply hh.trans
  have h8 : 8 ≤ N ^ 3 := by
    simpa only [show (2 : ℝ)^3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 3
  calc 4 * (N ^ M) ^ 2 * 2 = N ^ (2 * M) * 8 := by rw [pow_mul]; ring
       _ ≤ N ^ (2 * M) * N ^ 3 := mul_le_mul_of_nonneg_left h8 (by positivity)
       _ = _ := (pow_add _ _ _).symm

/-- The true fine mesh and bounded plank-frame entries give the complete lifted matrix
and inverse budget, fixed before the eventual exceptional exponent. -/
theorem lifted_plank_matrix_bound (F : Frame) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    {N : ℝ} {M H D : ℕ} (hN : 2 ≤ N)
    (hF : (∑ i : Fin 2, ∑ j : Fin 2, (|F.D i j| + |F.D⁻¹ i j|)) ≤ N ^ M)
    (hQ : (∑ i : Fin 2, ∑ j : Fin 2, (|Q i j| + |Q⁻¹ i j|)) ≤ 32 * (D : ℝ))
    (hmesh : (D : ℝ) ≤ N ^ H) :
    (∑ i : Fin 2, ∑ j : Fin 2, (|(F.D * Q) i j| + |(F.D * Q)⁻¹ i j|)) ≤
      N ^ (M + H + 6) := by
  have h32 : 32 ≤ N ^ 5 := by
    simpa only [show (2 : ℝ)^5 = 32 by norm_num] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 5
  have hQ' : (∑ i : Fin 2, ∑ j : Fin 2, (|Q i j| + |Q⁻¹ i j|)) ≤ N ^ (H + 5) := by
    calc _ ≤ 32 * (D : ℝ) := hQ
         _ ≤ N ^ 5 * N ^ H := mul_le_mul h32 hmesh (Nat.cast_nonneg _) (by positivity)
         _ = _ := by rw [← pow_add]; congr 1; omega
  simpa only [Nat.add_assoc] using lift_frame_bounds F.D Q hN hF hQ'

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → MeasureTheory.Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp in
/-- The original parent chart supplies every input of the lifted center/matrix budgets.
Its raw format exponent occurs only in a fixed polynomial bound. -/
theorem original_plank_lift_inputs (hN : 2 ≤ N) (hσ : σ ≤ 1)
    {MT : ℕ} (b : Fin p.C) (hT : (2 : ℝ) ^ p.T (p.lev b) ≤ N ^ MT) :
    let F := originalPlankFrame p b
    let M := Mp + MT + 4
    |F.t₀| ≤ 1 ∧ |F.q⁻¹| ≤ N ^ M ∧ ‖F.c‖ + ‖F.u‖ ≤ N ^ M ∧
      (∑ i : Fin 2, ∑ j : Fin 2, (|F.D i j| + |F.D⁻¹ i j|)) ≤ N ^ M := by
  let M := Mp + MT + 4
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hκ1 := hp.one_le_slack
  have hκN : p.κ ≤ N := hp.slack_le.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hσ)
  have hk : 0 < 4 * p.κ := by linarith
  have hscale : 4 * p.κ ≤ N ^ 3 := by
    have h4 : 4 ≤ N ^ 2 := by
      simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 2
    calc 4 * p.κ ≤ 4 * N := mul_le_mul_of_nonneg_left hκN (by norm_num)
         _ ≤ N ^ 2 * N := mul_le_mul_of_nonneg_right h4 hN0.le
         _ = _ := by ring
  have hscaleInv : (4 * p.κ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc := hp.chart b
  have hdet : IsUnit (p.frame b).det := isUnit_iff_ne_zero.mpr hc.1
  have hinv := Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.real_smul_matrix_inv
    (4 * p.κ) hk.ne' (p.frame b) hdet
  have hA : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, |p.frame b i j| := by positivity
  have hAi : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, |(p.frame b)⁻¹ i j| := by positivity
  have hbudget : (∑ i : Fin 2, ∑ j : Fin 2, |p.frame b i j|) +
      (∑ i : Fin 2, ∑ j : Fin 2, |(p.frame b)⁻¹ i j|) ≤ N ^ Mp := by
    simpa only [Finset.sum_add_distrib] using hc.2.2.1
  have hAs : (∑ i : Fin 2, ∑ j : Fin 2, |((4 * p.κ) • p.frame b) i j|) ≤ N ^ (Mp + 3) := by
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hk, ← Finset.mul_sum]
    calc _ ≤ N ^ 3 * N ^ Mp := mul_le_mul hscale (by linarith) hA (by positivity)
         _ = _ := by rw [← pow_add]; congr 1; omega
  have hAis : (∑ i : Fin 2, ∑ j : Fin 2, |((4 * p.κ) • p.frame b)⁻¹ i j|) ≤ N ^ Mp := by
    rw [hinv]
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hk, ← Finset.mul_sum]
    exact (mul_le_of_le_one_left hAi hscaleInv).trans (by linarith)
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
      (|((4 * p.κ) • p.frame b) i j| + |((4 * p.κ) • p.frame b)⁻¹ i j|)) ≤ N ^ M := by
    simp only [Finset.sum_add_distrib]
    have hMp : N ^ Mp ≤ N ^ (Mp + 3) := pow_le_pow_right₀ hN1 (by omega)
    calc _ ≤ 2 * N ^ (Mp + 3) := by linarith
         _ ≤ N * N ^ (Mp + 3) := mul_le_mul_of_nonneg_right hN (by positivity)
         _ = N ^ (Mp + 4) := by rw [← pow_succ']
         _ ≤ N ^ M := pow_le_pow_right₀ hN1 (by omega)
  have hclock : 0 < (2 : ℝ) ^ p.T (p.lev b) := by positivity
  have hj : (p.bin b : ℝ) ≤ (2 : ℝ) ^ p.T (p.lev b) := by
    exact_mod_cast (Nat.le_of_lt (hp.label_bin b))
  refine ⟨?_, ?_, ?_, hsum⟩
  · change |(p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b)| ≤ 1
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one hclock).mpr hj
  · change |(((2 : ℝ) ^ p.T (p.lev b))⁻¹)⁻¹| ≤ N ^ M
    rw [inv_inv, abs_of_pos hclock]
    exact hT.trans (pow_le_pow_right₀ hN1 (by omega))
  · exact hc.2.1.trans (pow_le_pow_right₀ hN1 (by omega))

include hp in
/-- The original parent size bound and the actual bounded plank frame supply the exact
chart-size budget, with only the original slack squared. -/
theorem original_lifted_plank_size (b : Fin p.C) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : (∑ i : Fin 2, ∑ j : Fin 2, |Q i j|) ≤ 16) :
    (∑ i : Fin 2, ∑ j : Fin 2, |((originalPlankFrame p b).D * Q) i j|) ≤
      64 * p.κ ^ 2 / (2 : ℝ) ^ p.T (p.lev b) := by
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hk : 0 < 4 * p.κ := by linarith [hp.one_le_slack]
  have hF : (∑ i : Fin 2, ∑ j : Fin 2, |(originalPlankFrame p b).D i j|) ≤
      4 * p.κ * (p.κ / (2 : ℝ) ^ p.T (p.lev b)) := by
    change (∑ i : Fin 2, ∑ j : Fin 2, |((4 * p.κ) • p.frame b) i j|) ≤ _
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hk, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hp.chart b).2.2.2.1 hk.le
  calc _ ≤ (∑ i : Fin 2, ∑ j : Fin 2, |(originalPlankFrame p b).D i j|) *
            (∑ i : Fin 2, ∑ j : Fin 2, |Q i j|) := matrix_l1_mul_le _ _
       _ ≤ (4 * p.κ * (p.κ / (2 : ℝ) ^ p.T (p.lev b))) * 16 :=
         mul_le_mul hF hQ (by positivity) (by positivity)
       _ = _ := by ring

include hp in
/-- The SAME lifted matrix has the actual full-gain determinant once the coarse mesh is
deep enough. The only additional geometric loss is the original profile tolerance. -/
theorem original_lifted_plank_det (hN : 0 < N) (b : Fin p.C)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) {Dc : ℝ} (hDc : 0 < Dc)
    (hthin : |Q.det| ≤ 8 / Dc) :
    |((originalPlankFrame p b).D * Q).det| * (4 : ℝ) ^ p.T (p.lev b) ≤
      (128 * p.κ ^ 2 / Dc) * N ^ (-(p.nw (p.lev b) - δ₀ * L)) := by
  have hκ : 0 < 4 * p.κ := by linarith [hp.one_le_slack]
  have heq : |((originalPlankFrame p b).D * Q).det| * (4 : ℝ) ^ p.T (p.lev b) =
      16 * p.κ ^ 2 * |Q.det| * (|(p.frame b).det| * (4 : ℝ) ^ p.T (p.lev b)) := by
    change |(((4 * p.κ) • p.frame b) * Q).det| * (4 : ℝ) ^ p.T (p.lev b) = _
    rw [Matrix.det_mul, Matrix.det_smul]
    simp only [abs_mul, abs_pow, abs_of_pos hκ, Fintype.card_fin]
    ring
  rw [heq]
  calc _ ≤ (16 * p.κ ^ 2) * (8 / Dc) * N ^ (-(p.nw (p.lev b) - δ₀ * L)) :=
         mul_le_mul (mul_le_mul_of_nonneg_left hthin (by positivity)) (hp.narrowness b).2
           (by positivity) (by positivity)
       _ = _ := by ring

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
