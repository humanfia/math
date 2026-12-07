import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.SectionalPinching
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientPoint

open scoped BigOperators

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step
open Submission.Obl.SphereFlow__PIC2__bw_deformation_inverse

variable {n : ℕ}

theorem scalar_eq_roundCoefficient (hn : 2 ≤ n) (R : CurvatureArray n) :
    scal R = (n : ℝ) * ((n : ℝ) - 1) * roundCoefficient R := by
  rw [roundCoefficient, mul_div_cancel₀ _ (round_denominator_pos hn).ne']

theorem ricciArray_scalarFree (hn : 2 ≤ n) (R : CurvatureArray n) (i j : Fin n) :
    ricciArray (scalarFree R) i j =
      ricciArray R i j - scal R / n * (if i = j then 1 else 0) := by
  have hr : ricciArray (round n) i j = ((n : ℝ) - 1) * (if i = j then 1 else 0) :=
    ric_round i j
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [scalarFree, ricciArray, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  change ricciArray R i j - roundCoefficient R * ricciArray (round n) i j = _
  rw [hr, roundCoefficient]
  field_simp
  simp only [ricciArray]
  ring

/-- Scalar curvature is uniformly positive on the preserved pinching region. -/
theorem powerPinching_scalar_lower (hn : 3 ≤ n) {ε : ℝ} {R : CurvatureArray n}
    (hR : R ∈ powerPinchingSet n ε) : 1 ≤ scal R ∧ 2 * roundCoefficient R ≤ scal R := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ roundCoefficient R := by have := hR.2.1; linarith
  have hdim : (2 : ℝ) ≤ n * ((n : ℝ) - 1) := by nlinarith
  have h := mul_le_mul_of_nonneg_right hdim hc
  rw [← scalar_eq_roundCoefficient (by omega) R] at h
  exact ⟨hR.2.1.trans h, h⟩

theorem powerPinching_scalarFree_component (hn : 3 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {R : CurvatureArray n} (hR : R ∈ powerPinchingSet n ε) (i j k l : Fin n) :
    |scalarFree R i j k l| ≤ 2 * ε * roundCoefficient R := by
  have hc := tensor_component_sq_le (scalarFree R) i j k l
  have hnorm := scalarFreeEuclidean_norm_sq R
  have hcomp : |scalarFree R i j k l| ≤ ‖scalarFreeEuclidean n R‖ := by
    have hn := norm_nonneg (scalarFreeEuclidean n R)
    have ha := abs_nonneg (scalarFree R i j k l)
    dsimp only [defectEnergy] at hnorm
    nlinarith only [hc, hnorm, hn, ha, sq_abs (scalarFree R i j k l)]
  have hb := (defectEnergy_bound_iff hε (le_trans zero_le_one hR.2.1)).mp hR.2.2
  have hp := pinchingExponent_bounds hn
  have hpow : (2 * roundCoefficient R) ^ (pinchingExponent n / 2) ≤ 2 * roundCoefficient R := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR.2.1
      (show pinchingExponent n / 2 ≤ 1 by linarith)
  have h := hcomp.trans (hb.trans (mul_le_mul_of_nonneg_left hpow hε))
  nlinarith only [h]

/-- A fixed multiple of the scalar curvature bounds every curvature component. -/
theorem powerPinching_component (hn : 3 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    {R : CurvatureArray n} (hR : R ∈ powerPinchingSet n ε) (i j k l : Fin n) :
    |R i j k l| ≤ scal R := by
  have hround : |round n i j k l| ≤ 1 := by
    simp only [Submission.Obl.SphereFlow__PIC2__shifted_cone_step.round]
    split_ifs <;> norm_num
  have hc : 0 ≤ roundCoefficient R := by have := hR.2.1; linarith
  have hcomp := powerPinching_scalarFree_component hn hε hR i j k l
  have heq : R i j k l = scalarFree R i j k l + roundCoefficient R * round n i j k l := by
    simp only [scalarFree, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  calc
    |scalarFree R i j k l + roundCoefficient R * round n i j k l|
        ≤ |scalarFree R i j k l| + |roundCoefficient R * round n i j k l| := abs_add_le _ _
    _ ≤ 2 * ε * roundCoefficient R + roundCoefficient R := by
      rw [abs_mul, abs_of_nonneg hc]
      exact add_le_add hcomp (by simpa using mul_le_mul_of_nonneg_left hround hc)
    _ ≤ 2 * roundCoefficient R := by nlinarith [mul_le_mul_of_nonneg_right hε1 hc]
    _ ≤ scal R := (powerPinching_scalar_lower hn hR).2

/-- Curvature power pinching implies subquadratic pinching of the Ricci tensor. -/
theorem powerPinching_ricci_energy (hn : 3 ≤ n) {ε : ℝ}
    {R : CurvatureArray n} (hR : R ∈ powerPinchingSet n ε) :
    (∑ i, ∑ j, (ricciArray R i j - scal R / n * (if i = j then 1 else 0)) ^ 2) ≤
      ((n : ℝ) * ε ^ 2) * (scal R) ^ pinchingExponent n := by
  have hAlg := scalarFree_alg hR.1
  have hlast : ∀ i j k l, scalarFree R i j k l = -scalarFree R i j l k := by
    intro i j k l
    rw [hAlg.2.1, hAlg.1 k l i j, hAlg.2.1 l k i j]
  have htrace : ∑ i, ricciArray (scalarFree R) i i = 0 := scalarFree_trace (by omega) R
  have h := tracefree_ricci_norm_bound hn (scalarFree R) hAlg.1 hlast htrace
  have hN : 0 ≤ defectEnergy R := tensorPair_self_nonneg _
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := pinchingExponent_bounds hn
  have hS := powerPinching_scalar_lower hn hR
  have hrpow : (2 * roundCoefficient R) ^ pinchingExponent n ≤ scal R ^ pinchingExponent n :=
    Real.rpow_le_rpow (le_trans zero_le_one hR.2.1) hS.2 hp.1.le
  have hupper := hR.2.2.trans (mul_le_mul_of_nonneg_left hrpow (sq_nonneg ε))
  have hmult := mul_le_mul_of_nonneg_left hupper (show 0 ≤ (n : ℝ) by positivity)
  simp only [← ricciArray_scalarFree (by omega) R, pow_two]
  change 4 * (∑ i, ∑ j, ricciArray (scalarFree R) i j * ricciArray (scalarFree R) i j) ≤
    ((n : ℝ) - 2) * defectEnergy R at h
  nlinarith only [h, hN, hmult, hnR]

/-- A component bound controls the quadratic form in the Euclidean norm. -/
theorem matrix_quadratic_abs_bound (A : Fin n → Fin n → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) (v : Fin n → ℝ) :
    |∑ i, ∑ j, A i j * v i * v j| ≤ (n : ℝ) * C * ∑ i, v i ^ 2 := by
  have hterm (i j : Fin n) : |A i j * v i * v j| ≤ C * (v i ^ 2 + v j ^ 2) / 2 := by
    have h := mul_le_mul_of_nonneg_right (hA i j) (mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j)))
    have hsq := sq_nonneg (|v i| - |v j|)
    have hsq' : 2 * (|v i| * |v j|) ≤ v i ^ 2 + v j ^ 2 := by
      nlinarith only [hsq, sq_abs (v i), sq_abs (v j)]
    have hm := mul_le_mul_of_nonneg_left hsq' hC
    simp only [abs_mul] at *
    nlinarith only [h, hm]
  calc
    |∑ i, ∑ j, A i j * v i * v j| ≤ ∑ i, ∑ j, |A i j * v i * v j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, C * (v i ^ 2 + v j ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by
      simp only [mul_add, add_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- A sufficiently small preserved curvature defect gives a positive Ricci lower bound. -/
theorem powerPinching_ricci_lower (hn : 3 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : 4 * (n : ℝ) ^ 2 * ε ≤ (n : ℝ) - 1)
    {R : CurvatureArray n} (hR : R ∈ powerPinchingSet n ε) (v : Fin n → ℝ) :
    scal R / (2 * n) * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, ricciArray R i j * v i * v j := by
  have hc : 0 ≤ roundCoefficient R := by have := hR.2.1; linarith
  have hcomp (i j) : |ricciArray (scalarFree R) i j| ≤ n * (2 * ε * roundCoefficient R) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      (∑ k, |scalarFree R i k j k|) ≤ ∑ _k : Fin n, 2 * ε * roundCoefficient R :=
        Finset.sum_le_sum fun k _ => powerPinching_scalarFree_component hn hε hR i k j k
      _ = _ := by simp
  have hquad := matrix_quadratic_abs_bound (ricciArray (scalarFree R))
    (by positivity) hcomp v
  have hnonneg : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : (∑ i, ∑ j, ricciArray (scalarFree R) i j * v i * v j) =
      (∑ i, ∑ j, ricciArray R i j * v i * v j) - scal R / n * ∑ i, v i ^ 2 := by
    simp only [ricciArray_scalarFree (by omega) R, sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp only [mul_ite, mul_zero, mul_one, one_mul, zero_mul, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, mul_assoc, pow_two]
  rw [hsplit] at hquad
  have hh := (abs_le.mp hquad).1
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall hc) hnonneg
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [scalar_eq_roundCoefficient (by omega) R]
  rw [scalar_eq_roundCoefficient (by omega) R] at hh
  simp only [mul_div_assoc] at *
  field_simp at hh ⊢
  nlinarith only [hh, hm]

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
