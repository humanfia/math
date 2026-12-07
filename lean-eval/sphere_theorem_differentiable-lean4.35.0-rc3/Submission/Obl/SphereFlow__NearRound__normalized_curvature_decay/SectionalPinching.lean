import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.InitialPinching

open scoped BigOperators

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step (round)
open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder (form dot)

def planeArray {n : ℕ} (u v : Fin n → ℝ) : CurvatureArray n :=
  fun i j k l => u i * v j * u k * v l

theorem tensorEuclidean_inner {n : ℕ} (R S : CurvatureArray n) :
    inner ℝ (tensorEuclideanLinear n R) (tensorEuclideanLinear n S) = tensorPair R S := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type, tensorPair]
  change (∑ i, ∑ j, ∑ k, ∑ l, S i j k l * R i j k l) = _
  simp only [mul_comm]

theorem tensorPair_planeArray {n : ℕ} (R : CurvatureArray n) (u v : Fin n → ℝ) :
    tensorPair R (planeArray u v) = form R u v u v := by
  simp only [tensorPair, planeArray,
    Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.form_apply, mul_assoc]

theorem planeArray_norm {n : ℕ} (u v : Fin n → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) :
    ‖tensorEuclideanLinear n (planeArray u v)‖ = 1 := by
  have hs : tensorPair (planeArray u v) (planeArray u v) =
      dot u u * dot v v * dot u u * dot v v := by
    have heq (i j k l : Fin n) : planeArray u v i j k l * planeArray u v i j k l =
        (u i * u i) * (v j * v j) * (u k * u k) * (v l * v l) := by
      dsimp [planeArray]
      ring
    simp only [tensorPair, heq]
    simp only [← Finset.mul_sum, ← Finset.sum_mul,
      Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.dot_apply]
  rw [hu, hv] at hs
  have he := tensorEuclidean_norm_sq (planeArray u v)
  rw [hs] at he
  nlinarith [norm_nonneg (tensorEuclideanLinear n (planeArray u v))]

theorem sectional_abs_le_tensorNorm {n : ℕ} (R : CurvatureArray n) (u v : Fin n → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) :
    |form R u v u v| ≤ ‖tensorEuclideanLinear n R‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ)
    (tensorEuclideanLinear n R) (tensorEuclideanLinear n (planeArray u v))
  simpa only [tensorEuclidean_inner, tensorPair_planeArray, Real.norm_eq_abs,
    planeArray_norm u v hu hv, mul_one] using h

theorem scalarFree_sectional {n : ℕ} (R : CurvatureArray n) (u v : Fin n → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0) :
    form (scalarFree R) u v u v = form R u v u v - roundCoefficient R := by
  have hr : Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.round n = round n := rfl
  have h := Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder.sectional_shift
    R (-roundCoefficient R) u v hu hv huv
  rw [hr, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact h

/-- Power pinching controls every orthonormal sectional evaluation by the
same scalar coefficient, with the same Hilbert--Schmidt constant. -/
theorem powerPinching_sectional_bound {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {R : CurvatureArray n} (hR : R ∈ powerPinchingSet n ε) (u v : Fin n → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0) :
    |form R u v u v - roundCoefficient R| ≤
      ε * (2 * roundCoefficient R) ^ (pinchingExponent n / 2) := by
  rw [← scalarFree_sectional R u v hu hv huv]
  have hbound := (defectEnergy_bound_iff hε (le_trans zero_le_one hR.2.1)).mp hR.2.2
  exact (sectional_abs_le_tensorNorm (scalarFree R) u v hu hv).trans hbound

theorem powerPinching_sectional_relative {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {R : CurvatureArray n} (hR : R ∈ powerPinchingSet n ε) (u v : Fin n → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0) :
    |form R u v u v - roundCoefficient R| ≤ 2 * ε * roundCoefficient R := by
  have hp := pinchingExponent_bounds hn
  have hpow : (2 * roundCoefficient R) ^ (pinchingExponent n / 2) ≤ 2 * roundCoefficient R := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hR.2.1 (show pinchingExponent n / 2 ≤ 1 by linarith)
  have h := (powerPinching_sectional_bound hε hR u v hu hv huv).trans
    (mul_le_mul_of_nonneg_left hpow hε)
  convert h using 1 <;> ring

theorem powerPinching_sectional_positive {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 4)
    {R : CurvatureArray n} (hR : R ∈ powerPinchingSet n ε) (u v : Fin n → ℝ)
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = 0) :
    roundCoefficient R / 2 ≤ form R u v u v ∧
      form R u v u v ≤ 3 * roundCoefficient R / 2 := by
  have hc : 0 < roundCoefficient R := by have := hR.2.1; linarith
  have h := abs_le.mp (powerPinching_sectional_relative hn hε hR u v hu hv huv)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hsmall hc.le]

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
