import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.ReactionODE

open Set
open scoped BigOperators

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Submission.Obl.SphereFlow__PIC2__shifted_cone_step

theorem roundCoefficient_add {n : ℕ} (R S : CurvatureArray n) :
    roundCoefficient (R + S) = roundCoefficient R + roundCoefficient S := by
  simp only [roundCoefficient, scal, Pi.add_apply, Finset.sum_add_distrib, add_div]

theorem roundCoefficient_smul {n : ℕ} (a : ℝ) (R : CurvatureArray n) :
    roundCoefficient (a • R) = a * roundCoefficient R := by
  simp only [roundCoefficient, scal_smul]
  ring

noncomputable def scalarFreeLinear (n : ℕ) : CurvatureArray n →ₗ[ℝ] CurvatureArray n where
  toFun := scalarFree
  map_add' := by
    intro R S
    simp only [scalarFree, roundCoefficient_add, add_smul]
    abel
  map_smul' := by
    intro a R
    simp only [scalarFree, roundCoefficient_smul, smul_sub, smul_smul, RingHom.id_apply]

noncomputable def tensorEuclideanLinear (n : ℕ) :
    CurvatureArray n →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n × Fin n × Fin n) where
  toFun R := WithLp.toLp 2 (fun i => R i.1 i.2.1 i.2.2.1 i.2.2.2)
  map_add' := by intro R S; rfl
  map_smul' := by intro a R; rfl

theorem tensorEuclidean_norm_sq {n : ℕ} (R : CurvatureArray n) :
    ‖tensorEuclideanLinear n R‖ ^ 2 = tensorPair R R := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [tensorEuclideanLinear, tensorPair, Fintype.sum_prod_type, sq]
  rfl

noncomputable def scalarFreeEuclidean (n : ℕ) :
    CurvatureArray n →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n × Fin n × Fin n) :=
  ((tensorEuclideanLinear n).comp (scalarFreeLinear n)).toContinuousLinearMap

theorem scalarFreeEuclidean_norm_sq {n : ℕ} (R : CurvatureArray n) :
    ‖scalarFreeEuclidean n R‖ ^ 2 = defectEnergy R :=
  tensorEuclidean_norm_sq (scalarFree R)

theorem defectEnergy_bound_iff {n : ℕ} {R : CurvatureArray n} {ε p : ℝ}
    (hε : 0 ≤ ε) (hc : 0 ≤ 2 * roundCoefficient R) :
    defectEnergy R ≤ ε ^ 2 * (2 * roundCoefficient R) ^ p ↔
      ‖scalarFreeEuclidean n R‖ ≤ ε * (2 * roundCoefficient R) ^ (p / 2) := by
  have hs : (ε * (2 * roundCoefficient R) ^ (p / 2)) ^ 2 =
      ε ^ 2 * (2 * roundCoefficient R) ^ p := by
    rw [mul_pow, ← Real.rpow_mul_natCast hc]
    congr 2
    norm_num
  rw [← scalarFreeEuclidean_norm_sq R, ← hs]
  exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (Real.rpow_nonneg hc _))

theorem continuous_roundCoefficient (n : ℕ) :
    Continuous (roundCoefficient : CurvatureArray n → ℝ) := by
  exact (scalCLM n).continuous.div_const _

theorem continuous_defectEnergy (n : ℕ) :
    Continuous (defectEnergy : CurvatureArray n → ℝ) := by
  have h := (scalarFreeEuclidean n).continuous.norm.pow 2
  change Continuous (fun R => ‖scalarFreeEuclidean n R‖ ^ 2) at h
  simpa only [scalarFreeEuclidean_norm_sq] using h

theorem powerPinchingSet_closed {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) :
    IsClosed (powerPinchingSet n ε) := by
  have halg : IsClosed {R : CurvatureArray n | Alg R} := (algSpace n).closed_of_finiteDimensional
  have hc := (continuous_roundCoefficient n).const_mul 2
  have hlow : IsClosed {R : CurvatureArray n | 1 ≤ 2 * roundCoefficient R} :=
    isClosed_le continuous_const hc
  have henergy : IsClosed {R : CurvatureArray n |
      defectEnergy R ≤ ε ^ 2 * (2 * roundCoefficient R) ^ pinchingExponent n} :=
    isClosed_le (continuous_defectEnergy n)
      ((hc.rpow_const (fun _ => Or.inr (pinchingExponent_bounds hn).1.le)).const_mul _)
  exact halg.inter (hlow.inter henergy)

theorem powerPinchingSet_convex {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    Convex ℝ (powerPinchingSet n ε) := by
  intro R hR S hS a b ha hb hab
  have hca : 0 ≤ 2 * roundCoefficient R := le_trans zero_le_one hR.2.1
  have hcb : 0 ≤ 2 * roundCoefficient S := le_trans zero_le_one hS.2.1
  have hc : 2 * roundCoefficient (a • R + b • S) =
      a * (2 * roundCoefficient R) + b * (2 * roundCoefficient S) := by
    rw [roundCoefficient_add, roundCoefficient_smul, roundCoefficient_smul]
    ring
  have hlow : 1 ≤ 2 * roundCoefficient (a • R + b • S) := by
    rw [hc]
    nlinarith only [mul_le_mul_of_nonneg_left hR.2.1 ha,
      mul_le_mul_of_nonneg_left hS.2.1 hb, hab]
  refine ⟨(hR.1.smul a).add (hS.1.smul b), hlow, ?_⟩
  apply (defectEnergy_bound_iff hε (le_trans zero_le_one hlow)).mpr
  have hnormR := (defectEnergy_bound_iff hε hca).mp hR.2.2
  have hnormS := (defectEnergy_bound_iff hε hcb).mp hS.2.2
  have hp := pinchingExponent_bounds hn
  have hconc := (Real.concaveOn_rpow (div_nonneg hp.1.le (by norm_num) : 0 ≤ pinchingExponent n / 2)
    (by linarith : pinchingExponent n / 2 ≤ 1)).2 hca hcb ha hb hab
  change a * (2 * roundCoefficient R) ^ (pinchingExponent n / 2) +
    b * (2 * roundCoefficient S) ^ (pinchingExponent n / 2) ≤
    (a * (2 * roundCoefficient R) + b * (2 * roundCoefficient S)) ^ (pinchingExponent n / 2) at hconc
  calc
    ‖scalarFreeEuclidean n (a • R + b • S)‖ ≤
        a * ‖scalarFreeEuclidean n R‖ + b * ‖scalarFreeEuclidean n S‖ := by
      rw [map_add, map_smul, map_smul]
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
        norm_add_le (a • scalarFreeEuclidean n R) (b • scalarFreeEuclidean n S)
    _ ≤ a * (ε * (2 * roundCoefficient R) ^ (pinchingExponent n / 2)) +
        b * (ε * (2 * roundCoefficient S) ^ (pinchingExponent n / 2)) := by
      exact _root_.add_le_add (mul_le_mul_of_nonneg_left hnormR ha)
        (mul_le_mul_of_nonneg_left hnormS hb)
    _ ≤ ε * (a * (2 * roundCoefficient R) + b * (2 * roundCoefficient S)) ^
        (pinchingExponent n / 2) := by
      nlinarith only [mul_le_mul_of_nonneg_left hconc hε]
    _ = _ := by rw [hc]

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
