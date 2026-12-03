import Submission.Obl.iharm_rescaled_limit_equation.DirectionAlgebra
import Submission.Obl.iharm_rescaled_limit_equation.Stability

open Filter Set Topology

namespace Submission.Obl.iharm_rescaled_limit_equation

open Submission.Seed.IHarm Submission.Lib.IHarmTransform

/-- The affine viscosity transformation, with its direction identified using the
anisotropic inner product identity of its linear part. -/
lemma normalized_subsolutions_of_inner {m : ℕ}
    (U : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) (r l c : ℝ)
    (M : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ)
    (hU : IsInfinityHarmonic (Metric.ball 0 1) U)
    (hr : 0 < r) (hl : 0 < l) (hc : 0 < c)
    (hM : ∀ X Y, inner ℝ (M X) (M Y) =
      r ^ 2 * (l * inner ℝ X.1 Y.1 + X.2 * Y.2))
    (hv : ∀ w, U (M w + z) = U z + r * c * (w.2 + l * v w)) :
    let Ω := (fun w => M w + z) ⁻¹' Metric.ball 0 1
    IsDirSubsolution (direction l) Ω v ∧
      IsDirSubsolution (fun L => direction l (-L)) Ω (fun w => -v w) := by
  let κ : ℝ := r * c * l
  let T : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ :=
    l⁻¹ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ
  let B : ℝ := κ⁻¹ * U z
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hbase : IsDirSubsolution (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))).symm (Metric.ball 0 1) U := by
    intro y hy φ hφ ht hup
    exact (hU.2 y hy φ hφ ht).1 hup
  have hbaseNeg : IsDirSubsolution (fun L => (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))).symm (-L)) (Metric.ball 0 1) (fun y => -U y) := by
    apply dirSubsolution_neg_iff.mpr
    intro y hy φ hφ ht hlo
    exact (hU.2 y hy φ hφ ht).2 hlo
  have hfun : (fun w => κ⁻¹ • U (M w + z) + (-T) w + -B) = v := by
    funext w
    simp only [smul_eq_mul, neg_apply]
    rw [hv]
    simp only [T, B, κ, smul_apply, smul_eq_mul]
    change (r * c * l)⁻¹ * (U z + r * c * (w.2 + l * v w)) -
      l⁻¹ * w.2 - (r * c * l)⁻¹ * U z = v w
    field_simp [hr.ne', hl.ne', hc.ne']
    ring
  have hfunNeg : (fun w => κ⁻¹ • (-U (M w + z)) + T w + B) = fun w => -v w := by
    funext w
    simp only [smul_eq_mul]
    rw [hv]
    simp only [T, B, κ, smul_apply, smul_eq_mul]
    change (r * c * l)⁻¹ * -(U z + r * c * (w.2 + l * v w)) +
      l⁻¹ * w.2 + (r * c * l)⁻¹ * U z = -v w
    field_simp [hr.ne', hl.ne', hc.ne']
    ring
  have hlin (L : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ) :
      κ • (L - -T) = (r * c) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ +
        (r * c * l) • L := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [κ, T, smul_apply, sub_apply, neg_apply, add_apply, smul_eq_mul]
    change (r * c * l) * (L w - -(l⁻¹ * w.2)) = r * c * w.2 + (r * c * l) * L w
    field_simp [hl.ne']
    ring
  have hdir (L : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ) :
      M.symm ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm
        ((κ • (L - -T)).comp M.symm.toContinuousLinearMap)) =
        (c / r) • direction l L := by
    rw [hlin]
    exact pullback_direction_of_inner M r l c hr.ne' hM L
  have hlinNeg (L : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ) :
      -((κ • (L - T)).comp M.symm.toContinuousLinearMap) =
        ((r * c) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ +
          (r * c * l) • (-L)).comp M.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro Z
    simp only [κ, T, ContinuousLinearMap.comp_apply, smul_apply,
      sub_apply, neg_apply, add_apply, smul_eq_mul]
    change -((r * c * l) * (L (M.symm Z) - l⁻¹ * (M.symm Z).2)) =
      r * c * (M.symm Z).2 + (r * c * l) * -L (M.symm Z)
    field_simp [hl.ne']
    ring
  have hdirNeg (L : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ) :
      M.symm ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm
        (-((κ • (L - T)).comp M.symm.toContinuousLinearMap))) =
        (c / r) • direction l (-L) := by
    rw [hlinNeg]
    exact pullback_direction_of_inner M r l c hr.ne' hM (-L)
  have hpos := dirSubsolution_affine_transform hbase M z (-T) (-B) (inv_pos.mpr hκ)
  have hneg := dirSubsolution_affine_transform hbaseNeg M z T B (inv_pos.mpr hκ)
  have hpos' : IsDirSubsolution (fun L => (c / r) • direction l L)
      ((fun w => M w + z) ⁻¹' Metric.ball 0 1) v := by
    simpa only [inv_inv, hdir, hfun] using hpos
  have hneg' : IsDirSubsolution (fun L => (c / r) • direction l (-L))
      ((fun w => M w + z) ⁻¹' Metric.ball 0 1) (fun w => -v w) := by
    simpa only [inv_inv, hdirNeg, hfunNeg] using hneg
  exact ⟨(dirSubsolution_smul_direction_iff _ (fun _ => div_ne_zero hc.ne' hr.ne')).mp hpos',
    (dirSubsolution_smul_direction_iff _ (fun _ => div_ne_zero hc.ne' hr.ne')).mp hneg'⟩

end Submission.Obl.iharm_rescaled_limit_equation
