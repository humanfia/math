import Submission.Lib.IHarmTransform

open Filter Set Topology
open Submission.Seed.IHarm Submission.Lib.IHarmTransform

namespace Submission.Obl.iharm_rescaled_limit_equation

lemma inner_coordinates_of_norm_sq {m : ℕ}
    (Q : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hQ : ∀ x t, ‖Q (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2)
    (X Y : EuclideanSpace ℝ (Fin m) × ℝ) :
    inner ℝ (Q X) (Q Y) = inner ℝ X.1 Y.1 + X.2 * Y.2 := by
  have h := hQ (X.1 + Y.1) (X.2 + Y.2)
  have he : (X.1 + Y.1, X.2 + Y.2) = X + Y := rfl
  rw [he, map_add, norm_add_sq_real, norm_add_sq_real] at h
  rw [hQ X.1 X.2, hQ Y.1 Y.2] at h
  nlinarith

end Submission.Obl.iharm_rescaled_limit_equation

namespace Submission.Obl.iharm_rescaled_limit_equation

lemma pullback_direction_of_inner {m : ℕ}
    (M : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (r l c : ℝ) (hr : r ≠ 0)
    (hM : ∀ X Y, inner ℝ (M X) (M Y) =
      r ^ 2 * (l * inner ℝ X.1 Y.1 + X.2 * Y.2))
    (L : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] ℝ) :
    M.symm ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm
      (((r * c) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ +
        (r * c * l) • L).comp M.symm.toContinuousLinearMap)) =
      (c / r) • ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
        (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)),
          1 + l * L (0, 1)) := by
  apply M.injective
  rw [M.apply_symm_apply]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).injective
  ext Z
  obtain ⟨w, rfl⟩ := M.surjective Z
  simp only [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_symm_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, add_apply, smul_apply, smul_eq_mul]
  rw [hM]
  simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul]
  have hp : inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
      (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ))) w.1 =
      L (w.1, 0) := by simp [InnerProductSpace.toDual_symm_apply]
  rw [hp]
  have hw : w = (w.1, 0) + w.2 • (0, 1) := by ext <;> simp
  have hL : L w = L (w.1, 0) + w.2 * L (0, 1) := by
    conv_lhs => rw [hw, map_add, map_smul]
    rfl
  change r * c * w.2 + (r * c * l) * L w = _
  rw [hL]
  field_simp [hr]
  ring

end Submission.Obl.iharm_rescaled_limit_equation
