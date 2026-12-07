-- Adapted from this LOT tree, o058/x0147 at 7a7615f, SobolevLift.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, SobolevLift.lean.
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Lifting a quadratic equation to a stronger Banach space -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.SobolevLift

open Set Filter Function
open scoped Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If a bilinear term gains the stronger target norm when either argument
has one extra derivative, every quadratic solution with a stronger source
has that extra derivative. The dense inclusion allows the large part of
the coefficient to be treated as a strong source. -/
theorem quadratic_gain (J : X →L[ℝ] Y) (dense : DenseRange J) (S : Y ≃L[ℝ] X)
    (B : X →L[ℝ] X →L[ℝ] Y) (L R : X →L[ℝ] X →L[ℝ] X)
    (left : ∀ e w, J (L e w) = B e (S (J w)))
    (right : ∀ e w, J (R e w) = B (S (J w)) e)
    (x f : X) (eqn : S.symm x + B x x = J f) : ∃ w, S (J w) = x := by
  let I := S.toContinuousLinearMap.comp J
  let idX := ContinuousLinearMap.id ℝ X
  let H (v : X) := idX + S.toContinuousLinearMap.comp (B v)
  let K (v : X) := idX + L v
  have id_inv : idX.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ X,rfl⟩
  have ih : (H 0).IsInvertible := by
    simpa [H] using id_inv
  have ik : (K 0).IsInvertible := by
    simpa [K] using id_inv
  have hH : Continuous H := continuous_const.add (continuous_const.clm_comp B.continuous)
  have hK : Continuous K := continuous_const.add L.continuous
  have near : ∀ᶠ e in 𝓝 (0 : X), (H e).IsInvertible ∧ (K e).IsInvertible :=
    ((hH.tendsto 0).eventually ih.eventually_nhds).and ((hK.tendsto 0).eventually ik.eventually_nhds)
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp near
  have denseI : DenseRange I := S.surjective.denseRange.comp dense S.continuous
  obtain ⟨z,hz⟩ := denseI.exists_dist_lt x hδ
  let e := x - I z
  have small : dist e 0 < δ := by simpa only [e,dist_zero_right,← dist_eq_norm] using hz
  obtain ⟨hi,hk⟩ := hball small
  obtain ⟨w,hw⟩ := hk.surjective (f - R x z)
  refine ⟨w,hi.injective ?_⟩
  have hiw : H e (I w) = I (K e w) := by
    change S (J w) + S (B e (S (J w))) = S (J (w + L e w))
    rw [J.map_add,S.map_add,left]
  have hsplit : B x x = B e x + B (I z) x := by
    rw [← add_apply,← B.map_add]
    simp only [e,sub_add_cancel]
  have hf : S (J f) = x + S (B x x) := by rw [← eqn,S.map_add,S.apply_symm_apply]
  calc
    H e (I w) = I (f - R x z) := hiw.trans (congrArg I hw)
    _ = S (J f) - S (B (I z) x) := by
      change S (J (f - R x z)) = _
      rw [J.map_sub,S.map_sub,right]
      rfl
    _ = H e x := by
      rw [hf,hsplit,S.map_add]
      change x + (S (B e x) + S (B (I z) x)) - _ = x + _
      abel

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.SobolevLift
