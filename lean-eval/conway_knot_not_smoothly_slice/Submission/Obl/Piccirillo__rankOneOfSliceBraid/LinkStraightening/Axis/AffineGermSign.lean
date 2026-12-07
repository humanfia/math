-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/AffineGermSign.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ReflectionGerm
import ChallengeDeps

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CubicalVolume

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology

noncomputable section

private theorem reflect_invol (x : E) : reflect (reflect x) = x := by
  funext i
  fin_cases i <;> simp [reflect]

private def mirror : E ≃ₗ[ℝ] E where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_invol
  right_inv := reflect_invol
  map_add' x y := by ext i; fin_cases i <;> simp [reflect,add_comm]
  map_smul' t x := by ext i; fin_cases i <;> simp [reflect]

private theorem det_mirror : mirror.toLinearMap.det = -1 := by
  have mat : LinearMap.toMatrix' mirror.toLinearMap = Matrix.diagonal ![-1,1,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply,mirror,reflect,Matrix.diagonal]
  rw [← LinearMap.det_toMatrix',mat,Matrix.det_diagonal,Fin.prod_univ_three]
  norm_num

/-- Once every positive linear change fixing two distinguished points can
be realized at one while fixing the other germ, the two germs of any
spatial homeomorphism have compatible affine orientation there. -/
theorem positive_of_affine_extension (a b : R3)
    (H : E ≃ᵃ[ℝ] R3) (ha : H 0 = a) {w : E} (hb : H w = b) (mw : reflect w = w)
    (realize : ∀ D : R3 ≃ᵃ[ℝ] R3, D a = a → D b = b → 0 < D.linear.toLinearMap.det →
      ∃ G : R3 ≃ₜ R3, ⇑G =ᶠ[𝓝 a] D ∧ ⇑G =ᶠ[𝓝 b] id)
    (g : R3 ≃ₜ R3) (A : R3 ≃ᵃ[ℝ] R3) (Aa : A a = a) (Ab : A b = b)
    (first : ⇑g =ᶠ[𝓝 a] A) (last : ⇑g =ᶠ[𝓝 b] id) : 0 < A.linear.toLinearMap.det := by
  by_contra! h
  have neg := lt_of_le_of_ne h A.linear.isUnit_det'.ne_zero
  let B := (H.symm.trans mirror.toAffineEquiv).trans H
  have action (x : E) : B (H x) = H (reflect x) := by
    change H (mirror (H.symm (H x))) = _
    rw [H.symm_apply_apply]
    rfl
  have Ba : B a = a := by rw [← ha,action,show reflect 0 = 0 from map_zero mirror]
  have Bb : B b = b := by rw [← hb,action,mw]
  have invol (x : R3) : B (B x) = x := by
    obtain ⟨x,rfl⟩ := H.surjective x
    rw [action,action,reflect_invol]
  have dB : B.linear.toLinearMap.det = -1 := (LinearMap.det_conj mirror.toLinearMap H.linear).trans det_mirror
  let D := B.trans A
  have pos : 0 < D.linear.toLinearMap.det := by
    change 0 < (A.linear.toLinearMap.comp B.linear.toLinearMap).det
    rw [LinearMap.det_comp,dB,mul_neg_one]
    exact neg_pos.mpr neg
  obtain ⟨G,Ga,Gb⟩ := realize D ((congrArg A Ba).trans Aa) ((congrArg A Bb).trans Ab) pos
  let k := g.trans G.symm
  have ka : ⇑k =ᶠ[𝓝 a] B := by
    have tend : Tendsto B (𝓝 a) (𝓝 (B a)) := B.toContinuousAffineEquiv.continuous.tendsto a
    rw [Ba] at tend
    filter_upwards [first,Ga.comp_tendsto tend] with x hx hx'
    apply G.symm_apply_eq.mpr
    change G (B x) = A (B (B x)) at hx'
    exact hx.trans ((congrArg A (invol _)).symm.trans hx'.symm)
  have kb : ⇑k =ᶠ[𝓝 b] id := by
    filter_upwards [last,Gb] with x hx hx'
    exact G.symm_apply_eq.mpr (hx.trans hx'.symm)
  let e := H.toContinuousAffineEquiv.toHomeomorph
  let f := (e.trans k).trans e.symm
  have t0 : Tendsto e (𝓝 0) (𝓝 a) := ha ▸ e.continuous.tendsto 0
  have tw : Tendsto e (𝓝 w) (𝓝 b) := hb ▸ e.continuous.tendsto w
  apply no_identity_and_reflection f (a := w)
  · filter_upwards [kb.comp_tendsto tw] with x hx
    exact e.symm_apply_eq.mpr hx
  · filter_upwards [ka.comp_tendsto t0] with x hx
    exact e.symm_apply_eq.mpr (hx.trans (action x))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CubicalVolume
