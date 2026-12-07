-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/NormalFramePath.lean.
import Mathlib
import ChallengeDeps

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Matrix LeanEval.KnotTheory

private abbrev PlaneMatrix := Matrix (Fin 2) (Fin 2) ℝ

private def complexFrame (z : ℂ) : PlaneMatrix := !![z.re,-z.im;z.im,z.re]

private theorem complexFrame_pos {z : ℂ} (hz : z ≠ 0) : 0 < (complexFrame z).det := by
  rw [Matrix.det_fin_two]
  change 0 < z.re * z.re - (-z.im)*z.im
  by_cases re : z.re = 0
  · have im : z.im ≠ 0 := fun h => hz (Complex.ext re h)
    nlinarith [sq_pos_of_ne_zero im]
  · nlinarith [sq_pos_of_ne_zero re, sq_nonneg z.im]

private theorem plane_matrix_path (B : PlaneMatrix) (hB : 0 < B.det) :
    ∃ p : unitInterval → PlaneMatrix, Continuous p ∧ p 0 = 1 ∧ p 1 = B ∧ ∀ t, 0 < (p t).det := by
  let E := {A : PlaneMatrix // 0 < A.det}
  let vec : ℂ := ⟨B 0 0,B 1 0⟩
  have nz : vec ≠ 0 := by
    intro h
    have l : B 0 0 = 0 := congrArg Complex.re h
    have r : B 1 0 = 0 := congrArg Complex.im h
    simp [Matrix.det_fin_two,l,r] at hB
  let R (z : ℂˣ) : E := ⟨complexFrame z,complexFrame_pos z.ne_zero⟩
  have cr : Continuous R := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [complexFrame] <;> fun_prop
  let z := Units.mk0 vec nz
  have J : Joined (R 1) (R z) := (PathConnectedSpace.joined (1:ℂˣ) z).map cr
  let T (t : unitInterval) : PlaneMatrix := !![B 0 0, (1-(t:ℝ))*(-B 1 0)+(t:ℝ)*B 0 1;
      B 1 0,(1-(t:ℝ))*B 0 0+(t:ℝ)*B 1 1]
  have cT : Continuous T := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [T] <;> fun_prop
  have pos (t : unitInterval) : 0 < (T t).det := by
    have eq : (T t).det = (1-(t:ℝ))*(complexFrame vec).det+(t:ℝ)*B.det := by
      simp [Matrix.det_fin_two,T,complexFrame,vec]; ring
    rw [eq]
    rcases t.2.1.eq_or_lt with h | h
    · simpa only [← h,sub_zero,one_mul,zero_mul,add_zero] using complexFrame_pos nz
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) (complexFrame_pos nz).le) (mul_pos h hB)
  let eB : E := ⟨B,hB⟩
  let β : Path (R z) eB := {
    toFun := fun t => ⟨T t,pos t⟩
    continuous_toFun := cT.subtype_mk _
    source' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [T,z,R,complexFrame,vec])
    target' := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [T,eB]) }
  let γ := J.somePath.trans β
  have e : (R (1:ℂˣ)).val = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [R,complexFrame]
  exact ⟨fun t => (γ t).val,continuous_subtype_val.comp γ.continuous,
    (congrArg Subtype.val γ.source).trans e,congrArg Subtype.val γ.target,fun t => (γ t).property⟩

/-- Positive planar linear frames can be joined through positive frames. -/
theorem normal_frame_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Module.Basis (Fin 2) ℝ E) (A : E →L[ℝ] E) (ha : 0 < A.toLinearMap.det) :
    ∃ f : unitInterval → E →L[ℝ] E, Continuous f ∧ f 0 = ContinuousLinearMap.id ℝ E ∧
      f 1 = A ∧ ∀ t, 0 < (f t).toLinearMap.det := by
  let m : (E →L[ℝ] E) ≃L[ℝ] PlaneMatrix :=
    (LinearMap.toContinuousLinearMap.symm.trans (LinearMap.toMatrix b b)).toContinuousLinearEquiv
  have det (L : E →L[ℝ] E) : (m L).det = L.toLinearMap.det := LinearMap.det_toMatrix b _
  obtain ⟨p,cp,p0,p1,hp⟩ := plane_matrix_path (m A) ((det A).symm ▸ ha)
  refine ⟨m.symm ∘ p,m.symm.continuous.comp cp,?_,?_,fun t => ?_⟩
  · apply m.injective
    rw [Function.comp_apply,m.apply_symm_apply,p0]
    exact (LinearMap.toMatrix_id b).symm
  · exact (congrArg m.symm p1).trans (m.symm_apply_apply A)
  · rw [← det,Function.comp_apply,m.apply_symm_apply]
    exact hp t

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
