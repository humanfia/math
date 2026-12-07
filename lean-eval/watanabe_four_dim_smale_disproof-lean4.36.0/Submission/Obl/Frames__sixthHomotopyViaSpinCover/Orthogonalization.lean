import Submission.Lib.FramedDisk
import Submission.Obl.Frames__sixthHomotopyViaSpinCover.Spin
import Submission.Obl.Frames__sixthHomotopyViaSpinCover.Homotopy

/-! Deform an invertible operator to its Gram–Schmidt orthogonal factor.
The diagonal of its triangular factor is strictly positive, so linear
interpolation preserves invertibility. -/
namespace Submission.Obl.Frames__sixthHomotopyViaSpinCover

open scoped Quaternion RealInnerProductSpace unitInterval
open Submission.Lib.FramedDisk InnerProductSpace

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev B := EuclideanSpace.basisFun (Fin 4) ℝ
private abbrev axes (A : Frame 4) (i : Fin 4) : E := A.val (B i)
private abbrev qBasis (A : Frame 4) : OrthonormalBasis (Fin 4) ℝ E :=
  gramSchmidtOrthonormalBasis finrank_euclideanSpace (axes A)

private theorem axes_independent (A : Frame 4) : LinearIndependent ℝ (axes A) :=
  B.toBasis.linearIndependent.map' A.val.toLinearMap (LinearMap.ker_eq_bot.mpr A.prop.1)

private theorem continuous_axis (i : Fin 4) : Continuous (fun A : Frame 4 ↦ axes A i) :=
  (continuous_clm_apply.mp continuous_subtype_val) (B i)

private theorem continuous_residual (i : Fin 4) :
    Continuous (fun A : Frame 4 ↦ gramSchmidt ℝ (axes A) i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    simp_rw [gramSchmidt_def ℝ _ i, Submodule.starProjection_singleton]
    apply (continuous_axis i).sub
    apply continuous_finsetSum
    intro j hj
    have hc := ih j (Finset.mem_Iio.mp hj)
    exact ((hc.inner (𝕜 := ℝ) (continuous_axis i)).div (hc.norm.pow 2)
      (fun A ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (axes_independent A))))).smul hc

private theorem qBasis_apply (A : Frame 4) (i : Fin 4) :
    qBasis A i = gramSchmidtNormed ℝ (axes A) i := by
  apply gramSchmidtOrthonormalBasis_apply
  intro h
  simpa [h] using gramSchmidtNormed_unit_length i (axes_independent A)

private theorem continuous_qBasis (i : Fin 4) : Continuous (fun A : Frame 4 ↦ qBasis A i) := by
  simp_rw [qBasis_apply, gramSchmidtNormed]
  exact ((continuous_residual i).norm.inv₀ (fun A ↦ norm_ne_zero_iff.mpr
    (gramSchmidt_ne_zero i (axes_independent A)))).smul (continuous_residual i)

private def rotation (A : Frame 4) : E ≃ₗᵢ[ℝ] E := B.equiv (qBasis A) (Equiv.refl _)

private theorem continuous_rotation (x : E) : Continuous (fun A : Frame 4 ↦ rotation A x) := by
  simp only [rotation, OrthonormalBasis.equiv_apply_euclideanSpace]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_const (y := x i)).smul (continuous_qBasis i)

private def asFrame (e : E ≃ₗᵢ[ℝ] E) : Frame 4 :=
  ⟨e.toContinuousLinearEquiv.toContinuousLinearMap, e.bijective⟩

private theorem rotation_asFrame (e : E ≃ₗᵢ[ℝ] E) : rotation (asFrame e) = e := by
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply B.toBasis.ext
  intro i
  change B.equiv (qBasis (asFrame e)) (Equiv.refl _) (B i) = axes (asFrame e) i
  rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, qBasis_apply, gramSchmidtNormed]
  have hon : Orthonormal ℝ (axes (asFrame e)) := B.orthonormal.comp_linearIsometry e.toLinearIsometry
  rw [gramSchmidt_of_orthogonal ℝ hon.2, hon.1 i]
  simp

private theorem diagonal_pos (A : Frame 4) (i : Fin 4) :
    0 < inner ℝ (qBasis A i) (axes A i) := by
  let g := gramSchmidt ℝ (axes A)
  have hg : inner ℝ (g i) (axes A i) = ‖g i‖ ^ 2 := by
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ (axes A) i]
    rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
    apply Finset.sum_eq_zero
    intro j hj
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ (axes A) (Finset.mem_Iio.mp hj).ne', mul_zero]
  rw [qBasis_apply, gramSchmidtNormed, real_inner_smul_left, hg]
  have hgpos : 0 < ‖g i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i (axes_independent A))
  exact mul_pos (inv_pos.mpr hgpos) (pow_pos hgpos _)

private def interpolate (t : I) (A : Frame 4) : E →L[ℝ] E :=
  (1 - (t : ℝ)) • (asFrame (rotation A)).val + (t : ℝ) • A.val

private theorem interpolate_bijective (t : I) (A : Frame 4) : Function.Bijective (interpolate t A) := by
  let M := LinearMap.toMatrix B.toBasis (qBasis A).toBasis (interpolate t A).toLinearMap
  have entry (i j : Fin 4) : M i j =
      (1 - (t : ℝ)) * (if i = j then 1 else 0) + (t : ℝ) * inner ℝ (qBasis A i) (axes A j) := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    change inner ℝ (qBasis A i) ((1 - (t : ℝ)) • rotation A (B j) + (t : ℝ) • axes A j) = _
    rw [rotation, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, OrthonormalBasis.inner_eq_ite]
  have tri : M.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hz : inner ℝ (qBasis A i) (axes A j) = 0 :=
      gramSchmidtOrthonormalBasis_inv_triangular (ι := Fin 4) (𝕜 := ℝ) (E := E)
        (finrank_euclideanSpace (ι := Fin 4) (𝕜 := ℝ)) (axes A) hij
    simp only [entry, ite_eq_right (ne_of_gt hij), hz, mul_zero, add_zero]
  have hd : M.det ≠ 0 := tri.det_ne_zero_iff.mpr fun i ↦ by
    change M i i ≠ 0
    rw [entry, ite_eq_left rfl, mul_one]
    apply ne_of_gt
    by_cases ht : (t : ℝ) = 0
    · simp [ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.prop.2)
        (mul_pos (lt_of_le_of_ne t.prop.1 (Ne.symm ht)) (diagonal_pos A i))
  exact (LinearEquiv.ofIsUnitDet (f := (interpolate t A).toLinearMap)
    (v := B.toBasis) (v' := (qBasis A).toBasis) (isUnit_iff_ne_zero.mpr hd)).bijective

private abbrev quatCoords := Quaternion.linearIsometryEquivTuple

private def quatToEuclidean (u : Ortho) : E ≃ₗᵢ[ℝ] E :=
  quatCoords.symm.trans (u.trans quatCoords)

/-- The orthogonal factor in quaternion coordinates. -/
def frameRotation : C(Frame 4, Ortho) where
  toFun A := quatCoords.trans ((rotation A).trans quatCoords.symm)
  continuous_toFun := continuous_ortho_iff.mpr fun x ↦
    quatCoords.symm.continuous.comp (continuous_rotation (quatCoords x))

/-- Use the Euclidean tuple coordinates of an orthogonal quaternion operator as a frame. -/
def orthoFrame : C(Ortho, Frame 4) where
  toFun u := asFrame (quatToEuclidean u)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_clm_apply.mpr
    intro x
    exact quatCoords.continuous.comp (continuous_ortho_iff.mp continuous_id (quatCoords.symm x))

private theorem from_rotation (A : Frame 4) : orthoFrame (frameRotation A) = asFrame (rotation A) := by
  apply Subtype.ext
  ext x : 1
  change quatCoords (quatCoords.symm (rotation A (quatCoords (quatCoords.symm x)))) = _
  rw [quatCoords.apply_symm_apply, quatCoords.apply_symm_apply]
  rfl

private theorem rotation_from (u : Ortho) : frameRotation (orthoFrame u) = u := by
  ext x : 1
  change quatCoords.symm (rotation (asFrame (quatToEuclidean u)) (quatCoords x)) = _
  rw [rotation_asFrame]
  simp [quatToEuclidean]

private theorem frame_one : orthoFrame 1 = standard 4 := by
  apply Subtype.ext
  ext x : 1
  exact quatCoords.apply_symm_apply x

private theorem rotate_standard : frameRotation (standard 4) = 1 :=
  frame_one ▸ rotation_from 1

private def frameHomotopy :
    (orthoFrame.comp frameRotation).HomotopyRel (ContinuousMap.id (Frame 4)) {standard 4} where
  toFun z := ⟨interpolate z.1 z.2, interpolate_bijective ..⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun A : Frame 4 ↦ (asFrame (rotation A)).val) :=
      continuous_clm_apply.mpr continuous_rotation
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hc.comp continuous_snd) |>.add
        ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
  map_zero_left A := by
    rw [ContinuousMap.comp_apply, from_rotation]
    apply Subtype.ext
    ext x : 1
    simp [interpolate]
  map_one_left A := by
    apply Subtype.ext
    ext x : 1
    simp [interpolate]
  prop' t A hA := by
    obtain rfl := Set.mem_singleton_iff.mp hA
    rw [ContinuousMap.comp_apply, rotate_standard, frame_one]
    apply Subtype.ext
    change (1 - (t : ℝ)) • _ + (t : ℝ) • _ = _
    have he := from_rotation (standard 4)
    rw [rotate_standard, frame_one] at he
    rw [← he]
    change (1 - (t : ℝ)) • (standard 4).val + (t : ℝ) • (standard 4).val = _
    ext x : 1
    change (1 - (t : ℝ)) • x + (t : ℝ) • x = x
    rw [← add_smul]
    simp

/-- The identity-based homotopy group of frames is the identity-based
homotopy group of the quaternion orthogonal group. -/
def frameOrthoEquiv {N : Type*} [DecidableEq N] [Nonempty N] :
    HomotopyGroup N (Frame 4) (standard 4) ≃* HomotopyGroup N Ortho 1 :=
  piDeformation frameRotation orthoFrame rotate_standard frame_one rotation_from frameHomotopy

end
end Submission.Obl.Frames__sixthHomotopyViaSpinCover
