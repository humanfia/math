import Mathlib.Analysis.Quaternion
import Submission.Lib.TetrahedronIntegral

/-!
# Quaternion multiplication and the angular form

Insert each of the four quaternion units between two varying nonzero
quaternions. The average of the four pulled-back angular forms is the sum
of the angular forms of the two factors. Conjugation by these units changes
signs in pairs, so every mixed term in the three-dimensional determinant
cancels.
-/

namespace Submission.Obl.Configuration__poweredAngularComparison

open Submission.Lib TetrahedronIntegral DiskAngular Matrix
open scoped Quaternion ContDiff

noncomputable section

private abbrev coords := Quaternion.linearIsometryEquivTuple

def quatBasis := QuaternionAlgebra.basisOneIJK (-1 : ℝ) (0 : ℝ) (-1 : ℝ)

def units4 : Fin 4 → ℍ :=
  ![1, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩]

private theorem basis_units (i : Fin 4) : quatBasis i = units4 i := by
  apply quatBasis.repr.injective
  ext j
  rw [Module.Basis.repr_self]
  change _ = quatBasis.repr (units4 i) j
  simp only [quatBasis, QuaternionAlgebra.coe_basisOneIJK_repr]
  fin_cases i <;> fin_cases j <;> norm_num [units4]

def quatVolume (v : Fin 4 → ℍ) : ℝ := quatBasis.det v

theorem quatVolume_coords (v : Fin 4 → ℍ) :
    fourVolume (fun i ↦ coords (v i)) = quatVolume v := by
  change (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det _ = _
  rfl

private theorem det_quat_mul_left (q : ℍ) : (LinearMap.mulLeft ℝ q).det = ‖q‖ ^ 4 := by
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  have hm : LinearMap.toMatrix quatBasis quatBasis (LinearMap.mulLeft ℝ q) =
      !![a,-b,-c,-d; b,a,-d,c; c,d,a,-b; d,-c,b,a] := by
    ext i j
    rw [LinearMap.toMatrix_apply,basis_units]
    change quatBasis.repr (q * units4 j) i = _
    simp only [quatBasis,QuaternionAlgebra.coe_basisOneIJK_repr]
    fin_cases i <;> fin_cases j <;>
      simp [units4,a,b,c,d]
  rw [← LinearMap.det_toMatrix quatBasis, hm, Matrix.det_succ_row_zero,
    show ‖q‖ ^ 4 = (Quaternion.normSq q)^2 by rw [Quaternion.normSq_eq_norm_mul_self]; ring]
  simp [Matrix.det_fin_three,Fin.sum_univ_four,Matrix.submatrix_apply,Fin.succAbove,
    Quaternion.normSq_def',a,b,c,d]
  ring

private theorem det_quat_mul_right (q : ℍ) : (LinearMap.mulRight ℝ q).det = ‖q‖ ^ 4 := by
  let a := q.re
  let b := q.imI
  let c := q.imJ
  let d := q.imK
  have hm : LinearMap.toMatrix quatBasis quatBasis (LinearMap.mulRight ℝ q) =
      !![a,-b,-c,-d; b,a,d,-c; c,-d,a,b; d,c,-b,a] := by
    ext i j
    rw [LinearMap.toMatrix_apply,basis_units]
    change quatBasis.repr (units4 j * q) i = _
    simp only [quatBasis,QuaternionAlgebra.coe_basisOneIJK_repr]
    fin_cases i <;> fin_cases j <;>
      simp [units4,a,b,c,d]
  rw [← LinearMap.det_toMatrix quatBasis, hm, Matrix.det_succ_row_zero,
    show ‖q‖ ^ 4 = (Quaternion.normSq q)^2 by rw [Quaternion.normSq_eq_norm_mul_self]; ring]
  simp [Matrix.det_fin_three,Fin.sum_univ_four,Matrix.submatrix_apply,Fin.succAbove,
    Quaternion.normSq_def',a,b,c,d]
  ring

theorem quatVolume_mul_left (q : ℍ) (v : Fin 4 → ℍ) :
    quatVolume (fun i ↦ q * v i) = ‖q‖ ^ 4 * quatVolume v := by
  change quatBasis.det (LinearMap.mulLeft ℝ q ∘ v) = _
  rw [Module.Basis.det_comp,det_quat_mul_left]
  rfl

theorem quatVolume_mul_right (q : ℍ) (v : Fin 4 → ℍ) :
    quatVolume (fun i ↦ v i * q) = ‖q‖ ^ 4 * quatVolume v := by
  change quatBasis.det (LinearMap.mulRight ℝ q ∘ v) = _
  rw [Module.Basis.det_comp,det_quat_mul_right]
  rfl

private theorem norm_unit4 (i : Fin 4) : ‖units4 i‖ = 1 := by
  have h : Quaternion.normSq (units4 i) = 1 := by
    fin_cases i <;> norm_num [units4, Quaternion.normSq_def']
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (units4 i)]

theorem unit4_ne_zero (i : Fin 4) : units4 i ≠ 0 := by
  intro h
  simpa [h] using norm_unit4 i

private theorem volume_add_units (A B : Fin 3 → ℍ) :
    (∑ j : Fin 4, quatVolume (Fin.cons (units4 j) (fun i ↦ A i * units4 j + units4 j * B i))) =
      4 * (quatVolume (Fin.cons 1 A) + quatVolume (Fin.cons 1 B)) := by
  simp only [Fin.sum_univ_four, quatVolume, Module.Basis.det_apply]
  simp only [Matrix.det_succ_column_zero (n := 3)]
  have hc2 (q : ℍ) (f : Fin 3 → ℍ) : Fin.cons (α := fun _ ↦ ℍ) q f 2 = f 1 := rfl
  have hc3 (q : ℍ) (f : Fin 3 → ℍ) : Fin.cons (α := fun _ ↦ ℍ) q f 3 = f 2 := rfl
  simp [hc2, hc3, units4, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Module.Basis.toMatrix_apply, quatBasis, QuaternionAlgebra.coe_basisOneIJK_repr,
    Fin.succAbove]
  ring

def quatAngular (q : ℍ) (v : Fin 3 → ℍ) : ℝ :=
  normalizedAngular (coords q) (fun i ↦ coords (v i))

theorem quatAngular_eq {q : ℍ} (hn : q ≠ 0) (v : Fin 3 → ℍ) :
    quatAngular q v = (2 * Real.pi ^ 2)⁻¹ * (‖q‖⁻¹ ^ 4 * quatVolume (Fin.cons q v)) := by
  have he : Fin.cons (α := fun _ ↦ E) (coords q) (fun i ↦ coords (v i)) =
      fun i ↦ coords (Fin.cons (α := fun _ ↦ ℍ) q v i) := by ext1 i; cases i using Fin.cases <;> rfl
  unfold quatAngular normalizedAngular
  rw [angular_eq ((show coords q ≠ 0 from fun heq ↦ hn (coords.injective (heq.trans (map_zero coords).symm))))]
  simp only [ContinuousAlternatingMap.smul_apply, coords.norm_map, smul_eq_mul]
  apply congrArg ((2 * Real.pi ^ 2)⁻¹ * ·)
  apply congrArg (‖q‖⁻¹ ^ 4 * ·)
  change fourVolume (Fin.cons (coords q) (fun i ↦ coords (v i))) = _
  rw [he,quatVolume_coords]

private theorem quatAngular_left {a q : ℍ} (ha : a ≠ 0) (hq : q ≠ 0) (v : Fin 3 → ℍ) :
    quatAngular (a*q) (fun i ↦ a*v i) = quatAngular q v := by
  have hv : Fin.cons (α := fun _ ↦ ℍ) (a*q) (fun i ↦ a*v i) = fun i ↦ a * (Fin.cons (α := fun _ ↦ ℍ) q v i) := by
    ext1 i; cases i using Fin.cases <;> rfl
  rw [quatAngular_eq (mul_ne_zero ha hq), quatAngular_eq hq, hv, quatVolume_mul_left,
    norm_mul]
  congr 1
  field_simp [norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hq]

private theorem quatAngular_right {b q : ℍ} (hb : b ≠ 0) (hq : q ≠ 0) (v : Fin 3 → ℍ) :
    quatAngular (q*b) (fun i ↦ v i*b) = quatAngular q v := by
  have hv : Fin.cons (α := fun _ ↦ ℍ) (q*b) (fun i ↦ v i*b) = fun i ↦ (Fin.cons (α := fun _ ↦ ℍ) q v i) * b := by
    ext1 i; cases i using Fin.cases <;> rfl
  rw [quatAngular_eq (mul_ne_zero hq hb), quatAngular_eq hq, hv, quatVolume_mul_right,
    norm_mul]
  congr 1
  field_simp [norm_ne_zero_iff.mpr hb, norm_ne_zero_iff.mpr hq]

/-- In the sum over the four middle factors, the mixed volume terms vanish.
The three tangent vectors of each input may be arbitrary ambient vectors. -/
theorem sum_quatAngular_products {a b : ℍ} (ha : a ≠ 0) (hb : b ≠ 0) (v w : Fin 3 → ℍ) :
    (∑ j : Fin 4, quatAngular (a * units4 j * b)
      (fun i ↦ v i * units4 j * b + a * units4 j * w i)) =
    4 * (quatAngular a v + quatAngular b w) := by
  let A i := a⁻¹ * v i
  let B i := w i * b⁻¹
  have hv (i) : a * A i = v i := by simp [A,ha]
  have hw (i) : B i * b = w i := by simp [B,hb]
  have he (j) : (fun i ↦ v i * units4 j * b + a * units4 j * w i) =
      fun i ↦ (a * (A i * units4 j + units4 j * B i)) * b := by
    funext i
    simp only [mul_add,add_mul,← mul_assoc, hv]
    simp only [mul_assoc,hw]
  simp_rw [he, quatAngular_right hb (mul_ne_zero ha (unit4_ne_zero _)),
    quatAngular_left ha (unit4_ne_zero _)]
  have hA : quatAngular a v = quatAngular 1 A := by
    simpa only [mul_one, hv] using quatAngular_left ha one_ne_zero A
  have hB : quatAngular b w = quatAngular 1 B := by
    simpa only [one_mul, hw] using quatAngular_right hb one_ne_zero B
  simp only [hA,hB,quatAngular_eq (unit4_ne_zero _),quatAngular_eq one_ne_zero,
    norm_unit4, norm_one, inv_one,one_pow,one_mul, ← Finset.mul_sum,volume_add_units]
  ring

section Pullbacks
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem pull_quat_apply {f : X → ℍ} {x : X} (hf : DifferentiableAt ℝ f x) (v : Fin 3 → X) :
    pull (fun y ↦ coords (f y)) normalizedAngular x v =
      quatAngular (f x) (fun i ↦ fderiv ℝ f x (v i)) := by
  have hd := coords.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt
  change _ = normalizedAngular _ _
  unfold pull
  rw [show fderiv ℝ (fun y ↦ coords (f y)) x = _ from hd.fderiv]
  rfl

theorem sum_pull_products {f g : X → ℍ} {x : X} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hnf : f x ≠ 0) (hng : g x ≠ 0) :
    (∑ j : Fin 4, pull (fun y ↦ coords (f y * units4 j * g y)) normalizedAngular x) =
      (4 : ℝ) • (pull (fun y ↦ coords (f y)) normalizedAngular x +
        pull (fun y ↦ coords (g y)) normalizedAngular x) := by
  ext v
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, pull_quat_apply hf, pull_quat_apply hg]
  refine Eq.trans (Finset.sum_congr rfl (fun j _ ↦ ?_)) (sum_quatAngular_products hnf hng
    (fun i ↦ fderiv ℝ f x (v i)) (fun i ↦ fderiv ℝ g x (v i)))
  rw [pull_quat_apply ((hf.mul_const (units4 j)).fun_mul hg)]
  apply congrArg (quatAngular _)
  funext i
  rw [fderiv_fun_mul' (hf.mul_const _) hg, fderiv_mul_const' hf]
  exact add_comm _ _

end Pullbacks

end
end Submission.Obl.Configuration__poweredAngularComparison
