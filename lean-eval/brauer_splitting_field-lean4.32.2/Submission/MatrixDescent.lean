import Submission.CharacterInjective
import Mathlib.LinearAlgebra.TensorProduct.Pi

namespace Submission.Helpers

open scoped TensorProduct

noncomputable section

section MatrixDescent

variable {K L G V ι : Type}
variable [Field K] [Field L] [Group G]
variable [AddCommGroup V] [Module L V]
variable [Fintype ι] [DecidableEq ι]

/-- The action of a representation in coordinates supplied by a linear
equivalence with a finite function space. -/
noncomputable def coordinateAction
    (rho : Representation L G V) (e : (ι → L) ≃ₗ[L] V) (g : G) :
    (ι → L) →ₗ[L] (ι → L) :=
  e.symm.toLinearMap.comp ((rho g).comp e.toLinearMap)

/-- A representation descends along a field embedding as soon as it admits a
finite basis in which all action matrices have entries in the embedded
field. -/
theorem Descends.of_coordinate_matrices
    (fieldMap : K →+* L)
    (rho : Representation L G V)
    (e : (ι → L) ≃ₗ[L] V)
    (hentries : ∀ (g : G) (i j : ι),
      LinearMap.toMatrix' (coordinateAction rho e g) i j ∈
        fieldMap.fieldRange) :
    Descends fieldMap rho := by
  letI : Algebra K L := fieldMap.toAlgebra
  let matrixK (g : G) : Matrix ι ι K :=
    fun i j =>
      fieldValueLift fieldMap
        (LinearMap.toMatrix' (coordinateAction rho e g) i j)
        (hentries g i j)
  let actionK (g : G) : (ι → K) →ₗ[K] (ι → K) :=
    Matrix.toLin' (matrixK g)
  let mapPi : (ι → K) → (ι → L) :=
    fun x i => fieldMap (x i)
  have mapPi_injective : Function.Injective mapPi := by
    intro x y hxy
    funext i
    apply fieldMap.injective
    exact congrFun hxy i
  have map_actionK (g : G) (x : ι → K) :
      mapPi (actionK g x) = coordinateAction rho e g (mapPi x) := by
    change mapPi (Matrix.toLin' (matrixK g) x) =
      coordinateAction rho e g (mapPi x)
    rw [Matrix.toLin'_apply, ← LinearMap.toMatrix'_mulVec]
    funext i
    change fieldMap (∑ j, matrixK g i j * x j) =
      ∑ j, LinearMap.toMatrix' (coordinateAction rho e g) i j *
        fieldMap (x j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    exact congrArg (· * fieldMap (x j))
      (map_fieldValueLift fieldMap
        (LinearMap.toMatrix' (coordinateAction rho e g) i j)
        (hentries g i j))
  have actionK_one : actionK 1 = 1 := by
    apply LinearMap.ext
    intro x
    apply mapPi_injective
    rw [map_actionK]
    simp [coordinateAction]
  have actionK_mul (g h : G) : actionK (g * h) = actionK g * actionK h := by
    apply LinearMap.ext
    intro x
    apply mapPi_injective
    change mapPi (actionK (g * h) x) =
      mapPi (actionK g (actionK h x))
    rw [map_actionK, map_actionK, map_actionK]
    simp [coordinateAction, map_mul]
  let sigma : Representation K G (ι → K) :=
    { toFun := actionK
      map_one' := actionK_one
      map_mul' := actionK_mul }
  let p : (L ⊗[K] (ι → K)) ≃ₗ[L] (ι → L) :=
    TensorProduct.piScalarRight K L L ι
  let f : (L ⊗[K] (ι → K)) ≃ₗ[L] V := p ≪≫ₗ e
  refine ⟨ι → K, inferInstance, inferInstance, sigma, f, ?_⟩
  intro g x
  change e (p ((sigma g).baseChange L x)) = rho g (e (p x))
  rw [← e.apply_symm_apply (rho g (e (p x)))]
  apply congrArg e
  change p ((sigma g).baseChange L x) =
    coordinateAction rho e g (p x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c w =>
      have hmap := map_actionK g w
      change (fun i => fieldMap (actionK g w i) * c) =
        coordinateAction rho e g (fun i => fieldMap (w i) * c)
      calc
        _ = c • mapPi (actionK g w) := by
          funext i
          simp [mapPi, mul_comm]
        _ = c • coordinateAction rho e g (mapPi w) :=
          congrArg (c • ·) hmap
        _ = coordinateAction rho e g (c • mapPi w) :=
          (map_smul _ c (mapPi w)).symm
        _ = _ := by
          congr 1
          funext i
          simp [mapPi, mul_comm]
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy

end MatrixDescent

end

end Submission.Helpers
