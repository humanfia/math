import Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
import Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization.TensorAlgebra

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization

noncomputable section

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

scoped instance smoothFieldSMul : SMul (Scalars I M) (Fields I M) := ⟨fmul⟩

@[simp] lemma smoothField_smul_apply (f : Scalars I M) (X : Fields I M) (x : M) :
    (f • X) x = f x • X x := rfl

scoped instance smoothFieldModule : Module (Scalars I M) (Fields I M) where
  one_smul X := by ext x; simp [smoothField_smul_apply]
  mul_smul f g X := by ext x; simp [smoothField_smul_apply, smul_smul]
  smul_add f X Y := by ext x; simp [smoothField_smul_apply, smul_add]
  smul_zero f := by ext x; simp [smoothField_smul_apply]
  add_smul f g X := by ext x; simp [smoothField_smul_apply, add_smul]
  zero_smul X := by ext x; simp [smoothField_smul_apply]

/-- Directional differentiation is linear over smooth functions in the vector field. -/
noncomputable def scalarDirection : Fields I M →ₗ[Scalars I M]
    (Scalars I M →+ Scalars I M) where
  toFun := Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.dir
  map_add' U V := by
    ext f x
    change mvfderiv I f x (U x + V x) =
      mvfderiv I f x (U x) + mvfderiv I f x (V x)
    exact map_add _ _ _
  map_smul' a U := by
    ext f x
    change mvfderiv I f x (a x • U x) = a x * mvfderiv I f x (U x)
    exact map_smul _ _ _

@[simp] lemma scalarDirection_apply (U : Fields I M) (f : Scalars I M) (x : M) :
    scalarDirection U f x = mvfderiv I f x (U x) := rfl

lemma scalarDirection_mul (U : Fields I M) (f g : Scalars I M) :
    scalarDirection U (f * g) = scalarDirection U f * g + f * scalarDirection U g := by
  ext x
  change mvfderiv I (fun y => f y * g y) x (U x) =
    mvfderiv I f x (U x) * g x + f x * mvfderiv I g x (U x)
  rw [mvfderiv_fun_mul (f.contMDiff.mdifferentiable (by simp) x)
    (g.contMDiff.mdifferentiable (by simp) x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- The connection is linear over smooth functions in the differentiation direction. -/
noncomputable def fieldConnection : Fields I M →ₗ[Scalars I M] (Fields I M →+ Fields I M) where
  toFun U := (nabla cov U).toAddHom
  map_add' U V := by
    ext W x
    exact map_add (cov W x) (U x) (V x)
  map_smul' a U := by
    ext W x
    exact map_smul (cov W x) (a x) (U x)

@[simp] lemma fieldConnection_apply (U V : Fields I M) (x : M) :
    fieldConnection cov U V x = cov V x (U x) := rfl

lemma fieldConnection_leibniz (U : Fields I M) (f : Scalars I M) (V : Fields I M) :
    fieldConnection cov U (f • V) = scalarDirection U f • V + f • fieldConnection cov U V := by
  ext x
  change cov (fun y => f y • V y) x (U x) =
    mvfderiv I f x (U x) • V x + f x • cov V x (U x)
  have h := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L (U x))
    (cov.isCovariantDerivativeOnUniv.leibniz V.mdifferentiableAt
      (f.contMDiff.mdifferentiable (by simp) x))
  simpa only [Pi.smul_def', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, add_comm] using h

end
end Submission.Obl.SphereFlow__Blowup__quantitative_schur_normalization
