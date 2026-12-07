import Submission.Obl.SphereFlow__quarter_pinched_pic2
import Submission.Seed.SphereBridge

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__surface_poisson_normalization

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The covariant Hessian of a smooth scalar function, evaluated on smooth
fields, is itself a smooth scalar function. -/
noncomputable def hessian (f : Scalars I M) (X Y : Fields I M) : Scalars I M :=
  direction X (direction Y f) - direction (nabla cov X Y) f

@[simp] lemma hessian_apply (f : Scalars I M) (X Y : Fields I M) (x : M) :
    hessian cov f X Y x =
      mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x (X x) -
        mvfderiv I f x (cov Y x (X x)) := rfl

lemma hessian_left_congr (f : Scalars I M) (X X' Y : Fields I M) (x : M)
    (hX : X x = X' x) : hessian cov f X Y x = hessian cov f X' Y x := by
  simp only [hessian_apply, hX]

lemma hessian_left_add (f : Scalars I M) (X X' Y : Fields I M) :
    hessian cov f (X + X') Y = hessian cov f X Y + hessian cov f X' Y := by
  ext x
  simp only [hessian_apply, ContMDiffSection.coe_add, Pi.add_apply,
    map_add, ContMDiffMap.coe_add]
  ring

lemma hessian_left_smul (f : Scalars I M) (a : ℝ) (X Y : Fields I M) :
    hessian cov f (a • X) Y = a • hessian cov f X Y := by
  ext x
  simp only [hessian_apply, ContMDiffSection.coe_smul, Pi.smul_apply,
    map_smul, ContMDiffMap.coe_smul, smul_eq_mul]
  ring

variable [T2Space M] [Nontrivial E]

/-- The Hessian of a scalar function is symmetric for a torsion-free connection. -/
lemma hessian_symm (htor : cov.torsion = 0) (f : Scalars I M) (X Y : Fields I M) :
    hessian cov f X Y = hessian cov f Y X := by
  ext x
  let : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  obtain ⟨U, hU, hUx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
  have h := direction_bracket cov htor X Y ⟨U, hU⟩ f x (by simpa [hUx] using hv)
  have hb : direction (bracket cov X Y) f x =
      direction (nabla cov X Y) f x - direction (nabla cov Y X) f x := by
    simp only [direction_apply, bracket_apply, ContMDiffSection.coe_sub, Pi.sub_apply, map_sub]
  rw [hb] at h
  change direction X (direction Y f) x - direction (nabla cov X Y) f x =
    direction Y (direction X f) x - direction (nabla cov Y X) f x
  linarith

/-- Consequently the Hessian depends only on the values of both fields. -/
lemma hessian_congr (htor : cov.torsion = 0) (f : Scalars I M)
    (X Y X' Y' : Fields I M) (x : M) (hX : X x = X' x) (hY : Y x = Y' x) :
    hessian cov f X Y x = hessian cov f X' Y' x := by
  calc
    _ = hessian cov f X' Y x := hessian_left_congr cov f X X' Y x hX
    _ = hessian cov f Y X' x := congrArg (fun a : Scalars I M ↦ a x) (hessian_symm cov htor f X' Y)
    _ = hessian cov f Y' X' x := hessian_left_congr cov f Y Y' X' x hY
    _ = _ := congrArg (fun a : Scalars I M ↦ a x) (hessian_symm cov htor f Y' X')

lemma hessian_right_add (htor : cov.torsion = 0) (f : Scalars I M) (X Y Y' : Fields I M) :
    hessian cov f X (Y + Y') = hessian cov f X Y + hessian cov f X Y' := by
  rw [hessian_symm cov htor f X, hessian_left_add]
  rw [hessian_symm cov htor f Y, hessian_symm cov htor f Y']

lemma hessian_right_smul (htor : cov.torsion = 0) (f : Scalars I M) (a : ℝ) (X Y : Fields I M) :
    hessian cov f X (a • Y) = a • hessian cov f X Y := by
  rw [hessian_symm cov htor f X, hessian_left_smul, hessian_symm cov htor f Y]

/-- The Hessian at a point as a bilinear form on smooth fields. -/
noncomputable def hessianForm (htor : cov.torsion = 0) (f : Scalars I M) (x : M) :
    Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y ↦ hessian cov f X Y x
      map_add' := fun Y Z ↦ congrArg (fun a : Scalars I M ↦ a x)
        (hessian_right_add cov htor f X Y Z)
      map_smul' := fun a Y ↦ congrArg (fun b : Scalars I M ↦ b x)
        (hessian_right_smul cov htor f a X Y) }
  map_add' X Y := by
    ext Z
    exact congrArg (fun a : Scalars I M ↦ a x) (hessian_left_add cov f X Y Z)
  map_smul' a X := by
    ext Y
    exact congrArg (fun b : Scalars I M ↦ b x) (hessian_left_smul cov f a X Y)

@[simp] lemma hessianForm_apply (htor : cov.torsion = 0) (f : Scalars I M)
    (x : M) (X Y : Fields I M) :
    hessianForm cov htor f x X Y = hessian cov f X Y x := rfl

end Submission.Obl.SphereFlow__surface_poisson_normalization
