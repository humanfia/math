import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CurveCohomology
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.IndexComparison
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
open AlgebraicGeometry CategoryTheory
open Submission.Lib.CurvePicard Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections ChartComplex
universe u
noncomputable section
variable {k : Type u} [Field k] {X : Scheme.{u}} (q : X ⟶ Spec (.of k))
def scalarFrame (U : X.Opens) :
    letI := openScalars q U
    Γ(X,U) ≃ₗ[k] overSections q 1 U := by
  let := openScalars q U
  let := sectionScalars q 1 U
  have : IsScalarTower k Γ(X,U) (sections (1 : Frames X) U) := IsScalarTower.of_compHom ..
  exact (frameEquiv (1 : Frames X) U 1 (fun x ↦ by
    change (1 : Picard.Families X) / 1 ∈ Picard.regularAt X x.val
    simp)).restrictScalars k
theorem scalarFrame_restrict {U V : X.Opens} (i : V ≤ U) (s : Γ(X,U)) :
    restrictSections q 1 i (scalarFrame q U s) = scalarFrame q V (X.presheaf.map i.hom.op s) := by
  apply Subtype.ext
  funext y
  change germs U s ⟨y.val,i y.prop⟩ * 1 = germs V (X.presheaf.map i.hom.op s) y * 1
  exact congrArg (· * 1) (X.presheaf.germ_res_apply i.hom y.val y.prop s).symm
variable {q} (P : PencilCover q)
def functionDiff :
    letI := openScalars q P.l.U
    letI := openScalars q P.r.U
    letI := openScalars q (P.l.U ⊓ P.r.U)
    (Γ(X,P.l.U) × Γ(X,P.r.U)) →ₗ[k] Γ(X,P.l.U ⊓ P.r.U) :=
  letI := openScalars q P.l.U
  letI := openScalars q P.r.U
  letI := openScalars q (P.l.U ⊓ P.r.U)
  (restrictOver q inf_le_left).toLinearMap.coprod (-(restrictOver q inf_le_right).toLinearMap)
theorem function_index :
    letI := openScalars q P.l.U
    letI := openScalars q P.r.U
    letI := openScalars q (P.l.U ⊓ P.r.U)
    IndexData (functionDiff P) (differential P 1).index := by
  let U := P.l.U
  let V := P.r.U
  let Z := U ⊓ V
  let := openScalars q U
  let := openScalars q V
  let := openScalars q Z
  let u := (scalarFrame q U).prodCongr (scalarFrame q V)
  let v := scalarFrame q Z
  let d := differential P 1
  have eq : v.symm.toLinearMap.comp (d.comp u.toLinearMap) = functionDiff P := by
    apply LinearMap.ext
    intro z
    apply v.injective
    change v (v.symm _) = _
    rw [v.apply_symm_apply]
    change restrictSections q 1 inf_le_left (scalarFrame q U z.1) + -restrictSections q 1 inf_le_right
      (scalarFrame q V z.2) = v (_ + -_)
    rw [map_add,map_neg,scalarFrame_restrict,scalarFrame_restrict]
    rfl
  have H := (indexData_equiv v.symm).comp ((differential_finiteModel P 1).indexData.comp (indexData_equiv u))
  rw [← eq]
  simpa only [zero_add,add_zero] using H
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodeEuler
