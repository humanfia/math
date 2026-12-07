import Submission.Lib.FiniteProjectiveLineFiber
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.DivisorNormalization
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.SmoothSections
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five (torsionFree_open_sections)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R : Type u} [CommRing R] {X : Scheme.{u}}
/-- On a two-open cover of a scheme with constant global functions, compatible
sections are restrictions of one and the same scalar. -/
theorem compatible_sections_constant (w : X ⟶ Spec (.of R)) [IsIso w.appTop]
    {U V : X.Opens} (hc : U ⊔ V = ⊤) (a : Γ(X,U)) (b : Γ(X,V))
    (he : restrictOver w (inf_le_left : U ⊓ V ≤ U) a = restrictOver w (inf_le_right : U ⊓ V ≤ V) b) :
    ∃ r : R, sectionMap w U r = a ∧ sectionMap w V r = b := by
  let opens : Bool → X.Opens := fun i => if i then V else U
  let x : (i : Bool) → Γ(X, opens i) | false => a | true => b
  have cover : ⊤ ≤ iSup opens := by simp [opens, iSup_bool_eq, sup_comm V U, hc]
  have compatible : TopCat.Presheaf.IsCompatible X.presheaf opens x := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact he
    · change X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op b =
        X.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op a
      generalize_proofs hv hu
      revert hv hu
      rw [inf_comm]
      exact fun _ _ => he.symm
    · rfl
  obtain ⟨z,hz,_⟩ := X.sheaf.existsUnique_gluing' opens ⊤ (fun _ => homOfLE le_top) cover x compatible
  let f := (Scheme.ΓSpecIso (.of R)).inv ≫ w.appTop
  obtain ⟨r,hr⟩ := ((ConcreteCategory.isIso_iff_bijective f).mp inferInstance).surjective z
  exact ⟨r, (congrArg (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) hr).trans (hz false),
    (congrArg (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) hr).trans (hz true)⟩
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
