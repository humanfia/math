import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionPullback
import Submission.Lib.FiniteProjectiveLineFiber.ReciprocalCover
import Mathlib.RingTheory.Localization.BaseChange
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Submission.Lib.FiniteProjectiveLineFiber
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) (e : Frames X)
abbrev sectionScalars (U : X.Opens) : Module R (sections e U) :=
  letI := openScalars p U
  Module.compHom _ (algebraMap R Γ(X,U))
def restriction {U V : X.Opens} (i : V ≤ U) :
    sections e U →ₛₗ[(X.presheaf.map i.hom.op).hom] sections e V where
  toFun s := ⟨fun y => s.val ⟨y.val,i y.prop⟩, (predicate e).res i.hom s.val s.prop⟩
  map_add' _ _ := rfl
  map_smul' r s := Subtype.ext <| funext fun y =>
    congrArg (· * s.val ⟨y.val,i y.prop⟩) (X.presheaf.germ_res_apply i.hom y.val y.prop r).symm
def restrictSections {U V : X.Opens} (i : V ≤ U) :
    letI := sectionScalars p e U
    letI := sectionScalars p e V
    sections e U →ₗ[R] sections e V := by
  let := openScalars p U
  let := openScalars p V
  let := sectionScalars p e U
  let := sectionScalars p e V
  exact {
    toAddHom := (restriction e i).toAddHom
    map_smul' := fun r s => (restriction e i).map_smulₛₗ _ s |>.trans
      (congrArg (· • (restriction e i s)) ((restrictOver p i).commutes r)) }
def sectionDiff (U V : X.Opens) :
    letI := sectionScalars p e U
    letI := sectionScalars p e V
    letI := sectionScalars p e (U ⊓ V)
    (sections e U × sections e V) →ₗ[R] sections e (U ⊓ V) :=
  letI := sectionScalars p e U
  letI := sectionScalars p e V
  letI := sectionScalars p e (U ⊓ V)
  (restrictSections p e inf_le_left).coprod (-restrictSections p e inf_le_right)
/-- Sections on the whole curve are the kernel of the difference of the
two restrictions, also over a nonreduced coefficient ring. -/
def globalKernelEquiv {U V : X.Opens} (h : U ⊔ V = ⊤) :
    letI := sectionScalars p e (⊤ : X.Opens)
    letI := sectionScalars p e U
    letI := sectionScalars p e V
    letI := sectionScalars p e (U ⊓ V)
    sections e ⊤ ≃ₗ[R] (sectionDiff p e U V).ker := by
  classical
  let := sectionScalars p e (⊤ : X.Opens)
  let := sectionScalars p e U
  let := sectionScalars p e V
  let := sectionScalars p e (U ⊓ V)
  let r := ((restrictSections p e (le_top : U ≤ ⊤)).prod
    (restrictSections p e (le_top : V ≤ ⊤))).codRestrict (sectionDiff p e U V).ker fun s => by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    funext y
    exact add_neg_cancel (s.val ⟨y.val,trivial⟩)
  apply LinearEquiv.ofBijective r
  have hc (x : X) : x ∈ U ∨ x ∈ V := h.ge (Set.mem_univ x)
  constructor
  · intro a b eq
    apply Subtype.ext
    funext x
    rcases hc x.val with hU|hV
    · exact congrArg (fun v : (sectionDiff p e U V).ker => v.val.1.val ⟨x.val,hU⟩) eq
    · exact congrArg (fun v : (sectionDiff p e U V).ker => v.val.2.val ⟨x.val,hV⟩) eq
  · rintro ⟨⟨a,b⟩,hab⟩
    have hx (x : X) (hu : x ∈ U) (hv : x ∈ V) : a.val ⟨x,hu⟩ = b.val ⟨x,hv⟩ := by
      have he := congrArg (fun q : sections e (U ⊓ V) => q.val ⟨x,hu,hv⟩) (LinearMap.mem_ker.mp hab)
      change a.val ⟨x,hu⟩ + -b.val ⟨x,hv⟩ = 0 at he
      exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])
    let z : Values (⊤ : X.Opens) := fun x => if hu : x.val ∈ U then a.val ⟨x.val,hu⟩
      else b.val ⟨x.val,(hc x.val).resolve_left hu⟩
    have za (x : U) : z ⟨x.val,trivial⟩ = a.val x := dite_eq_left x.prop
    have zb (x : V) : z ⟨x.val,trivial⟩ = b.val x := by
      by_cases hu : x.val ∈ U
      · exact (dite_eq_left hu).trans (hx x.val hu x.prop)
      · exact dite_eq_right hu
    have hz : z ∈ sections e ⊤ := by
      apply (predicate e).locality
      intro x
      rcases hc x.val with hu|hv
      · exact ⟨U,hu,homOfLE le_top, (show (fun y : U => z ⟨y.val,trivial⟩) = a.val from funext za).symm ▸ a.prop⟩
      · exact ⟨V,hv,homOfLE le_top, (show (fun y : V => z ⟨y.val,trivial⟩) = b.val from funext zb).symm ▸ b.prop⟩
    exact ⟨⟨z,hz⟩,Subtype.ext (Prod.ext (Subtype.ext (funext za)) (Subtype.ext (funext zb)))⟩
def restrictLinear {U V : X.Opens} (i : V ≤ U) :
    letI := Module.compHom (sections e V) (X.presheaf.map i.hom.op).hom
    sections e U →ₗ[Γ(X,U)] sections e V :=
  letI := Module.compHom (sections e V) (X.presheaf.map i.hom.op).hom
  { toAddHom := (restriction e i).toAddHom
    map_smul' := (restriction e i).map_smulₛₗ }
theorem isBaseChange_restriction {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (i : V ≤ U) :
    letI := (X.presheaf.map i.hom.op).hom.toAlgebra
    letI := Module.compHom (sections e V) (X.presheaf.map i.hom.op).hom
    letI : IsScalarTower Γ(X,U) Γ(X,V) (sections e V) := IsScalarTower.of_compHom ..
    IsBaseChange Γ(X,V) (restrictLinear e i) := by
  let := (X.presheaf.map i.hom.op).hom.toAlgebra
  let := Module.compHom (sections e V) (X.presheaf.map i.hom.op).hom
  let : IsScalarTower Γ(X,U) Γ(X,V) (sections e V) := IsScalarTower.of_compHom ..
  have := invertible_sections_affine e hU
  apply baseChange_of_generators _ hV
  exact fun x => exists_section_unit_affine e hU ⟨x.val,i x.prop⟩
theorem localized_restriction {U V : X.Opens} (hU : IsAffineOpen U)
    (a : Γ(X,U)) (i : V ≤ U) (h : V = X.basicOpen a) :
    letI := Module.compHom (sections e V) (X.presheaf.map i.hom.op).hom
    IsLocalizedModule.Away a (restrictLinear e i) := by
  let := (X.presheaf.map i.hom.op).hom.toAlgebra
  let := Module.compHom (sections e V) (X.presheaf.map i.hom.op).hom
  let : IsScalarTower Γ(X,U) Γ(X,V) (sections e V) := IsScalarTower.of_compHom ..
  have := hU.isLocalization_of_eq_basicOpen a i.hom h
  exact (isLocalizedModule_iff_isBaseChange (.powers a) Γ(X,V) _).mpr
    (isBaseChange_restriction e hU (h ▸ hU.basicOpen a) i)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
