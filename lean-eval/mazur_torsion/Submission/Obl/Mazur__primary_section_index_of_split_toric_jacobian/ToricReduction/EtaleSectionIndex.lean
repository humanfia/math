-- From o093/x0213 at 443cb50.
-- Adapted from the working branch o035/x0178, EtaleSectionIndex.
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ConnectedSmoothImage
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ToricSections
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory IsLocalRing
open scoped CategoryTheory.Obj
open EndomorphismIndex Submission.Lib.EisensteinWeakDescent.FieldKernel
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable (R : Type u) [CommRing R] [IsLocalRing R]
variable (G : Over (Spec (.of R))) [GrpObj G]
/-- The reduction homomorphism whose codomain is the group of points
on the special fiber itself. -/
def specialReduction :
    (𝟙_ (Over (Spec (.of R))) ⟶ G) →*
    (Over.mk (𝟙 (Spec (.of (ResidueField R)))) ⟶ (Over.pullback (toResidue R)).obj G) :=
  (fiberEquiv (toResidue R) G).toMonoidHom.comp (sectionReduction R G)
/-- Reduction commutes with any endomorphism of the integral model. -/
theorem specialReduction_comp (h : G ⟶ G) (x : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    specialReduction R G (x ≫ h) =
      specialReduction R G x ≫ (Over.pullback (toResidue R)).map h := by
  let F := Over.pullback (toResidue R)
  change _ ≫ F.map (_ ≫ x ≫ h) = (_ ≫ F.map (_ ≫ x)) ≫ F.map h
  rw [← Category.assoc _ x h, F.map_comp, Category.assoc]
variable [IsAdicComplete (maximalIdeal R) R] [IsCommMonObj G]
variable (h : G ⟶ G) [IsMonHom h]
local instance (T : Over (Spec (.of (ResidueField R)))) :
    CommGroup (T ⟶ (Over.pullback (toResidue R)).obj G) :=
  @CategoryTheory.Hom.commGroup _ _ _ _ _ _ _
    (Functor.isCommMonObj_obj (F := Over.pullback (toResidue R)) (M := G))
private abbrev hSections := IsMonHom.monoidHom h (𝟙_ (Over (Spec (.of R))))
private abbrev hSpecial := IsMonHom.monoidHom ((Over.pullback (toResidue R)).map h)
  (𝟙_ (Over (Spec (.of (ResidueField R)))))
/-- An étale group endomorphism acts invertibly on the kernel of reduction. -/
theorem bijective_etale_congruence [Etale h.left] :
    Function.Bijective (onKernel (specialReduction R G) (hSections R G h) (hSpecial R G h)
      (specialReduction_comp R G h)) := by
  let red := sectionReduction R G
  let E := fiberEquiv (toResidue R) G
  let K := (specialReduction R G).ker
  have hr (x : K) : red x.val = 1 := E.injective (x.prop.trans (map_one E).symm)
  constructor
  · intro x y he
    apply Subtype.ext
    apply Over.OverMorphism.ext
    apply Submission.Lib.CuspSpecialization.hom_eq_of_unramified_at_specialization h.left
    · exact congrArg Over.Hom.left ((hr x).trans (hr y).symm)
    · exact congrArg Over.Hom.left (congrArg Subtype.val he)
  · intro y
    let z : Over.mk (toResidue R) ⟶ G := 1
    have hz : z.left ≫ h.left = toResidue R ≫ y.val.left := by
      change (z ≫ h).left = (red y.val).left
      rw [show z = 1 from rfl,one_comp,hr y]
    obtain ⟨a, ha, hs⟩ := lift_through_smooth_of_residue R h.left y.val.left z.left hz
    let x : 𝟙_ (Over (Spec (.of R))) ⟶ G := Over.homMk a (by
      rw [← h.w, ← Category.assoc, ha, y.val.w])
    have hx : red x = 1 := Over.OverMorphism.ext hs
    exact ⟨⟨x,(congrArg E hx).trans (map_one E)⟩,Subtype.ext (Over.OverMorphism.ext ha)⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
