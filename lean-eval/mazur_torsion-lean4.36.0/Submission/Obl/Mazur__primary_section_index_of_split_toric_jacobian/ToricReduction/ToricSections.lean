-- From o093/x0213 at 443cb50.
-- Adapted from the working branch o035/x0178, ToricSections.
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ComponentGroup
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SmoothTrait
import Submission.Lib.CuspSpecialization
import Submission.Lib.EisensteinWeakDescent.FieldKernel
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory IsLocalRing
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable (R : Type u) [CommRing R] [IsLocalRing R]
abbrev toResidue := Spec.map (CommRingCat.ofHom (residue R))
/-- Reduction on sections, with the residue point regarded as a test scheme over R. -/
def sectionReduction (G : Over (Spec (.of R))) [GrpObj G] :
    (𝟙_ (Over (Spec (.of R))) ⟶ G) →* (Over.mk (toResidue R) ⟶ G) :=
  ((yonedaMonObj G).map (CartesianMonoidalCategory.toUnit (Over.mk (toResidue R))).op).hom
variable [IsAdicComplete (maximalIdeal R) R]
variable (G : Over (Spec (.of R))) [GrpObj G] [IsCommMonObj G]
omit [IsCommMonObj G] in
theorem sectionReduction_surjective [Smooth G.hom] : Function.Surjective (sectionReduction R G) := by
  intro y
  obtain ⟨a, ha, hr⟩ := lift_smooth_residue_section R G.hom y.left y.w
  exact ⟨Over.homMk a ha, Over.OverMorphism.ext hr⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
