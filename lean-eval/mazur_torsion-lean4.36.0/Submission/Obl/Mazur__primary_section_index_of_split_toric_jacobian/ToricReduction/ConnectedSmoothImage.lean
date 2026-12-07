-- From o093/x0213 at 443cb50.
-- Adapted from the working branch o035/x0178, ConnectedSmoothImage.
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.ComponentGroup
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.EndomorphismIndex
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory IsLocalRing
open scoped CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] [IsAlgClosed k]
variable {G H : Over (Spec (.of k))} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
variable [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [LocallyOfFiniteType H.hom]
/-- Restriction of a group endomorphism to the points on the identity component. -/
def identityComponentMap (f : G ⟶ G) [IsMonHom f] :
    identityComponentPoints G →* identityComponentPoints G :=
  ((IsMonHom.monoidHom f (𝟙_ _)).comp (identityComponentPoints G).subtype).codRestrict _ fun x => by
    change geomCenter (x.val ≫ f) ∈ connectedComponent (geomCenter 1)
    have h := f.left.continuous.mapsTo_connectedComponent (geomCenter (1 : 𝟙_ _ ⟶ G)) x.prop
    change geomCenter (x.val ≫ f) ∈ connectedComponent (geomCenter ((1 : 𝟙_ _ ⟶ G) ≫ f)) at h
    rwa [one_comp] at h
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
