import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.LieLattice
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
open AlgebraicGeometry CategoryTheory MonObj GrpObj
noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] {G : Over (Spec (.of R))} [GrpObj G] [IsCommMonObj G]
variable {M : Type u} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
variable (f g : G ⟶ G) [IsMonHom f] [IsMonHom g]
theorem lieMap_zero (hf : f = 1) : lieMap (M := M) f = 0 := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (by change x.toMul.val ≫ f = 1; rw [hf, comp_one])
theorem lieMap_add (h : G ⟶ G) [IsMonHom h] (he : h = f*g) :
    lieMap (M := M) h = lieMap f + lieMap g := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (by change x.toMul.val ≫ h = _; rw [he]; exact comp_mul _ _ _)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.InfinitesimalIndices
