import Submission.StableLatticeRoots
import Submission.BrauerDecomposition

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

theorem brauerCharacter_ordinaryReducedRepresentation_apply
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (g : TwoRegularElements G) :
    brauerCharacter (ordinaryReducedRepresentation χ) g =
      χ.character (g : G) := by
  rw [brauerCharacter, modularEigenvalues,
    ordinaryReducedRepresentation_roots_eq_integralRoots_map]
  rw [Multiset.map_map]
  have hmap :
      (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
        (ordinaryStableLattice χ) (g : G)).roots.map
          (brauerLiftValue (twoRegularOrder g) ∘
            algebraMap (OrdinaryCoefficientRing χ) BrauerField) =
        (stableLatticeIntegralCharpoly (ordinaryDescendedRepresentation χ)
          (ordinaryStableLattice χ) (g : G)).roots.map
            (brauerRamifiedComplexEmbedding
              (OrdinaryRepresentationField χ)) := by
    apply Multiset.map_congr rfl
    intro root hroot
    exact brauerLiftValue_reduction_integralRoot χ g hroot
  rw [hmap, ← ordinaryComplexRepresentation_roots_eq_integralRoots_map]
  rw [← Module.End.trace_eq_sum_roots_charpoly_of_splits
    (IsAlgClosed.splits
      (LinearMap.charpoly (FDRep.ρ χ.rep (g : G))))]
  rfl

theorem brauerCharacter_ordinaryReducedRepresentation
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    brauerCharacter (ordinaryReducedRepresentation χ) =
      ordinaryTwoRegularClassFunction χ := by
  funext g
  exact brauerCharacter_ordinaryReducedRepresentation_apply χ g

theorem brauerClassFunctionOfRep_ordinaryReducedRepresentation
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    brauerClassFunctionOfRep (ordinaryReducedRepresentation χ) =
      ordinaryTwoRegularClassFunction χ := by
  apply Subtype.ext
  exact brauerCharacter_ordinaryReducedRepresentation χ

end

end Submission
