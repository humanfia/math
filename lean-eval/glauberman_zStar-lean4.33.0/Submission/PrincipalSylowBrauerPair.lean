import Submission.PrincipalBlockOddCore
import Submission.InvolutionBrauerBlockComplement
import Submission.BrauerProductAction

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance principalSylowBrauerPairDecidableProp
    (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def modularGroupAlgebraAugmentation
    {G : Type*} [Group G] :
    MonoidAlgebra BrauerField G →ₐ[BrauerField] BrauerField :=
  (MonoidAlgebra.lift BrauerField BrauerField G) 1

theorem modularGroupAlgebraAugmentation_eq_coeff_sum
    {G : Type*} [Group G]
    (x : MonoidAlgebra BrauerField G) :
    modularGroupAlgebraAugmentation x =
      x.coeff.sum (fun _ coefficient ↦ coefficient) := by
  rw [modularGroupAlgebraAugmentation, MonoidAlgebra.lift_apply]
  simp

theorem modularRepresentationAction_eq_augmentation
    {G : Type*} [Group G] [Finite G]
    (V : FDRep BrauerField G) (hV : ∀ g, FDRep.ρ V g = 1)
    (x : MonoidAlgebra BrauerField G) :
    modularRepresentationAction V x =
      algebraMap BrauerField (Module.End BrauerField V)
        (modularGroupAlgebraAugmentation x) := by
  let scalarHom := Algebra.ofId BrauerField (Module.End BrauerField V)
  have hhom : modularRepresentationAction V =
      scalarHom.comp modularGroupAlgebraAugmentation := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      simp [modularRepresentationAction, modularGroupAlgebraAugmentation,
        scalarHom, hV g]
    · apply AlgHom.ext
      intro scalar
      simp only [AlgHom.comp_apply, modularRepresentationAction,
        Representation.asAlgebraHom_single,
        MonoidAlgebra.singleOneAlgHom_apply, map_one,
        modularGroupAlgebraAugmentation, MonoidAlgebra.lift_single]
      simp
      rw [Algebra.smul_def, mul_one]
      rfl
  exact DFunLike.congr_fun hhom x

private theorem brauerIrrep_rep_nontrivial
    {G : Type*} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  exact Subsingleton.elim v 0

theorem principalBlock_augmentation_eq_one
    (G : Type) [Group G] [Finite G] :
    modularGroupAlgebraAugmentation (blockIdempotent (principalBlock G)) = 1 := by
  let φ := ordinaryIrrepBrauerNeighbor (trivialOrdinaryIrrep G)
  have hdecomposition : decompositionNumberAtOne (trivialOrdinaryIrrep G) φ ≠ 0 :=
    ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero
      (trivialOrdinaryIrrep G)
  have hmultiplicity : brauerCompositionMultiplicity
      (ordinaryReducedRepresentation (trivialOrdinaryIrrep G)) φ ≠ 0 := by
    intro hzero
    apply hdecomposition
    rw [decompositionNumberAtOne_eq_compositionMultiplicity, hzero]
    simp
  have hφrho (g : G) : FDRep.ρ φ.rep g = 1 := by
    have hambient : modularRepresentationAction
        (ordinaryReducedRepresentation (trivialOrdinaryIrrep G))
        (MonoidAlgebra.of BrauerField G g) = 1 := by
      simpa [modularRepresentationAction,
        Representation.asAlgebraHom_single] using
        ordinaryReducedRepresentation_trivial_rho g
    have hfactor :=
      modularGroupAlgebraAction_eq_one_of_compositionMultiplicity_ne_zero
        (ordinaryReducedRepresentation (trivialOrdinaryIrrep G))
        (MonoidAlgebra.of BrauerField G g) hambient φ hmultiplicity
    simpa [modularGroupAlgebraAction,
      Representation.asAlgebraHom_single] using hfactor
  have hlabel : Quotient.mk' (Sum.inr φ : BlockVertex G) = principalBlock G := by
    exact (Quotient.sound (show BlockRelated
      (Sum.inl (trivialOrdinaryIrrep G) : BlockVertex G)
      (Sum.inr φ : BlockVertex G) from
        Relation.EqvGen.rel _ _ hdecomposition)).symm
  have hblockAction : modularGroupAlgebraAction φ
      (blockIdempotent (principalBlock G)) = 1 := by
    rw [blockIdempotent_action, if_pos hlabel]
  have hactionAugmentation := modularRepresentationAction_eq_augmentation
    φ.rep hφrho (blockIdempotent (principalBlock G))
  change modularGroupAlgebraAction φ (blockIdempotent (principalBlock G)) =
      algebraMap BrauerField (Module.End BrauerField φ.rep)
        (modularGroupAlgebraAugmentation
          (blockIdempotent (principalBlock G))) at hactionAugmentation
  letI : Nontrivial φ.rep := brauerIrrep_rep_nontrivial φ
  apply (algebraMap BrauerField (Module.End BrauerField φ.rep)).injective
  rw [← hactionAugmentation, hblockAction]
  simp

theorem principalBlock_brauerImage_augmentation_eq_one
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) :
    modularGroupAlgebraAugmentation
        (brauerHomomorphism Q hQ
          (blockIdempotentFixed Q (principalBlock G))) = 1 := by
  rw [modularGroupAlgebraAugmentation_eq_coeff_sum,
    brauerHomomorphism_coeff_sum]
  rw [← modularGroupAlgebraAugmentation_eq_coeff_sum]
  exact principalBlock_augmentation_eq_one G

set_option maxHeartbeats 500000 in
theorem principalBlock_brauerImage_trivial_neighbor_action_eq_one
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) :
    modularGroupAlgebraAction
        (ordinaryIrrepBrauerNeighbor
          (trivialOrdinaryIrrep (Subgroup.centralizer (Q : Set G))))
        (brauerHomomorphism Q hQ
          (blockIdempotentFixed Q (principalBlock G))) = 1 := by
  let H := Subgroup.centralizer (Q : Set G)
  let φ := ordinaryIrrepBrauerNeighbor (trivialOrdinaryIrrep H)
  have hambient : modularRepresentationAction
      (ordinaryReducedRepresentation (trivialOrdinaryIrrep H))
      (brauerHomomorphism Q hQ
        (blockIdempotentFixed Q (principalBlock G))) = 1 := by
    rw [modularRepresentationAction_eq_augmentation]
    · rw [principalBlock_brauerImage_augmentation_eq_one]
      simp
    · exact ordinaryReducedRepresentation_trivial_rho
  have hdecomposition : decompositionNumberAtOne
      (trivialOrdinaryIrrep H) φ ≠ 0 :=
    ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero
      (trivialOrdinaryIrrep H)
  have hmultiplicity : brauerCompositionMultiplicity
      (ordinaryReducedRepresentation (trivialOrdinaryIrrep H)) φ ≠ 0 := by
    intro hzero
    apply hdecomposition
    rw [decompositionNumberAtOne_eq_compositionMultiplicity, hzero]
    simp
  have hfactor :=
    modularGroupAlgebraAction_eq_one_of_compositionMultiplicity_ne_zero
      (ordinaryReducedRepresentation (trivialOrdinaryIrrep H))
      (brauerHomomorphism Q hQ
        (blockIdempotentFixed Q (principalBlock G))) hambient φ hmultiplicity
  exact hfactor

set_option maxHeartbeats 500000 in
theorem principalBlock_sylow_brauerPair
    {G : Type} [Group G] [Finite G] (P : Sylow 2 G) :
    ∃ b : BrauerBlock (Subgroup.centralizer (P : Set G)),
      IsBrauerPair P b (principalBlock G) := by
  let hP : IsPGroup 2 (P : Subgroup G) := P.isPGroup'
  let φ := ordinaryIrrepBrauerNeighbor
    (trivialOrdinaryIrrep (Subgroup.centralizer (P : Set G)))
  letI : Nontrivial φ.rep := brauerIrrep_rep_nontrivial φ
  refine ⟨Quotient.mk' (Sum.inr φ :
    BlockVertex (Subgroup.centralizer (P : Set G))), hP, ?_⟩
  apply brauerProduct_ne_zero_of_action_ne_zero P hP (principalBlock G) φ
  dsimp only [φ]
  have hone := principalBlock_brauerImage_trivial_neighbor_action_eq_one
    (G := G) (P : Subgroup G) hP
  intro hzero
  exact zero_ne_one (hzero.symm.trans hone)

end

end Submission
