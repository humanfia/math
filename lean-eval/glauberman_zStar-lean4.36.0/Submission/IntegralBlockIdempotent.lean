import Submission.OrdinaryPrimitiveIdempotent

namespace Submission

open CategoryTheory
open scoped BigOperators

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

local instance {α : Type*} : DecidableEq α := Classical.decEq α
local instance (P : Prop) : Decidable P := Classical.propDecidable P

universe u v

noncomputable def ordinaryIrrepsInBlock
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    Finset (OrdinaryIrrep G) :=
  Finset.univ.filter fun χ ↦
    Quotient.mk' (Sum.inl χ : BlockVertex G) = B

@[simp]
theorem mem_ordinaryIrrepsInBlock
    {G : Type*} [Group G] [Finite G]
    {B : BrauerBlock G} {χ : OrdinaryIrrep G} :
    χ ∈ ordinaryIrrepsInBlock B ↔
      Quotient.mk' (Sum.inl χ : BlockVertex G) = B := by
  simp [ordinaryIrrepsInBlock]

noncomputable def blockBrauerIrrep
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    BrauerIrrep G :=
  Classical.choose (exists_brauerIrrep_mem_block B)

theorem blockBrauerIrrep_mem
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    Quotient.mk' (Sum.inr (blockBrauerIrrep B) : BlockVertex G) = B :=
  Classical.choose_spec (exists_brauerIrrep_mem_block B)

noncomputable def integralBlockIdempotent
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    MonoidAlgebra BrauerWittRing G :=
  brauerIrrepWittBlockIdempotent (blockBrauerIrrep B)

theorem integralBlockIdempotent_isIdempotent
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    IsIdempotentElem (integralBlockIdempotent B) :=
  brauerIrrepWittBlockIdempotent_isIdempotent (blockBrauerIrrep B)

theorem integralBlockIdempotent_central
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    ∀ z, integralBlockIdempotent B * z = z * integralBlockIdempotent B :=
  brauerIrrepWittBlockIdempotent_central (blockBrauerIrrep B)

noncomputable def integralBlockIdempotentTwoAdic
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    MonoidAlgebra OrdinaryTwoAdicField G :=
  MonoidAlgebra.mapRingHom G
    (algebraMap BrauerWittRing OrdinaryTwoAdicField)
    (integralBlockIdempotent B)

theorem integralBlockIdempotentTwoAdic_isIdempotent
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    IsIdempotentElem (integralBlockIdempotentTwoAdic B) :=
  (integralBlockIdempotent_isIdempotent B).map _

theorem integralBlockIdempotentTwoAdic_central
    {G : Type*} [Group G] [Finite G] (B : BrauerBlock G) :
    ∀ z, integralBlockIdempotentTwoAdic B * z =
      z * integralBlockIdempotentTwoAdic B :=
  monoidAlgebra_mapRingHom_central _ _
    (integralBlockIdempotent_central B)

private theorem brauerIrrepWittBlockIdempotent_eq_of_blockRelated
    {G : Type*} [Group G] [Finite G]
    (φ ψ : BrauerIrrep G)
    (hrelated : BlockRelated
      (Sum.inr φ : BlockVertex G) (Sum.inr ψ : BlockVertex G)) :
    brauerIrrepWittBlockIdempotent φ =
      brauerIrrepWittBlockIdempotent ψ := by
  let E := brauerIrrepWittBlockIdempotent φ
  let F := brauerIrrepWittBlockIdempotent ψ
  have hmodular := brauerIrrepBlockIdempotent_eq_of_blockRelated φ ψ hrelated
  have hproductIdem : IsIdempotentElem (E * F) := by
    change (E * F) * (E * F) = E * F
    calc
      (E * F) * (E * F) = E * (F * E) * F := by group
      _ = E * (E * F) * F := by
        rw [brauerIrrepWittBlockIdempotent_central ψ E]
      _ = (E * E) * (F * F) := by group
      _ = E * F := by
        rw [(brauerIrrepWittBlockIdempotent_isIdempotent φ).eq,
          (brauerIrrepWittBlockIdempotent_isIdempotent ψ).eq]
  have hproductCentral : ∀ z, (E * F) * z = z * (E * F) := by
    intro z
    dsimp only [E, F]
    rw [mul_assoc, brauerIrrepWittBlockIdempotent_central ψ z,
      ← mul_assoc, brauerIrrepWittBlockIdempotent_central φ z,
      mul_assoc]
  have hproductNe : E * F ≠ 0 := by
    intro hzero
    have hreduced := congrArg (brauerWittGroupAlgebraReduction G) hzero
    rw [map_mul, brauerIrrepWittBlockIdempotent_reduction,
      brauerIrrepWittBlockIdempotent_reduction, hmodular,
      (brauerIrrepBlockIdempotent_primitive ψ).1.eq, map_zero] at hreduced
    exact (brauerIrrepBlockIdempotent_primitive ψ).2.2.1 hreduced
  have hproductLeE : (E * F) * E = E * F := by
    dsimp only [E, F]
    rw [mul_assoc, brauerIrrepWittBlockIdempotent_central ψ,
      ← mul_assoc, (brauerIrrepWittBlockIdempotent_isIdempotent φ).eq]
  have hproductLeF : (E * F) * F = E * F := by
    dsimp only [E, F]
    rw [mul_assoc, (brauerIrrepWittBlockIdempotent_isIdempotent ψ).eq]
  rcases (brauerIrrepWittBlockIdempotent_primitive φ).2.2.2
      (E * F) hproductIdem hproductCentral hproductLeE with
    hzero | heqE
  · exact (hproductNe hzero).elim
  rcases (brauerIrrepWittBlockIdempotent_primitive ψ).2.2.2
      (E * F) hproductIdem hproductCentral hproductLeF with
    hzero | heqF
  · exact (hproductNe hzero).elim
  exact heqE.symm.trans heqF

private theorem stableLatticeGroupAlgebraAction_eq_one_iff_ambient
    {R K V : Type u} {G : Type v} [CommRing R] [Field K]
    [Algebra R K] [Group G] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V)) (L : StableLattice R K G V ρ)
    (a : MonoidAlgebra R G) :
    stableLatticeGroupAlgebraAction ρ L a = 1 ↔
      representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
          (MonoidAlgebra.mapRingHom G (algebraMap R K) a) = 1 := by
  constructor
  · intro hstable
    apply LinearMap.ext
    intro v
    change representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
        (MonoidAlgebra.mapRingHom G (algebraMap R K) a) v = v
    have hv : v ∈ Submodule.span K (L.carrier : Set V) := by
      rw [L.span_eq_top]
      exact Submodule.mem_top
    refine Submodule.span_induction (p := fun x _ ↦
      representationGroupAlgebraActionOf (linearEquivRepresentation ρ)
          (MonoidAlgebra.mapRingHom G (algebraMap R K) a) x = x)
      ?_ ?_ ?_ ?_ hv
    · intro x hx
      let latticeElement : L.carrier := ⟨x, hx⟩
      have hlattice := LinearMap.congr_fun hstable latticeElement
      have hcoe := stableLatticeGroupAlgebraAction_coe ρ L a latticeElement
      simpa [latticeElement] using hcoe.symm.trans
        (congrArg Subtype.val hlattice)
    · simp
    · intro x y _ _ hx hy
      simp only [map_add, hx, hy]
    · intro scalar x _ hx
      simp only [map_smul, hx]
  · intro hambient
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [stableLatticeGroupAlgebraAction_coe]
    exact LinearMap.congr_fun hambient (x : V)

private theorem representationAction_eq_one_iff_of_toMatrix_map
    {R S V W ι : Type u} {G : Type v}
    [CommRing R] [CommRing S] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    [Fintype ι]
    (f : R →+* S) (hf : Function.Injective f)
    (ρ : Representation R G V) (σ : Representation S G W)
    (basisV : Module.Basis ι R V) (basisW : Module.Basis ι S W)
    (hmatrix : ∀ g,
      (LinearMap.toMatrix basisV basisV (ρ g)).map f =
        LinearMap.toMatrix basisW basisW (σ g))
    (a : MonoidAlgebra R G) :
    representationGroupAlgebraActionOf ρ a = 1 ↔
      representationGroupAlgebraActionOf σ
        (MonoidAlgebra.mapRingHom G f a) = 1 := by
  have htransport := representationGroupAlgebraActionOf_toMatrix_map
    f ρ σ basisV basisW hmatrix a
  constructor
  · intro hone
    apply (LinearMap.toMatrix basisW basisW).injective
    rw [← htransport, hone]
    simp
  · intro hone
    apply (LinearMap.toMatrix basisV basisV).injective
    apply Matrix.map_injective hf
    calc
      ((LinearMap.toMatrix basisV basisV)
          (representationGroupAlgebraActionOf ρ a)).map f =
        (LinearMap.toMatrix basisW basisW)
          (representationGroupAlgebraActionOf σ
            (MonoidAlgebra.mapRingHom G f a)) := htransport
      _ = (LinearMap.toMatrix basisW basisW) 1 := by rw [hone]
      _ = ((LinearMap.toMatrix basisV basisV) 1).map f := by simp

private noncomputable def ordinaryAlgebraicClosureWittBlockIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    MonoidAlgebra OrdinaryTwoAdicField G :=
  MonoidAlgebra.mapRingHom G
    (algebraMap BrauerWittRing OrdinaryTwoAdicField)
    (brauerIrrepWittBlockIdempotent φ)

private theorem ordinaryRepresentationFieldWittBlockIdempotent_map
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    MonoidAlgebra.mapRingHom G
        (algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField)
        (MonoidAlgebra.mapRingHom G
          (algebraMap (OrdinaryCoefficientRing χ)
            (OrdinaryRepresentationField χ))
          (ordinaryCoefficientRingWittBlockIdempotent χ φ)) =
      ordinaryAlgebraicClosureWittBlockIdempotent φ := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  simp only [ordinaryAlgebraicClosureWittBlockIdempotent,
    ordinaryCoefficientRingWittBlockIdempotent,
    MonoidAlgebra.coeff_mapRingHom]
  change algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField
      (algebraMap (OrdinaryCoefficientRing χ)
        (OrdinaryRepresentationField χ)
        (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ)
          ((brauerIrrepWittBlockIdempotent φ).coeff g))) =
    algebraMap BrauerWittRing OrdinaryTwoAdicField
      ((brauerIrrepWittBlockIdempotent φ).coeff g)
  rw [← brauerRamifiedRing_algebraMap_witt
    (OrdinaryRepresentationField χ)]
  calc
    algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField
        (algebraMap BrauerWittRing (OrdinaryRepresentationField χ)
          ((brauerIrrepWittBlockIdempotent φ).coeff g)) =
      algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField
        (algebraMap BrauerWittFractionField (OrdinaryRepresentationField χ)
          (algebraMap BrauerWittRing BrauerWittFractionField
            ((brauerIrrepWittBlockIdempotent φ).coeff g))) := by
              congr 1
    _ = algebraMap BrauerWittFractionField OrdinaryTwoAdicField
        (algebraMap BrauerWittRing BrauerWittFractionField
          ((brauerIrrepWittBlockIdempotent φ).coeff g)) := by
            exact (IsScalarTower.algebraMap_apply BrauerWittFractionField
              (OrdinaryRepresentationField χ) OrdinaryTwoAdicField _).symm
    _ = algebraMap BrauerWittRing OrdinaryTwoAdicField
        ((brauerIrrepWittBlockIdempotent φ).coeff g) := by
          exact (IsScalarTower.algebraMap_apply BrauerWittRing
            BrauerWittFractionField OrdinaryTwoAdicField _).symm

private theorem ordinaryTwoAdicWittBlock_action_eq_one_iff_stable
    {G : Type*} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    ordinaryTwoAdicGroupAlgebraAction χ
        (ordinaryAlgebraicClosureWittBlockIdempotent φ) = 1 ↔
      stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        (ordinaryCoefficientRingWittBlockIdempotent χ φ) = 1 := by
  let E := OrdinaryRepresentationField χ
  let A := OrdinaryTwoAdicField
  let aR := ordinaryCoefficientRingWittBlockIdempotent χ φ
  let aE : MonoidAlgebra E G := MonoidAlgebra.mapRingHom G
    (algebraMap (OrdinaryCoefficientRing χ) E) aR
  let aA : MonoidAlgebra A G := MonoidAlgebra.mapRingHom G
    (algebraMap E A) aE
  have haA : aA = ordinaryAlgebraicClosureWittBlockIdempotent φ :=
    ordinaryRepresentationFieldWittBlockIdempotent_map χ φ
  have hstableE := stableLatticeGroupAlgebraAction_eq_one_iff_ambient
    (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ) aR
  have hEA := representationAction_eq_one_iff_of_toMatrix_map
    (algebraMap E A) (algebraMap E A).injective
    (linearEquivRepresentation (ordinaryDescendedRepresentation χ))
    (linearEquivRepresentation (ordinaryWittRepresentation χ))
    (Pi.basisFun E (OrdinaryWittIndex χ))
    (Pi.basisFun A (OrdinaryWittIndex χ))
    (fun g ↦ by
      change (LinearMap.toMatrix
          (Pi.basisFun E (OrdinaryWittIndex χ))
          (Pi.basisFun E (OrdinaryWittIndex χ))
          (ordinaryDescendedRepresentation χ g).toLinearMap).map
            (algebraMap E A) =
        LinearMap.toMatrix (Pi.basisFun A (OrdinaryWittIndex χ))
          (Pi.basisFun A (OrdinaryWittIndex χ))
          (ordinaryWittRepresentation χ g).toLinearMap
      exact descendedRepresentation_toMatrix_map
        (ordinaryWittRepresentation χ)
        (Pi.basisFun A (OrdinaryWittIndex χ)) g)
    aE
  have hAC := representationAction_eq_one_iff_of_toMatrix_map
    brauerWittAlgebraicClosureEquivComplex.toRingHom
    brauerWittAlgebraicClosureEquivComplex.injective
    (linearEquivRepresentation (ordinaryWittRepresentation χ))
    (FDRep.ρ χ.rep)
    (Pi.basisFun A (OrdinaryWittIndex χ))
    (ordinaryComplexBasis χ)
    (fun g ↦ by
      change (LinearMap.toMatrix
          (Pi.basisFun A (OrdinaryWittIndex χ))
          (Pi.basisFun A (OrdinaryWittIndex χ))
          (ordinaryWittRepresentation χ g).toLinearMap).map
            brauerWittAlgebraicClosureEquivComplex.toRingHom =
        LinearMap.toMatrix (ordinaryComplexBasis χ)
          (ordinaryComplexBasis χ) (FDRep.ρ χ.rep g)
      exact ordinaryWittRepresentation_matrix_compatible χ g)
    aA
  change representationGroupAlgebraAction χ.rep
      (ordinaryTwoAdicGroupAlgebraComplexification G
        (ordinaryAlgebraicClosureWittBlockIdempotent φ)) = 1 ↔ _
  rw [← haA]
  exact hAC.symm.trans (hEA.symm.trans hstableE.symm)

private theorem ordinaryStableLattice_wittBlock_action_eq_one_iff_block
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (φ : BrauerIrrep G) :
    stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        (ordinaryCoefficientRingWittBlockIdempotent χ φ) = 1 ↔
      Quotient.mk' (Sum.inl χ : BlockVertex G) =
        Quotient.mk' (Sum.inr φ : BlockVertex G) := by
  constructor
  · intro hstable
    have hreduced :=
      stableLatticeReductionFDRep_groupAlgebraAction_eq_one
        (k := BrauerField)
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        (ordinaryCoefficientRingWittBlockIdempotent χ φ) hstable
    have hreducedBlock :
        modularRepresentationAction (ordinaryReducedRepresentation χ)
          (brauerIrrepBlockIdempotent φ) = 1 := by
      change representationGroupAlgebraAction (ordinaryReducedRepresentation χ)
          (brauerIrrepBlockIdempotent φ) = 1
      rw [← ordinaryCoefficientRing_blockIdempotent_reduction χ φ]
      exact hreduced
    let ξ := ordinaryIrrepBrauerNeighbor χ
    have hξMultiplicity :
        brauerCompositionMultiplicity (ordinaryReducedRepresentation χ) ξ ≠ 0 := by
      intro hzero
      apply ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero χ
      rw [decompositionNumberAtOne_eq_compositionMultiplicity, hzero]
      norm_num
    have hξAction :
        modularGroupAlgebraAction ξ (brauerIrrepBlockIdempotent φ) = 1 :=
      modularGroupAlgebraAction_eq_one_of_compositionMultiplicity_ne_zero
        (ordinaryReducedRepresentation χ) (brauerIrrepBlockIdempotent φ)
        hreducedBlock ξ hξMultiplicity
    have hidempotents : brauerIrrepBlockIdempotent φ =
        brauerIrrepBlockIdempotent ξ :=
      (brauerIrrepBlockIdempotent_eq_iff_action φ ξ).mpr hξAction
    have hφξ : BlockRelated
        (Sum.inr φ : BlockVertex G) (Sum.inr ξ : BlockVertex G) :=
      blockRelated_of_brauerIrrepBlockIdempotent_eq φ ξ hidempotents
    calc
      Quotient.mk' (Sum.inl χ : BlockVertex G) =
          Quotient.mk' (Sum.inr ξ : BlockVertex G) :=
        Quotient.sound (Relation.EqvGen.rel _ _
          (ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero χ))
      _ = Quotient.mk' (Sum.inr φ : BlockVertex G) :=
        (Quotient.sound hφξ).symm
  · intro hblock
    let ξ := ordinaryIrrepBrauerNeighbor χ
    have hχξ : BlockRelated
        (Sum.inl χ : BlockVertex G) (Sum.inr ξ : BlockVertex G) :=
      Relation.EqvGen.rel _ _
        (ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero χ)
    have hχφ : BlockRelated
        (Sum.inl χ : BlockVertex G) (Sum.inr φ : BlockVertex G) :=
      Quotient.exact hblock
    have hξφ : BlockRelated
        (Sum.inr ξ : BlockVertex G) (Sum.inr φ : BlockVertex G) :=
      Relation.EqvGen.trans (Sum.inr ξ) (Sum.inl χ) (Sum.inr φ)
        hχξ.symm hχφ
    have hwitt : brauerIrrepWittBlockIdempotent ξ =
        brauerIrrepWittBlockIdempotent φ :=
      brauerIrrepWittBlockIdempotent_eq_of_blockRelated ξ φ hξφ
    change stableLatticeGroupAlgebraAction
        (ordinaryDescendedRepresentation χ) (ordinaryStableLattice χ)
        (MonoidAlgebra.mapRingHom G
          (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ))
          (brauerIrrepWittBlockIdempotent φ)) = 1
    rw [← hwitt]
    exact
      ordinaryStableLattice_wittBlockIdempotent_action_eq_one_of_decompositionNumber_ne_zero
        χ ξ (ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero χ)

theorem integralBlockIdempotentTwoAdic_action_eq_one_iff
    {G : Type} [Group G] [Finite G]
    (B : BrauerBlock G) (χ : OrdinaryIrrep G) :
    ordinaryTwoAdicGroupAlgebraAction χ
        (integralBlockIdempotentTwoAdic B) = 1 ↔
      Quotient.mk' (Sum.inl χ : BlockVertex G) = B := by
  change ordinaryTwoAdicGroupAlgebraAction χ
      (ordinaryAlgebraicClosureWittBlockIdempotent
        (blockBrauerIrrep B)) = 1 ↔ _
  rw [ordinaryTwoAdicWittBlock_action_eq_one_iff_stable,
    ordinaryStableLattice_wittBlock_action_eq_one_iff_block,
    blockBrauerIrrep_mem]

private theorem ordinaryIrrep_eq_of_rep_iso_for_block
    {G : Type} [Group G] {χ ψ : OrdinaryIrrep G}
    (hiso : Nonempty (χ.rep ≅ ψ.rep)) : χ = ψ := by
  rw [← IrrepIndex.mk_rep χ, ← IrrepIndex.mk_rep ψ]
  apply Quotient.sound
  exact hiso

private theorem ordinaryPrimitiveIdempotent_action_eq_if
    {G : Type} [Group G] [Finite G]
    (χ ψ : OrdinaryIrrep G) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (ordinaryPrimitiveIdempotent χ) =
      if ψ = χ then 1 else 0 := by
  rw [ordinaryPrimitiveIdempotent_action]
  by_cases heq : ψ = χ
  · subst ψ
    rw [if_pos ⟨Iso.refl χ.rep⟩, if_pos rfl]
  · have hnoIso : ¬ Nonempty (ψ.rep ≅ χ.rep) := by
      intro hiso
      exact heq (ordinaryIrrep_eq_of_rep_iso_for_block hiso)
    rw [if_neg hnoIso, if_neg heq]

private theorem ordinaryPrimitiveIdempotent_blockSum_central
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    ∀ z,
      (∑ χ ∈ ordinaryIrrepsInBlock B,
          ordinaryPrimitiveIdempotent χ) * z =
        z * (∑ χ ∈ ordinaryIrrepsInBlock B,
          ordinaryPrimitiveIdempotent χ) := by
  intro z
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  exact ordinaryPrimitiveIdempotent_central χ z

private theorem ordinaryPrimitiveIdempotent_blockSum_action
    {G : Type} [Group G] [Finite G]
    (B : BrauerBlock G) (ψ : OrdinaryIrrep G) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (∑ χ ∈ ordinaryIrrepsInBlock B,
          ordinaryPrimitiveIdempotent χ) =
      if ψ ∈ ordinaryIrrepsInBlock B then 1 else 0 := by
  rw [map_sum]
  simp_rw [ordinaryPrimitiveIdempotent_action_eq_if]
  simpa only using Finset.sum_ite_eq (ordinaryIrrepsInBlock B) ψ
    (fun _ : OrdinaryIrrep G ↦
      (1 : Module.End ℂ ψ.rep))

private theorem integralBlockIdempotentTwoAdic_action
    {G : Type} [Group G] [Finite G]
    (B : BrauerBlock G) (χ : OrdinaryIrrep G) :
    ordinaryTwoAdicGroupAlgebraAction χ
        (integralBlockIdempotentTwoAdic B) =
      if χ ∈ ordinaryIrrepsInBlock B then 1 else 0 := by
  by_cases hmem : χ ∈ ordinaryIrrepsInBlock B
  · rw [if_pos hmem]
    apply (integralBlockIdempotentTwoAdic_action_eq_one_iff B χ).mpr
    exact mem_ordinaryIrrepsInBlock.mp hmem
  · rw [if_neg hmem]
    rcases ordinaryTwoAdicCentralIdempotent_action_eq_zero_or_one χ
      (integralBlockIdempotentTwoAdic B)
      (integralBlockIdempotentTwoAdic_isIdempotent B)
      (integralBlockIdempotentTwoAdic_central B) with hzero | hone
    · exact hzero
    · exact (hmem (mem_ordinaryIrrepsInBlock.mpr
        ((integralBlockIdempotentTwoAdic_action_eq_one_iff B χ).mp hone))).elim

theorem integralBlockIdempotent_algebraMap
    {G : Type} [Group G] [Finite G] (B : BrauerBlock G) :
    integralBlockIdempotentTwoAdic B =
      ∑ χ ∈ ordinaryIrrepsInBlock B,
        ordinaryPrimitiveIdempotent χ := by
  apply ordinaryTwoAdicCentral_ext
    (integralBlockIdempotentTwoAdic_central B)
    (ordinaryPrimitiveIdempotent_blockSum_central B)
  intro χ
  rw [integralBlockIdempotentTwoAdic_action,
    ordinaryPrimitiveIdempotent_blockSum_action]

end

end Submission
