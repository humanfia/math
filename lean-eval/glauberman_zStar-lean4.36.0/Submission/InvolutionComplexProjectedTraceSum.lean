import Submission.InvolutionTwoAdicTraceTransport

namespace Submission

open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance involutionComplexTraceSumDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α
local instance involutionComplexTraceSumDecidableProp
    (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def transportedOrdinaryPrimitiveIdempotentComplex
    {G : Type} [Group G] [Finite G]
    (t : G)
    (ψ : OrdinaryIrrep
      (Subgroup.centralizer (Subgroup.zpowers t : Set G))) :
    MonoidAlgebra ℂ (Subgroup.centralizer ({t} : Set G)) :=
  MonoidAlgebra.mapRingHom (Subgroup.centralizer ({t} : Set G))
    brauerWittAlgebraicClosureEquivComplex.toRingHom
    (MonoidAlgebra.domCongr OrdinaryTwoAdicField OrdinaryTwoAdicField
      (MulEquiv.subgroupCongr
        (centralizer_zpowers_eq_centralizer_singleton t))
      (ordinaryPrimitiveIdempotent ψ))

set_option maxHeartbeats 2000000 in
theorem ordinaryCentralizerComplex_complement_product_trace_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g)) :
    LinearMap.trace ℂ χ.rep
        (representationGroupAlgebraActionOf
          ((FDRep.ρ χ.rep).comp
            (Subgroup.centralizer ({t} : Set G)).subtype)
          (MonoidAlgebra.single
              (ordinaryInvolutionCentralizerElement t * g) 1 *
            ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
                (Subgroup.centralizer (Subgroup.zpowers t : Set G)) ↦
              ψ ∉ localOrdinaryIrrepsInBrauerFilter
                (Subgroup.zpowers t) hQ
                (Quotient.mk' (Sum.inl χ : BlockVertex G)),
              transportedOrdinaryPrimitiveIdempotentComplex t ψ)) = 0 := by
  let H := Subgroup.centralizer ({t} : Set G)
  let Hpow := Subgroup.centralizer (Subgroup.zpowers t : Set G)
  let A := OrdinaryTwoAdicField
  let C := ℂ
  let c := ordinaryInvolutionCentralizerElement t
  let support := localOrdinaryIrrepsInBrauerFilter
    (Subgroup.zpowers t) hQ
    (Quotient.mk' (Sum.inl χ : BlockVertex G))
  let offFilter : Finset (OrdinaryIrrep Hpow) :=
    Finset.univ.filter fun ψ ↦ ψ ∉ support
  let transportA := MonoidAlgebra.domCongr A A
    (MulEquiv.subgroupCongr
      (centralizer_zpowers_eq_centralizer_singleton t))
  let ρA := linearEquivRepresentation
    ((ordinaryWittRepresentation χ).comp H.subtype)
  let ρC := (FDRep.ρ χ.rep).comp H.subtype
  let aA : MonoidAlgebra A H :=
    MonoidAlgebra.single (c * g) 1 *
      (1 - transportA
        (localBrauerTwoAdicBlockFilter (Subgroup.zpowers t) hQ
          (Quotient.mk' (Sum.inl χ : BlockVertex G))))
  let projectorC : OrdinaryIrrep Hpow → MonoidAlgebra C H := fun ψ ↦
    transportedOrdinaryPrimitiveIdempotentComplex t ψ
  let aC : MonoidAlgebra C H :=
    MonoidAlgebra.single (c * g) 1 *
      ∑ ψ ∈ offFilter, projectorC ψ
  have hA : LinearMap.trace A (OrdinaryWittIndex χ → A)
      (representationGroupAlgebraActionOf ρA aA) = 0 := by
    exact ordinaryCentralizerWitt_complement_product_trace_eq_zero
      χ t ht2 hQ g hg
  have hmatrix : ∀ x : H,
      (LinearMap.toMatrix
        (Pi.basisFun A (OrdinaryWittIndex χ))
        (Pi.basisFun A (OrdinaryWittIndex χ)) (ρA x)).map
          brauerWittAlgebraicClosureEquivComplex.toRingHom =
        LinearMap.toMatrix (ordinaryComplexBasis χ) (ordinaryComplexBasis χ)
          (ρC x) := by
    intro x
    exact ordinaryWittRepresentation_matrix_compatible χ (x : G)
  have htraceMap := representationGroupAlgebraActionOf_trace_map
    brauerWittAlgebraicClosureEquivComplex.toRingHom ρA ρC
    (Pi.basisFun A (OrdinaryWittIndex χ)) (ordinaryComplexBasis χ)
    hmatrix aA
  have hmappedTrace : LinearMap.trace C χ.rep
      (representationGroupAlgebraActionOf ρC
        (MonoidAlgebra.mapRingHom H
          brauerWittAlgebraicClosureEquivComplex.toRingHom aA)) = 0 := by
    rw [hA, map_zero] at htraceMap
    exact htraceMap.symm
  have hcomplement :=
    involutionOrdinaryTwoAdicBlockComplement_eq_sum_offFilter t hQ
      (Quotient.mk' (Sum.inl χ : BlockVertex G))
  have ha : MonoidAlgebra.mapRingHom H
      brauerWittAlgebraicClosureEquivComplex.toRingHom aA = aC := by
    simp only [aA, aC, projectorC,
      transportedOrdinaryPrimitiveIdempotentComplex,
      offFilter, support, transportA,
      map_mul, MonoidAlgebra.mapRingHom_single, map_one]
    rw [hcomplement, map_sum]
  rw [ha] at hmappedTrace
  exact hmappedTrace

set_option maxHeartbeats 2000000 in
theorem ordinaryCentralizerComplex_offFilter_projected_trace_sum_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g)) :
    ∑ ψ ∈ Finset.univ.filter fun ψ : OrdinaryIrrep
        (Subgroup.centralizer (Subgroup.zpowers t : Set G)) ↦
      ψ ∉ localOrdinaryIrrepsInBrauerFilter
        (Subgroup.zpowers t) hQ
        (Quotient.mk' (Sum.inl χ : BlockVertex G)),
      LinearMap.trace ℂ χ.rep
        ((FDRep.ρ χ.rep)
            ((ordinaryInvolutionCentralizerElement t * g :
              Subgroup.centralizer ({t} : Set G)) : G) *
          representationGroupAlgebraActionOf
            ((FDRep.ρ χ.rep).comp
              (Subgroup.centralizer ({t} : Set G)).subtype)
            (transportedOrdinaryPrimitiveIdempotentComplex t ψ)) = 0 := by
  let H := Subgroup.centralizer ({t} : Set G)
  let Hpow := Subgroup.centralizer (Subgroup.zpowers t : Set G)
  let c := ordinaryInvolutionCentralizerElement t
  let support := localOrdinaryIrrepsInBrauerFilter
    (Subgroup.zpowers t) hQ
    (Quotient.mk' (Sum.inl χ : BlockVertex G))
  let offFilter : Finset (OrdinaryIrrep Hpow) :=
    Finset.univ.filter fun ψ ↦ ψ ∉ support
  let ρC := (FDRep.ρ χ.rep).comp H.subtype
  let projectorC : OrdinaryIrrep Hpow → MonoidAlgebra ℂ H := fun ψ ↦
    transportedOrdinaryPrimitiveIdempotentComplex t ψ
  let aC : MonoidAlgebra ℂ H :=
    MonoidAlgebra.single (c * g) 1 *
      ∑ ψ ∈ offFilter, projectorC ψ
  have htrace : LinearMap.trace ℂ χ.rep
      (representationGroupAlgebraActionOf ρC aC) = 0 := by
    exact ordinaryCentralizerComplex_complement_product_trace_eq_zero
      χ t ht2 hQ g hg
  have hsingle : representationGroupAlgebraActionOf ρC
      (MonoidAlgebra.single (c * g) 1) =
        (FDRep.ρ χ.rep) ((c * g : H) : G) := by
    simp only [representationGroupAlgebraActionOf,
      Representation.asAlgebraHom_single, one_smul, ρC,
      MonoidHom.comp_apply]
    rfl
  have haction : representationGroupAlgebraActionOf ρC aC =
      ∑ ψ ∈ offFilter,
        (FDRep.ρ χ.rep) ((c * g : H) : G) *
          representationGroupAlgebraActionOf ρC (projectorC ψ) := by
    dsimp only [aC]
    rw [map_mul, map_sum, hsingle, Finset.mul_sum]
  calc
    ∑ ψ ∈ offFilter,
        LinearMap.trace ℂ χ.rep
          ((FDRep.ρ χ.rep) ((c * g : H) : G) *
            representationGroupAlgebraActionOf ρC (projectorC ψ)) =
      LinearMap.trace ℂ χ.rep
        (∑ ψ ∈ offFilter,
          (FDRep.ρ χ.rep) ((c * g : H) : G) *
            representationGroupAlgebraActionOf ρC (projectorC ψ)) := by
        rw [map_sum]
    _ = LinearMap.trace ℂ χ.rep
        (representationGroupAlgebraActionOf ρC aC) := congrArg
          (LinearMap.trace ℂ χ.rep) haction.symm
    _ = 0 := htrace

end

end Submission
