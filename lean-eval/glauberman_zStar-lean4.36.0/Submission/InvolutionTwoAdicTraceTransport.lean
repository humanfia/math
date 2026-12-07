import Submission.InvolutionDescendedTraceTransport

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

local instance involutionTwoAdicTraceTransportDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

theorem representationGroupAlgebraActionOf_trace_map
    {R S V W ι G : Type}
    [Field R] [Field S] [Group G]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    [Fintype ι]
    (f : R →+* S) (ρ : Representation R G V)
    (σ : Representation S G W) (basisV : Module.Basis ι R V)
    (basisW : Module.Basis ι S W)
    (hmatrix : ∀ g,
      (LinearMap.toMatrix basisV basisV (ρ g)).map f =
        LinearMap.toMatrix basisW basisW (σ g))
    (a : MonoidAlgebra R G) :
    f (LinearMap.trace R V (representationGroupAlgebraActionOf ρ a)) =
      LinearMap.trace S W
        (representationGroupAlgebraActionOf σ
          (MonoidAlgebra.mapRingHom G f a)) := by
  rw [LinearMap.trace_eq_matrix_trace R basisV,
    LinearMap.trace_eq_matrix_trace S basisW]
  have haction := representationGroupAlgebraActionOf_toMatrix_map
    f ρ σ basisV basisW hmatrix a
  rw [← haction]
  simp [Matrix.trace, map_sum]

theorem ordinaryInvolutionCoefficientBlockFilter_map_twoAdic
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    MonoidAlgebra.mapRingHom (Subgroup.centralizer ({t} : Set G))
        (algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField)
        (MonoidAlgebra.mapRingHom (Subgroup.centralizer ({t} : Set G))
          (algebraMap (OrdinaryCoefficientRing χ)
            (OrdinaryRepresentationField χ))
          (ordinaryInvolutionCoefficientBlockFilter χ t hQ)) =
      MonoidAlgebra.domCongr OrdinaryTwoAdicField OrdinaryTwoAdicField
        (MulEquiv.subgroupCongr
          (centralizer_zpowers_eq_centralizer_singleton t))
        (localBrauerTwoAdicBlockFilter (Subgroup.zpowers t) hQ
          (Quotient.mk' (Sum.inl χ : BlockVertex G))) := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro c
  simp only [ordinaryInvolutionCoefficientBlockFilter,
    involutionBrauerWittBlockFilter,
    localBrauerTwoAdicBlockFilter, MonoidAlgebra.coeff_mapRingHom,
    MonoidAlgebra.coeff_domCongr]
  let x := (localBrauerWittBlockFilter (Subgroup.zpowers t) hQ
    (Quotient.mk' (Sum.inl χ : BlockVertex G))).coeff
      ((MulEquiv.subgroupCongr
        (centralizer_zpowers_eq_centralizer_singleton t)).symm c)
  change algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField
      (algebraMap (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ)
        (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ) x)) =
    algebraMap BrauerWittRing OrdinaryTwoAdicField x
  calc
    algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField
        (algebraMap (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ)
          (algebraMap BrauerWittRing (OrdinaryCoefficientRing χ) x)) =
      algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField
        (algebraMap BrauerWittRing (OrdinaryRepresentationField χ) x) :=
      congrArg
        (algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField)
        (brauerRamifiedRing_algebraMap_witt
          (OrdinaryRepresentationField χ) x).symm
    _ =
      algebraMap (OrdinaryRepresentationField χ) OrdinaryTwoAdicField
        (algebraMap BrauerWittFractionField (OrdinaryRepresentationField χ)
          (algebraMap BrauerWittRing BrauerWittFractionField x)) := by
      congr 1
    _ = algebraMap BrauerWittFractionField OrdinaryTwoAdicField
        (algebraMap BrauerWittRing BrauerWittFractionField x) := by
      exact (IsScalarTower.algebraMap_apply BrauerWittFractionField
        (OrdinaryRepresentationField χ) OrdinaryTwoAdicField _).symm
    _ = algebraMap BrauerWittRing OrdinaryTwoAdicField x := by
      exact (IsScalarTower.algebraMap_apply BrauerWittRing
        BrauerWittFractionField OrdinaryTwoAdicField _).symm

set_option maxHeartbeats 2000000 in
theorem ordinaryCentralizerWitt_complement_product_trace_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g)) :
    LinearMap.trace OrdinaryTwoAdicField
        (OrdinaryWittIndex χ → OrdinaryTwoAdicField)
        (representationGroupAlgebraActionOf
          (linearEquivRepresentation
            ((ordinaryWittRepresentation χ).comp
              (Subgroup.centralizer ({t} : Set G)).subtype))
          (MonoidAlgebra.single
              (ordinaryInvolutionCentralizerElement t * g) 1 *
            (1 - MonoidAlgebra.domCongr
              OrdinaryTwoAdicField OrdinaryTwoAdicField
              (MulEquiv.subgroupCongr
                (centralizer_zpowers_eq_centralizer_singleton t))
              (localBrauerTwoAdicBlockFilter (Subgroup.zpowers t) hQ
                (Quotient.mk' (Sum.inl χ : BlockVertex G)))))) = 0 := by
  let H := Subgroup.centralizer ({t} : Set G)
  let E := OrdinaryRepresentationField χ
  let A := OrdinaryTwoAdicField
  let c := ordinaryInvolutionCentralizerElement t
  let ρE := linearEquivRepresentation
    ((ordinaryDescendedRepresentation χ).comp H.subtype)
  let ρA := linearEquivRepresentation
    ((ordinaryWittRepresentation χ).comp H.subtype)
  let aR : MonoidAlgebra (OrdinaryCoefficientRing χ) H :=
    MonoidAlgebra.single (c * g) 1 *
      (1 - ordinaryInvolutionCoefficientBlockFilter χ t hQ)
  let aE : MonoidAlgebra E H :=
    MonoidAlgebra.mapRingHom H
      (algebraMap (OrdinaryCoefficientRing χ) E) aR
  let aA : MonoidAlgebra A H :=
    MonoidAlgebra.single (c * g) 1 *
      (1 - MonoidAlgebra.domCongr A A
        (MulEquiv.subgroupCongr
          (centralizer_zpowers_eq_centralizer_singleton t))
        (localBrauerTwoAdicBlockFilter (Subgroup.zpowers t) hQ
          (Quotient.mk' (Sum.inl χ : BlockVertex G))))
  have hE : LinearMap.trace E (OrdinaryDescendedSpace χ)
      (representationGroupAlgebraActionOf ρE aE) = 0 := by
    exact ordinaryCentralizerDescended_complement_product_trace_eq_zero
      χ t ht2 hQ g hg
  have hmatrix : ∀ x : H,
      (LinearMap.toMatrix
        (Pi.basisFun E (OrdinaryWittIndex χ))
        (Pi.basisFun E (OrdinaryWittIndex χ)) (ρE x)).map
          (algebraMap E A) =
        LinearMap.toMatrix
          (Pi.basisFun A (OrdinaryWittIndex χ))
          (Pi.basisFun A (OrdinaryWittIndex χ)) (ρA x) := by
    intro x
    exact descendedRepresentation_toMatrix_map
      (ordinaryWittRepresentation χ)
      (Pi.basisFun A (OrdinaryWittIndex χ)) (x : G)
  have htraceMap := representationGroupAlgebraActionOf_trace_map
    (algebraMap E A) ρE ρA
    (Pi.basisFun E (OrdinaryWittIndex χ))
    (Pi.basisFun A (OrdinaryWittIndex χ)) hmatrix aE
  have hmappedTrace : LinearMap.trace A
      (OrdinaryWittIndex χ → A)
      (representationGroupAlgebraActionOf ρA
        (MonoidAlgebra.mapRingHom H (algebraMap E A) aE)) = 0 := by
    rw [hE, map_zero] at htraceMap
    exact htraceMap.symm
  have hfilter := ordinaryInvolutionCoefficientBlockFilter_map_twoAdic
    χ t hQ
  have ha : MonoidAlgebra.mapRingHom H (algebraMap E A) aE = aA := by
    simp only [aE, aR, aA, map_mul, MonoidAlgebra.mapRingHom_single,
      map_one, map_sub]
    rw [hfilter]
  rw [ha] at hmappedTrace
  exact hmappedTrace

end

end Submission
