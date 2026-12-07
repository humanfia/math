import Submission.InvolutionProjectorTraceRecombination

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

set_option synthInstance.maxHeartbeats 200000

noncomputable local instance concreteTraceLiftFractionAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)

noncomputable local instance concreteTraceLiftFractionModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  @Algebra.toModule _ _ _ _ (concreteTraceLiftFractionAlgebra χ)

noncomputable local instance concreteTraceLiftStableComplementAddCommGroup
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    AddCommGroup (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  @Submodule.addCommGroup (OrdinaryCoefficientRing χ)
    (ordinaryCentralizerStableLattice χ t).carrier inferInstance inferInstance
    inferInstance (ordinaryCentralizerStableBlockComplement χ t hQ)

set_option maxHeartbeats 5000000 in
theorem ordinaryCentralizerStableBlockComplement_cyclicEigenProjection_lift
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : OrdinaryRepresentationField χ) (hμ : μ ^ orderOf g = 1) :
    Nonempty (CyclicEigenProjectionLiftData
      ((ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
        (OrdinaryRepresentationField χ))
      (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g)
      (orderOf g) μ) := by
  obtain ⟨ν, hν, hνμ⟩ :=
    exists_brauerRoot_lifting_fractionRoot χ (orderOf g) hg μ hμ
  let P := ordinaryCentralizerStableBlockComplementIntegralEigenProjection
    χ t hQ g hg ν hν
  have hP : IsIdempotentElem P :=
    ordinaryCentralizerStableBlockComplementIntegralEigenProjection_isIdempotent
      χ t hQ g hg ν hν
  have hcommAP :
      ordinaryCentralizerStableBlockComplementInvolution χ t hQ * P =
        P * ordinaryCentralizerStableBlockComplementInvolution χ t hQ :=
    ordinaryCentralizerStableBlockComplementInvolution_commutes_integralEigenProjection
      χ t hQ g hg ν hν
  have hPk : P.baseChange BrauerField =
      ordinaryCentralizerBlockComplementResidueEigenProjection χ t hQ g ν :=
    ordinaryCentralizerStableBlockComplementIntegralEigenProjection_baseChange_residue'
      χ t hQ g hg ν hν
  have hPF : P.baseChange (OrdinaryRepresentationField χ) =
      cyclicEigenProjection
        (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g)
        μ (orderOf g) := by
    calc
      P.baseChange (OrdinaryRepresentationField χ) =
          ordinaryCentralizerBlockComplementFractionEigenProjection χ t hQ g
            (ordinaryCentralizerFractionEigenvalue χ ν) :=
        ordinaryCentralizerStableBlockComplementIntegralEigenProjection_baseChange_fraction'
          χ t hQ g hg ν hν
      _ = cyclicEigenProjection
          (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g)
          μ (orderOf g) := by
        exact congrArg
          (fun z ↦ cyclicEigenProjection
            (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g)
            z (orderOf g)) hνμ
  refine ⟨{
    projector := P
    commutes := LinearMap.baseChange_commutes_of_commutes
      (ordinaryCentralizerStableBlockComplementInvolution χ t hQ) P hcommAP
    baseChange_eq := hPF
    trace_eq_zero := ?_ }⟩
  exact ordinaryCentralizerStableBlockComplement_projected_trace_eq_zero
    χ t ht2 hQ g hg ν hν P hP hcommAP hPk

end

end Submission
