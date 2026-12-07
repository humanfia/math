import Submission.InvolutionConcreteTraceProjectorLift

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] concreteTraceLiftFractionAlgebra
  concreteTraceLiftFractionModule concreteTraceLiftStableComplementAddCommGroup

set_option maxHeartbeats 500000 in
theorem ordinaryCentralizerStableBlockComplement_baseChange_involution_mul_action_trace_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g)) :
    LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        ((ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ) *
          ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g) = 0 := by
  let A0 := ordinaryCentralizerStableBlockComplementInvolution χ t hQ
  let A := A0.baseChange (OrdinaryRepresentationField χ)
  let B := ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g
  have hA : A = ordinaryCentralizerBlockComplementFractionInvolution χ t hQ :=
    ordinaryCentralizerStableBlockComplementInvolution_baseChange_fraction χ t hQ
  have hBA : Commute B A := by
    calc
      B * A = B * ordinaryCentralizerBlockComplementFractionInvolution χ t hQ :=
        congrArg (fun X ↦ B * X) hA
      _ = ordinaryCentralizerBlockComplementFractionInvolution χ t hQ * B :=
        (ordinaryCentralizerBlockComplementFractionEndRepresentation_commutes_action
          χ t hQ g).symm
      _ = A * B := congrArg (fun X ↦ X * B) hA.symm
  have hBn : B ^ orderOf g = 1 := representation_pow_orderOf _ g
  have hn : ((orderOf g : ℕ) : OrdinaryRepresentationField χ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  have hspan : ⨆ μ, Module.End.maxGenEigenspace B μ = ⊤ :=
    ordinaryRepresentationField_iSup_maxGenEigenspace_eq_top χ B
      (orderOf g) hg hBn
  apply trace_mul_eq_zero_of_cyclicEigenProjection_lifts
    A B (orderOf g) hBA hBn hn hspan
  intro μ hμ
  exact ordinaryCentralizerStableBlockComplement_cyclicEigenProjection_lift
    χ t ht2 hQ g hg μ hμ

set_option maxHeartbeats 1000000 in
theorem ordinaryCentralizerStableBlockComplement_involution_mul_action_trace_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g)) :
    LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        (ordinaryCentralizerBlockComplementFractionInvolution χ t hQ *
          ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g) = 0 := by
  let B := ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g
  have hA := ordinaryCentralizerStableBlockComplementInvolution_baseChange_fraction
    χ t hQ
  calc
    LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        (ordinaryCentralizerBlockComplementFractionInvolution χ t hQ * B) =
      LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        ((ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
          (OrdinaryRepresentationField χ) * B) := by
      exact congrArg
        (fun A ↦ LinearMap.trace (OrdinaryRepresentationField χ)
          (TensorProduct (OrdinaryCoefficientRing χ)
            (OrdinaryRepresentationField χ)
            (ordinaryCentralizerStableBlockComplement χ t hQ)) (A * B)) hA.symm
    _ = 0 :=
      ordinaryCentralizerStableBlockComplement_baseChange_involution_mul_action_trace_eq_zero
        χ t ht2 hQ g hg

end

end Submission
