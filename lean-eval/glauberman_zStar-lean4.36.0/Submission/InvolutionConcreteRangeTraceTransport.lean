import Submission.InvolutionRangeTraceTransport

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] concreteTraceLiftFractionAlgebra
  concreteTraceLiftFractionModule concreteTraceLiftStableComplementAddCommGroup

theorem ordinaryCentralizerStableBlockComplementEndRepresentation_eq_restriction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g =
      endomorphismOnRangeOfCommute
        (ordinaryCentralizerStableGroupAlgebraAction χ t
          (MonoidAlgebra.single g 1))
        (ordinaryCentralizerStableBlockComplementAction χ t hQ)
        (ordinaryCentralizerStableBlockComplementAction_commutes χ t hQ g).symm := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem ordinaryCentralizerBlockComplementFractionEndRepresentation_product_trace_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g)) :
    LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ
          (ordinaryInvolutionCentralizerElement t * g)) = 0 := by
  have hmul :
      ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ
          (ordinaryInvolutionCentralizerElement t * g) =
        ordinaryCentralizerBlockComplementFractionInvolution χ t hQ *
          ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g := by
    exact map_mul
      (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ)
      (ordinaryInvolutionCentralizerElement t) g
  calc
    LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ
          (ordinaryInvolutionCentralizerElement t * g)) =
      LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        (ordinaryCentralizerBlockComplementFractionInvolution χ t hQ *
          ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g) :=
      congrArg
        (LinearMap.trace (OrdinaryRepresentationField χ)
          (TensorProduct (OrdinaryCoefficientRing χ)
            (OrdinaryRepresentationField χ)
            (ordinaryCentralizerStableBlockComplement χ t hQ))) hmul
    _ = 0 :=
      ordinaryCentralizerStableBlockComplement_involution_mul_action_trace_eq_zero
        χ t ht2 hQ g hg

set_option maxHeartbeats 2000000 in
theorem ordinaryCentralizerStableBlockComplement_ambient_projected_trace_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g)) :
    LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableLattice χ t).carrier)
        ((ordinaryCentralizerStableGroupAlgebraAction χ t
            (MonoidAlgebra.single
              (ordinaryInvolutionCentralizerElement t * g) 1)).baseChange
            (OrdinaryRepresentationField χ) *
          (ordinaryCentralizerStableBlockComplementAction χ t hQ).baseChange
            (OrdinaryRepresentationField χ)) = 0 := by
  letI : Module.Finite (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableLattice χ t).carrier :=
    Module.Finite.iff_fg.mpr (ordinaryCentralizerStableLattice χ t).fg
  let c := ordinaryInvolutionCentralizerElement t
  let A := ordinaryCentralizerStableGroupAlgebraAction χ t
    (MonoidAlgebra.single (c * g) 1)
  let P := ordinaryCentralizerStableBlockComplementAction χ t hQ
  have hP : IsIdempotentElem P :=
    ordinaryCentralizerStableBlockComplementAction_isIdempotent χ t hQ
  have hcomm : A * P = P * A :=
    (ordinaryCentralizerStableBlockComplementAction_commutes χ t hQ (c * g)).symm
  have hrestricted : endomorphismOnRangeOfCommute A P hcomm =
      ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ (c * g) := by
    exact (ordinaryCentralizerStableBlockComplementEndRepresentation_eq_restriction
      χ t hQ (c * g)).symm
  have hrestrictedBase :
      (endomorphismOnRangeOfCommute A P hcomm).baseChange
          (OrdinaryRepresentationField χ) =
        ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ
          (c * g) := by
    exact
      (congrArg
        (fun B : Module.End (OrdinaryCoefficientRing χ)
            (ordinaryCentralizerStableBlockComplement χ t hQ) ↦
          B.baseChange (OrdinaryRepresentationField χ)) hrestricted).trans
        (ordinaryCentralizerStableBlockComplementAction_baseChange_fraction
          χ t hQ (c * g))
  have hbridge := trace_baseChange_restriction_eq_trace_mul_baseChange
    (R := OrdinaryCoefficientRing χ)
    (K := OrdinaryRepresentationField χ)
    (M := (ordinaryCentralizerStableLattice χ t).carrier)
    (A := A) (P := P) hP hcomm
  calc
    LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableLattice χ t).carrier)
        (A.baseChange (OrdinaryRepresentationField χ) *
          P.baseChange (OrdinaryRepresentationField χ)) =
      LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        ((endomorphismOnRangeOfCommute A P hcomm).baseChange
          (OrdinaryRepresentationField χ)) := hbridge.symm
    _ = LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))
        (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ
          (c * g)) := congrArg
      (LinearMap.trace (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ))) hrestrictedBase
    _ = 0 :=
      ordinaryCentralizerBlockComplementFractionEndRepresentation_product_trace_eq_zero
        χ t ht2 hQ g hg

end

end Submission
