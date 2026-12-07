import Submission.InvolutionProjectedTrace

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

set_option synthInstance.maxHeartbeats 200000

theorem LinearMap.baseChange_commutes_of_commutes
    {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M]
    (A P : Module.End R M) (hcomm : A * P = P * A) :
    A.baseChange S * P.baseChange S = P.baseChange S * A.baseChange S := by
  calc
    A.baseChange S * P.baseChange S = (A * P).baseChange S :=
      (LinearMap.baseChange_mul A P).symm
    _ = (P * A).baseChange S := congrArg (fun f ↦ f.baseChange S) hcomm
    _ = P.baseChange S * A.baseChange S := LinearMap.baseChange_mul P A

theorem projected_ranges_balanced_of_baseChange
    {R K M : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (A P : Module.End R M)
    (hbalance : Module.finrank K
        (LinearMap.range (((LinearMap.id + A) * P).baseChange K)) =
      Module.finrank K
        (LinearMap.range (((LinearMap.id - A) * P).baseChange K))) :
    Module.finrank K
        (LinearMap.range ((LinearMap.id + A.baseChange K) * P.baseChange K)) =
      Module.finrank K
        (LinearMap.range ((LinearMap.id - A.baseChange K) * P.baseChange K)) := by
  have hplus : ((LinearMap.id + A) * P).baseChange K =
      (LinearMap.id + A.baseChange K) * P.baseChange K := by
    calc
      ((LinearMap.id + A) * P).baseChange K =
          (LinearMap.id + A).baseChange K * P.baseChange K :=
        LinearMap.baseChange_mul _ _
      _ = (LinearMap.id.baseChange K + A.baseChange K) * P.baseChange K :=
        congrArg (fun f ↦ f * P.baseChange K) (LinearMap.baseChange_add _ _)
      _ = (LinearMap.id + A.baseChange K) * P.baseChange K :=
        congrArg (fun f ↦ (f + A.baseChange K) * P.baseChange K)
          (LinearMap.baseChange_id (R := R) (A := K) (M := M))
  have hminus : ((LinearMap.id - A) * P).baseChange K =
      (LinearMap.id - A.baseChange K) * P.baseChange K := by
    calc
      ((LinearMap.id - A) * P).baseChange K =
          (LinearMap.id - A).baseChange K * P.baseChange K :=
        LinearMap.baseChange_mul _ _
      _ = (LinearMap.id.baseChange K - A.baseChange K) * P.baseChange K :=
        congrArg (fun f ↦ f * P.baseChange K) (LinearMap.baseChange_sub _ _)
      _ = (LinearMap.id - A.baseChange K) * P.baseChange K :=
        congrArg (fun f ↦ (f - A.baseChange K) * P.baseChange K)
          (LinearMap.baseChange_id (R := R) (A := K) (M := M))
  rw [hplus, hminus] at hbalance
  exact hbalance

set_option maxHeartbeats 800000 in
theorem trace_baseChange_restricted_involution_eq_zero_of_integral_balance
    {R K M : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (A P : Module.End R M) (hA : A * A = 1)
    (hcomm : A * P = P * A) (htwo : (2 : K) ≠ 0)
    (hbalance : Module.finrank K
        (LinearMap.range (((LinearMap.id + A) * P).baseChange K)) =
      Module.finrank K
        (LinearMap.range (((LinearMap.id - A) * P).baseChange K))) :
    LinearMap.trace K (LinearMap.range (P.baseChange K))
      (endomorphismOnRangeOfCommute (A.baseChange K) (P.baseChange K)
        (LinearMap.baseChange_commutes_of_commutes A P hcomm)) = 0 := by
  have hAK : A.baseChange K * A.baseChange K = 1 := by
    calc
      A.baseChange K * A.baseChange K = (A * A).baseChange K :=
        (LinearMap.baseChange_mul A A).symm
      _ = (1 : Module.End R M).baseChange K :=
        congrArg (fun f ↦ f.baseChange K) hA
      _ = 1 := LinearMap.baseChange_one R M
  exact trace_restricted_involution_eq_zero_of_projected_ranges_balanced
    (A.baseChange K) (P.baseChange K) hAK
    (LinearMap.baseChange_commutes_of_commutes A P hcomm) htwo
    (projected_ranges_balanced_of_baseChange A P hbalance)

noncomputable local instance concreteTraceFractionAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)

noncomputable local instance concreteTraceFractionModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  @Algebra.toModule _ _ _ _ (concreteTraceFractionAlgebra χ)

noncomputable local instance concreteTraceStableComplementAddCommGroup
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    AddCommGroup (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  @Submodule.addCommGroup (OrdinaryCoefficientRing χ)
    (ordinaryCentralizerStableLattice χ t).carrier inferInstance inferInstance
    inferInstance (ordinaryCentralizerStableBlockComplement χ t hQ)

set_option maxHeartbeats 5000000 in
theorem ordinaryCentralizerStableBlockComplement_projected_trace_eq_zero
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1)
    (P : Module.End (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableBlockComplement χ t hQ))
    (hP : IsIdempotentElem P)
    (hcommAP : ordinaryCentralizerStableBlockComplementInvolution χ t hQ * P =
      P * ordinaryCentralizerStableBlockComplementInvolution χ t hQ)
    (hPk : P.baseChange BrauerField =
      ordinaryCentralizerBlockComplementResidueEigenProjection χ t hQ g μ) :
    LinearMap.trace (OrdinaryRepresentationField χ)
        (LinearMap.range (P.baseChange (OrdinaryRepresentationField χ)))
        (endomorphismOnRangeOfCommute
          ((ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ))
          (P.baseChange (OrdinaryRepresentationField χ))
          (LinearMap.baseChange_commutes_of_commutes
            (ordinaryCentralizerStableBlockComplementInvolution χ t hQ) P
            hcommAP)) = 0 := by
  exact trace_baseChange_restricted_involution_eq_zero_of_integral_balance
    (ordinaryCentralizerStableBlockComplementInvolution χ t hQ) P
    (ordinaryCentralizerStableBlockComplementInvolution_sq χ t ht2 hQ)
    hcommAP (by norm_num)
    (ordinaryCentralizerStableBlockComplement_projected_ranges_balanced
      χ t ht2 hQ g hg μ hμ P hP hcommAP hPk)

end

end Submission
