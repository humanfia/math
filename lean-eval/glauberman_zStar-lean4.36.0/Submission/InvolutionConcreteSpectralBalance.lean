import Submission.InvolutionProjectedBalance

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

set_option synthInstance.maxHeartbeats 200000

noncomputable local instance concreteBalanceResidueAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) BrauerField :=
  brauerRamifiedRing_brauerField_algebra (OrdinaryRepresentationField χ)

noncomputable local instance concreteBalanceResidueModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) BrauerField :=
  @Algebra.toModule _ _ _ _ (concreteBalanceResidueAlgebra χ)

noncomputable local instance concreteBalanceFractionAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)

noncomputable local instance concreteBalanceFractionModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  @Algebra.toModule _ _ _ _ (concreteBalanceFractionAlgebra χ)

noncomputable local instance concreteBalanceFractionFlat
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module.Flat (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) :=
  IsLocalization.flat (OrdinaryRepresentationField χ)
    (nonZeroDivisors (OrdinaryCoefficientRing χ))

noncomputable local instance concreteBalanceStableComplementAddCommGroup
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    AddCommGroup (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  @Submodule.addCommGroup (OrdinaryCoefficientRing χ)
    (ordinaryCentralizerStableLattice χ t).carrier inferInstance inferInstance
    inferInstance (ordinaryCentralizerStableBlockComplement χ t hQ)

theorem representation_pow_orderOf_commRing
    {R V H : Type} [CommRing R] [Group H]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R H V) (g : H) :
    (ρ g) ^ orderOf g = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

theorem representation_commutes_of_commute_commRing
    {R V H : Type} [CommRing R] [Group H]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R H V) (g h : H) (hcomm : g * h = h * g) :
    ρ g * ρ h = ρ h * ρ g := by
  rw [← map_mul, ← map_mul, hcomm]

theorem twice_finrank_product_eq_of_restricted
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (T P : Module.End k V) (hcomm : T * P = P * T)
    (hhalf : 2 * Module.finrank k
        (LinearMap.range (endomorphismOnRangeOfCommute T P hcomm)) =
      Module.finrank k (LinearMap.range P)) :
    2 * Module.finrank k (LinearMap.range (T * P)) =
      Module.finrank k (LinearMap.range P) := by
  exact (congrArg (2 * ·)
    (restrictedEndomorphismRange_finrank_eq_productRange T P hcomm).symm).trans
      hhalf

theorem twice_finrank_range_eq_of_map_eq
    {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (S U P : Module.End k V) (hSU : S = U)
    (hhalf : 2 * Module.finrank k (LinearMap.range U) =
      Module.finrank k (LinearMap.range P)) :
    2 * Module.finrank k (LinearMap.range S) =
      Module.finrank k (LinearMap.range P) := by
  exact (congrArg (fun X ↦ 2 * Module.finrank k (LinearMap.range X)) hSU).trans
    hhalf

noncomputable def ordinaryCentralizerStableBlockComplementIntegralEigenProjection
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    Module.End (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  integralCyclicEigenProjection
    (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g)
    (ordinaryCentralizerIntegralEigenvalue χ μ) (orderOf g)
    (odd_natCast_isUnit_ordinaryCoefficientRing χ hg)
    (IsUnit.of_pow_eq_one
      (ordinaryCentralizerIntegralEigenvalue_pow χ μ (orderOf g) hμ)
      (hg.pos.ne'))

set_option maxHeartbeats 1000000 in
theorem ordinaryCentralizerStableBlockComplementIntegralEigenProjection_baseChange_residue'
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    (ordinaryCentralizerStableBlockComplementIntegralEigenProjection
      χ t hQ g hg μ hμ).baseChange BrauerField =
        ordinaryCentralizerBlockComplementResidueEigenProjection χ t hQ g μ := by
  exact ordinaryCentralizerStableBlockComplementIntegralEigenProjection_baseChange_residue
    χ t hQ g hg μ hμ

set_option maxHeartbeats 1000000 in
theorem ordinaryCentralizerStableBlockComplementIntegralEigenProjection_baseChange_fraction'
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    (ordinaryCentralizerStableBlockComplementIntegralEigenProjection
      χ t hQ g hg μ hμ).baseChange (OrdinaryRepresentationField χ) =
        ordinaryCentralizerBlockComplementFractionEigenProjection χ t hQ g
          (ordinaryCentralizerFractionEigenvalue χ μ) := by
  exact ordinaryCentralizerStableBlockComplementIntegralEigenProjection_baseChange_fraction
    χ t hQ g hg μ hμ

set_option maxHeartbeats 1000000 in
theorem ordinaryCentralizerStableBlockComplementIntegralEigenProjection_isIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    IsIdempotentElem
      (ordinaryCentralizerStableBlockComplementIntegralEigenProjection
        χ t hQ g hg μ hμ) := by
  exact integralCyclicEigenProjection_isIdempotent
    (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g)
    (ordinaryCentralizerIntegralEigenvalue χ μ) (orderOf g)
    (odd_natCast_isUnit_ordinaryCoefficientRing χ hg)
    (IsUnit.of_pow_eq_one
      (ordinaryCentralizerIntegralEigenvalue_pow χ μ (orderOf g) hμ)
      (hg.pos.ne'))
    (representation_pow_orderOf_commRing
      (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ) g)
    (ordinaryCentralizerIntegralEigenvalue_pow χ μ (orderOf g) hμ)

set_option maxHeartbeats 1000000 in
theorem ordinaryCentralizerStableBlockComplementInvolution_commutes_integralEigenProjection
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    ordinaryCentralizerStableBlockComplementInvolution χ t hQ *
        ordinaryCentralizerStableBlockComplementIntegralEigenProjection
          χ t hQ g hg μ hμ =
      ordinaryCentralizerStableBlockComplementIntegralEigenProjection
          χ t hQ g hg μ hμ *
        ordinaryCentralizerStableBlockComplementInvolution χ t hQ := by
  let R := ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ
  have htg : ordinaryInvolutionCentralizerElement t * g =
      g * ordinaryInvolutionCentralizerElement t := by
    apply Subtype.ext
    exact ((Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp g.property).symm
  have hcomm : R (ordinaryInvolutionCentralizerElement t) * R g =
      R g * R (ordinaryInvolutionCentralizerElement t) := by
    exact representation_commutes_of_commute_commRing R _ _ htg
  exact integralCyclicEigenProjection_commutes
    (ordinaryCentralizerStableBlockComplementInvolution χ t hQ)
    (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g)
    (ordinaryCentralizerIntegralEigenvalue χ μ) (orderOf g)
    (odd_natCast_isUnit_ordinaryCoefficientRing χ hg)
    (IsUnit.of_pow_eq_one
      (ordinaryCentralizerIntegralEigenvalue_pow χ μ (orderOf g) hμ)
      (hg.pos.ne')) hcomm

noncomputable def ordinaryCentralizerStableBlockComplementIntegralEigenPlus
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    Module.End (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  (LinearMap.id + ordinaryCentralizerStableBlockComplementInvolution χ t hQ) *
    ordinaryCentralizerStableBlockComplementIntegralEigenProjection
      χ t hQ g hg μ hμ

noncomputable def ordinaryCentralizerStableBlockComplementIntegralEigenMinus
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    Module.End (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  (LinearMap.id - ordinaryCentralizerStableBlockComplementInvolution χ t hQ) *
    ordinaryCentralizerStableBlockComplementIntegralEigenProjection
      χ t hQ g hg μ hμ

set_option maxHeartbeats 5000000 in
theorem ordinaryCentralizerStableBlockComplement_projected_ranges_balanced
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
    Module.finrank (OrdinaryRepresentationField χ)
        (LinearMap.range
          (((LinearMap.id +
              ordinaryCentralizerStableBlockComplementInvolution χ t hQ) * P).baseChange
            (OrdinaryRepresentationField χ))) =
      Module.finrank (OrdinaryRepresentationField χ)
        (LinearMap.range
          (((LinearMap.id -
              ordinaryCentralizerStableBlockComplementInvolution χ t hQ) * P).baseChange
            (OrdinaryRepresentationField χ))) := by
  let A := ordinaryCentralizerStableBlockComplementInvolution χ t hQ
  let E := ordinaryCentralizerStableBlockComplementReductionEquiv χ t hQ
  let T := ordinaryReducedInvolutionBlockComplementRelativeTrace χ t hQ
  let C := ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ
  let Pk := P.baseChange BrauerField
  let S : Module.End BrauerField
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
    LinearMap.id + ordinaryCentralizerBlockComplementResidueInvolution χ t hQ
  have hPk' : Pk =
      ordinaryCentralizerBlockComplementResidueEigenProjection χ t hQ g μ := hPk
  have hPkIdempotent : IsIdempotentElem Pk := by
    rw [hPk']
    exact ordinaryCentralizerBlockComplementResidueEigenProjection_isIdempotent
      χ t hQ g hg μ hμ
  have hcommC : C * Pk = Pk * C := by
    rw [hPk']
    exact ordinaryCentralizerStableBlockComplementResidueRelativeTrace_commutes_eigenProjection
      χ t hQ g μ
  have hrestricted :=
    ordinaryCentralizerStableBlockComplementResidueRelativeTrace_twice_finrank_on_idempotentRange
      χ t ht2 hQ Pk hPkIdempotent hcommC
  have hCS : C = S := by
    apply LinearMap.ext
    intro x
    apply E.injective
    calc
      E (C x) = T (E x) := by
        dsimp only [C]
        change E (E.symm (T (E x))) = T (E x)
        rw [E.apply_symm_apply]
      _ = E x + ordinaryReducedInvolutionBlockComplementRepresentation χ t hQ
          (ordinaryInvolutionCentralizerElement t) (E x) := by
        have hT := LinearMap.congr_fun
          (ordinaryReducedInvolutionBlockComplementRelativeTrace_eq χ t hQ) (E x)
        dsimp only [T]
        simpa only [involutionRelativeTrace_apply, linearEquivRepresentation,
          MonoidHom.comp_apply,
          LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply,
          LinearEquiv.coe_toLinearMap] using hT
      _ = E x + E (ordinaryCentralizerBlockComplementResidueInvolution χ t hQ x) :=
        congrArg (fun y ↦ E x + y)
          (ordinaryCentralizerBlockComplementResidueInvolution_intertwines
            χ t hQ x).symm
      _ = E (x + ordinaryCentralizerBlockComplementResidueInvolution χ t hQ x) :=
        (map_add E _ _).symm
      _ = E (S x) := rfl
  have hSbase : (LinearMap.id + A).baseChange BrauerField = S := by
    calc
      (LinearMap.id + A).baseChange BrauerField =
          LinearMap.id.baseChange BrauerField + A.baseChange BrauerField :=
        LinearMap.baseChange_add _ _
      _ = LinearMap.id +
          ordinaryCentralizerBlockComplementResidueInvolution χ t hQ :=
        congrArg₂ (· + ·)
          (LinearMap.baseChange_id (R := OrdinaryCoefficientRing χ)
            (A := BrauerField)
            (M := ordinaryCentralizerStableBlockComplement χ t hQ))
          (ordinaryCentralizerStableBlockComplementInvolution_baseChange_residue
            χ t hQ)
      _ = S := rfl
  have hplus : ((LinearMap.id + A) * P).baseChange BrauerField = C * Pk := by
    calc
      ((LinearMap.id + A) * P).baseChange BrauerField =
          (LinearMap.id + A).baseChange BrauerField * P.baseChange BrauerField :=
        LinearMap.baseChange_mul _ _
      _ = S * Pk := congrArg₂ (· * ·) hSbase rfl
      _ = C * Pk := congrArg (fun X ↦ X * Pk) hCS.symm
  have hproductHalf :=
    twice_finrank_product_eq_of_restricted C Pk hcommC hrestricted
  have hhalf := twice_finrank_range_eq_of_map_eq
    (((LinearMap.id + A) * P).baseChange BrauerField) (C * Pk) Pk
    hplus hproductHalf
  exact fraction_projected_involution_ranges_balanced A P
    (ordinaryCentralizerStableBlockComplementInvolution_sq χ t ht2 hQ)
    hP hcommAP (by norm_num) hhalf

end

end Submission
