import Submission.InvolutionCyclicProjector

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

noncomputable local instance centralizerSpectralResidueAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) BrauerField :=
  brauerRamifiedRing_brauerField_algebra (OrdinaryRepresentationField χ)

noncomputable local instance centralizerSpectralResidueModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) BrauerField :=
  @Algebra.toModule _ _ _ _ (centralizerSpectralResidueAlgebra χ)

noncomputable local instance centralizerSpectralFractionAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)

noncomputable local instance centralizerSpectralFractionModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  @Algebra.toModule _ _ _ _ (centralizerSpectralFractionAlgebra χ)

noncomputable local instance centralizerSpectralStableComplementAddCommGroup
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    AddCommGroup (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  @Submodule.addCommGroup (OrdinaryCoefficientRing χ)
    (ordinaryCentralizerStableLattice χ t).carrier inferInstance inferInstance
    inferInstance (ordinaryCentralizerStableBlockComplement χ t hQ)

theorem representation_pow_orderOf
    {k V H : Type} [Field k] [Group H]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) (g : H) :
    (ρ g) ^ orderOf g = 1 := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]

theorem involutionRelativeTrace_commutes_of_commute
    {k V H : Type} [Field k] [Group H]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) (t g : H) (hcomm : t * g = g * t) :
    involutionRelativeTrace ρ t * ρ g = ρ g * involutionRelativeTrace ρ t := by
  change (1 + ρ t) * ρ g = ρ g * (1 + ρ t)
  rw [add_mul, mul_add, one_mul, mul_one, ← map_mul, ← map_mul, hcomm]

theorem representation_commutes_of_commute
    {k V H : Type} [Field k] [Group H]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k H V) (g h : H) (hcomm : g * h = h * g) :
    ρ g * ρ h = ρ h * ρ g := by
  rw [← map_mul, ← map_mul, hcomm]

noncomputable def ordinaryCentralizerBlockComplementFractionEndRepresentation
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Representation (OrdinaryRepresentationField χ)
      (Subgroup.centralizer ({t} : Set G))
      (TensorProduct (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ)
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
  linearEquivRepresentation
    (ordinaryCentralizerBlockComplementFractionRepresentation χ t hQ)

theorem linearEquiv_symm_conj_commutes_of_intertwines
    {k M N : Type} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (E : M ≃ₗ[k] N) (T R : Module.End k N) (B : Module.End k M)
    (hTR : T * R = R * T)
    (hBR : E.toLinearMap.comp B = R.comp E.toLinearMap) :
    E.symm.conj T * B = B * E.symm.conj T := by
  apply LinearMap.ext
  intro x
  apply E.injective
  change E (E.symm (T (E (B x)))) = E (B (E.symm (T (E x))))
  rw [E.apply_symm_apply]
  have hx := LinearMap.congr_fun hBR x
  have hy := LinearMap.congr_fun hBR (E.symm (T (E x)))
  simp only [LinearMap.comp_apply] at hx hy
  have hy' : E (B (E.symm (T (E x)))) = R (T (E x)) := by
    calc
      E (B (E.symm (T (E x)))) = R (E (E.symm (T (E x)))) := hy
      _ = R (T (E x)) := congrArg R (E.apply_symm_apply _)
  exact (congrArg T hx).trans
    ((LinearMap.congr_fun hTR (E x)).trans hy'.symm)

theorem ordinaryCentralizerStableBlockComplementResidueRelativeTrace_commutes_action
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ *
        ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g =
      ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g *
        ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ := by
  let E := ordinaryCentralizerStableBlockComplementReductionEquiv χ t hQ
  let T := ordinaryReducedInvolutionBlockComplementRelativeTrace χ t hQ
  let R : Module.End BrauerField
      (ordinaryReducedInvolutionBlockComplement χ t) :=
    (ordinaryReducedInvolutionBlockComplementRepresentation χ t hQ g).toLinearMap
  let B := ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g
  have hTR : T * R = R * T := by
    dsimp only [T, R]
    rw [ordinaryReducedInvolutionBlockComplementRelativeTrace_eq]
    apply involutionRelativeTrace_commutes_of_commute
    apply Subtype.ext
    exact ((Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp g.property).symm
  have hBR : E.toLinearMap.comp B = R.comp E.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact ordinaryCentralizerStableBlockComplementReductionEquiv_intertwines
      χ t hQ g x
  exact linearEquiv_symm_conj_commutes_of_intertwines E T R B hTR hBR

noncomputable def ordinaryCentralizerBlockComplementResidueEigenProjection
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (μ : BrauerField) :
    Module.End BrauerField
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
  cyclicEigenProjection
    (ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g)
    μ (orderOf g)

theorem ordinaryCentralizerBlockComplementResidueEigenProjection_range
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    LinearMap.range
        (ordinaryCentralizerBlockComplementResidueEigenProjection χ t hQ g μ) =
      Module.End.eigenspace
        (ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g) μ := by
  exact cyclicEigenProjection_range_eq_eigenspace_brauerField _ μ (orderOf g)
    hg (representation_pow_orderOf _ g) hμ

theorem ordinaryCentralizerBlockComplementResidueEigenProjection_isIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    IsIdempotentElem
      (ordinaryCentralizerBlockComplementResidueEigenProjection χ t hQ g μ) := by
  exact cyclicEigenProjection_isIdempotent_brauerField _ μ (orderOf g)
    hg (representation_pow_orderOf _ g) hμ

theorem ordinaryCentralizerStableBlockComplementResidueRelativeTrace_commutes_eigenProjection
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (μ : BrauerField) :
    ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ *
        ordinaryCentralizerBlockComplementResidueEigenProjection χ t hQ g μ =
      ordinaryCentralizerBlockComplementResidueEigenProjection χ t hQ g μ *
        ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ := by
  exact cyclicEigenProjection_commutes _ _ μ (orderOf g)
    (ordinaryCentralizerStableBlockComplementResidueRelativeTrace_commutes_action
      χ t hQ g)

noncomputable def ordinaryCentralizerBlockComplementFractionEigenProjection
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (μ : OrdinaryRepresentationField χ) :
    Module.End (OrdinaryRepresentationField χ)
      (TensorProduct (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ)
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
  cyclicEigenProjection
    (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g)
    μ (orderOf g)

theorem ordinaryCentralizerBlockComplementFractionEigenProjection_range
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (μ : OrdinaryRepresentationField χ) (hμ : μ ^ orderOf g = 1) :
    LinearMap.range
        (ordinaryCentralizerBlockComplementFractionEigenProjection χ t hQ g μ) =
      Module.End.eigenspace
        (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g) μ := by
  have hn : ((orderOf g : ℕ) : OrdinaryRepresentationField χ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
  have hμ0 : μ ≠ 0 := by
    intro hzero
    subst μ
    rw [zero_pow (orderOf_pos g).ne'] at hμ
    exact zero_ne_one hμ
  exact cyclicEigenProjection_range_eq_eigenspace _ μ (orderOf g) hn
    (representation_pow_orderOf _ g) hμ hμ0

theorem ordinaryCentralizerBlockComplementFractionEigenProjection_isIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (μ : OrdinaryRepresentationField χ) (hμ : μ ^ orderOf g = 1) :
    IsIdempotentElem
      (ordinaryCentralizerBlockComplementFractionEigenProjection χ t hQ g μ) := by
  exact cyclicEigenProjection_isIdempotent _ μ (orderOf g)
    (Nat.cast_ne_zero.mpr (orderOf_pos g).ne')
    (representation_pow_orderOf _ g) hμ

theorem ordinaryCentralizerBlockComplementFractionEndRepresentation_commutes_action
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ
          (ordinaryInvolutionCentralizerElement t) *
        ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g =
      ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g *
        ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ
          (ordinaryInvolutionCentralizerElement t) := by
  apply representation_commutes_of_commute
  apply Subtype.ext
  exact ((Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)).mp g.property).symm

theorem ordinaryCentralizerBlockComplementFractionEndRepresentation_commutes_eigenProjection
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (μ : OrdinaryRepresentationField χ) :
    ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ
          (ordinaryInvolutionCentralizerElement t) *
        ordinaryCentralizerBlockComplementFractionEigenProjection χ t hQ g μ =
      ordinaryCentralizerBlockComplementFractionEigenProjection χ t hQ g μ *
        ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ
          (ordinaryInvolutionCentralizerElement t) := by
  exact cyclicEigenProjection_commutes _ _ μ (orderOf g)
    (ordinaryCentralizerBlockComplementFractionEndRepresentation_commutes_action
      χ t hQ g)

end

end Submission
