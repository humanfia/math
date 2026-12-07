import Submission.InvolutionCentralizerSpectral

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

noncomputable local instance integralSpectralResidueAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) BrauerField :=
  brauerRamifiedRing_brauerField_algebra (OrdinaryRepresentationField χ)

noncomputable local instance integralSpectralResidueModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) BrauerField :=
  @Algebra.toModule _ _ _ _ (integralSpectralResidueAlgebra χ)

noncomputable local instance integralSpectralFractionAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)

noncomputable local instance integralSpectralFractionModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  @Algebra.toModule _ _ _ _ (integralSpectralFractionAlgebra χ)

noncomputable local instance integralSpectralStableComplementAddCommGroup
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    AddCommGroup (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  @Submodule.addCommGroup (OrdinaryCoefficientRing χ)
    (ordinaryCentralizerStableLattice χ t).carrier inferInstance inferInstance
    inferInstance (ordinaryCentralizerStableBlockComplement χ t hQ)

theorem odd_natCast_isUnit_ordinaryCoefficientRing
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    {n : ℕ} (hn : Odd n) :
    IsUnit (n : OrdinaryCoefficientRing χ) := by
  by_contra hunit
  have hmem : (n : OrdinaryCoefficientRing χ) ∈
      IsLocalRing.maximalIdeal (OrdinaryCoefficientRing χ) :=
    (IsLocalRing.mem_maximalIdeal _).2 ((mem_nonunits_iff).2 hunit)
  have hresidue : IsLocalRing.residue (OrdinaryCoefficientRing χ)
      (n : OrdinaryCoefficientRing χ) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 hmem
  have hmap : algebraMap (OrdinaryCoefficientRing χ) BrauerField
      (n : OrdinaryCoefficientRing χ) = 0 := by
    rw [brauerRamifiedRing_brauerField_algebraMap, hresidue, map_zero]
  have hcast : (n : BrauerField) = 0 := by
    simpa only [map_natCast] using hmap
  exact odd_natCast_ne_zero_brauerField hn hcast

theorem algebraMap_coe_isUnit_unit_inv
    {R k : Type} [CommRing R] [Field k] [Algebra R k]
    {x : R} (hx : IsUnit x) :
    algebraMap R k (↑hx.unit⁻¹ : R) = (algebraMap R k x)⁻¹ := by
  exact (map_units_inv (algebraMap R k) hx.unit).trans
    (congrArg Inv.inv (congrArg (algebraMap R k) hx.unit_spec))

noncomputable def integralCyclicEigenProjection
    {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (B : Module.End R V) (μ : R) (n : ℕ)
    (hn : IsUnit (n : R)) (hμ : IsUnit μ) : Module.End R V :=
  (↑hn.unit⁻¹ : R) •
    ∑ i ∈ Finset.range n, ((↑hμ.unit⁻¹ : R) • B) ^ i

theorem LinearMap.baseChange_finset_sum
    {R k V : Type} [CommRing R] [Field k] [Algebra R k]
    [AddCommGroup V] [Module R V]
    (s : Finset ℕ) (f : ℕ → Module.End R V) :
    (∑ i ∈ s, f i).baseChange k = ∑ i ∈ s, (f i).baseChange k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, LinearMap.baseChange_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        LinearMap.baseChange_add, ih]

theorem integralCyclicEigenProjection_baseChange
    {R k V : Type} [CommRing R] [Field k] [Algebra R k]
    [AddCommGroup V] [Module R V]
    (B : Module.End R V) (μ : R) (n : ℕ)
    (hn : IsUnit (n : R)) (hμ : IsUnit μ) :
    (integralCyclicEigenProjection B μ n hn hμ).baseChange k =
      cyclicEigenProjection (B.baseChange k) (algebraMap R k μ) n := by
  simp only [integralCyclicEigenProjection, cyclicEigenProjection,
    cyclicAverageProjection, LinearMap.baseChange_smul,
    LinearMap.baseChange_finset_sum, LinearMap.baseChange_pow]
  rw [← algebraMap_smul k (↑hn.unit⁻¹ : R)]
  rw [algebraMap_coe_isUnit_unit_inv hn]
  rw [map_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  rw [← algebraMap_smul k (↑hμ.unit⁻¹ : R)]
  rw [algebraMap_coe_isUnit_unit_inv hμ]

noncomputable def ordinaryCentralizerStableBlockComplementEndRepresentation
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Representation (OrdinaryCoefficientRing χ)
      (Subgroup.centralizer ({t} : Set G))
      (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  linearEquivRepresentation
    (ordinaryCentralizerStableBlockComplementRepresentation χ t hQ)

noncomputable def ordinaryCentralizerIntegralEigenvalue
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (μ : BrauerField) : OrdinaryCoefficientRing χ :=
  brauerRamifiedTeichmullerLift (OrdinaryRepresentationField χ) μ

@[simp]
theorem ordinaryCentralizerIntegralEigenvalue_reduction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (μ : BrauerField) :
    algebraMap (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerIntegralEigenvalue χ μ) = μ := by
  exact brauerRamifiedTeichmullerLift_reduction
    (OrdinaryRepresentationField χ) μ

theorem ordinaryCentralizerIntegralEigenvalue_pow
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (μ : BrauerField) (n : ℕ)
    (hμ : μ ^ n = 1) :
    (ordinaryCentralizerIntegralEigenvalue χ μ) ^ n = 1 := by
  rw [ordinaryCentralizerIntegralEigenvalue,
    brauerRamifiedTeichmullerLift]
  rw [← map_pow, ← map_pow, hμ, map_one, map_one]

noncomputable def ordinaryCentralizerFractionEigenvalue
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (μ : BrauerField) : OrdinaryRepresentationField χ :=
  algebraMap (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ)
    (ordinaryCentralizerIntegralEigenvalue χ μ)

theorem ordinaryCentralizerFractionEigenvalue_pow
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (μ : BrauerField) (n : ℕ)
    (hμ : μ ^ n = 1) :
    (ordinaryCentralizerFractionEigenvalue χ μ) ^ n = 1 := by
  rw [ordinaryCentralizerFractionEigenvalue, ← map_pow,
    ordinaryCentralizerIntegralEigenvalue_pow χ μ n hμ, map_one]

theorem ordinaryCentralizerStableBlockComplementAction_baseChange_residue
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g).baseChange
        BrauerField =
      ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g := by
  rfl

theorem ordinaryCentralizerStableBlockComplementAction_baseChange_fraction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g).baseChange
        (OrdinaryRepresentationField χ) =
      ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g := by
  rfl

set_option maxHeartbeats 1000000 in
theorem ordinaryCentralizerStableBlockComplementIntegralEigenProjection_baseChange_residue
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    (integralCyclicEigenProjection
        (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g)
        (ordinaryCentralizerIntegralEigenvalue χ μ) (orderOf g)
        (odd_natCast_isUnit_ordinaryCoefficientRing χ hg)
        (IsUnit.of_pow_eq_one
          (ordinaryCentralizerIntegralEigenvalue_pow χ μ (orderOf g) hμ)
          (hg.pos.ne'))).baseChange BrauerField =
      cyclicEigenProjection
        (ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g)
        μ (orderOf g) := by
  calc
    _ = cyclicEigenProjection
        ((ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g).baseChange
          BrauerField)
        (algebraMap (OrdinaryCoefficientRing χ) BrauerField
          (ordinaryCentralizerIntegralEigenvalue χ μ)) (orderOf g) :=
      integralCyclicEigenProjection_baseChange
        (R := OrdinaryCoefficientRing χ) (k := BrauerField)
        (V := ordinaryCentralizerStableBlockComplement χ t hQ)
        (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g)
        (ordinaryCentralizerIntegralEigenvalue χ μ) (orderOf g)
        (odd_natCast_isUnit_ordinaryCoefficientRing χ hg)
        (IsUnit.of_pow_eq_one
          (ordinaryCentralizerIntegralEigenvalue_pow χ μ (orderOf g) hμ)
          (hg.pos.ne'))
    _ = _ := by
      exact congrArg₂ (fun B z ↦ cyclicEigenProjection B z (orderOf g))
        (ordinaryCentralizerStableBlockComplementAction_baseChange_residue
          χ t hQ g)
        (ordinaryCentralizerIntegralEigenvalue_reduction χ μ)

set_option maxHeartbeats 1000000 in
theorem ordinaryCentralizerStableBlockComplementIntegralEigenProjection_baseChange_fraction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) (hg : Odd (orderOf g))
    (μ : BrauerField) (hμ : μ ^ orderOf g = 1) :
    (integralCyclicEigenProjection
        (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g)
        (ordinaryCentralizerIntegralEigenvalue χ μ) (orderOf g)
        (odd_natCast_isUnit_ordinaryCoefficientRing χ hg)
        (IsUnit.of_pow_eq_one
          (ordinaryCentralizerIntegralEigenvalue_pow χ μ (orderOf g) hμ)
          (hg.pos.ne'))).baseChange (OrdinaryRepresentationField χ) =
      cyclicEigenProjection
        (ordinaryCentralizerBlockComplementFractionEndRepresentation χ t hQ g)
        (ordinaryCentralizerFractionEigenvalue χ μ) (orderOf g) := by
  calc
    _ = cyclicEigenProjection
        ((ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g).baseChange
          (OrdinaryRepresentationField χ))
        (ordinaryCentralizerFractionEigenvalue χ μ) (orderOf g) :=
      integralCyclicEigenProjection_baseChange
        (R := OrdinaryCoefficientRing χ)
        (k := OrdinaryRepresentationField χ)
        (V := ordinaryCentralizerStableBlockComplement χ t hQ)
        (ordinaryCentralizerStableBlockComplementEndRepresentation χ t hQ g)
        (ordinaryCentralizerIntegralEigenvalue χ μ) (orderOf g)
        (odd_natCast_isUnit_ordinaryCoefficientRing χ hg)
        (IsUnit.of_pow_eq_one
          (ordinaryCentralizerIntegralEigenvalue_pow χ μ (orderOf g) hμ)
          (hg.pos.ne'))
    _ = _ := by
      exact congrArg
        (fun B ↦ cyclicEigenProjection B
          (ordinaryCentralizerFractionEigenvalue χ μ) (orderOf g))
        (ordinaryCentralizerStableBlockComplementAction_baseChange_fraction
          χ t hQ g)

end

end Submission
