import Submission.InvolutionStableComplementRepresentation
import Submission.BrauerProjectiveRank

namespace Submission

noncomputable section

set_option synthInstance.maxHeartbeats 200000

attribute [local instance] Fintype.ofFinite

noncomputable local instance ordinaryIrrepBrauerFieldAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) BrauerField :=
  brauerRamifiedRing_brauerField_algebra (OrdinaryRepresentationField χ)

noncomputable local instance ordinaryIrrepBrauerFieldModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) BrauerField :=
  @Algebra.toModule _ _ _ _ (ordinaryIrrepBrauerFieldAlgebra χ)

noncomputable def idempotentRangeBaseChangeEquiv
    {R k M : Type} [CommSemiring R] [Semiring k] [Algebra R k]
    [AddCommMonoid M] [Module R M]
    (f : Module.End R M) (hf : f.comp f = f) :
    TensorProduct R k (LinearMap.range f) ≃ₗ[k]
      LinearMap.range (f.baseChange k) := by
  let projection : M →ₗ[R] LinearMap.range f :=
    f.codRestrict (LinearMap.range f) (LinearMap.mem_range_self f)
  let inclusion : LinearMap.range f →ₗ[R] M :=
    (LinearMap.range f).subtype
  have hprojection_inclusion : projection.comp inclusion = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    obtain ⟨y, hy⟩ := x.property
    change f x = x
    rw [← hy]
    exact LinearMap.congr_fun hf y
  have hinclusion_projection : inclusion.comp projection = f := by
    rfl
  let projectionBaseChange := projection.baseChange k
  let inclusionBaseChange := inclusion.baseChange k
  have hprojectionBaseChange_inclusionBaseChange :
      projectionBaseChange.comp inclusionBaseChange = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hprojection_inclusion,
      LinearMap.baseChange_id]
  have hinclusionBaseChange_projectionBaseChange :
      inclusionBaseChange.comp projectionBaseChange = f.baseChange k := by
    rw [← LinearMap.baseChange_comp, hinclusion_projection]
  have hinclusionBaseChange_injective :
      Function.Injective inclusionBaseChange := by
    intro x y hxy
    have h := congrArg projectionBaseChange hxy
    simpa only [← LinearMap.comp_apply,
      hprojectionBaseChange_inclusionBaseChange, LinearMap.id_apply] using h
  let forward : TensorProduct R k (LinearMap.range f) →ₗ[k]
      LinearMap.range (f.baseChange k) :=
    { toFun := fun x ↦ ⟨inclusionBaseChange x, by
          refine ⟨inclusionBaseChange x, ?_⟩
          calc
            (f.baseChange k) (inclusionBaseChange x) =
                inclusionBaseChange (projectionBaseChange
                  (inclusionBaseChange x)) := by
              exact LinearMap.congr_fun
                hinclusionBaseChange_projectionBaseChange
                (inclusionBaseChange x) |>.symm
            _ = inclusionBaseChange x := by
              exact congrArg inclusionBaseChange
                (LinearMap.congr_fun
                  hprojectionBaseChange_inclusionBaseChange x)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact inclusionBaseChange.map_add x y
      map_smul' := by
        intro a x
        apply Subtype.ext
        exact inclusionBaseChange.map_smul a x }
  apply LinearEquiv.ofBijective forward
  constructor
  · intro x y hxy
    exact hinclusionBaseChange_injective (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx⟩ := y.property
    refine ⟨projectionBaseChange x, ?_⟩
    apply Subtype.ext
    calc
      inclusionBaseChange (projectionBaseChange x) =
          (f.baseChange k) x :=
        LinearMap.congr_fun hinclusionBaseChange_projectionBaseChange x
      _ = y := hx

@[simp]
theorem idempotentRangeBaseChangeEquiv_apply
    {R k M : Type} [CommSemiring R] [Semiring k] [Algebra R k]
    [AddCommMonoid M] [Module R M]
    (f : Module.End R M) (hf : f.comp f = f)
    (x : TensorProduct R k (LinearMap.range f)) :
    (idempotentRangeBaseChangeEquiv f hf x).1 =
      ((LinearMap.range f).subtype.baseChange k) x := by
  unfold idempotentRangeBaseChangeEquiv
  rfl

noncomputable def linearMapRangeEquivOfEq
    {R M : Type} [Semiring R] [AddCommMonoid M] [Module R M]
    {p q : Module.End R M} (h : p = q) :
    LinearMap.range p ≃ₗ[R] LinearMap.range q := by
  subst q
  exact LinearEquiv.refl R _

noncomputable def linearMapRangeEquivOfIntertwining
    {R M N : Type} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (E : M ≃ₗ[R] N) (p : Module.End R M) (q : Module.End R N)
    (h : E.toLinearMap.comp p = q.comp E.toLinearMap) :
    LinearMap.range p ≃ₗ[R] LinearMap.range q := by
  let forward : LinearMap.range p →ₗ[R] LinearMap.range q :=
    { toFun := fun y ↦ ⟨E y, by
          obtain ⟨x, hx⟩ := y.property
          refine ⟨E x, ?_⟩
          calc
            q (E x) = E (p x) := (LinearMap.congr_fun h x).symm
            _ = E y := congrArg E hx⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact E.map_add x y
      map_smul' := by
        intro a x
        apply Subtype.ext
        exact E.map_smul a x }
  apply LinearEquiv.ofBijective forward
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact E.injective (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx⟩ := y.property
    let z : LinearMap.range p :=
      ⟨p (E.symm x), LinearMap.mem_range_self p (E.symm x)⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    calc
      E (p (E.symm x)) = q (E (E.symm x)) :=
        LinearMap.congr_fun h (E.symm x)
      _ = q x := by rw [E.apply_symm_apply]
      _ = y := hx

@[simp]
theorem linearMapRangeEquivOfIntertwining_apply
    {R M N : Type} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (E : M ≃ₗ[R] N) (p : Module.End R M) (q : Module.End R N)
    (h : E.toLinearMap.comp p = q.comp E.toLinearMap)
    (x : LinearMap.range p) :
    (linearMapRangeEquivOfIntertwining E p q h x).1 = E x.1 := by
  unfold linearMapRangeEquivOfIntertwining
  rfl

noncomputable def ordinaryReducedInvolutionBlockComplement
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) :
    Submodule BrauerField (ordinaryReducedRepresentation χ) :=
  LinearMap.range
    ((LinearMap.id : Module.End BrauerField
      (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t)

theorem ordinaryCentralizerReducedBlockComplementAction_eq_baseChange
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    ordinaryCentralizerReducedBlockComplementAction χ t hQ =
      (ordinaryCentralizerStableBlockComplementAction χ t hQ).baseChange
        BrauerField := by
  let a := 1 - ordinaryInvolutionCoefficientBlockFilter χ t hQ
  have hreduction :=
    ordinaryCentralizerStableBlockComplementAction_reduction χ t hQ
  have hbaseChange := stableLatticeReduction_groupAlgebraAction_eq_baseChange
    (k := BrauerField)
    ((ordinaryDescendedRepresentation χ).comp
      (Subgroup.centralizer ({t} : Set G)).subtype)
    (ordinaryCentralizerStableLattice χ t) a
  exact hreduction.symm.trans hbaseChange

theorem ordinaryCentralizerReducedBlockComplementAction_intertwines
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    (ordinaryCentralizerReductionCarrierEquiv χ t).toLinearMap.comp
        (ordinaryCentralizerReducedBlockComplementAction χ t hQ) =
      ((LinearMap.id : Module.End BrauerField
          (ordinaryReducedRepresentation χ)) -
        ordinaryReducedInvolutionBlockAction χ t).comp
          (ordinaryCentralizerReductionCarrierEquiv χ t).toLinearMap := by
  apply LinearMap.ext
  intro x
  have hconj := LinearMap.congr_fun
    (ordinaryCentralizerReducedBlockComplementAction_conj χ t hQ)
    (ordinaryCentralizerReductionCarrierEquiv χ t x)
  change ordinaryCentralizerReductionCarrierEquiv χ t
      (ordinaryCentralizerReducedBlockComplementAction χ t hQ x) =
    ((LinearMap.id : Module.End BrauerField
        (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t)
      (ordinaryCentralizerReductionCarrierEquiv χ t x)
  simpa only [LinearMap.comp_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply] using hconj

theorem ordinaryCentralizerStableBlockComplementBaseChangeAction_intertwines
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    (ordinaryCentralizerReductionCarrierEquiv χ t).toLinearMap.comp
        ((ordinaryCentralizerStableBlockComplementAction χ t hQ).baseChange
          BrauerField) =
      ((LinearMap.id : Module.End BrauerField
          (ordinaryReducedRepresentation χ)) -
        ordinaryReducedInvolutionBlockAction χ t).comp
          (ordinaryCentralizerReductionCarrierEquiv χ t).toLinearMap := by
  rw [← ordinaryCentralizerReducedBlockComplementAction_eq_baseChange χ t hQ]
  exact ordinaryCentralizerReducedBlockComplementAction_intertwines χ t hQ

noncomputable def ordinaryCentralizerStableBlockComplementReductionEquiv
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ) ≃ₗ[BrauerField]
      ordinaryReducedInvolutionBlockComplement χ t :=
  (idempotentRangeBaseChangeEquiv
      (ordinaryCentralizerStableBlockComplementAction χ t hQ)
      (ordinaryCentralizerStableBlockComplementAction_isIdempotent χ t hQ)).trans
    (linearMapRangeEquivOfIntertwining
      (ordinaryCentralizerReductionCarrierEquiv χ t)
      ((ordinaryCentralizerStableBlockComplementAction χ t hQ).baseChange
        BrauerField)
      ((LinearMap.id : Module.End BrauerField
          (ordinaryReducedRepresentation χ)) -
        ordinaryReducedInvolutionBlockAction χ t)
      (ordinaryCentralizerStableBlockComplementBaseChangeAction_intertwines
        χ t hQ))

noncomputable def ordinaryReducedCentralizerRepresentation
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) :
    Representation BrauerField (Subgroup.centralizer ({t} : Set G))
      (ordinaryReducedRepresentation χ) :=
  (FDRep.ρ (ordinaryReducedRepresentation χ)).comp
    (Subgroup.centralizer ({t} : Set G)).subtype

theorem ordinaryReducedInvolutionBlockComplementAction_commutes
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    ((LinearMap.id : Module.End BrauerField
        (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t) *
        ordinaryReducedCentralizerRepresentation χ t g =
      ordinaryReducedCentralizerRepresentation χ t g *
        ((LinearMap.id : Module.End BrauerField
          (ordinaryReducedRepresentation χ)) -
        ordinaryReducedInvolutionBlockAction χ t) := by
  rw [ordinaryReducedInvolutionBlockAction_eq_brauerFilter χ t hQ]
  let e := involutionBrauerBlockFilter t hQ
    (Quotient.mk' (Sum.inl χ : BlockVertex G))
  let σ := ordinaryReducedCentralizerRepresentation χ t
  change (1 - representationGroupAlgebraActionOf σ e) * σ g =
    σ g * (1 - representationGroupAlgebraActionOf σ e)
  rw [← Representation.asAlgebraHom_single_one (ρ := σ) g]
  change (1 - representationGroupAlgebraActionOf σ e) *
      representationGroupAlgebraActionOf σ (MonoidAlgebra.single g 1) =
    representationGroupAlgebraActionOf σ (MonoidAlgebra.single g 1) *
      (1 - representationGroupAlgebraActionOf σ e)
  rw [sub_mul, mul_sub, one_mul, mul_one, ← map_mul, ← map_mul]
  congr 1
  exact congrArg (representationGroupAlgebraActionOf σ)
    (involutionBrauerBlockFilter_central t hQ
      (Quotient.mk' (Sum.inl χ : BlockVertex G))
      (MonoidAlgebra.single g 1))

theorem ordinaryReducedInvolutionBlockComplement_stable
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (x : ordinaryReducedInvolutionBlockComplement χ t) :
    ordinaryReducedCentralizerRepresentation χ t g x.1 ∈
      ordinaryReducedInvolutionBlockComplement χ t := by
  let P := (LinearMap.id : Module.End BrauerField
    (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t
  obtain ⟨y, hy⟩ := x.property
  refine ⟨ordinaryReducedCentralizerRepresentation χ t g y, ?_⟩
  have hcomm := LinearMap.congr_fun
    (ordinaryReducedInvolutionBlockComplementAction_commutes χ t hQ g) y
  change P (ordinaryReducedCentralizerRepresentation χ t g y) =
    ordinaryReducedCentralizerRepresentation χ t g x.1
  simpa only [Module.End.mul_apply, hy] using hcomm

noncomputable def ordinaryReducedInvolutionBlockComplementLinearEquiv
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    ordinaryReducedInvolutionBlockComplement χ t ≃ₗ[BrauerField]
      ordinaryReducedInvolutionBlockComplement χ t where
  toFun x := ⟨ordinaryReducedCentralizerRepresentation χ t g x.1,
    ordinaryReducedInvolutionBlockComplement_stable χ t hQ g x⟩
  invFun x := ⟨ordinaryReducedCentralizerRepresentation χ t g⁻¹ x.1,
    ordinaryReducedInvolutionBlockComplement_stable χ t hQ g⁻¹ x⟩
  left_inv x := by
    apply Subtype.ext
    change ordinaryReducedCentralizerRepresentation χ t g⁻¹
        (ordinaryReducedCentralizerRepresentation χ t g x.1) = x.1
    rw [← Module.End.mul_apply, ← map_mul]
    simp
  right_inv x := by
    apply Subtype.ext
    change ordinaryReducedCentralizerRepresentation χ t g
        (ordinaryReducedCentralizerRepresentation χ t g⁻¹ x.1) = x.1
    rw [← Module.End.mul_apply, ← map_mul]
    simp
  map_add' x y := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    exact map_smul _ _ _

noncomputable def ordinaryReducedInvolutionBlockComplementRepresentation
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Subgroup.centralizer ({t} : Set G) →*
      (ordinaryReducedInvolutionBlockComplement χ t ≃ₗ[BrauerField]
        ordinaryReducedInvolutionBlockComplement χ t) where
  toFun := ordinaryReducedInvolutionBlockComplementLinearEquiv χ t hQ
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ordinaryReducedCentralizerRepresentation χ t 1 x.1 = x.1
    rw [map_one, Module.End.one_apply]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ordinaryReducedCentralizerRepresentation χ t (g * h) x.1 =
      ordinaryReducedCentralizerRepresentation χ t g
        (ordinaryReducedCentralizerRepresentation χ t h x.1)
    rw [map_mul, Module.End.mul_apply]

theorem ordinaryReducedInvolutionBlockAction_isIdempotent
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    (ordinaryReducedInvolutionBlockAction χ t).comp
        (ordinaryReducedInvolutionBlockAction χ t) =
      ordinaryReducedInvolutionBlockAction χ t := by
  change ordinaryReducedInvolutionBlockAction χ t *
      ordinaryReducedInvolutionBlockAction χ t =
    ordinaryReducedInvolutionBlockAction χ t
  rw [ordinaryReducedInvolutionBlockAction_eq_brauerFilter χ t hQ,
    ← map_mul,
    (involutionBrauerBlockFilter_isIdempotent t hQ
      (Quotient.mk' (Sum.inl χ : BlockVertex G))).eq]

theorem ordinaryReducedInvolutionBlockComplement_le_blockKernel
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    ordinaryReducedInvolutionBlockComplement χ t ≤
      LinearMap.ker (ordinaryReducedInvolutionBlockAction χ t) := by
  intro x hx
  obtain ⟨y, hy⟩ := hx
  rw [LinearMap.mem_ker]
  rw [← hy]
  change ordinaryReducedInvolutionBlockAction χ t
      (((LinearMap.id : Module.End BrauerField
        (ordinaryReducedRepresentation χ)) -
        ordinaryReducedInvolutionBlockAction χ t) y) = 0
  rw [LinearMap.sub_apply, map_sub, LinearMap.id_apply,
    ← LinearMap.comp_apply,
    ordinaryReducedInvolutionBlockAction_isIdempotent χ t hQ,
    sub_self]

theorem ordinaryReducedInvolutionBlockComplement_relativeTrace_commutes
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    ((LinearMap.id : Module.End BrauerField
        (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t).comp
        (involutionRelativeTrace
          (FDRep.ρ (ordinaryReducedRepresentation χ)) t) =
      (involutionRelativeTrace
        (FDRep.ρ (ordinaryReducedRepresentation χ)) t).comp
          ((LinearMap.id : Module.End BrauerField
            (ordinaryReducedRepresentation χ)) -
          ordinaryReducedInvolutionBlockAction χ t) := by
  let tC : Subgroup.centralizer ({t} : Set G) :=
    ⟨t, by simp [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]⟩
  have hcomm :=
    ordinaryReducedInvolutionBlockComplementAction_commutes χ t hQ tC
  change ((LinearMap.id : Module.End BrauerField
        (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t) *
        (1 + FDRep.ρ (ordinaryReducedRepresentation χ) t) =
    (1 + FDRep.ρ (ordinaryReducedRepresentation χ) t) *
      ((LinearMap.id : Module.End BrauerField
        (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t)
  rw [mul_add, add_mul, mul_one, one_mul]
  change ((LinearMap.id : Module.End BrauerField
        (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t) +
        ((LinearMap.id : Module.End BrauerField
          (ordinaryReducedRepresentation χ)) -
        ordinaryReducedInvolutionBlockAction χ t) *
          ordinaryReducedCentralizerRepresentation χ t tC =
    ((LinearMap.id : Module.End BrauerField
        (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t) +
        ordinaryReducedCentralizerRepresentation χ t tC *
          ((LinearMap.id : Module.End BrauerField
            (ordinaryReducedRepresentation χ)) -
          ordinaryReducedInvolutionBlockAction χ t)
  rw [hcomm]

noncomputable def ordinaryReducedInvolutionBlockComplementRelativeTrace
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.End BrauerField (ordinaryReducedInvolutionBlockComplement χ t) where
  toFun x := ⟨involutionRelativeTrace
      (FDRep.ρ (ordinaryReducedRepresentation χ)) t x.1, by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨involutionRelativeTrace
      (FDRep.ρ (ordinaryReducedRepresentation χ)) t y, ?_⟩
    have hcomm := LinearMap.congr_fun
      (ordinaryReducedInvolutionBlockComplement_relativeTrace_commutes
        χ t hQ) y
    simpa only [LinearMap.comp_apply, hy] using hcomm⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    exact map_smul _ _ _

theorem ordinaryReducedInvolutionBlockComplement_relativeTrace_exact
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    LinearMap.ker
        (ordinaryReducedInvolutionBlockComplementRelativeTrace χ t hQ) =
      LinearMap.range
        (ordinaryReducedInvolutionBlockComplementRelativeTrace χ t hQ) := by
  let ρ := FDRep.ρ (ordinaryReducedRepresentation χ)
  let T := involutionRelativeTrace ρ t
  let Y := ordinaryReducedInvolutionBlockAction χ t
  let P : Module.End BrauerField (ordinaryReducedRepresentation χ) :=
    LinearMap.id - Y
  let TC := ordinaryReducedInvolutionBlockComplementRelativeTrace χ t hQ
  apply le_antisymm
  · intro x hx
    have hTx : T x.1 = 0 := by
      have hx0 := LinearMap.mem_ker.mp hx
      exact congrArg Subtype.val hx0
    have hYx : Y x.1 = 0 := by
      exact LinearMap.mem_ker.mp
        (ordinaryReducedInvolutionBlockComplement_le_blockKernel χ t hQ
          x.property)
    have hxAmbient : x.1 ∈ LinearMap.ker T ⊓ LinearMap.ker Y :=
      ⟨LinearMap.mem_ker.mpr hTx, LinearMap.mem_ker.mpr hYx⟩
    rw [ordinaryReduced_involutionRelativeTrace_exact_on_blockComplement
      χ t ht2 hQ] at hxAmbient
    obtain ⟨w, hw⟩ := hxAmbient
    let z : ordinaryReducedInvolutionBlockComplement χ t :=
      ⟨P w, LinearMap.mem_range_self P w⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    exact hw
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    exact LinearMap.mem_ker.mp
      (involutionRelativeTrace_range_le_ker ρ t ht2
        ⟨x.1, rfl⟩)

noncomputable def ordinaryCentralizerBlockComplementResidueEndRepresentation
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Representation BrauerField (Subgroup.centralizer ({t} : Set G))
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
  linearEquivRepresentation
    (ordinaryCentralizerBlockComplementResidueRepresentation χ t hQ)

@[simp]
theorem ordinaryCentralizerBlockComplementResidueEndRepresentation_tmul
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (b : BrauerField)
    (x : ordinaryCentralizerStableBlockComplement χ t hQ) :
    ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g
        (b ⊗ₜ[OrdinaryCoefficientRing χ] x) =
      b ⊗ₜ[OrdinaryCoefficientRing χ]
        ordinaryCentralizerStableBlockComplementLinearEquiv χ t hQ g x := by
  rfl

theorem ordinaryCentralizerStableBlockComplementLinearEquiv_coe
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (x : ordinaryCentralizerStableBlockComplement χ t hQ) :
    (ordinaryCentralizerStableBlockComplementLinearEquiv χ t hQ g x).1 =
      stableLatticeRepresentation
        ((ordinaryDescendedRepresentation χ).comp
          (Subgroup.centralizer ({t} : Set G)).subtype)
        (ordinaryCentralizerStableLattice χ t) g x.1 := by
  exact ordinaryCentralizerStableGroupAlgebraAction_single χ t g x.1

noncomputable def ordinaryCentralizerStableBlockComplementResidueInclusion
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ) →ₗ[BrauerField]
      TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableLattice χ t).carrier :=
  (ordinaryCentralizerStableBlockComplement χ t hQ).subtype.baseChange BrauerField

@[simp]
theorem ordinaryCentralizerStableBlockComplementResidueInclusion_tmul
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (b : BrauerField)
    (x : ordinaryCentralizerStableBlockComplement χ t hQ) :
    ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ
        (b ⊗ₜ[OrdinaryCoefficientRing χ] x) =
      b ⊗ₜ[OrdinaryCoefficientRing χ] x.1 := by
  rfl

noncomputable def ordinaryCentralizerStableReductionRepresentation
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) :
    Representation BrauerField (Subgroup.centralizer ({t} : Set G))
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableLattice χ t).carrier) :=
  stableLatticeReductionEndRepresentation (k := BrauerField)
    ((ordinaryDescendedRepresentation χ).comp
      (Subgroup.centralizer ({t} : Set G)).subtype)
    (ordinaryCentralizerStableLattice χ t)

@[simp]
theorem ordinaryCentralizerStableReductionRepresentation_tmul
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (g : Subgroup.centralizer ({t} : Set G))
    (b : BrauerField)
    (x : (ordinaryCentralizerStableLattice χ t).carrier) :
    ordinaryCentralizerStableReductionRepresentation χ t g
        (b ⊗ₜ[OrdinaryCoefficientRing χ] x) =
      b ⊗ₜ[OrdinaryCoefficientRing χ]
        stableLatticeRepresentation
          ((ordinaryDescendedRepresentation χ).comp
            (Subgroup.centralizer ({t} : Set G)).subtype)
          (ordinaryCentralizerStableLattice χ t) g x := by
  rfl

theorem ordinaryCentralizerBlockComplementResidueRepresentation_subtype
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G)) :
    (ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ).comp
        (ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g) =
      (ordinaryCentralizerStableReductionRepresentation χ t g).comp
        (ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero =>
      exact
        (map_zero ((ordinaryCentralizerStableBlockComplementResidueInclusion
          χ t hQ).comp
            (ordinaryCentralizerBlockComplementResidueEndRepresentation
              χ t hQ g))).trans
          (map_zero ((ordinaryCentralizerStableReductionRepresentation χ t g).comp
            (ordinaryCentralizerStableBlockComplementResidueInclusion
              χ t hQ))).symm
  | tmul b x =>
      exact calc
        ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ
            (ordinaryCentralizerBlockComplementResidueEndRepresentation
              χ t hQ g (b ⊗ₜ[OrdinaryCoefficientRing χ] x)) =
            ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ
              (b ⊗ₜ[OrdinaryCoefficientRing χ]
                ordinaryCentralizerStableBlockComplementLinearEquiv
                  χ t hQ g x) := congrArg
                    (ordinaryCentralizerStableBlockComplementResidueInclusion
                      χ t hQ)
                    (ordinaryCentralizerBlockComplementResidueEndRepresentation_tmul
                      χ t hQ g b x)
        _ = b ⊗ₜ[OrdinaryCoefficientRing χ]
              (ordinaryCentralizerStableBlockComplementLinearEquiv
                χ t hQ g x).1 :=
          ordinaryCentralizerStableBlockComplementResidueInclusion_tmul
            χ t hQ b
            (ordinaryCentralizerStableBlockComplementLinearEquiv χ t hQ g x)
        _ = b ⊗ₜ[OrdinaryCoefficientRing χ]
              stableLatticeRepresentation
                ((ordinaryDescendedRepresentation χ).comp
                  (Subgroup.centralizer ({t} : Set G)).subtype)
                (ordinaryCentralizerStableLattice χ t) g x.1 :=
          congrArg (fun y ↦ b ⊗ₜ[OrdinaryCoefficientRing χ] y)
            (ordinaryCentralizerStableBlockComplementLinearEquiv_coe
              χ t hQ g x)
        _ = ordinaryCentralizerStableReductionRepresentation χ t g
              (b ⊗ₜ[OrdinaryCoefficientRing χ] x.1) :=
          (ordinaryCentralizerStableReductionRepresentation_tmul
            χ t g b x.1).symm
        _ = ordinaryCentralizerStableReductionRepresentation χ t g
              (ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ
                (b ⊗ₜ[OrdinaryCoefficientRing χ] x)) := congrArg
          (ordinaryCentralizerStableReductionRepresentation χ t g)
          (ordinaryCentralizerStableBlockComplementResidueInclusion_tmul
            χ t hQ b x).symm
  | add x y hx hy =>
      exact calc
        ((ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ).comp
            (ordinaryCentralizerBlockComplementResidueEndRepresentation
              χ t hQ g)) (x + y) =
            ((ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ).comp
              (ordinaryCentralizerBlockComplementResidueEndRepresentation
                χ t hQ g)) x +
            ((ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ).comp
              (ordinaryCentralizerBlockComplementResidueEndRepresentation
                χ t hQ g)) y := map_add _ _ _
        _ = ((ordinaryCentralizerStableReductionRepresentation χ t g).comp
              (ordinaryCentralizerStableBlockComplementResidueInclusion
                χ t hQ)) x +
            ((ordinaryCentralizerStableReductionRepresentation χ t g).comp
              (ordinaryCentralizerStableBlockComplementResidueInclusion
                χ t hQ)) y := congrArg₂ (· + ·) hx hy
        _ = ((ordinaryCentralizerStableReductionRepresentation χ t g).comp
              (ordinaryCentralizerStableBlockComplementResidueInclusion
                χ t hQ)) (x + y) := (map_add _ _ _).symm

theorem ordinaryCentralizerReductionCarrierEquiv_representation
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (g : Subgroup.centralizer ({t} : Set G))
    (x : TensorProduct (OrdinaryCoefficientRing χ) BrauerField
      (ordinaryCentralizerStableLattice χ t).carrier) :
    ordinaryCentralizerReductionCarrierEquiv χ t
        (ordinaryCentralizerStableReductionRepresentation χ t g x) =
      ordinaryReducedCentralizerRepresentation χ t g
        (ordinaryCentralizerReductionCarrierEquiv χ t x) := by
  have h := congrArg (fun ρ ↦ ρ g x)
    (ordinaryCentralizerReductionRepresentation_eq χ t)
  exact h

set_option maxHeartbeats 800000 in
theorem ordinaryCentralizerStableBlockComplementReductionEquiv_intertwines
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (g : Subgroup.centralizer ({t} : Set G))
    (x : TensorProduct (OrdinaryCoefficientRing χ) BrauerField
      (ordinaryCentralizerStableBlockComplement χ t hQ)) :
    ordinaryCentralizerStableBlockComplementReductionEquiv χ t hQ
        (ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ g x) =
      ordinaryReducedInvolutionBlockComplementRepresentation χ t hQ g
        (ordinaryCentralizerStableBlockComplementReductionEquiv χ t hQ x) := by
  let stableAction := ordinaryCentralizerStableBlockComplementAction χ t hQ
  let baseEquiv := idempotentRangeBaseChangeEquiv (k := BrauerField) stableAction
    (ordinaryCentralizerStableBlockComplementAction_isIdempotent χ t hQ)
  let carrierEquiv := ordinaryCentralizerReductionCarrierEquiv χ t
  let rangeEquiv := linearMapRangeEquivOfIntertwining carrierEquiv
    (stableAction.baseChange BrauerField)
    ((LinearMap.id : Module.End BrauerField
      (ordinaryReducedRepresentation χ)) -
      ordinaryReducedInvolutionBlockAction χ t)
    (ordinaryCentralizerStableBlockComplementBaseChangeAction_intertwines
      χ t hQ)
  change rangeEquiv
      (baseEquiv
        (ordinaryCentralizerBlockComplementResidueEndRepresentation
          χ t hQ g x)) =
    ordinaryReducedInvolutionBlockComplementRepresentation χ t hQ g
      (rangeEquiv (baseEquiv x))
  apply Subtype.ext
  calc
    (rangeEquiv (baseEquiv
        (ordinaryCentralizerBlockComplementResidueEndRepresentation
          χ t hQ g x))).1 =
        carrierEquiv
          (baseEquiv
            (ordinaryCentralizerBlockComplementResidueEndRepresentation
              χ t hQ g x)).1 :=
      linearMapRangeEquivOfIntertwining_apply _ _ _ _ _
    _ = carrierEquiv
          (ordinaryCentralizerStableBlockComplementResidueInclusion χ t hQ
            (ordinaryCentralizerBlockComplementResidueEndRepresentation
              χ t hQ g x)) := congrArg carrierEquiv
      (idempotentRangeBaseChangeEquiv_apply _ _ _)
    _ = carrierEquiv
          (ordinaryCentralizerStableReductionRepresentation χ t g
            (ordinaryCentralizerStableBlockComplementResidueInclusion
              χ t hQ x)) := congrArg carrierEquiv
      (LinearMap.congr_fun
        (ordinaryCentralizerBlockComplementResidueRepresentation_subtype
          χ t hQ g) x)
    _ = ordinaryReducedCentralizerRepresentation χ t g
          (carrierEquiv
            (ordinaryCentralizerStableBlockComplementResidueInclusion
              χ t hQ x)) :=
      ordinaryCentralizerReductionCarrierEquiv_representation χ t g _
    _ = ordinaryReducedCentralizerRepresentation χ t g
          (carrierEquiv (baseEquiv x).1) := congrArg
      (ordinaryReducedCentralizerRepresentation χ t g)
      (congrArg carrierEquiv
        (idempotentRangeBaseChangeEquiv_apply _ _ x).symm)
    _ = ordinaryReducedCentralizerRepresentation χ t g
          (rangeEquiv (baseEquiv x)).1 := congrArg
      (ordinaryReducedCentralizerRepresentation χ t g)
      (linearMapRangeEquivOfIntertwining_apply _ _ _ _ _).symm
    _ = (ordinaryReducedInvolutionBlockComplementRepresentation χ t hQ g
          (rangeEquiv (baseEquiv x))).1 := rfl

def ordinaryInvolutionCentralizerElement
    {G : Type} [Group G] (t : G) :
    Subgroup.centralizer ({t} : Set G) :=
  ⟨t, by simp [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]⟩

theorem ordinaryReducedInvolutionBlockComplementRelativeTrace_eq
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    ordinaryReducedInvolutionBlockComplementRelativeTrace χ t hQ =
      involutionRelativeTrace
        (linearEquivRepresentation
          (ordinaryReducedInvolutionBlockComplementRepresentation χ t hQ))
        (ordinaryInvolutionCentralizerElement t) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

noncomputable def ordinaryCentralizerStableBlockComplementResidueRelativeTrace
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.End BrauerField
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
  (ordinaryCentralizerStableBlockComplementReductionEquiv χ t hQ).symm.conj
    (ordinaryReducedInvolutionBlockComplementRelativeTrace χ t hQ)

theorem linearEquiv_symm_conj_ker_eq_range
    {R M N : Type} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (E : M ≃ₗ[R] N) (T : Module.End R N)
    (h : LinearMap.ker T = LinearMap.range T) :
    LinearMap.ker (E.symm.conj T) = LinearMap.range (E.symm.conj T) := by
  apply le_antisymm
  · intro x hx
    have hTx : T (E x) = 0 := by
      have hx0 := LinearMap.mem_ker.mp hx
      have hmapped := congrArg E hx0
      simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply, map_zero] using hmapped
    have hxN : E x ∈ LinearMap.ker T := LinearMap.mem_ker.mpr hTx
    rw [h] at hxN
    obtain ⟨y, hy⟩ := hxN
    refine ⟨E.symm y, ?_⟩
    change E.symm (T (E (E.symm y))) = x
    rw [E.apply_symm_apply, hy, E.symm_apply_apply]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    have hTT : T (T (E x)) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [h]
      exact ⟨E x, rfl⟩
    simp only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
      LinearEquiv.apply_symm_apply, hTT, map_zero]

theorem ordinaryCentralizerStableBlockComplementResidue_relativeTrace_exact
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    LinearMap.ker
        (ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ) =
      LinearMap.range
        (ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ) := by
  exact linearEquiv_symm_conj_ker_eq_range
    (ordinaryCentralizerStableBlockComplementReductionEquiv χ t hQ)
    (ordinaryReducedInvolutionBlockComplementRelativeTrace χ t hQ)
    (ordinaryReducedInvolutionBlockComplement_relativeTrace_exact
      χ t ht2 hQ)

end

end Submission
