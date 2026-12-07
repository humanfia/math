import Submission.InvolutionStableComplementDimension
import Mathlib.RingTheory.Flat.Localization

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite
attribute [local irreducible] representationField

set_option synthInstance.maxHeartbeats 200000

private theorem twice_eq_of_eq_of_twice_eq
    {a b n : ℕ} (hab : a = b) (hbn : 2 * b = n) : 2 * a = n := by
  omega

theorem finrank_range_baseChange_le_integral
    {R S M N : Type} [CommRing R] [IsDomain R] [Field S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) [Module.Finite R (LinearMap.range f)]
    [Module.Free R (LinearMap.range f)] :
    Module.finrank S (LinearMap.range (f.baseChange S)) ≤
      Module.finrank R (LinearMap.range f) := by
  let q := f.rangeRestrict
  let i := (LinearMap.range f).subtype
  have hfactor : f.baseChange S =
      (i.baseChange S).comp (q.baseChange S) := by
    rw [← LinearMap.baseChange_comp]
    rfl
  rw [hfactor]
  calc
    Module.finrank S (LinearMap.range
        ((i.baseChange S).comp (q.baseChange S))) ≤
      Module.finrank S (LinearMap.range (i.baseChange S)) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    _ ≤ Module.finrank S
        (TensorProduct R S (LinearMap.range f)) :=
      (i.baseChange S).finrank_range_le
    _ = Module.finrank R (LinearMap.range f) :=
      Module.finrank_baseChange

theorem finrank_range_fraction_baseChange
    {R K M N : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [Module.Flat R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) [Module.Finite R (LinearMap.range f)]
    [Module.Free R (LinearMap.range f)] :
    Module.finrank K (LinearMap.range (f.baseChange K)) =
      Module.finrank R (LinearMap.range f) := by
  let q := f.rangeRestrict
  let i := (LinearMap.range f).subtype
  have hfactor : f.baseChange K =
      (i.baseChange K).comp (q.baseChange K) := by
    rw [← LinearMap.baseChange_comp]
    rfl
  have hq : Function.Surjective (q.baseChange K) :=
    LinearMap.baseChange_surjective K f.surjective_rangeRestrict
  have hi : Function.Injective (i.baseChange K) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap i
      Subtype.val_injective
  have hrange : LinearMap.range (f.baseChange K) =
      LinearMap.range (i.baseChange K) := by
    rw [hfactor, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hq)]
  rw [hrange, ← Module.finrank_baseChange (R := K) (S := R)]
  apply le_antisymm
  · exact (i.baseChange K).finrank_range_le
  · exact LinearMap.finrank_le_finrank_of_injective
      (f := (i.baseChange K).rangeRestrict) fun x y hxy ↦ by
        apply hi
        exact Subtype.ext_iff.mp hxy

theorem fraction_involution_ranges_balanced
    {R k K M : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R]
    [Field k] [Algebra R k] [CharP k 2]
    [Field K] [Algebra R K] [Module.Flat R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    (A : Module.End R M) (hA : A * A = 1)
    (hhalf : 2 * Module.finrank k
        (LinearMap.range ((LinearMap.id + A).baseChange k)) =
      Module.finrank k (TensorProduct R k M)) :
    Module.finrank K
        (LinearMap.range ((LinearMap.id + A).baseChange K)) =
      Module.finrank K
        (LinearMap.range ((LinearMap.id - A).baseChange K)) := by
  let plus : Module.End R M := LinearMap.id + A
  let minus : Module.End R M := LinearMap.id - A
  have hminusResidue : minus.baseChange k = plus.baseChange k := by
    dsimp only [minus, plus]
    rw [LinearMap.baseChange_sub, LinearMap.baseChange_add]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    rw [sub_eq_add_neg, ← neg_one_smul k ((A.baseChange k) x),
      CharTwo.neg_eq (1 : k), one_smul]
  have hplusLe := finrank_range_baseChange_le_integral
    (S := k) plus
  have hminusLe := finrank_range_baseChange_le_integral
    (S := k) minus
  have hplusFraction := finrank_range_fraction_baseChange
    (K := K) plus
  have hminusFraction := finrank_range_fraction_baseChange
    (K := K) minus
  have hproduct : plus * minus = 0 := by
    apply LinearMap.ext
    intro x
    have hAx : A (A x) = x := by
      have := congrArg (fun f : Module.End R M ↦ f x) hA
      simpa only [Module.End.mul_apply, Module.End.one_apply] using this
    change (x - A x) + A (x - A x) = 0
    rw [map_sub, hAx]
    abel
  have hproductFraction : plus.baseChange K * minus.baseChange K = 0 := by
    rw [← LinearMap.baseChange_mul, hproduct, LinearMap.baseChange_zero]
  have hrangeLeKer : LinearMap.range (minus.baseChange K) ≤
      LinearMap.ker (plus.baseChange K) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change (plus.baseChange K * minus.baseChange K) x = 0
    rw [hproductFraction, LinearMap.zero_apply]
  have hsum : Module.finrank K (LinearMap.range (plus.baseChange K)) +
      Module.finrank K (LinearMap.range (minus.baseChange K)) ≤
      Module.finrank K (TensorProduct R K M) := by
    calc
      Module.finrank K (LinearMap.range (plus.baseChange K)) +
          Module.finrank K (LinearMap.range (minus.baseChange K)) ≤
        Module.finrank K (LinearMap.range (plus.baseChange K)) +
          Module.finrank K (LinearMap.ker (plus.baseChange K)) :=
        Nat.add_le_add_left (Submodule.finrank_mono hrangeLeKer) _
      _ = Module.finrank K (TensorProduct R K M) :=
        (plus.baseChange K).finrank_range_add_finrank_ker
  have hambient : Module.finrank k (TensorProduct R k M) =
      Module.finrank K (TensorProduct R K M) := by
    rw [Module.finrank_baseChange, Module.finrank_baseChange]
  have hhalf' : 2 * Module.finrank k
        (LinearMap.range (plus.baseChange k)) =
      Module.finrank K (TensorProduct R K M) := hhalf.trans hambient
  have hplusLower : Module.finrank k
        (LinearMap.range (plus.baseChange k)) ≤
      Module.finrank K (LinearMap.range (plus.baseChange K)) :=
    hplusLe.trans_eq hplusFraction.symm
  have hminusLower : Module.finrank k
        (LinearMap.range (plus.baseChange k)) ≤
      Module.finrank K (LinearMap.range (minus.baseChange K)) := by
    rw [← hminusResidue]
    exact hminusLe.trans_eq hminusFraction.symm
  change Module.finrank K (LinearMap.range (plus.baseChange K)) =
    Module.finrank K (LinearMap.range (minus.baseChange K))
  omega

theorem involution_one_add_range_eq_eigenspace_one
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (hA : A * A = 1) (htwo : (2 : K) ≠ 0) :
    LinearMap.range (LinearMap.id + A) = A.eigenspace 1 := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    have hAx : A (A x) = x := by
      have := congrArg (fun f : Module.End K V ↦ f x) hA
      simpa only [Module.End.mul_apply, Module.End.one_apply] using this
    simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, hAx, one_smul]
    exact add_comm _ _
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    refine ⟨(2 : K)⁻¹ • x, ?_⟩
    simp only [LinearMap.add_apply, LinearMap.id_apply, map_smul, hx, one_smul]
    rw [← two_smul K x, smul_smul, inv_mul_cancel₀ htwo, one_smul]

theorem involution_one_sub_range_eq_eigenspace_neg_one
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (A : Module.End K V) (hA : A * A = 1) (htwo : (2 : K) ≠ 0) :
    LinearMap.range (LinearMap.id - A) = A.eigenspace (-1) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    have hAx : A (A x) = x := by
      have := congrArg (fun f : Module.End K V ↦ f x) hA
      simpa only [Module.End.mul_apply, Module.End.one_apply] using this
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hAx,
      neg_smul, one_smul]
    abel
  · intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx
    refine ⟨(2 : K)⁻¹ • x, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, hx,
      neg_smul, one_smul]
    rw [sub_neg_eq_add, ← two_smul K x, smul_smul,
      inv_mul_cancel₀ htwo, one_smul]

noncomputable local instance ordinaryFractionAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  brauerRamifiedRing_algebra (OrdinaryRepresentationField χ)

noncomputable local instance ordinaryFractionModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) (OrdinaryRepresentationField χ) :=
  @Algebra.toModule _ _ _ _ (ordinaryFractionAlgebra χ)

noncomputable local instance ordinaryFractionFlat
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module.Flat (OrdinaryCoefficientRing χ)
      (OrdinaryRepresentationField χ) :=
  IsLocalization.flat (OrdinaryRepresentationField χ)
    (nonZeroDivisors (OrdinaryCoefficientRing χ))

noncomputable local instance ordinaryResidueAlgebra
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Algebra (OrdinaryCoefficientRing χ) BrauerField :=
  brauerRamifiedRing_brauerField_algebra (OrdinaryRepresentationField χ)

noncomputable local instance ordinaryResidueModule
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    Module (OrdinaryCoefficientRing χ) BrauerField :=
  @Algebra.toModule _ _ _ _ (ordinaryResidueAlgebra χ)

noncomputable local instance ordinaryStableBlockComplementAddCommGroup
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    AddCommGroup (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  @Submodule.addCommGroup (OrdinaryCoefficientRing χ)
    (ordinaryCentralizerStableLattice χ t).carrier inferInstance inferInstance
    inferInstance (ordinaryCentralizerStableBlockComplement χ t hQ)

noncomputable def ordinaryCentralizerStableBlockComplementInvolution
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.End (OrdinaryCoefficientRing χ)
      (ordinaryCentralizerStableBlockComplement χ t hQ) :=
  (ordinaryCentralizerStableBlockComplementLinearEquiv χ t hQ
    (ordinaryInvolutionCentralizerElement t)).toLinearMap

noncomputable def ordinaryCentralizerBlockComplementFractionInvolution
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.End (OrdinaryRepresentationField χ)
      (TensorProduct (OrdinaryCoefficientRing χ)
        (OrdinaryRepresentationField χ)
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
  (ordinaryCentralizerBlockComplementFractionRepresentation χ t hQ
    (ordinaryInvolutionCentralizerElement t)).toLinearMap

noncomputable def ordinaryCentralizerBlockComplementResidueInvolution
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.End BrauerField
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
  ordinaryCentralizerBlockComplementResidueEndRepresentation χ t hQ
    (ordinaryInvolutionCentralizerElement t)

theorem ordinaryCentralizerStableBlockComplementInvolution_baseChange_fraction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
        (OrdinaryRepresentationField χ) =
      ordinaryCentralizerBlockComplementFractionInvolution χ t hQ := by
  rfl

theorem ordinaryCentralizerStableBlockComplementInvolution_baseChange_residue
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
        BrauerField =
      ordinaryCentralizerBlockComplementResidueInvolution χ t hQ := by
  rfl

theorem ordinaryCentralizerBlockComplementResidueInvolution_intertwines
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (x : TensorProduct (OrdinaryCoefficientRing χ) BrauerField
      (ordinaryCentralizerStableBlockComplement χ t hQ)) :
    ordinaryCentralizerStableBlockComplementReductionEquiv χ t hQ
        (ordinaryCentralizerBlockComplementResidueInvolution χ t hQ x) =
      ordinaryReducedInvolutionBlockComplementRepresentation χ t hQ
        (ordinaryInvolutionCentralizerElement t)
        (ordinaryCentralizerStableBlockComplementReductionEquiv χ t hQ x) := by
  exact ordinaryCentralizerStableBlockComplementReductionEquiv_intertwines
    χ t hQ (ordinaryInvolutionCentralizerElement t) x

set_option maxHeartbeats 1600000 in
theorem ordinaryCentralizerStableBlockComplementResidue_direct_finrank
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.finrank BrauerField
        (LinearMap.range
          ((LinearMap.id +
            ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
              BrauerField)) =
      Module.finrank BrauerField
        (LinearMap.range
          (ordinaryCentralizerStableBlockComplementResidueRelativeTrace
            χ t hQ)) := by
  let E := ordinaryCentralizerStableBlockComplementReductionEquiv χ t hQ
  let S : Module.End BrauerField
      (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
        (ordinaryCentralizerStableBlockComplement χ t hQ)) :=
    LinearMap.id + ordinaryCentralizerBlockComplementResidueInvolution χ t hQ
  let T := ordinaryReducedInvolutionBlockComplementRelativeTrace χ t hQ
  let C := ordinaryCentralizerStableBlockComplementResidueRelativeTrace χ t hQ
  have hST : E.toLinearMap.comp S = T.comp E.toLinearMap := by
    apply LinearMap.ext
    intro x
    change E (x +
      ordinaryCentralizerBlockComplementResidueInvolution χ t hQ x) = T (E x)
    have hinter :=
      ordinaryCentralizerBlockComplementResidueInvolution_intertwines χ t hQ x
    have hT := LinearMap.congr_fun
      (ordinaryReducedInvolutionBlockComplementRelativeTrace_eq χ t hQ) (E x)
    calc
      E (x + ordinaryCentralizerBlockComplementResidueInvolution χ t hQ x) =
          E x + E
            (ordinaryCentralizerBlockComplementResidueInvolution χ t hQ x) :=
        map_add E _ _
      _ = E x + ordinaryReducedInvolutionBlockComplementRepresentation χ t hQ
          (ordinaryInvolutionCentralizerElement t) (E x) :=
        congrArg (fun y ↦ E x + y) hinter
      _ = T (E x) := by
        dsimp only [T]
        simpa only [involutionRelativeTrace_apply, linearEquivRepresentation,
          MonoidHom.comp_apply,
          LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply,
          LinearEquiv.coe_toLinearMap] using hT.symm
  have hCT : E.toLinearMap.comp C = T.comp E.toLinearMap := by
    apply LinearMap.ext
    intro x
    change E (E.symm (T (E x))) = T (E x)
    rw [E.apply_symm_apply]
  have hbase : (LinearMap.id +
      ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
        BrauerField = S := by
    dsimp only [S]
    calc
      (LinearMap.id +
          ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            BrauerField =
        LinearMap.id.baseChange BrauerField +
          (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            BrauerField := LinearMap.baseChange_add _ _
      _ = LinearMap.id +
          ordinaryCentralizerBlockComplementResidueInvolution χ t hQ := by
        congr 1
        exact LinearMap.baseChange_id
  have hS := (linearMapRangeEquivOfIntertwining E S T hST).finrank_eq
  have hC := (linearMapRangeEquivOfIntertwining E C T hCT).finrank_eq
  have hbaseFinrank := congrArg
    (fun f ↦ Module.finrank BrauerField (LinearMap.range f)) hbase
  exact hbaseFinrank.trans (hS.trans hC.symm)

set_option maxHeartbeats 800000 in
theorem ordinaryCentralizerStableBlockComplementInvolution_sq
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    ordinaryCentralizerStableBlockComplementInvolution χ t hQ *
        ordinaryCentralizerStableBlockComplementInvolution χ t hQ = 1 := by
  let ρ := ordinaryCentralizerStableBlockComplementRepresentation χ t hQ
  let c := ordinaryInvolutionCentralizerElement t
  have hc : c * c = 1 := by
    apply Subtype.ext
    exact ht2
  apply LinearMap.ext
  intro x
  change ρ c (ρ c x) = x
  calc
    ρ c (ρ c x) = (ρ c * ρ c) x := (LinearEquiv.mul_apply _ _ _).symm
    _ = ρ (c * c) x := congrArg (fun e ↦ e x) (map_mul ρ c c).symm
    _ = ρ 1 x := congrArg (fun e ↦ e x) (congrArg ρ hc)
    _ = (1 : ordinaryCentralizerStableBlockComplement χ t hQ ≃ₗ[
        OrdinaryCoefficientRing χ]
          ordinaryCentralizerStableBlockComplement χ t hQ) x :=
      congrArg (fun e ↦ e x) (map_one ρ)
    _ = x := rfl

set_option maxHeartbeats 4000000 in
theorem ordinaryCentralizerStableBlockComplementResidue_direct_twice_finrank
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    2 * Module.finrank BrauerField
        (LinearMap.range
          ((LinearMap.id +
            ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
              BrauerField)) =
      Module.finrank BrauerField
        (TensorProduct (OrdinaryCoefficientRing χ) BrauerField
          (ordinaryCentralizerStableBlockComplement χ t hQ)) := by
  have hdirect :=
    ordinaryCentralizerStableBlockComplementResidue_direct_finrank χ t hQ
  exact twice_eq_of_eq_of_twice_eq hdirect
    (ordinaryCentralizerStableBlockComplementResidueRelativeTrace_twice_finrank
      χ t ht2 hQ)

set_option maxHeartbeats 4000000 in
theorem ordinaryCentralizerBlockComplementFractionInvolution_ranges_balanced
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.finrank (OrdinaryRepresentationField χ)
        (LinearMap.range
          (LinearMap.id +
            ordinaryCentralizerBlockComplementFractionInvolution χ t hQ)) =
      Module.finrank (OrdinaryRepresentationField χ)
        (LinearMap.range
          (LinearMap.id -
            ordinaryCentralizerBlockComplementFractionInvolution χ t hQ)) := by
  have hbalanced := fraction_involution_ranges_balanced
    (R := OrdinaryCoefficientRing χ) (k := BrauerField)
    (K := OrdinaryRepresentationField χ)
    (M := ordinaryCentralizerStableBlockComplement χ t hQ)
    (ordinaryCentralizerStableBlockComplementInvolution χ t hQ)
    (ordinaryCentralizerStableBlockComplementInvolution_sq χ t ht2 hQ)
    (by
      exact ordinaryCentralizerStableBlockComplementResidue_direct_twice_finrank
        χ t ht2 hQ)
  have hbase :=
    ordinaryCentralizerStableBlockComplementInvolution_baseChange_fraction
      χ t hQ
  have hplusMap :
      (LinearMap.id +
        ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
          (OrdinaryRepresentationField χ) =
        LinearMap.id +
          (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ) := by
    calc
      (LinearMap.id +
          ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ) =
        LinearMap.id.baseChange (OrdinaryRepresentationField χ) +
          (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ) := LinearMap.baseChange_add _ _
      _ = LinearMap.id +
          (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ) := by
        congr 1
        exact LinearMap.baseChange_id
  have hminusMap :
      (LinearMap.id -
        ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
          (OrdinaryRepresentationField χ) =
        LinearMap.id -
          (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ) := by
    calc
      (LinearMap.id -
          ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ) =
        LinearMap.id.baseChange (OrdinaryRepresentationField χ) -
          (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ) :=
              LinearMap.baseChange_sub (R := OrdinaryCoefficientRing χ)
                (M := ordinaryCentralizerStableBlockComplement χ t hQ)
                (N := ordinaryCentralizerStableBlockComplement χ t hQ) _ _
      _ = LinearMap.id -
          (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
            (OrdinaryRepresentationField χ) := by
        congr 1
        exact LinearMap.baseChange_id
  have hplusBase := congrArg
    (fun f ↦ Module.finrank (OrdinaryRepresentationField χ)
      (LinearMap.range f)) hplusMap
  have hminusBase := congrArg
    (fun f ↦ Module.finrank (OrdinaryRepresentationField χ)
      (LinearMap.range f)) hminusMap
  have hbalanced' :
      Module.finrank (OrdinaryRepresentationField χ)
          (LinearMap.range (LinearMap.id +
            (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
              (OrdinaryRepresentationField χ))) =
        Module.finrank (OrdinaryRepresentationField χ)
          (LinearMap.range (LinearMap.id -
            (ordinaryCentralizerStableBlockComplementInvolution χ t hQ).baseChange
              (OrdinaryRepresentationField χ))) := by
    exact hplusBase.symm.trans (hbalanced.trans hminusBase)
  have hplus := congrArg
    (fun A ↦ Module.finrank (OrdinaryRepresentationField χ)
      (LinearMap.range (LinearMap.id + A))) hbase
  have hminus := congrArg
    (fun A ↦ Module.finrank (OrdinaryRepresentationField χ)
      (LinearMap.range (LinearMap.id - A))) hbase
  exact hplus.symm.trans (hbalanced'.trans hminus)

set_option maxHeartbeats 4000000 in
theorem ordinaryCentralizerBlockComplementFractionInvolution_eigenspaces_balanced
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    Module.finrank (OrdinaryRepresentationField χ)
        ((ordinaryCentralizerBlockComplementFractionInvolution χ t hQ).eigenspace 1) =
      Module.finrank (OrdinaryRepresentationField χ)
        ((ordinaryCentralizerBlockComplementFractionInvolution χ t hQ).eigenspace
          (-1)) := by
  let A := ordinaryCentralizerStableBlockComplementInvolution χ t hQ
  let AF := ordinaryCentralizerBlockComplementFractionInvolution χ t hQ
  have hbase : A.baseChange (OrdinaryRepresentationField χ) = AF :=
    ordinaryCentralizerStableBlockComplementInvolution_baseChange_fraction χ t hQ
  have hA : A * A = 1 :=
    ordinaryCentralizerStableBlockComplementInvolution_sq χ t ht2 hQ
  have hAF : AF * AF = 1 := by
    calc
      AF * AF = A.baseChange (OrdinaryRepresentationField χ) *
          A.baseChange (OrdinaryRepresentationField χ) :=
        congrArg₂ (· * ·) hbase.symm hbase.symm
      _ = (A * A).baseChange (OrdinaryRepresentationField χ) :=
        (LinearMap.baseChange_mul A A).symm
      _ = (1 : Module.End (OrdinaryCoefficientRing χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ)).baseChange
            (OrdinaryRepresentationField χ) :=
        congrArg (fun f ↦ f.baseChange (OrdinaryRepresentationField χ)) hA
      _ = 1 := LinearMap.baseChange_one
        (A := OrdinaryRepresentationField χ) (OrdinaryCoefficientRing χ)
        (ordinaryCentralizerStableBlockComplement χ t hQ)
  have htwo : (2 : OrdinaryRepresentationField χ) ≠ 0 := by norm_num
  have hplus := congrArg
    (fun p : Submodule (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ)) ↦
      Module.finrank (OrdinaryRepresentationField χ) p)
    (involution_one_add_range_eq_eigenspace_one AF hAF htwo)
  have hminus := congrArg
    (fun p : Submodule (OrdinaryRepresentationField χ)
        (TensorProduct (OrdinaryCoefficientRing χ)
          (OrdinaryRepresentationField χ)
          (ordinaryCentralizerStableBlockComplement χ t hQ)) ↦
      Module.finrank (OrdinaryRepresentationField χ) p)
    (involution_one_sub_range_eq_eigenspace_neg_one AF hAF htwo)
  exact hplus.symm.trans
    ((ordinaryCentralizerBlockComplementFractionInvolution_ranges_balanced
      χ t ht2 hQ).trans hminus)

end

end Submission
