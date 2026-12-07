import Submission.BrauerProductAction
import Submission.BrauerRamifiedBlockIdempotent
import Submission.InvolutionBrauerComplement
import Submission.OrdinaryBlockCompositionSupport

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

theorem centralizer_zpowers_eq_centralizer_singleton
    {G : Type*} [Group G] (t : G) :
    Subgroup.centralizer (Subgroup.zpowers t : Set G) =
      Subgroup.centralizer ({t} : Set G) := by
  rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]

noncomputable def involutionBrauerBlockFilter
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (B : BrauerBlock G) :
    MonoidAlgebra BrauerField (Subgroup.centralizer ({t} : Set G)) :=
  MonoidAlgebra.domCongr BrauerField BrauerField
    (MulEquiv.subgroupCongr
      (centralizer_zpowers_eq_centralizer_singleton t))
    (brauerHomomorphism (Subgroup.zpowers t) hQ
      (blockIdempotentFixed (Subgroup.zpowers t) B))

theorem involutionBrauerBlockFilter_eq_centralizerRestriction
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (B : BrauerBlock G) :
    involutionBrauerBlockFilter t hQ B =
      involutionCentralizerRestriction t (blockIdempotent B) := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro c
  simp [involutionBrauerBlockFilter, brauerHomomorphism,
    blockIdempotentFixed]

theorem involutionBrauerBlockFilter_isIdempotent
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (B : BrauerBlock G) :
    IsIdempotentElem (involutionBrauerBlockFilter t hQ B) := by
  exact (brauerHomomorphism_blockIdempotent_isIdempotent
    (Subgroup.zpowers t) hQ B).map
      (MonoidAlgebra.domCongr BrauerField BrauerField
        (MulEquiv.subgroupCongr
          (centralizer_zpowers_eq_centralizer_singleton t))).toRingHom

theorem involutionBrauerBlockFilter_central
    {G : Type} [Group G] [Finite G]
    (t : G) (hQ : IsPGroup 2 (Subgroup.zpowers t))
    (B : BrauerBlock G) :
    ∀ z : MonoidAlgebra BrauerField
        (Subgroup.centralizer ({t} : Set G)),
      involutionBrauerBlockFilter t hQ B * z =
        z * involutionBrauerBlockFilter t hQ B := by
  intro z
  let e := MonoidAlgebra.domCongr BrauerField BrauerField
    (MulEquiv.subgroupCongr
      (centralizer_zpowers_eq_centralizer_singleton t))
  have hcomm := brauerHomomorphism_blockIdempotent_central
    (Subgroup.zpowers t) hQ B (e.symm z)
  have hmapped := congrArg e hcomm
  simp only [map_mul] at hmapped
  rw [e.apply_symm_apply] at hmapped
  change e (brauerHomomorphism (Subgroup.zpowers t) hQ
      (blockIdempotentFixed (Subgroup.zpowers t) B)) * z =
    z * e (brauerHomomorphism (Subgroup.zpowers t) hQ
      (blockIdempotentFixed (Subgroup.zpowers t) B))
  exact hmapped

theorem ordinaryReducedRepresentation_globalBlock_action_eq_one
    {G : Type} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    representationGroupAlgebraAction (ordinaryReducedRepresentation χ)
        (blockIdempotent
          (Quotient.mk' (Sum.inl χ : BlockVertex G))) = 1 := by
  let φ := ordinaryIrrepBrauerNeighbor χ
  have hdecomposition : decompositionNumberAtOne χ φ ≠ 0 :=
    ordinaryIrrepBrauerNeighbor_decompositionNumber_ne_zero χ
  have hstable :=
    ordinaryStableLattice_wittBlockIdempotent_action_eq_one_of_decompositionNumber_ne_zero
      χ φ hdecomposition
  have hreduced :
      representationGroupAlgebraAction (ordinaryReducedRepresentation χ)
          (brauerIrrepBlockIdempotent φ) = 1 :=
    ordinaryReducedRepresentation_blockIdempotent_action_eq_one χ φ hstable
  have hφBlock :
      Quotient.mk' (Sum.inr φ : BlockVertex G) =
        Quotient.mk' (Sum.inl χ : BlockVertex G) :=
    (Quotient.sound (show BlockRelated
      (Sum.inl χ : BlockVertex G) (Sum.inr φ : BlockVertex G) from
        Relation.EqvGen.rel _ _ hdecomposition)).symm
  have hidempotent :
      blockIdempotent (Quotient.mk' (Sum.inl χ : BlockVertex G)) =
        brauerIrrepBlockIdempotent φ :=
    primitiveCentralIdempotent_eq_of_actions_one φ
      (blockIdempotent_primitive
        (Quotient.mk' (Sum.inl χ : BlockVertex G)))
      (brauerIrrepBlockIdempotent_primitive φ)
      ((blockIdempotent_represents
        (Quotient.mk' (Sum.inl χ : BlockVertex G)) φ).mp hφBlock)
      (brauerIrrepBlockIdempotent_action φ)
  rw [hidempotent]
  exact hreduced

noncomputable def ordinaryReducedInvolutionBlockAction
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) :
    Module.End BrauerField (ordinaryReducedRepresentation χ) :=
  representationGroupAlgebraActionOf
    ((FDRep.ρ (ordinaryReducedRepresentation χ)).comp
      (Subgroup.centralizer ({t} : Set G)).subtype)
    (involutionCentralizerRestriction t
      (blockIdempotent (Quotient.mk' (Sum.inl χ : BlockVertex G))))

theorem ordinaryReducedInvolutionBlockAction_eq_brauerFilter
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    ordinaryReducedInvolutionBlockAction χ t =
      representationGroupAlgebraActionOf
        ((FDRep.ρ (ordinaryReducedRepresentation χ)).comp
          (Subgroup.centralizer ({t} : Set G)).subtype)
        (involutionBrauerBlockFilter t hQ
          (Quotient.mk' (Sum.inl χ : BlockVertex G))) := by
  rw [ordinaryReducedInvolutionBlockAction,
    involutionBrauerBlockFilter_eq_centralizerRestriction]

theorem ordinaryReduced_involutionRelativeTrace_exact_on_blockComplement
    {G : Type} [Group G] [Finite G]
    (χ : OrdinaryIrrep G) (t : G) (ht2 : t * t = 1)
    (hQ : IsPGroup 2 (Subgroup.zpowers t)) :
    LinearMap.ker
          (involutionRelativeTrace
            (FDRep.ρ (ordinaryReducedRepresentation χ)) t) ⊓
        LinearMap.ker (ordinaryReducedInvolutionBlockAction χ t) =
      LinearMap.range
        ((involutionRelativeTrace
          (FDRep.ρ (ordinaryReducedRepresentation χ)) t).comp
          (LinearMap.id - ordinaryReducedInvolutionBlockAction χ t)) := by
  let ρ := FDRep.ρ (ordinaryReducedRepresentation χ)
  let B := Quotient.mk' (Sum.inl χ : BlockVertex G)
  let T := involutionRelativeTrace ρ t
  let Y := ordinaryReducedInvolutionBlockAction χ t
  let P : Module.End BrauerField (ordinaryReducedRepresentation χ) :=
    LinearMap.id - Y
  change LinearMap.ker T ⊓ LinearMap.ker Y =
    LinearMap.range (T.comp P)
  have hxcomm : MonoidAlgebra.single t 1 * blockIdempotent B =
      blockIdempotent B * MonoidAlgebra.single t 1 :=
    (blockIdempotent_mem_center B (MonoidAlgebra.single t 1)).symm
  have hxone : representationGroupAlgebraActionOf ρ (blockIdempotent B) = 1 :=
    ordinaryReducedRepresentation_globalBlock_action_eq_one χ
  have hT_range_le_ker : LinearMap.range T ≤ LinearMap.ker T := by
    exact involutionRelativeTrace_range_le_ker ρ t ht2
  have hY_idempotent : Y.comp Y = Y := by
    change Y * Y = Y
    dsimp only [Y, ordinaryReducedInvolutionBlockAction]
    rw [← involutionBrauerBlockFilter_eq_centralizerRestriction t hQ B]
    rw [← map_mul, (involutionBrauerBlockFilter_isIdempotent t hQ B).eq]
  have hTY : T.comp Y = Y.comp T := by
    let C := Subgroup.centralizer ({t} : Set G)
    let tC : C := ⟨t, by simp [C, (Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _))]⟩
    let σ := ρ.comp C.subtype
    let x := involutionCentralizerRestriction t (blockIdempotent B)
    have hxcentral : x * MonoidAlgebra.single tC 1 =
        MonoidAlgebra.single tC 1 * x := by
      dsimp only [x]
      rw [← involutionBrauerBlockFilter_eq_centralizerRestriction t hQ B]
      exact involutionBrauerBlockFilter_central t hQ B _
    have hρY : ρ t * Y = Y * ρ t := by
      change σ tC * representationGroupAlgebraActionOf σ x =
        representationGroupAlgebraActionOf σ x * σ tC
      rw [← Representation.asAlgebraHom_single_one (ρ := σ) tC]
      change representationGroupAlgebraActionOf σ
          (MonoidAlgebra.single tC 1) *
          representationGroupAlgebraActionOf σ x =
        representationGroupAlgebraActionOf σ x *
          representationGroupAlgebraActionOf σ
            (MonoidAlgebra.single tC 1)
      rw [← map_mul, ← map_mul, hxcentral]
    apply LinearMap.ext
    intro v
    have hρYv : ρ t (Y v) = Y (ρ t v) := by
      simpa only [Module.End.mul_apply] using LinearMap.congr_fun hρY v
    dsimp only [T, involutionRelativeTrace]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      map_add, hρYv]
  have hYP : Y.comp P = 0 := by
    apply LinearMap.ext
    intro v
    dsimp only [P]
    rw [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
      ← LinearMap.comp_apply, hY_idempotent]
    simp only [sub_self, LinearMap.zero_apply]
  apply le_antisymm
  · intro v hv
    have hTv : T v = 0 := LinearMap.mem_ker.mp hv.1
    have hYv : Y v = 0 := LinearMap.mem_ker.mp hv.2
    have hvfixed : ρ t v = v := by
      have hneg : -v = v := by
        have htwo : v + v = 0 := by
          rw [← two_smul BrauerField v,
            show (2 : BrauerField) = 0 from CharP.cast_eq_zero BrauerField 2,
            zero_smul]
        exact (eq_neg_of_add_eq_zero_left htwo).symm
      rw [show T v = v + ρ t v from rfl] at hTv
      exact (eq_neg_of_add_eq_zero_right hTv).trans hneg
    have hvRange : v ∈ LinearMap.range T := by
      apply fixed_mem_range_one_add_of_ambient_action_eq_one_of_restriction_action_eq_zero
        ρ t ht2 (blockIdempotent B) hxcomm hxone v hvfixed
      exact hYv
    obtain ⟨w, hw⟩ := hvRange
    refine ⟨w, ?_⟩
    change T (P w) = v
    dsimp only [P]
    rw [LinearMap.sub_apply, map_sub, LinearMap.id_apply, ← LinearMap.comp_apply,
      hTY, LinearMap.comp_apply, hw, hYv, sub_zero]
  · intro v hv
    obtain ⟨w, rfl⟩ := hv
    constructor
    · exact hT_range_le_ker ⟨P w, rfl⟩
    · change Y (T (P w)) = 0
      rw [← LinearMap.comp_apply, ← hTY, LinearMap.comp_apply]
      have hYPw : Y (P w) = 0 := by
        simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
          LinearMap.congr_fun hYP w
      rw [hYPw, map_zero]

end

end Submission
