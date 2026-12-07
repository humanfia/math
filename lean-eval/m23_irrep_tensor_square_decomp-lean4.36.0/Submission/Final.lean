import Submission.Simplicity
import Submission.Moments
import Submission.Isotypic
import Mathlib.RepresentationTheory.FinGroupCharZero

open scoped MonoidAlgebra TensorProduct

namespace Submission.Final

open Module
open Submission.M23.Design

attribute [local instance] Helpers.fixedByFintype
attribute [local instance] Deleted.deletedComplexField

theorem isSimpleModule_of_finrank_eq_one
    {k R M : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (hfin : finrank k M = 1) : IsSimpleModule R M := by
  have hpos : 0 < finrank k M := by rw [hfin]; norm_num
  letI : Module.Finite k M := Module.finite_of_finrank_pos hpos
  letI : Nontrivial M := Module.nontrivial_of_finrank_pos hpos
  apply (isSimpleModule_iff R M).2
  refine { eq_bot_or_eq_top := ?_ }
  intro N
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  letI : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hN
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  apply top_unique
  intro x _
  have hn' : (n : M) ≠ 0 := Subtype.coe_ne_coe.mpr hn
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' (n : M) hn').mp hfin x
  rw [← hc, ← IsScalarTower.algebraMap_smul R]
  exact N.smul_mem (algebraMap k R c) n.property

theorem isSimpleModule_of_finrank_end_eq_one
    {k R M : Type*} [Field k] [Ring R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    [IsSemisimpleModule R M] [Nontrivial M]
    (hend : finrank k (Module.End R M) = 1) : IsSimpleModule R M := by
  letI : Module.Finite k (Module.End R M) :=
    Module.finite_of_finrank_pos (by omega)
  apply (isSimpleModule_iff R M).2
  refine { eq_bot_or_eq_top := ?_ }
  intro N
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  letI : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hN
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  obtain ⟨Q, hQ⟩ := exists_isCompl N
  let p : Module.End R M := N.projection Q hQ
  have hone : (1 : Module.End R M) ≠ 0 := one_ne_zero
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' (1 : Module.End R M) hone).mp hend p
  have hcn : c • (n : M) = n := by
    have h := congrArg (fun f : Module.End R M => f (n : M)) hc
    simpa [p] using h
  have hc1 : c = 1 := by
    apply smul_left_injective k (show (n : M) ≠ 0 from Subtype.coe_ne_coe.mpr hn)
    simpa using hcn
  have hp : p = 1 := by
    simpa [hc1] using hc.symm
  apply top_unique
  intro x _
  have hx := Submodule.projection_apply_mem hQ x
  change p x ∈ N at hx
  rw [hp] at hx
  simpa using hx

local instance groupCardNeZero : NeZero (Nat.card GroupType : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩)⟩

noncomputable local instance groupCardInvertible :
    Invertible (Nat.card GroupType : ℂ) :=
  invertibleOfNonzero (NeZero.ne _)

noncomputable abbrev deletedSpace : Type :=
  (Deleted.deletedSubrep (G := GroupType) (X := M23.Point)).toSubmodule

noncomputable abbrev deletedRepresentation :
    Representation ℂ GroupType deletedSpace :=
  Deleted.deletedRep (G := GroupType) (X := M23.Point)

theorem finrank_deletedSpace : finrank ℂ deletedSpace = 22 := by
  simpa [M23.Point] using
    (Deleted.finrank_deletedRep (G := GroupType) (X := M23.Point))

theorem deletedCharacter (g : GroupType) :
    Deleted.complexCharacter (W := deletedSpace) deletedRepresentation g =
      (fixCount g : ℂ) - 1 := by
  exact Deleted.character_deletedRep (G := GroupType) (X := M23.Point) g

theorem finrank_deletedSelfIntertwining :
    finrank ℂ
      (deletedRepresentation.IntertwiningMap deletedRepresentation) = 1 := by
  have h := @Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    GroupType ℂ deletedSpace deletedSpace inferInstance Deleted.deletedComplexField
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    deletedRepresentation deletedRepresentation inferInstance groupCardInvertible
  change (Nat.card GroupType : ℂ)⁻¹ *
      ∑ g : GroupType,
        Deleted.complexCharacter (W := deletedSpace) deletedRepresentation g *
          Deleted.complexCharacter (W := deletedSpace) deletedRepresentation g⁻¹ =
      (finrank ℂ
        (deletedRepresentation.IntertwiningMap deletedRepresentation) : ℂ) at h
  simp_rw [deletedCharacter, fixCount_inv, ← pow_two] at h
  rw [sum_centered_two, Fintype.card_eq_nat_card,
    inv_mul_cancel₀ (NeZero.ne (Nat.card GroupType : ℂ))] at h
  exact_mod_cast h.symm

theorem deletedRepresentation_irreducible :
    @Representation.IsIrreducible GroupType ℂ deletedSpace inferInstance
      Deleted.deletedComplexField inferInstance inferInstance deletedRepresentation := by
  letI : Nontrivial deletedSpace :=
    Module.finrank_pos_iff.mp (by rw [finrank_deletedSpace]; norm_num)
  letI : Nontrivial deletedRepresentation.asModule :=
    deletedRepresentation.asModuleEquiv.symm.injective.nontrivial
  letI : Module (MonoidAlgebra ℂ GroupType) deletedSpace :=
    Module.compHom deletedSpace
      (Representation.asAlgebraHom deletedRepresentation).toRingHom
  letI : IsScalarTower ℂ (MonoidAlgebra ℂ GroupType) deletedSpace :=
    IsScalarTower.of_algebraMap_smul fun c x => by
      change (Representation.asAlgebraHom deletedRepresentation)
        (algebraMap ℂ (MonoidAlgebra ℂ GroupType) c) x = c • x
      have h := (Representation.asAlgebraHom deletedRepresentation).commutes c
      simpa only [Module.algebraMap_end_apply] using
        congrArg (fun f : Module.End ℂ deletedSpace => f x) h
  apply (@Representation.irreducible_iff_isSimpleModule_asModule
    GroupType ℂ deletedSpace inferInstance Deleted.deletedComplexField
    inferInstance inferInstance deletedRepresentation).mpr
  change IsSimpleModule (MonoidAlgebra ℂ GroupType) deletedSpace
  apply (isSimpleModule_of_finrank_end_eq_one
    (k := ℂ) (R := MonoidAlgebra ℂ GroupType)
    (M := deletedSpace))
  calc
    finrank ℂ (Module.End (MonoidAlgebra ℂ GroupType)
        deletedSpace) =
        finrank ℂ
          (deletedRepresentation.IntertwiningMap deletedRepresentation) :=
      (LinearEquiv.finrank_eq
        (Representation.IntertwiningMap.equivAlgEnd
          deletedRepresentation).toLinearEquiv).symm
    _ = 1 := finrank_deletedSelfIntertwining

noncomputable abbrev tensorSpace : Type := deletedSpace ⊗[ℂ] deletedSpace

noncomputable abbrev tensorRepresentation :
    Representation ℂ GroupType tensorSpace :=
  deletedRepresentation.tprod deletedRepresentation

noncomputable local instance tensorSpaceAddCommGroup : AddCommGroup tensorSpace :=
  TensorProduct.addCommGroup (R := ℂ) (M := deletedSpace) (N := deletedSpace)

noncomputable abbrev trivialRepresentation :
    Representation ℂ GroupType ℂ :=
  Representation.trivial ℂ GroupType ℂ

theorem tensorCharacter (g : GroupType) :
    Deleted.complexCharacter (W := tensorSpace) tensorRepresentation g =
      ((fixCount g : ℂ) - 1) ^ 2 := by
  rw [Deleted.complexCharacter, Representation.character]
  change LinearMap.trace ℂ tensorSpace
      ((deletedRepresentation.tprod deletedRepresentation) g) = _
  rw [Representation.tprod_apply]
  change LinearMap.trace ℂ (deletedSpace ⊗[ℂ] deletedSpace)
      (TensorProduct.map (deletedRepresentation g) (deletedRepresentation g)) = _
  calc
    _ = LinearMap.trace ℂ deletedSpace (deletedRepresentation g) *
        LinearMap.trace ℂ deletedSpace (deletedRepresentation g) := by
      exact @LinearMap.trace_tensorProduct'
        ℂ Deleted.deletedComplexField.toCommRing
        deletedSpace inferInstance inferInstance
        deletedSpace inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        (deletedRepresentation g) (deletedRepresentation g)
    _ = ((fixCount g : ℂ) - 1) ^ 2 := by
      change
        Deleted.complexCharacter (W := deletedSpace) deletedRepresentation g *
            Deleted.complexCharacter (W := deletedSpace) deletedRepresentation g = _
      rw [deletedCharacter]
      ring

theorem trivialCharacter (g : GroupType) :
    Deleted.complexCharacter (W := ℂ) trivialRepresentation g = 1 := by
  rw [Deleted.complexCharacter, Representation.character]
  simp [Representation.isTrivial_def]

theorem finrank_tensorSelfIntertwining :
    finrank ℂ (tensorRepresentation.IntertwiningMap tensorRepresentation) = 4 := by
  have h := @Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    GroupType ℂ tensorSpace tensorSpace inferInstance Deleted.deletedComplexField
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    tensorRepresentation tensorRepresentation inferInstance groupCardInvertible
  change (Nat.card GroupType : ℂ)⁻¹ *
      ∑ g : GroupType,
        Deleted.complexCharacter (W := tensorSpace) tensorRepresentation g *
          Deleted.complexCharacter (W := tensorSpace) tensorRepresentation g⁻¹ =
      (finrank ℂ
        (tensorRepresentation.IntertwiningMap tensorRepresentation) : ℂ) at h
  simp_rw [tensorCharacter, fixCount_inv] at h
  have hsum :
      ∑ g : GroupType, (((fixCount g : ℂ) - 1) ^ 2) *
          ((fixCount g : ℂ) - 1) ^ 2 =
        4 * (Fintype.card GroupType : ℂ) := by
    convert sum_centered_four using 1
    all_goals ring_nf
  rw [hsum, Fintype.card_eq_nat_card, mul_comm (4 : ℂ),
    ← mul_assoc, inv_mul_cancel₀ (NeZero.ne (Nat.card GroupType : ℂ)), one_mul] at h
  exact_mod_cast h.symm

theorem finrank_trivialTensorIntertwining :
    finrank ℂ (trivialRepresentation.IntertwiningMap tensorRepresentation) = 1 := by
  have h := @Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    GroupType ℂ ℂ tensorSpace inferInstance Deleted.deletedComplexField
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    trivialRepresentation tensorRepresentation inferInstance groupCardInvertible
  change (Nat.card GroupType : ℂ)⁻¹ *
      ∑ g : GroupType,
        Deleted.complexCharacter (W := tensorSpace) tensorRepresentation g *
          Deleted.complexCharacter (W := ℂ) trivialRepresentation g⁻¹ =
      (finrank ℂ
        (trivialRepresentation.IntertwiningMap tensorRepresentation) : ℂ) at h
  simp_rw [tensorCharacter, trivialCharacter, mul_one] at h
  rw [sum_centered_two, Fintype.card_eq_nat_card,
    inv_mul_cancel₀ (NeZero.ne (Nat.card GroupType : ℂ))] at h
  exact_mod_cast h.symm

theorem finrank_deletedTensorIntertwining :
    finrank ℂ (deletedRepresentation.IntertwiningMap tensorRepresentation) = 1 := by
  have h := @Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    GroupType ℂ deletedSpace tensorSpace inferInstance Deleted.deletedComplexField
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    deletedRepresentation tensorRepresentation inferInstance groupCardInvertible
  change (Nat.card GroupType : ℂ)⁻¹ *
      ∑ g : GroupType,
        Deleted.complexCharacter (W := tensorSpace) tensorRepresentation g *
          Deleted.complexCharacter (W := deletedSpace) deletedRepresentation g⁻¹ =
      (finrank ℂ
        (deletedRepresentation.IntertwiningMap tensorRepresentation) : ℂ) at h
  simp_rw [tensorCharacter, deletedCharacter, fixCount_inv] at h
  have hsum :
      ∑ g : GroupType, (((fixCount g : ℂ) - 1) ^ 2) *
          ((fixCount g : ℂ) - 1) =
        (Fintype.card GroupType : ℂ) := by
    convert sum_centered_three using 1
    all_goals ring_nf
  rw [hsum, Fintype.card_eq_nat_card,
    inv_mul_cancel₀ (NeZero.ne (Nat.card GroupType : ℂ))] at h
  exact_mod_cast h.symm

local notation "R" => MonoidAlgebra ℂ GroupType

noncomputable local instance deletedGroupModule : Module R deletedSpace :=
  Module.compHom deletedSpace
    (Representation.asAlgebraHom deletedRepresentation).toRingHom

local instance deletedScalarTower : IsScalarTower ℂ R deletedSpace :=
  IsScalarTower.of_algebraMap_smul fun c x => by
    change (Representation.asAlgebraHom deletedRepresentation)
      (algebraMap ℂ R c) x = c • x
    have h := (Representation.asAlgebraHom deletedRepresentation).commutes c
    simpa only [Module.algebraMap_end_apply] using
      congrArg (fun f : Module.End ℂ deletedSpace => f x) h

noncomputable local instance trivialGroupModule : Module R ℂ :=
  Module.compHom ℂ
    (Representation.asAlgebraHom trivialRepresentation).toRingHom

local instance trivialScalarTower : IsScalarTower ℂ R ℂ :=
  IsScalarTower.of_algebraMap_smul fun c x => by
    change (Representation.asAlgebraHom trivialRepresentation)
      (algebraMap ℂ R c) x = c • x
    have h := (Representation.asAlgebraHom trivialRepresentation).commutes c
    simpa only [Module.algebraMap_end_apply] using
      congrArg (fun f : Module.End ℂ ℂ => f x) h

noncomputable local instance (priority := 2000) tensorGroupModule : Module R tensorSpace :=
  Module.compHom tensorSpace
    (Representation.asAlgebraHom tensorRepresentation).toRingHom

noncomputable local instance (priority := 3000) tensorGroupSMul : SMul R tensorSpace :=
  tensorGroupModule.toSMul

noncomputable local instance (priority := 2000) tensorScalarTower :
    @IsScalarTower ℂ R tensorSpace
      (inferInstance : SMul ℂ R)
      tensorGroupModule.toSMul
      (inferInstance : SMul ℂ tensorSpace) :=
  ⟨fun c r x => by
    change (Representation.asAlgebraHom tensorRepresentation (c • r)) x =
      c • (Representation.asAlgebraHom tensorRepresentation r) x
    rw [map_smul]
    rfl⟩

local instance deletedSimpleModule : IsSimpleModule R deletedSpace :=
  (@Representation.irreducible_iff_isSimpleModule_asModule
    GroupType ℂ deletedSpace inferInstance Deleted.deletedComplexField
    inferInstance inferInstance deletedRepresentation).mp
      deletedRepresentation_irreducible

local instance trivialSimpleModule : IsSimpleModule R ℂ :=
  isSimpleModule_of_finrank_eq_one (k := ℂ) (by simp)

theorem finrank_tensorEnd :
    finrank ℂ (Module.End R tensorSpace) = 4 := by
  calc
    finrank ℂ (Module.End R tensorSpace) =
        finrank ℂ
          (tensorRepresentation.IntertwiningMap tensorRepresentation) :=
      (LinearEquiv.finrank_eq
        (Representation.IntertwiningMap.equivAlgEnd
          tensorRepresentation).toLinearEquiv).symm
    _ = 4 := finrank_tensorSelfIntertwining

theorem two_le_tensor_isotypicComponents :
    2 ≤ (isotypicComponents R tensorSpace).ncard := by
  letI : Module.Finite R tensorSpace :=
    Module.Finite.of_restrictScalars_finite ℂ R tensorSpace
  have htrivPos :
      0 < finrank ℂ
        (trivialRepresentation.IntertwiningMap tensorRepresentation) := by
    rw [finrank_trivialTensorIntertwining]
    norm_num
  letI : Nontrivial
      (trivialRepresentation.IntertwiningMap tensorRepresentation) :=
    Module.nontrivial_of_finrank_pos htrivPos
  obtain ⟨f, hf⟩ := exists_ne
    (0 : trivialRepresentation.IntertwiningMap tensorRepresentation)
  let fR : ℂ →ₗ[R] tensorSpace :=
    Representation.IntertwiningMap.equivLinearMapAsModule
      trivialRepresentation tensorRepresentation f
  have hfR : fR ≠ 0 := by
    intro hzero
    let e := Representation.IntertwiningMap.equivLinearMapAsModule
      trivialRepresentation tensorRepresentation
    change e f = 0 at hzero
    have heq : e f = e 0 := by simpa only [map_zero] using hzero
    exact hf (e.injective heq)
  have hdeletedPos :
      0 < finrank ℂ
        (deletedRepresentation.IntertwiningMap tensorRepresentation) := by
    rw [finrank_deletedTensorIntertwining]
    norm_num
  letI : Nontrivial
      (deletedRepresentation.IntertwiningMap tensorRepresentation) :=
    Module.nontrivial_of_finrank_pos hdeletedPos
  obtain ⟨g, hg⟩ := exists_ne
    (0 : deletedRepresentation.IntertwiningMap tensorRepresentation)
  let gR : deletedSpace →ₗ[R] tensorSpace :=
    Representation.IntertwiningMap.equivLinearMapAsModule
      deletedRepresentation tensorRepresentation g
  have hgR : gR ≠ 0 := by
    intro hzero
    let e := Representation.IntertwiningMap.equivLinearMapAsModule
      deletedRepresentation tensorRepresentation
    change e g = 0 at hzero
    have heq : e g = e 0 := by simpa only [map_zero] using hzero
    exact hg (e.injective heq)
  have hne : ¬ Nonempty (ℂ ≃ₗ[R] deletedSpace) := by
    rintro ⟨e⟩
    have hfin := LinearEquiv.finrank_eq (e.restrictScalars ℂ)
    rw [finrank_deletedSpace] at hfin
    norm_num at hfin
  exact Isotypic.two_le_ncard_of_nonisomorphic_simple_maps
    (R₀ := R) (M := tensorSpace) (A := ℂ) (B := deletedSpace)
    fR hfR gR hgR hne

theorem tensor_isotypicComponents_ncard :
    (isotypicComponents R tensorSpace).ncard = 4 :=
  Isotypic.ncard_eq_four_of_end_finrank_and_two_components
    finrank_tensorEnd two_le_tensor_isotypicComponents

theorem m23_irrep_tensor_square_decomp :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G = 10200960 ∧
      IsSimpleGroup G ∧
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
          (ρ : Representation ℂ G V),
        finrank ℂ V = 22 ∧
        ρ.IsIrreducible ∧
        (@isotypicComponents (MonoidAlgebra ℂ G) (V ⊗[ℂ] V) _ _
          (Module.compHom (V ⊗[ℂ] V)
            (Representation.asAlgebraHom (ρ.tprod ρ)).toRingHom)).ncard = 4 := by
  refine ⟨GroupType, inferInstance, inferInstance, card_groupType,
    groupTypeIsSimple, deletedSpace, inferInstance, inferInstance,
    deletedRepresentation, finrank_deletedSpace,
    deletedRepresentation_irreducible, ?_⟩
  exact tensor_isotypicComponents_ncard

end Submission.Final
