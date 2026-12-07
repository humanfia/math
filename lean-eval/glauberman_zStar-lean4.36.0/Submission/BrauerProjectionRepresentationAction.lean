import Submission.InvolutionBrauerQuotient
import Submission.InducedModularCentralCharacter
import Submission.SubgroupConjugationTraceRestrictedAction

namespace Submission

open scoped BigOperators
open MulAction

noncomputable section

attribute [local instance] Fintype.ofFinite
local instance brauerProjectionRepresentationActionDecidableEq
    {α : Type*} : DecidableEq α := Classical.decEq α

theorem sum_eq_sum_fixedPoints_of_isPGroup_module
    {p : ℕ} {P α k M : Type*}
    [Group P] [MulAction P α] [Fintype α]
    [Fintype (fixedPoints P α)]
    [Field k] [CharP k p] [Fact p.Prime]
    [AddCommMonoid M] [Module k M]
    (hP : IsPGroup p P) (f : α → M)
    (hf : ∀ (q : P) (a : α), f (q • a) = f a) :
    ∑ a : α, f a = ∑ a : fixedPoints P α, f a := by
  have fiberCard (z : M) :
      (Nat.card {a : α // f a = z} : k) =
        Nat.card {a : fixedPoints P α // f a.1 = z} := by
    letI : MulAction P {a : α // f a = z} := {
      smul q a := ⟨q • a.1, (hf q a.1).trans a.2⟩
      one_smul a := Subtype.ext (one_smul P a.1)
      mul_smul q r a := Subtype.ext (mul_smul q r a.1) }
    let fixedFiberEquiv :
        fixedPoints P {a : α // f a = z} ≃
          {a : fixedPoints P α // f a.1 = z} := {
      toFun a :=
        ⟨⟨a.1.1, by
          rw [mem_fixedPoints]
          intro q
          exact congrArg Subtype.val ((mem_fixedPoints.mp a.2) q)⟩,
          a.1.2⟩
      invFun a :=
        ⟨⟨a.1.1, a.2⟩, by
          rw [mem_fixedPoints]
          intro q
          apply Subtype.ext
          exact (mem_fixedPoints.mp a.1.2) q⟩
      left_inv a := by ext; rfl
      right_inv a := by ext; rfl }
    calc
      (Nat.card {a : α // f a = z} : k) =
          Nat.card (fixedPoints P {a : α // f a = z}) :=
        CharP.natCast_eq_natCast' k p
          (hP.card_modEq_card_fixedPoints {a : α // f a = z})
      _ = Nat.card {a : fixedPoints P α // f a.1 = z} := by
        rw [Nat.card_congr fixedFiberEquiv]
  let values : Finset M := Finset.univ.image f
  calc
    ∑ a : α, f a =
        ∑ z ∈ values, ∑ a ∈ Finset.univ with f a = z, z := by
      symm
      rw [Finset.sum_fiberwise_of_maps_to'
        (fun a _ ↦ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        (fun z : M ↦ z)]
    _ = ∑ z ∈ values,
        ∑ a ∈ (Finset.univ : Finset (fixedPoints P α))
          with f a.1 = z, z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_const, Finset.sum_const,
        ← Fintype.card_subtype (fun a : α ↦ f a = z),
        ← Fintype.card_subtype
          (fun a : fixedPoints P α ↦ f a.1 = z)]
      simp only [← Nat.cast_smul_eq_nsmul k]
      simpa only [Nat.card_eq_fintype_card] using
        congrArg (fun n : k ↦ n • z) (fiberCard z)
    _ = ∑ a : fixedPoints P α, f a := by
      rw [Finset.sum_fiberwise_of_maps_to'
        (fun a _ ↦ Finset.mem_image.mpr
          ⟨a.1, Finset.mem_univ _, rfl⟩)
        (fun z : M ↦ z)]

local instance brauerProjectionRepresentationActionConjugation
    {G : Type*} [Group G] (Q : Subgroup G) : MulAction Q G :=
  MulAction.compHom G (ConjAct.toConjAct.toMonoidHom.comp Q.subtype)

private theorem brauerProjectionRepresentationAction_fixed_iff_mem_centralizer
    {G : Type*} [Group G] (Q : Subgroup G) (g : G) :
    g ∈ fixedPoints Q G ↔ g ∈ Subgroup.centralizer (Q : Set G) := by
  rw [mem_fixedPoints, Subgroup.mem_centralizer_iff]
  constructor
  · intro h q hq
    exact (mul_inv_eq_iff_eq_mul).mp (h ⟨q, hq⟩)
  · intro h q
    change (q : G) * g * (q : G)⁻¹ = g
    rw [h q q.property, mul_assoc, mul_inv_cancel, mul_one]

theorem representationGroupAlgebraActionOf_eq_brauerProjection_of_subgroup_trivial
    {G : Type*} {V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module BrauerField V]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (ρ : Representation BrauerField G V)
    (htrivial : ∀ q : Q, ρ (q : G) = 1)
    (x : brauerFixedSubalgebra Q) :
    representationGroupAlgebraActionOf ρ x.1 =
      representationGroupAlgebraActionOf
        (ρ.comp (Subgroup.centralizer (Q : Set G)).subtype)
        (brauerHomomorphism Q hQ x) := by
  apply LinearMap.ext
  intro v
  rw [representationGroupAlgebraActionOf_apply_eq_sum,
    representationGroupAlgebraActionOf_apply_eq_sum]
  let summand : G → V := fun g ↦ x.1.coeff g • ρ g v
  have hsummand (q : Q) (g : G) : summand (q • g) = summand g := by
    dsimp only [summand]
    change x.1.coeff ((q : G) * g * (q : G)⁻¹) •
        ρ ((q : G) * g * (q : G)⁻¹) v =
      x.1.coeff g • ρ g v
    rw [brauerFixedSubalgebra_coeff_conj Q x q g]
    congr 1
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      htrivial q]
    have htrivialInv : ρ (q : G)⁻¹ = 1 := by
      simpa using htrivial q⁻¹
    rw [htrivialInv]
    rfl
  change (∑ g : G, summand g) = _
  rw [sum_eq_sum_fixedPoints_of_isPGroup_module
    (k := BrauerField) (M := V) hQ summand hsummand]
  let fixedEquiv : fixedPoints Q G ≃
      Subgroup.centralizer (Q : Set G) := {
    toFun g :=
      ⟨g.1,
        (brauerProjectionRepresentationAction_fixed_iff_mem_centralizer
          Q g.1).mp g.2⟩
    invFun c :=
      ⟨c.1,
        (brauerProjectionRepresentationAction_fixed_iff_mem_centralizer
          Q c.1).mpr c.2⟩
    left_inv g := by ext; rfl
    right_inv c := by ext; rfl }
  apply Fintype.sum_equiv fixedEquiv
  intro g
  change x.1.coeff g.1 • ρ g.1 v =
    (brauerHomomorphism Q hQ x).coeff (fixedEquiv g) •
      ρ (fixedEquiv g : G) v
  change x.1.coeff g.1 • ρ g.1 v =
    (brauerProjection Q x).coeff (fixedEquiv g) •
      ρ (fixedEquiv g : G) v
  rw [brauerProjection_coeff]
  rfl

theorem modularGroupAlgebraAction_eq_brauerHomomorphismCenter_of_subgroup_trivial
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (φ : BrauerIrrep G)
    (htrivial : ∀ q : Q, FDRep.ρ φ.rep (q : G) = 1)
    (z : ModularGroupAlgebraCenter G) :
    modularGroupAlgebraAction φ z.1 =
      modularSubgroupGroupAlgebraAction
        (Subgroup.centralizer (Q : Set G)) φ
        (brauerHomomorphismCenter Q hQ z).1 := by
  change representationGroupAlgebraActionOf (FDRep.ρ φ.rep) z.1 =
    representationGroupAlgebraActionOf
      ((FDRep.ρ φ.rep).comp
        (Subgroup.centralizer (Q : Set G)).subtype)
      (brauerHomomorphism Q hQ (modularCenterToBrauerFixed Q z))
  exact
    representationGroupAlgebraActionOf_eq_brauerProjection_of_subgroup_trivial
      Q hQ (FDRep.ρ φ.rep) htrivial (modularCenterToBrauerFixed Q z)

private theorem brauerProjectionRepresentationAction_irrep_nontrivial
    {G : Type*} [Group G] (φ : BrauerIrrep G) : Nontrivial φ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ φ.rep) :=
    IrrepIndex.rep_isIrreducible φ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton φ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ φ.rep))
  apply le_antisymm bot_le
  intro v _
  exact Subsingleton.elim v 0

theorem modularCentralCharacter_eq_of_brauerHomomorphismCenter_eq_of_subgroup_trivial
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (φ : BrauerIrrep G)
    (htrivial : ∀ q : Q, FDRep.ρ φ.rep (q : G) = 1)
    (z w : ModularGroupAlgebraCenter G)
    (hbrauer : brauerHomomorphismCenter Q hQ z =
      brauerHomomorphismCenter Q hQ w) :
    modularCentralCharacter φ z = modularCentralCharacter φ w := by
  have hz :=
    modularGroupAlgebraAction_eq_brauerHomomorphismCenter_of_subgroup_trivial
      Q hQ φ htrivial z
  have hw :=
    modularGroupAlgebraAction_eq_brauerHomomorphismCenter_of_subgroup_trivial
      Q hQ φ htrivial w
  rw [hbrauer] at hz
  have haction : modularGroupAlgebraAction φ z.1 =
      modularGroupAlgebraAction φ w.1 := hz.trans hw.symm
  rw [modularGroupAlgebraAction_center_eq_smul_one,
    modularGroupAlgebraAction_center_eq_smul_one] at haction
  letI : Nontrivial φ.rep :=
    brauerProjectionRepresentationAction_irrep_nontrivial φ
  apply (algebraMap BrauerField (Module.End BrauerField φ.rep)).injective
  simpa [Algebra.smul_def] using haction

theorem modularCentralCharacter_eq_zero_of_brauerHomomorphismCenter_eq_zero
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q)
    (φ : BrauerIrrep G)
    (htrivial : ∀ q : Q, FDRep.ρ φ.rep (q : G) = 1)
    (z : ModularGroupAlgebraCenter G)
    (hbrauer : brauerHomomorphismCenter Q hQ z = 0) :
    modularCentralCharacter φ z = 0 := by
  calc
    modularCentralCharacter φ z = modularCentralCharacter φ 0 :=
      modularCentralCharacter_eq_of_brauerHomomorphismCenter_eq_of_subgroup_trivial
        Q hQ φ htrivial z 0 (by simpa using hbrauer)
    _ = 0 := map_zero (modularCentralCharacter φ)

end

end Submission
