import Submission.OrdinaryCharacterTransport

namespace Submission

open CategoryTheory
open scoped BigOperators

noncomputable section

attribute [local instance] Fintype.ofFinite

local instance {α : Type*} : DecidableEq α := Classical.decEq α
local instance (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def ordinaryTwoAdicGroupAlgebraComplexification
    (G : Type*) [Group G] :
    MonoidAlgebra OrdinaryTwoAdicField G →+* MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G
    brauerWittAlgebraicClosureEquivComplex.toRingHom

theorem ordinaryTwoAdicGroupAlgebraComplexification_injective
    (G : Type*) [Group G] :
    Function.Injective (ordinaryTwoAdicGroupAlgebraComplexification G) := by
  intro x y hxy
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  apply brauerWittAlgebraicClosureEquivComplex.injective
  have hcoeff := congrArg (fun z : MonoidAlgebra ℂ G ↦ z.coeff g) hxy
  simpa [ordinaryTwoAdicGroupAlgebraComplexification,
    MonoidAlgebra.coeff_mapRingHom] using hcoeff

noncomputable def ordinaryTwoAdicGroupAlgebraAction
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    MonoidAlgebra OrdinaryTwoAdicField G →+*
      Module.End ℂ χ.rep :=
  (representationGroupAlgebraAction χ.rep).toRingHom.comp
    (ordinaryTwoAdicGroupAlgebraComplexification G)

def IsOrdinaryPrimitiveCentralIdempotent
    {G : Type*} [Group G]
    (e : MonoidAlgebra OrdinaryTwoAdicField G) : Prop :=
  IsIdempotentElem e ∧
    (∀ z, e * z = z * e) ∧
    e ≠ 0 ∧
    ∀ f, IsIdempotentElem f → (∀ z, f * z = z * f) →
      f * e = f → f = 0 ∨ f = e

noncomputable def ordinaryPrimitiveIdempotent
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    MonoidAlgebra OrdinaryTwoAdicField G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g : G ↦
    (Nat.card G : OrdinaryTwoAdicField)⁻¹ *
      ordinaryCharacterTwoAdic χ 1 *
      ordinaryCharacterTwoAdic χ g⁻¹)

@[simp]
theorem ordinaryPrimitiveIdempotent_coeff
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) (g : G) :
    (ordinaryPrimitiveIdempotent χ).coeff g =
      (Nat.card G : OrdinaryTwoAdicField)⁻¹ *
        ordinaryCharacterTwoAdic χ 1 *
        ordinaryCharacterTwoAdic χ g⁻¹ := by
  classical
  change (Finsupp.equivFunOnFinite.symm (fun x : G ↦
    (Nat.card G : OrdinaryTwoAdicField)⁻¹ *
      ordinaryCharacterTwoAdic χ 1 *
      ordinaryCharacterTwoAdic χ x⁻¹)) g = _
  simpa only [Finsupp.equivFunOnFinite_apply] using congrFun
    ((Finsupp.equivFunOnFinite (α := G) (M := OrdinaryTwoAdicField)).apply_symm_apply _)
    g

private noncomputable def ordinaryComplexPrimitiveIdempotent
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    MonoidAlgebra ℂ G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g : G ↦
    (Nat.card G : ℂ)⁻¹ * χ.character 1 * χ.character g⁻¹)

@[simp]
private theorem ordinaryComplexPrimitiveIdempotent_coeff
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) (g : G) :
    (ordinaryComplexPrimitiveIdempotent χ).coeff g =
      (Nat.card G : ℂ)⁻¹ * χ.character 1 * χ.character g⁻¹ := by
  classical
  change (Finsupp.equivFunOnFinite.symm (fun x : G ↦
    (Nat.card G : ℂ)⁻¹ * χ.character 1 * χ.character x⁻¹)) g = _
  simpa only [Finsupp.equivFunOnFinite_apply] using congrFun
    ((Finsupp.equivFunOnFinite (α := G) (M := ℂ)).apply_symm_apply _)
    g

theorem ordinaryTwoAdicGroupAlgebraComplexification_primitiveIdempotent
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    ordinaryTwoAdicGroupAlgebraComplexification G
        (ordinaryPrimitiveIdempotent χ) =
      ordinaryComplexPrimitiveIdempotent χ := by
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  rw [ordinaryComplexPrimitiveIdempotent_coeff]
  simp [ordinaryTwoAdicGroupAlgebraComplexification,
    MonoidAlgebra.coeff_mapRingHom]

private theorem ordinaryPrimitiveIdempotent_commutes_single
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (g : G) (r : OrdinaryTwoAdicField) :
    ordinaryPrimitiveIdempotent χ * MonoidAlgebra.single g r =
      MonoidAlgebra.single g r * ordinaryPrimitiveIdempotent χ := by
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro x
  rw [MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply]
  simp only [ordinaryPrimitiveIdempotent_coeff]
  have hchar := ordinaryCharacterTwoAdic_conj χ (x⁻¹ * g) g
  have hinvLeft : (x * g⁻¹)⁻¹ = g * x⁻¹ := by group
  have hinvRight : (g⁻¹ * x)⁻¹ = x⁻¹ * g := by group
  rw [hinvLeft, hinvRight]
  have hchar' : ordinaryCharacterTwoAdic χ (g * x⁻¹) =
      ordinaryCharacterTwoAdic χ (x⁻¹ * g) := by
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using hchar
  rw [hchar', mul_comm]

theorem ordinaryPrimitiveIdempotent_central
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    ∀ z : MonoidAlgebra OrdinaryTwoAdicField G,
      ordinaryPrimitiveIdempotent χ * z =
        z * ordinaryPrimitiveIdempotent χ := by
  intro z
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add left right hleft hright => simp [mul_add, add_mul, hleft, hright]
  | single g r => exact ordinaryPrimitiveIdempotent_commutes_single χ g r

private theorem complexCentral_coeff_conj
    {G : Type*} [Group G] {z : MonoidAlgebra ℂ G}
    (hz : ∀ a, z * a = a * z) (g a : G) :
    z.coeff (a * g * a⁻¹) = z.coeff g := by
  have hcoeff := congrArg (fun x : MonoidAlgebra ℂ G ↦ x.coeff (a * g))
    (hz (MonoidAlgebra.single a 1))
  simpa [MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply, mul_assoc] using hcoeff

private noncomputable def conjugacyClassRepresentative
    {G : Type*} [Group G] (c : ConjClasses G) : G :=
  Classical.choose (ConjClasses.exists_rep c)

private theorem conjugacyClassRepresentative_mk
    {G : Type*} [Group G] (c : ConjClasses G) :
    ConjClasses.mk (conjugacyClassRepresentative c) = c :=
  Classical.choose_spec (ConjClasses.exists_rep c)

private noncomputable def complexCentralCoefficientClassFunction
    {G : Type*} [Group G] [Finite G]
    (z : MonoidAlgebra ℂ G) (_hz : ∀ a, z * a = a * z) :
    Representation.ClassFunction G :=
  fun c ↦ (Nat.card G : ℂ) *
    z.coeff (conjugacyClassRepresentative c)⁻¹

private theorem complexCentralCoefficientClassFunction_mk
    {G : Type*} [Group G] [Finite G]
    (z : MonoidAlgebra ℂ G) (hz : ∀ a, z * a = a * z) (g : G) :
    complexCentralCoefficientClassFunction z hz (ConjClasses.mk g) =
      (Nat.card G : ℂ) * z.coeff g⁻¹ := by
  dsimp only [complexCentralCoefficientClassFunction]
  have hclass : ConjClasses.mk
      (conjugacyClassRepresentative (ConjClasses.mk g)) =
      ConjClasses.mk g :=
    conjugacyClassRepresentative_mk (ConjClasses.mk g)
  obtain ⟨a, ha⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
  have hainv :
      a * (conjugacyClassRepresentative (ConjClasses.mk g))⁻¹ * a⁻¹ =
        g⁻¹ := by
    calc
      a * (conjugacyClassRepresentative (ConjClasses.mk g))⁻¹ * a⁻¹ =
          (a * conjugacyClassRepresentative (ConjClasses.mk g) * a⁻¹)⁻¹ := by
            group
      _ = g⁻¹ := congrArg Inv.inv ha
  have hcoeff := complexCentral_coeff_conj hz
    (conjugacyClassRepresentative (ConjClasses.mk g))⁻¹ a
  calc
    (Nat.card G : ℂ) *
        z.coeff (conjugacyClassRepresentative (ConjClasses.mk g))⁻¹ =
      (Nat.card G : ℂ) *
        z.coeff (a *
          (conjugacyClassRepresentative (ConjClasses.mk g))⁻¹ * a⁻¹) := by
            rw [hcoeff]
    _ = (Nat.card G : ℂ) * z.coeff g⁻¹ := by rw [hainv]

private theorem representationGroupAlgebraAction_trace_complex
    {G : Type*} [Group G] [Finite G] (V : FDRep ℂ G)
    (a : MonoidAlgebra ℂ G) :
    LinearMap.trace ℂ V (representationGroupAlgebraAction V a) =
      ∑ g : G, a.coeff g * V.character g := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      classical
      simp only [MonoidAlgebra.of_apply, representationGroupAlgebraAction,
        Representation.asAlgebraHom_single, one_smul, FDRep.character,
        MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  | add left right hleft hright =>
      rw [map_add, map_add, hleft, hright]
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul,
        Finset.sum_add_distrib]
  | smul r element helement =>
      rw [map_smul, map_smul]
      change r * (LinearMap.trace ℂ V)
          (representationGroupAlgebraAction V element) = _
      rw [helement, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      simp [smul_eq_mul, mul_assoc]

private theorem complexCentralCoefficientClassFunction_inner_eq_trace
    {G : Type*} [Group G] [Finite G]
    (z : MonoidAlgebra ℂ G) (hz : ∀ a, z * a = a * z)
    (χ : OrdinaryIrrep G) :
    Representation.classFunctionInner
        (complexCentralCoefficientClassFunction z hz)
        (ordinaryIrrepFamily G χ) =
      LinearMap.trace ℂ χ.rep
        (representationGroupAlgebraAction χ.rep z) := by
  classical
  rw [Representation.classFunctionInner,
    representationGroupAlgebraAction_trace_complex]
  simp_rw [complexCentralCoefficientClassFunction_mk]
  simp_rw [← OrdinaryIrrep.character_eq_family χ]
  simp_rw [← ordinaryCharacter_inv χ]
  let inversion : G ≃ G := Equiv.inv G
  have hreindex :
      ∑ g : G, z.coeff g⁻¹ * χ.character g⁻¹ =
        ∑ g : G, z.coeff g * χ.character g := by
    simpa only [inversion, Equiv.inv_apply] using
      (Equiv.sum_comp inversion
        (fun g : G ↦ z.coeff g * χ.character g))
  change (Nat.card G : ℂ)⁻¹ *
      ∑ x : G, (Nat.card G : ℂ) * z.coeff x⁻¹ * χ.character x⁻¹ =
    ∑ g : G, z.coeff g * χ.character g
  calc
    (Nat.card G : ℂ)⁻¹ *
        ∑ x : G, (Nat.card G : ℂ) * z.coeff x⁻¹ * χ.character x⁻¹ =
      (Nat.card G : ℂ)⁻¹ * ((Nat.card G : ℂ) *
        ∑ x : G, z.coeff x⁻¹ * χ.character x⁻¹) := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = (Nat.card G : ℂ)⁻¹ * ((Nat.card G : ℂ) *
        ∑ x : G, z.coeff x * χ.character x) := by rw [hreindex]
    _ = ∑ x : G, z.coeff x * χ.character x := by
      have hcard : (Nat.card G : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := G)).ne'
      field_simp

private theorem complexCentral_eq_zero_of_actions_eq_zero
    {G : Type*} [Group G] [Finite G]
    (z : MonoidAlgebra ℂ G) (hz : ∀ a, z * a = a * z)
    (haction : ∀ χ : OrdinaryIrrep G,
      representationGroupAlgebraAction χ.rep z = 0) :
    z = 0 := by
  classical
  let coefficientFunction := complexCentralCoefficientClassFunction z hz
  have hinner (χ : OrdinaryIrrep G) :
      Representation.classFunctionInner coefficientFunction
          (ordinaryIrrepFamily G χ) = 0 := by
    rw [complexCentralCoefficientClassFunction_inner_eq_trace]
    rw [haction χ, map_zero]
  have hexpand := Representation.completeFamily_sum_inner_smul_eq
    (ordinaryIrrepFamily_complete G) coefficientFunction
  simp_rw [hinner] at hexpand
  simp only [zero_smul, Finset.sum_const_zero] at hexpand
  have hfunction : coefficientFunction = 0 := hexpand.symm
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  have hg := congrFun hfunction (ConjClasses.mk g⁻¹)
  change complexCentralCoefficientClassFunction z hz
    (ConjClasses.mk g⁻¹) = 0 at hg
  rw [complexCentralCoefficientClassFunction_mk] at hg
  simp only [inv_inv] at hg
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G)).ne'
  simpa using (mul_eq_zero.mp hg).resolve_left hcard

private theorem ordinaryIrrep_rep_nontrivial_for_idempotent
    {G : Type*} [Group G] (χ : OrdinaryIrrep G) : Nontrivial χ.rep := by
  letI : Representation.IsIrreducible (FDRep.ρ χ.rep) :=
    IrrepIndex.rep_isIrreducible χ
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  letI : Subsingleton χ.rep := hsub
  apply bot_ne_top (α := Subrepresentation (FDRep.ρ χ.rep))
  apply le_antisymm bot_le
  intro v _
  change v = 0
  exact Subsingleton.elim _ _

private theorem representationGroupAlgebraAction_eq_smul_one_of_central
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (z : MonoidAlgebra ℂ G) (hz : ∀ a, z * a = a * z) :
    ∃ scalar : ℂ,
      representationGroupAlgebraAction χ.rep z = scalar • 1 := by
  let ρ := FDRep.ρ χ.rep
  letI : Representation.IsIrreducible ρ :=
    IrrepIndex.rep_isIrreducible χ
  have hzCenter : z ∈ Submonoid.center (MonoidAlgebra ℂ G) := by
    rw [Submonoid.mem_center_iff]
    exact fun a ↦ (hz a).symm
  let f := Representation.IntertwiningMap.centralAlgebraMul ρ hzCenter
  obtain ⟨scalar, hscalar⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective f
  refine ⟨scalar, ?_⟩
  have hlinear :
      ((algebraMap ℂ (Representation.IntertwiningMap ρ ρ) scalar :
        Representation.IntertwiningMap ρ ρ) :
          Module.End ℂ χ.rep) =
        (f : Module.End ℂ χ.rep) := by
    simpa using congrArg
      (fun h : Representation.IntertwiningMap ρ ρ ↦
        (h : Module.End ℂ χ.rep)) hscalar
  calc
    representationGroupAlgebraAction χ.rep z =
        (f : Module.End ℂ χ.rep) := rfl
    _ = ((algebraMap ℂ (Representation.IntertwiningMap ρ ρ) scalar :
          Representation.IntertwiningMap ρ ρ) :
            Module.End ℂ χ.rep) := hlinear.symm
    _ = scalar • (1 : Module.End ℂ χ.rep) := by
      ext v
      simp [Representation.IntertwiningMap.algebraMap_apply,
        LinearMap.smul_apply]

private theorem ordinaryComplexPrimitiveIdempotent_central
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    ∀ z : MonoidAlgebra ℂ G,
      ordinaryComplexPrimitiveIdempotent χ * z =
        z * ordinaryComplexPrimitiveIdempotent χ := by
  rw [← ordinaryTwoAdicGroupAlgebraComplexification_primitiveIdempotent χ]
  exact monoidAlgebra_mapRingHom_central
    brauerWittAlgebraicClosureEquivComplex.toRingHom
    (ordinaryPrimitiveIdempotent χ)
    (ordinaryPrimitiveIdempotent_central χ)

private theorem ordinaryComplexPrimitiveIdempotent_trace
    {G : Type*} [Group G] [Finite G]
    (χ ψ : OrdinaryIrrep G) :
    LinearMap.trace ℂ ψ.rep
        (representationGroupAlgebraAction ψ.rep
          (ordinaryComplexPrimitiveIdempotent χ)) =
      if Nonempty (ψ.rep ≅ χ.rep) then χ.character 1 else 0 := by
  classical
  rw [representationGroupAlgebraAction_trace_complex]
  simp_rw [ordinaryComplexPrimitiveIdempotent_coeff]
  have horth := congrArg brauerWittAlgebraicClosureEquivComplex
    (ordinaryCharacterTwoAdic_orthogonality ψ χ)
  simp only [map_mul, map_inv₀, map_sum,
    ordinaryCharacterTwoAdic_map_complex,
    map_natCast] at horth
  have horth' :
      (Nat.card G : ℂ)⁻¹ *
          ∑ g : G, ψ.character g * χ.character g⁻¹ =
        if Nonempty (ψ.rep ≅ χ.rep) then 1 else 0 := by
    split <;> simp_all
  calc
    ∑ g : G,
        ((Nat.card G : ℂ)⁻¹ * χ.character 1 * χ.character g⁻¹) *
          ψ.character g =
      χ.character 1 * ((Nat.card G : ℂ)⁻¹ *
        ∑ g : G, ψ.character g * χ.character g⁻¹) := by
          conv_rhs => rw [← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          ring
    _ = χ.character 1 *
        (if Nonempty (ψ.rep ≅ χ.rep) then 1 else 0) := by rw [horth']
    _ = if Nonempty (ψ.rep ≅ χ.rep) then χ.character 1 else 0 := by
      split <;> simp

theorem ordinaryPrimitiveIdempotent_action
    {G : Type*} [Group G] [Finite G]
    (χ ψ : OrdinaryIrrep G) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (ordinaryPrimitiveIdempotent χ) =
      if Nonempty (ψ.rep ≅ χ.rep) then 1 else 0 := by
  classical
  letI : Nontrivial ψ.rep :=
    ordinaryIrrep_rep_nontrivial_for_idempotent ψ
  change representationGroupAlgebraAction ψ.rep
      (ordinaryTwoAdicGroupAlgebraComplexification G
        (ordinaryPrimitiveIdempotent χ)) = _
  rw [ordinaryTwoAdicGroupAlgebraComplexification_primitiveIdempotent]
  obtain ⟨scalar, hscalar⟩ :=
    representationGroupAlgebraAction_eq_smul_one_of_central ψ
      (ordinaryComplexPrimitiveIdempotent χ)
      (ordinaryComplexPrimitiveIdempotent_central χ)
  have htraceScalar := congrArg (LinearMap.trace ℂ ψ.rep) hscalar
  rw [map_smul, LinearMap.trace_one] at htraceScalar
  have htraceScalar' :
      LinearMap.trace ℂ ψ.rep
          (representationGroupAlgebraAction ψ.rep
            (ordinaryComplexPrimitiveIdempotent χ)) =
        scalar * ψ.character 1 := by
    simpa [OrdinaryIrrep.character, FDRep.char_one, smul_eq_mul] using
      htraceScalar
  rw [ordinaryComplexPrimitiveIdempotent_trace χ ψ] at htraceScalar'
  by_cases hiso : Nonempty (ψ.rep ≅ χ.rep)
  · rw [if_pos hiso] at htraceScalar' ⊢
    have hcharacters := congrFun (FDRep.char_iso hiso.some) 1
    have hcharacters' : ψ.character 1 = χ.character 1 := by
      simpa [OrdinaryIrrep.character] using hcharacters
    have hdegree : ψ.character 1 ≠ 0 := by
      rw [OrdinaryIrrep.character, FDRep.char_one]
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ ψ.rep).ne'
    have hscalarOne : scalar = 1 := by
      apply mul_right_cancel₀ hdegree
      calc
        scalar * ψ.character 1 = χ.character 1 := htraceScalar'.symm
        _ = 1 * ψ.character 1 := by rw [one_mul, hcharacters']
    simpa [hscalarOne] using hscalar
  · rw [if_neg hiso] at htraceScalar' ⊢
    have hdegree : ψ.character 1 ≠ 0 := by
      rw [OrdinaryIrrep.character, FDRep.char_one]
      exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℂ ψ.rep).ne'
    have hscalarZero : scalar = 0 :=
      (mul_eq_zero.mp htraceScalar'.symm).resolve_right hdegree
    simpa [hscalarZero] using hscalar

private theorem ordinaryTwoAdicCentral_eq_zero_of_actions_eq_zero
    {G : Type*} [Group G] [Finite G]
    (z : MonoidAlgebra OrdinaryTwoAdicField G)
    (hz : ∀ a, z * a = a * z)
    (haction : ∀ χ : OrdinaryIrrep G,
      ordinaryTwoAdicGroupAlgebraAction χ z = 0) :
    z = 0 := by
  apply ordinaryTwoAdicGroupAlgebraComplexification_injective G
  rw [map_zero]
  apply complexCentral_eq_zero_of_actions_eq_zero
  · exact monoidAlgebra_mapRingHom_central
      brauerWittAlgebraicClosureEquivComplex.toRingHom z hz
  · intro χ
    exact haction χ

theorem ordinaryTwoAdicCentral_ext
    {G : Type*} [Group G] [Finite G]
    {x y : MonoidAlgebra OrdinaryTwoAdicField G}
    (hx : ∀ z, x * z = z * x) (hy : ∀ z, y * z = z * y)
    (haction : ∀ χ : OrdinaryIrrep G,
      ordinaryTwoAdicGroupAlgebraAction χ x =
        ordinaryTwoAdicGroupAlgebraAction χ y) :
    x = y := by
  apply sub_eq_zero.mp
  apply ordinaryTwoAdicCentral_eq_zero_of_actions_eq_zero (x - y)
  · intro z
    rw [sub_mul, mul_sub, hx z, hy z]
  · intro χ
    rw [map_sub, haction χ, sub_self]

theorem ordinaryPrimitiveIdempotent_isIdempotent
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    IsIdempotentElem (ordinaryPrimitiveIdempotent χ) := by
  let e := ordinaryPrimitiveIdempotent χ
  have hecentral : ∀ z, e * z = z * e :=
    ordinaryPrimitiveIdempotent_central χ
  have hdcentral : ∀ z, (e * e - e) * z = z * (e * e - e) := by
    intro z
    rw [sub_mul, mul_sub]
    calc
      e * e * z - e * z = e * (e * z) - e * z := by rw [mul_assoc]
      _ = e * (z * e) - e * z := by rw [hecentral z]
      _ = (e * z) * e - e * z := by rw [mul_assoc]
      _ = (z * e) * e - z * e := by rw [hecentral z]
      _ = z * (e * e) - z * e := by rw [mul_assoc]
  have hdaction : ∀ ψ : OrdinaryIrrep G,
      ordinaryTwoAdicGroupAlgebraAction ψ (e * e - e) = 0 := by
    intro ψ
    rw [map_sub, map_mul]
    dsimp only [e]
    rw [ordinaryPrimitiveIdempotent_action χ ψ]
    split <;> simp
  have hzero := ordinaryTwoAdicCentral_eq_zero_of_actions_eq_zero
    (e * e - e) hdcentral hdaction
  exact sub_eq_zero.mp hzero

private theorem ordinaryPrimitiveIdempotent_ne_zero
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    ordinaryPrimitiveIdempotent χ ≠ 0 := by
  letI : Nontrivial χ.rep :=
    ordinaryIrrep_rep_nontrivial_for_idempotent χ
  intro hzero
  have haction := ordinaryPrimitiveIdempotent_action χ χ
  rw [hzero, map_zero, if_pos ⟨Iso.refl χ.rep⟩] at haction
  exact (zero_ne_one : (0 : Module.End ℂ χ.rep) ≠ 1) haction

private theorem ordinaryTwoAdicGroupAlgebraAction_eq_zero_or_one
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (z : MonoidAlgebra OrdinaryTwoAdicField G)
    (hzIdem : IsIdempotentElem z)
    (hzCentral : ∀ a, z * a = a * z) :
    ordinaryTwoAdicGroupAlgebraAction χ z = 0 ∨
      ordinaryTwoAdicGroupAlgebraAction χ z = 1 := by
  letI : Nontrivial χ.rep :=
    ordinaryIrrep_rep_nontrivial_for_idempotent χ
  have hzComplexCentral : ∀ a : MonoidAlgebra ℂ G,
      ordinaryTwoAdicGroupAlgebraComplexification G z * a =
        a * ordinaryTwoAdicGroupAlgebraComplexification G z :=
    monoidAlgebra_mapRingHom_central
      brauerWittAlgebraicClosureEquivComplex.toRingHom z hzCentral
  obtain ⟨scalar, hscalar⟩ :=
    representationGroupAlgebraAction_eq_smul_one_of_central χ
      (ordinaryTwoAdicGroupAlgebraComplexification G z) hzComplexCentral
  have hactionIdem :
      ordinaryTwoAdicGroupAlgebraAction χ z *
          ordinaryTwoAdicGroupAlgebraAction χ z =
        ordinaryTwoAdicGroupAlgebraAction χ z := by
    rw [← map_mul, hzIdem.eq]
  have hscalarIdem : scalar * scalar = scalar := by
    change representationGroupAlgebraAction χ.rep
        (ordinaryTwoAdicGroupAlgebraComplexification G z) *
        representationGroupAlgebraAction χ.rep
          (ordinaryTwoAdicGroupAlgebraComplexification G z) =
      representationGroupAlgebraAction χ.rep
        (ordinaryTwoAdicGroupAlgebraComplexification G z) at hactionIdem
    rw [hscalar] at hactionIdem
    apply (smul_left_injective ℂ
      (M := Module.End ℂ χ.rep) one_ne_zero)
    simpa [mul_smul] using hactionIdem
  have hfactor : scalar * (scalar - 1) = 0 := by
    rw [mul_sub, mul_one, hscalarIdem, sub_self]
  rcases mul_eq_zero.mp hfactor with hzero | hone
  · left
    simpa [ordinaryTwoAdicGroupAlgebraAction, hzero] using hscalar
  · right
    have hscalarOne : scalar = 1 := sub_eq_zero.mp hone
    simpa [ordinaryTwoAdicGroupAlgebraAction, hscalarOne] using hscalar

theorem ordinaryTwoAdicCentralIdempotent_action_eq_zero_or_one
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G)
    (z : MonoidAlgebra OrdinaryTwoAdicField G)
    (hzIdem : IsIdempotentElem z)
    (hzCentral : ∀ a, z * a = a * z) :
    ordinaryTwoAdicGroupAlgebraAction χ z = 0 ∨
      ordinaryTwoAdicGroupAlgebraAction χ z = 1 :=
  ordinaryTwoAdicGroupAlgebraAction_eq_zero_or_one χ z hzIdem hzCentral

private theorem ordinaryIrrep_eq_of_rep_iso
    {G : Type*} [Group G] {χ ψ : OrdinaryIrrep G}
    (hiso : Nonempty (χ.rep ≅ ψ.rep)) : χ = ψ := by
  rw [← IrrepIndex.mk_rep χ, ← IrrepIndex.mk_rep ψ]
  apply Quotient.sound
  exact hiso

theorem ordinaryPrimitiveIdempotent_action_eq_one_iff
    {G : Type*} [Group G] [Finite G]
    (χ ψ : OrdinaryIrrep G) :
    ordinaryTwoAdicGroupAlgebraAction ψ
        (ordinaryPrimitiveIdempotent χ) = 1 ↔
      ψ = χ := by
  letI : Nontrivial ψ.rep :=
    ordinaryIrrep_rep_nontrivial_for_idempotent ψ
  have hiso : Nonempty (ψ.rep ≅ χ.rep) ↔ ψ = χ := by
    constructor
    · exact ordinaryIrrep_eq_of_rep_iso
    · rintro rfl
      exact ⟨Iso.refl _⟩
  rw [ordinaryPrimitiveIdempotent_action]
  simp [hiso]

theorem ordinaryPrimitiveIdempotent_primitive
    {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrrep G) :
    IsOrdinaryPrimitiveCentralIdempotent
      (ordinaryPrimitiveIdempotent χ) := by
  let e := ordinaryPrimitiveIdempotent χ
  have heIdem : IsIdempotentElem e :=
    ordinaryPrimitiveIdempotent_isIdempotent χ
  have heCentral : ∀ z, e * z = z * e :=
    ordinaryPrimitiveIdempotent_central χ
  refine ⟨heIdem, heCentral, ordinaryPrimitiveIdempotent_ne_zero χ, ?_⟩
  intro f hfIdem hfCentral hfe
  rcases ordinaryTwoAdicGroupAlgebraAction_eq_zero_or_one
    χ f hfIdem hfCentral with hfAction | hfAction
  · left
    apply ordinaryTwoAdicCentral_eq_zero_of_actions_eq_zero f hfCentral
    intro ψ
    by_cases hiso : Nonempty (ψ.rep ≅ χ.rep)
    · have hψχ := ordinaryIrrep_eq_of_rep_iso hiso
      subst ψ
      exact hfAction
    · have hproduct := congrArg
        (ordinaryTwoAdicGroupAlgebraAction ψ) hfe
      rw [map_mul, ordinaryPrimitiveIdempotent_action χ ψ,
        if_neg hiso, mul_zero] at hproduct
      exact hproduct.symm
  · right
    have hzero : e - f = 0 := by
      apply ordinaryTwoAdicCentral_eq_zero_of_actions_eq_zero
        (e - f)
      · intro z
        rw [sub_mul, mul_sub, heCentral z, hfCentral z]
      · intro ψ
        rw [map_sub]
        by_cases hiso : Nonempty (ψ.rep ≅ χ.rep)
        · have hψχ := ordinaryIrrep_eq_of_rep_iso hiso
          subst ψ
          rw [ordinaryPrimitiveIdempotent_action χ χ,
            if_pos ⟨Iso.refl χ.rep⟩, hfAction, sub_self]
        · have hproduct := congrArg
            (ordinaryTwoAdicGroupAlgebraAction ψ) hfe
          rw [map_mul, ordinaryPrimitiveIdempotent_action χ ψ,
            if_neg hiso, mul_zero] at hproduct
          rw [ordinaryPrimitiveIdempotent_action χ ψ, if_neg hiso,
            hproduct.symm, sub_zero]
    exact (sub_eq_zero.mp hzero).symm

end

end Submission
