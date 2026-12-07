import Submission.BrauerCartan
import Submission.IncidenceBlockLabels
import Mathlib.RingTheory.TwoSidedIdeal.Operations

namespace Submission

open CategoryTheory
noncomputable section

attribute [local instance] Fintype.ofFinite
local instance {α : Type*} : DecidableEq α := Classical.decEq α
open scoped BigOperators

def BrauerCartanAdjacent
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) : Prop :=
  modularCartanEntry φ ψ ≠ 0

def BrauerCartanRelated
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) : Prop :=
  Relation.EqvGen BrauerCartanAdjacent φ ψ

theorem modularCartanEntry_comm
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    modularCartanEntry φ ψ = modularCartanEntry ψ φ := by
  apply Nat.cast_injective (R := ℂ)
  rw [modularCartanEntry_eq_decomposition_sum,
    modularCartanEntry_eq_decomposition_sum]
  apply Finset.sum_congr rfl
  intro χ _
  ring

theorem brauerCartanAdjacent_symm
    {G : Type} [Group G] [Finite G] {φ ψ : BrauerIrrep G}
    (hφψ : BrauerCartanAdjacent φ ψ) :
    BrauerCartanAdjacent ψ φ := by
  rw [BrauerCartanAdjacent, modularCartanEntry_comm]
  exact hφψ

theorem exists_common_ordinaryIrrep_of_cartanAdjacent
    {G : Type} [Group G] [Finite G] {φ ψ : BrauerIrrep G}
    (hφψ : BrauerCartanAdjacent φ ψ) :
    ∃ χ : OrdinaryIrrep G,
      decompositionNumberAtOne χ φ ≠ 0 ∧
        decompositionNumberAtOne χ ψ ≠ 0 := by
  have hsum : (∑ χ : OrdinaryIrrep G,
      decompositionNumberAtOne χ φ *
        decompositionNumberAtOne χ ψ : ℂ) ≠ 0 := by
    rw [← modularCartanEntry_eq_decomposition_sum φ ψ]
    exact_mod_cast hφψ
  obtain ⟨χ, _, hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨χ, (mul_ne_zero_iff.mp hχ).1, (mul_ne_zero_iff.mp hχ).2⟩

theorem brauerIrrepBlockIdempotent_eq_of_cartanAdjacent
    {G : Type} [Group G] [Finite G] {φ ψ : BrauerIrrep G}
    (hφψ : BrauerCartanAdjacent φ ψ) :
    brauerIrrepBlockIdempotent φ = brauerIrrepBlockIdempotent ψ := by
  obtain ⟨χ, hχφ, hχψ⟩ :=
    exists_common_ordinaryIrrep_of_cartanAdjacent hφψ
  exact brauerIrrepBlockIdempotent_eq_of_decompositionNumbers_ne_zero
    χ φ ψ hχφ hχψ

theorem brauerIrrepBlockIdempotent_eq_of_cartanRelated
    {G : Type} [Group G] [Finite G] {φ ψ : BrauerIrrep G}
    (hφψ : BrauerCartanRelated φ ψ) :
    brauerIrrepBlockIdempotent φ = brauerIrrepBlockIdempotent ψ := by
  induction hφψ with
  | rel φ ψ h =>
      exact brauerIrrepBlockIdempotent_eq_of_cartanAdjacent h
  | refl φ => rfl
  | symm φ ψ _ ih => exact ih.symm
  | trans φ ψ ξ _ _ hφψ hψξ => exact hφψ.trans hψξ

theorem blockRelated_of_brauerCartanAdjacent
    {G : Type} [Group G] [Finite G] {φ ψ : BrauerIrrep G}
    (hφψ : BrauerCartanAdjacent φ ψ) :
    BlockRelated (Sum.inr φ : BlockVertex G) (Sum.inr ψ : BlockVertex G) := by
  obtain ⟨χ, hχφ, hχψ⟩ :=
    exists_common_ordinaryIrrep_of_cartanAdjacent hφψ
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ (show BlockAdjacent
      (Sum.inr φ : BlockVertex G) (Sum.inl χ) from hχφ))
    (Relation.EqvGen.rel _ _ (show BlockAdjacent
      (Sum.inl χ : BlockVertex G) (Sum.inr ψ) from hχψ))

theorem blockRelated_of_brauerCartanRelated
    {G : Type} [Group G] [Finite G] {φ ψ : BrauerIrrep G}
    (hφψ : BrauerCartanRelated φ ψ) :
    BlockRelated (Sum.inr φ : BlockVertex G) (Sum.inr ψ : BlockVertex G) := by
  induction hφψ with
  | rel φ ψ h => exact blockRelated_of_brauerCartanAdjacent h
  | refl φ => exact Relation.EqvGen.refl _
  | symm φ ψ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans φ ψ ξ _ _ hφψ hψξ =>
      exact Relation.EqvGen.trans _ _ _ hφψ hψξ

private theorem centralIdempotent_mul_projectiveIdempotent
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (e : ModularGroupAlgebra G)
    (heidem : IsIdempotentElem e)
    (hecentral : ∀ a : ModularGroupAlgebra G, e * a = a * e)
    (haction : modularGroupAlgebraAction φ e = 1) :
    e * brauerIrrepProjectiveIdempotent φ =
      brauerIrrepProjectiveIdempotent φ := by
  let quotientMap :=
    Ideal.Quotient.mk (Ring.jacobson (ModularGroupAlgebra G))
  letI := brauerIrrepQuotientModule φ
  let quotientProjective : brauerIrrepIdeal φ :=
    ⟨quotientMap (brauerIrrepProjectiveIdempotent φ), by
      rw [brauerIrrepProjectiveIdempotent_quotient,
        brauerIrrepIdeal_eq_span_quotientIdempotent]
      exact Ideal.mem_span_singleton_self _⟩
  let preimage := (brauerIrrepIdealEquiv φ).symm quotientProjective
  have hpreimage : e • preimage = preimage := by
    exact LinearMap.congr_fun haction preimage
  have hquotientPreimage : quotientMap e • preimage = preimage := by
    change e • preimage = preimage
    exact hpreimage
  have hquotientProjective :
      quotientMap e • quotientProjective = quotientProjective := by
    calc
      quotientMap e • quotientProjective =
          (brauerIrrepIdealEquiv φ)
            (quotientMap e • preimage) := by
        rw [map_smul]
        exact congrArg (quotientMap e • ·)
          ((brauerIrrepIdealEquiv φ).apply_symm_apply
            quotientProjective).symm
      _ = (brauerIrrepIdealEquiv φ) preimage := by
        rw [hquotientPreimage]
      _ = quotientProjective :=
        (brauerIrrepIdealEquiv φ).apply_symm_apply quotientProjective
  have hquotientMul :
      quotientMap (e * brauerIrrepProjectiveIdempotent φ) =
        quotientMap (brauerIrrepProjectiveIdempotent φ) := by
    simpa [quotientMap, quotientProjective] using
      congrArg Subtype.val hquotientProjective
  let ep := e * brauerIrrepProjectiveIdempotent φ
  have hepIdem : IsIdempotentElem ep := by
    change (e * brauerIrrepProjectiveIdempotent φ) *
        (e * brauerIrrepProjectiveIdempotent φ) =
      e * brauerIrrepProjectiveIdempotent φ
    calc
      (e * brauerIrrepProjectiveIdempotent φ) *
          (e * brauerIrrepProjectiveIdempotent φ) =
        e * (brauerIrrepProjectiveIdempotent φ * e) *
          brauerIrrepProjectiveIdempotent φ := by
            simp only [mul_assoc]
      _ = e * (e * brauerIrrepProjectiveIdempotent φ) *
          brauerIrrepProjectiveIdempotent φ := by
            rw [← hecentral (brauerIrrepProjectiveIdempotent φ)]
      _ = (e * e) *
          (brauerIrrepProjectiveIdempotent φ *
            brauerIrrepProjectiveIdempotent φ) := by
              simp only [mul_assoc]
      _ = e * brauerIrrepProjectiveIdempotent φ := by
        rw [heidem.eq,
          (brauerIrrepProjectiveIdempotent_isIdempotent φ).eq]
  have hdiffMem : brauerIrrepProjectiveIdempotent φ - ep ∈
      Ring.jacobson (ModularGroupAlgebra G) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change quotientMap (brauerIrrepProjectiveIdempotent φ) -
      quotientMap ep = 0
    rw [show quotientMap ep =
      quotientMap (brauerIrrepProjectiveIdempotent φ) from hquotientMul,
      sub_self]
  have hradicalNilpotent :=
    IsArtinianRing.isNilpotent_jacobson_bot
      (R := ModularGroupAlgebra G)
  rw [Ideal.jacobson_bot] at hradicalNilpotent
  obtain ⟨n, hn⟩ := hradicalNilpotent
  have hdiffNilpotent :
      IsNilpotent (brauerIrrepProjectiveIdempotent φ - ep) := by
    refine ⟨n, ?_⟩
    have hpow := Ideal.pow_mem_pow hdiffMem n
    rw [hn] at hpow
    exact hpow
  have hcommute : Commute (brauerIrrepProjectiveIdempotent φ) ep := by
    rw [Commute]
    dsimp only [ep]
    calc
      brauerIrrepProjectiveIdempotent φ *
          (e * brauerIrrepProjectiveIdempotent φ) =
        (brauerIrrepProjectiveIdempotent φ * e) *
          brauerIrrepProjectiveIdempotent φ := by
            rw [mul_assoc]
      _ = (e * brauerIrrepProjectiveIdempotent φ) *
          brauerIrrepProjectiveIdempotent φ := by
            rw [hecentral (brauerIrrepProjectiveIdempotent φ)]
      _ = e * (brauerIrrepProjectiveIdempotent φ *
          brauerIrrepProjectiveIdempotent φ) := by
            rw [mul_assoc]
      _ = e * brauerIrrepProjectiveIdempotent φ := by
        rw [(brauerIrrepProjectiveIdempotent_isIdempotent φ).eq]
      _ = (e * brauerIrrepProjectiveIdempotent φ) *
          brauerIrrepProjectiveIdempotent φ := by
        rw [mul_assoc,
          (brauerIrrepProjectiveIdempotent_isIdempotent φ).eq]
  exact (eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute
    (brauerIrrepProjectiveIdempotent_isIdempotent φ)
    hepIdem hdiffNilpotent hcommute).symm

private theorem blockIdempotent_mul_projectiveIdempotent_of_eq
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G)
    (hblock : brauerIrrepBlockIdempotent ψ =
      brauerIrrepBlockIdempotent φ) :
    brauerIrrepBlockIdempotent φ *
        brauerIrrepProjectiveIdempotent ψ =
      brauerIrrepProjectiveIdempotent ψ := by
  apply centralIdempotent_mul_projectiveIdempotent ψ
    (brauerIrrepBlockIdempotent φ)
    (brauerIrrepBlockIdempotent_primitive φ).1
    (brauerIrrepBlockIdempotent_primitive φ).2.1
  rw [← hblock]
  exact brauerIrrepBlockIdempotent_action ψ

private theorem twoSidedIdeal_span_mul_eq_zero
    {R : Type*} [Ring R] {P Q : Set R}
    (hgenerators : ∀ p ∈ P, ∀ q ∈ Q, ∀ a : R, p * a * q = 0)
    {x y : R} (hx : x ∈ TwoSidedIdeal.span P)
    (hy : y ∈ TwoSidedIdeal.span Q) :
    x * y = 0 := by
  have generator_annihilates_span :
      ∀ p ∈ P, ∀ y, y ∈ TwoSidedIdeal.span Q → p * y = 0 := by
    intro p hp y hy
    have hseparated : ∀ a : R, p * a * y = 0 := by
      refine TwoSidedIdeal.span_induction
        (p := fun y _ ↦ ∀ a : R, p * a * y = 0)
        ?_ ?_ ?_ ?_ ?_ ?_ hy
      · intro q hq a
        exact hgenerators p hp q hq a
      · intro a
        simp
      · intro left right _ _ hleft hright a
        simp [mul_add, hleft a, hright a]
      · intro element _ helement a
        simp [helement a]
      · intro b element _ helement a
        simpa only [mul_assoc] using helement (a * b)
      · intro b element _ helement a
        calc
          p * a * (element * b) = (p * a * element) * b := by
            simp only [mul_assoc]
          _ = 0 := by rw [helement a, zero_mul]
    simpa using hseparated 1
  refine TwoSidedIdeal.span_induction
    (p := fun x _ ↦ ∀ y, y ∈ TwoSidedIdeal.span Q → x * y = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ hx y hy
  · intro p hp
    exact generator_annihilates_span p hp
  · intro y _
    simp
  · intro left right _ _ hleft hright y hy
    simp [add_mul, hleft y hy, hright y hy]
  · intro element _ helement y hy
    simp [helement y hy]
  · intro a element _ helement y hy
    calc
      (a * element) * y = a * (element * y) := mul_assoc _ _ _
      _ = 0 := by rw [helement y hy, mul_zero]
  · intro b element _ helement y hy
    exact (mul_assoc element b y).trans
      (helement (b * y) (TwoSidedIdeal.mul_mem_left _ _ _ hy))

private theorem centralIdempotent_mul_eq_self_of_mem_span
    {R : Type*} [Ring R] (e : R) (P : Set R)
    (hecentral : ∀ a : R, e * a = a * e)
    (hgenerators : ∀ p ∈ P, e * p = p)
    {x : R} (hx : x ∈ TwoSidedIdeal.span P) :
    e * x = x := by
  refine TwoSidedIdeal.span_induction
    (p := fun x _ ↦ e * x = x) hgenerators ?_ ?_ ?_ ?_ ?_ hx
  · simp
  · intro left right _ _ hleft hright
    rw [mul_add, hleft, hright]
  · intro element _ helement
    rw [mul_neg, helement]
  · intro a element _ helement
    calc
      e * (a * element) = (e * a) * element := by rw [mul_assoc]
      _ = (a * e) * element := by rw [hecentral]
      _ = a * (e * element) := by rw [mul_assoc]
      _ = a * element := by rw [helement]
  · intro a element _ helement
    rw [← mul_assoc, helement]

private def brauerProjectiveIdempotentSet
    {G : Type} [Group G] [Finite G]
    (P : BrauerIrrep G → Prop) : Set (ModularGroupAlgebra G) :=
  {p | ∃ φ, P φ ∧ p = brauerIrrepProjectiveIdempotent φ}

private def brauerCartanComponentProjectives
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Set (ModularGroupAlgebra G) :=
  brauerProjectiveIdempotentSet (BrauerCartanRelated φ)

private def brauerCartanComplementProjectives
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Set (ModularGroupAlgebra G) :=
  brauerProjectiveIdempotentSet (fun ψ ↦
    brauerIrrepBlockIdempotent ψ = brauerIrrepBlockIdempotent φ ∧
      ¬ BrauerCartanRelated φ ψ)

private def brauerCartanComponentIdeal
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    TwoSidedIdeal (ModularGroupAlgebra G) :=
  TwoSidedIdeal.span (brauerCartanComponentProjectives φ)

private def brauerCartanComplementIdeal
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    TwoSidedIdeal (ModularGroupAlgebra G) :=
  TwoSidedIdeal.span (brauerCartanComplementProjectives φ)

private theorem ofModule'_asAlgebraHom_apply_apply
    {k G M : Type} [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module (MonoidAlgebra k G) M]
    [IsScalarTower k (MonoidAlgebra k G) M]
    (a : MonoidAlgebra k G) (x : M) :
    (Representation.ofModule' M).asAlgebraHom a x = a • x := by
  apply MonoidAlgebra.induction_on a
  · intro g
    simp only [one_smul, MonoidAlgebra.lift_symm_apply,
      MonoidAlgebra.of_apply, Representation.asAlgebraHom_single,
      Representation.ofModule', Algebra.lsmul_apply]
  · intro b c hb hc
    simp only [hb, hc, map_add, add_smul, LinearMap.add_apply]
  · intro r b hb
    simp only [hb, map_smul, LinearMap.smul_apply, smul_assoc]

private theorem blockIdempotent_mem_componentIdeal_sup_complementIdeal
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerIrrepBlockIdempotent φ ∈
      brauerCartanComponentIdeal φ ⊔ brauerCartanComplementIdeal φ := by
  let e := brauerIrrepBlockIdempotent φ
  let I := brauerCartanComponentIdeal φ
  let J := brauerCartanComplementIdeal φ
  let K := I ⊔ J
  by_contra hnot
  let Q := ModularGroupAlgebra G ⧸ K.asIdeal
  let quotientMap : ModularGroupAlgebra G →+* Q :=
    Ideal.Quotient.mk K.asIdeal
  let quotientE : Q := quotientMap e
  have hquotientENe : quotientE ≠ 0 := by
    intro hzero
    apply hnot
    change e ∈ K
    simpa [quotientE, quotientMap] using
      Ideal.Quotient.eq_zero_iff_mem.mp hzero
  let quotientIdeal : Ideal Q := Ideal.span {quotientE}
  let quotientRepresentation :
      Representation BrauerField G quotientIdeal :=
    Representation.ofModule' quotientIdeal
  let quotientFDRep : FDRep BrauerField G :=
    FDRep.of quotientRepresentation
  let quotientGenerator : quotientIdeal :=
    ⟨quotientE, Ideal.mem_span_singleton_self quotientE⟩
  have hquotientGeneratorNe : quotientGenerator ≠ 0 := by
    intro hzero
    apply hquotientENe
    exact congrArg Subtype.val hzero
  letI : Nontrivial quotientIdeal := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hsubsingleton
    exact hquotientGeneratorNe
      (Subsingleton.elim quotientGenerator 0)
  have hquotientECentral : ∀ a : Q, quotientE * a = a * quotientE := by
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg quotientMap
      ((brauerIrrepBlockIdempotent_primitive φ).2.1 b)
  have hquotientEIdempotent : IsIdempotentElem quotientE := by
    exact (brauerIrrepBlockIdempotent_primitive φ).1.map quotientMap
  have hquotientAction :
      modularRepresentationAction quotientFDRep e = 1 := by
    apply LinearMap.ext
    intro x
    change (Representation.ofModule' quotientIdeal).asAlgebraHom e x = x
    rw [ofModule'_asAlgebraHom_apply_apply]
    apply Subtype.ext
    change quotientE * (x : Q) = x
    refine Submodule.span_induction
      (p := fun y _ ↦ quotientE * y = y) ?_ ?_ ?_ ?_ x.property
    · intro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst y
      exact hquotientEIdempotent.eq
    · simp
    · intro left right _ _ hleft hright
      rw [mul_add, hleft, hright]
    · intro a y _ hy
      calc
        quotientE * (a * y) = (quotientE * a) * y := by
          rw [mul_assoc]
        _ = (a * quotientE) * y := by rw [hquotientECentral]
        _ = a * (quotientE * y) := by rw [mul_assoc]
        _ = a * y := by rw [hy]
  letI : Nontrivial quotientFDRep := by
    change Nontrivial quotientIdeal
    infer_instance
  obtain ⟨W, _, hWsimple⟩ :=
    exists_nonzero_simpleSubrepresentation_public quotientFDRep
  let quotientSimple : FDRep BrauerField G :=
    brauerSubrepresentation quotientFDRep W
  letI : CategoryTheory.Simple quotientSimple := hWsimple
  let ξ : BrauerIrrep G :=
    IrrepIndex.mk
      (⟨quotientSimple, hWsimple⟩ : SimpleFDRep BrauerField G)
  have hξIso : Nonempty (ξ.rep ≅ quotientSimple) :=
    IrrepIndex.rep_mk_iso
      (⟨quotientSimple, hWsimple⟩ : SimpleFDRep BrauerField G)
  have hquotientSimpleAction :
      modularRepresentationAction quotientSimple e = 1 :=
    modularRepresentationAction_subrepresentation_eq_one
      quotientFDRep W e hquotientAction
  have hξAction : modularGroupAlgebraAction ξ e = 1 := by
    change modularRepresentationAction ξ.rep e = 1
    exact modularRepresentationAction_iso_eq_one hξIso.some.symm e
      hquotientSimpleAction
  have hξBlock : brauerIrrepBlockIdempotent ξ =
      brauerIrrepBlockIdempotent φ :=
    ((brauerIrrepBlockIdempotent_eq_iff_action φ ξ).mpr hξAction).symm
  have hprojectiveMemK : brauerIrrepProjectiveIdempotent ξ ∈ K := by
    by_cases hrelated : BrauerCartanRelated φ ξ
    · apply TwoSidedIdeal.mem_sup_left
      apply TwoSidedIdeal.subset_span
      exact ⟨ξ, hrelated, rfl⟩
    · apply TwoSidedIdeal.mem_sup_right
      apply TwoSidedIdeal.subset_span
      exact ⟨ξ, ⟨hξBlock, hrelated⟩, rfl⟩
  have hprojectiveQuotient :
      quotientMap (brauerIrrepProjectiveIdempotent ξ) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [K] using hprojectiveMemK
  have hprojectiveAction :
      modularRepresentationAction quotientFDRep
        (brauerIrrepProjectiveIdempotent ξ) = 0 := by
    apply LinearMap.ext
    intro x
    change (Representation.ofModule' quotientIdeal).asAlgebraHom
      (brauerIrrepProjectiveIdempotent ξ) x = 0
    rw [ofModule'_asAlgebraHom_apply_apply]
    apply Subtype.ext
    change quotientMap (brauerIrrepProjectiveIdempotent ξ) * (x : Q) = 0
    rw [hprojectiveQuotient, zero_mul]
  have hprojectiveSimpleAction :
      modularRepresentationAction quotientSimple
        (brauerIrrepProjectiveIdempotent ξ) = 0 := by
    change modularRepresentationAction (brauerSubrepresentation quotientFDRep W)
      (brauerIrrepProjectiveIdempotent ξ) = 0
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    calc
      (modularRepresentationAction (brauerSubrepresentation quotientFDRep W)
          (brauerIrrepProjectiveIdempotent ξ) ⟨x, hx⟩).1 =
          modularRepresentationAction quotientFDRep
            (brauerIrrepProjectiveIdempotent ξ) x :=
        modularRepresentationAction_subrepresentation_val quotientFDRep W
          (brauerIrrepProjectiveIdempotent ξ) ⟨x, hx⟩
      _ = 0 := LinearMap.congr_fun hprojectiveAction x
  have hprojectiveξAction :
      modularGroupAlgebraAction ξ
        (brauerIrrepProjectiveIdempotent ξ) = 0 := by
    change modularRepresentationAction ξ.rep
      (brauerIrrepProjectiveIdempotent ξ) = 0
    rw [modularRepresentationAction_iso_conj hξIso.some.symm,
      hprojectiveSimpleAction]
    ext x
    simp [LinearEquiv.conj_apply]
  let projectiveAction := DistribSMul.toLinearMap BrauerField
    (BrauerIrrepCarrier ξ).ρ.asModule
    (brauerIrrepProjectiveIdempotent ξ)
  have hprojectiveActionZero : projectiveAction = 0 := by
    change modularGroupAlgebraAction ξ
      (brauerIrrepProjectiveIdempotent ξ) = 0
    exact hprojectiveξAction
  have hprojectiveRangeZero : Module.finrank BrauerField
      (LinearMap.range projectiveAction) = 0 := by
    letI : Subsingleton (LinearMap.range projectiveAction) := by
      constructor
      intro x y
      apply Subtype.ext
      obtain ⟨x', hx'⟩ := x.property
      obtain ⟨y', hy'⟩ := y.property
      rw [← hx', ← hy']
      rw [LinearMap.congr_fun hprojectiveActionZero x',
        LinearMap.congr_fun hprojectiveActionZero y']
      rfl
    exact Module.finrank_eq_zero_of_subsingleton BrauerField
      (LinearMap.range projectiveAction)
  have hprojectiveRangeOne :=
    brauerIrrepProjectiveIdempotent_range_finrank ξ ξ
  rw [if_pos rfl] at hprojectiveRangeOne
  exact Nat.zero_ne_one
    (hprojectiveRangeZero.symm.trans hprojectiveRangeOne)

private theorem componentIdeal_mul_complementIdeal_eq_zero
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    {x y : ModularGroupAlgebra G}
    (hx : x ∈ brauerCartanComponentIdeal φ)
    (hy : y ∈ brauerCartanComplementIdeal φ) :
    x * y = 0 := by
  apply twoSidedIdeal_span_mul_eq_zero (P :=
    brauerCartanComponentProjectives φ) (Q :=
    brauerCartanComplementProjectives φ) ?_ hx hy
  intro p hp q hq a
  obtain ⟨ξ, hξ, rfl⟩ := hp
  obtain ⟨η, ⟨_, hη⟩, rfl⟩ := hq
  apply brauerIrrepProjectiveIdempotent_sandwich_eq_zero_of_cartanEntry_eq_zero
  by_contra hcartan
  exact hη (Relation.EqvGen.trans _ _ _ hξ
    (Relation.EqvGen.rel _ _ hcartan))

private theorem complementIdeal_mul_componentIdeal_eq_zero
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    {x y : ModularGroupAlgebra G}
    (hx : x ∈ brauerCartanComplementIdeal φ)
    (hy : y ∈ brauerCartanComponentIdeal φ) :
    x * y = 0 := by
  apply twoSidedIdeal_span_mul_eq_zero (P :=
    brauerCartanComplementProjectives φ) (Q :=
    brauerCartanComponentProjectives φ) ?_ hx hy
  intro p hp q hq a
  obtain ⟨η, ⟨_, hη⟩, rfl⟩ := hp
  obtain ⟨ξ, hξ, rfl⟩ := hq
  apply brauerIrrepProjectiveIdempotent_sandwich_eq_zero_of_cartanEntry_eq_zero
  by_contra hcartan
  have hξη : BrauerCartanAdjacent ξ η :=
    brauerCartanAdjacent_symm hcartan
  exact hη (Relation.EqvGen.trans _ _ _ hξ
    (Relation.EqvGen.rel _ _ hξη))

private theorem blockIdempotent_mul_eq_self_of_mem_componentIdeal
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    {x : ModularGroupAlgebra G}
    (hx : x ∈ brauerCartanComponentIdeal φ) :
    brauerIrrepBlockIdempotent φ * x = x := by
  apply centralIdempotent_mul_eq_self_of_mem_span
    (brauerIrrepBlockIdempotent φ)
    (brauerCartanComponentProjectives φ)
    (brauerIrrepBlockIdempotent_primitive φ).2.1 ?_ hx
  intro p hp
  obtain ⟨ξ, hξ, rfl⟩ := hp
  apply blockIdempotent_mul_projectiveIdempotent_of_eq φ ξ
  exact (brauerIrrepBlockIdempotent_eq_of_cartanRelated hξ).symm

private theorem blockIdempotent_mul_eq_self_of_mem_complementIdeal
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    {x : ModularGroupAlgebra G}
    (hx : x ∈ brauerCartanComplementIdeal φ) :
    brauerIrrepBlockIdempotent φ * x = x := by
  apply centralIdempotent_mul_eq_self_of_mem_span
    (brauerIrrepBlockIdempotent φ)
    (brauerCartanComplementProjectives φ)
    (brauerIrrepBlockIdempotent_primitive φ).2.1 ?_ hx
  intro p hp
  obtain ⟨ξ, ⟨hblock, _⟩, rfl⟩ := hp
  exact blockIdempotent_mul_projectiveIdempotent_of_eq φ ξ hblock

theorem brauerCartanRelated_of_blockIdempotent_eq
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G)
    (hblock : brauerIrrepBlockIdempotent φ =
      brauerIrrepBlockIdempotent ψ) :
    BrauerCartanRelated φ ψ := by
  by_contra hnot
  let e := brauerIrrepBlockIdempotent φ
  let I := brauerCartanComponentIdeal φ
  let J := brauerCartanComplementIdeal φ
  have hprimitive : IsPrimitiveCentralIdempotent e :=
    brauerIrrepBlockIdempotent_primitive φ
  have hecentral : ∀ a : ModularGroupAlgebra G, e * a = a * e :=
    hprimitive.2.1
  have hcomponentComplement :
      ∀ {x y : ModularGroupAlgebra G}, x ∈ I → y ∈ J → x * y = 0 := by
    intro x y hx hy
    exact componentIdeal_mul_complementIdeal_eq_zero φ hx hy
  have hcomplementComponent :
      ∀ {x y : ModularGroupAlgebra G}, x ∈ J → y ∈ I → x * y = 0 := by
    intro x y hx hy
    exact complementIdeal_mul_componentIdeal_eq_zero φ hx hy
  have hleftComponent :
      ∀ {x : ModularGroupAlgebra G}, x ∈ I → e * x = x := by
    intro x hx
    exact blockIdempotent_mul_eq_self_of_mem_componentIdeal φ hx
  have hleftComplement :
      ∀ {x : ModularGroupAlgebra G}, x ∈ J → e * x = x := by
    intro x hx
    exact blockIdempotent_mul_eq_self_of_mem_complementIdeal φ hx
  have hφMem : brauerIrrepProjectiveIdempotent φ ∈ I := by
    apply TwoSidedIdeal.subset_span
    exact ⟨φ, Relation.EqvGen.refl _, rfl⟩
  have hψMem : brauerIrrepProjectiveIdempotent ψ ∈ J := by
    apply TwoSidedIdeal.subset_span
    exact ⟨ψ, ⟨hblock.symm, hnot⟩, rfl⟩
  have heSup : e ∈ I ⊔ J :=
    blockIdempotent_mem_componentIdeal_sup_complementIdeal φ
  obtain ⟨i, hi, j, hj, hsum⟩ := TwoSidedIdeal.mem_sup.mp heSup
  have hintersection :
      ∀ {x : ModularGroupAlgebra G}, x ∈ I → x ∈ J → x = 0 := by
    intro x hxI hxJ
    calc
      x = e * x := (hleftComponent hxI).symm
      _ = (i + j) * x := by rw [hsum]
      _ = i * x + j * x := by rw [add_mul]
      _ = 0 := by
        rw [hcomponentComplement hi hxJ,
          hcomplementComponent hj hxI, zero_add]
  have hiIdempotent : IsIdempotentElem i := by
    change i * i = i
    calc
      i * i = (i + j) * i := by
        rw [add_mul, hcomplementComponent hj hi, add_zero]
      _ = e * i := by rw [hsum]
      _ = i := hleftComponent hi
  have hjIdempotent : IsIdempotentElem j := by
    change j * j = j
    calc
      j * j = (i + j) * j := by
        rw [add_mul, hcomponentComplement hi hj, zero_add]
      _ = e * j := by rw [hsum]
      _ = j := hleftComplement hj
  have hiCentral : ∀ a : ModularGroupAlgebra G, i * a = a * i := by
    intro a
    have hcentralSum : i * a + j * a = a * i + a * j := by
      calc
        i * a + j * a = (i + j) * a := by rw [add_mul]
        _ = e * a := by rw [hsum]
        _ = a * e := hecentral a
        _ = a * (i + j) := by rw [hsum]
        _ = a * i + a * j := by rw [mul_add]
    have hdifference : i * a - a * i = a * j - j * a := by
      calc
        i * a - a * i = (i * a + j * a) - (a * i + j * a) := by
          noncomm_ring
        _ = (a * i + a * j) - (a * i + j * a) := by rw [hcentralSum]
        _ = a * j - j * a := by noncomm_ring
    have hdiffI : i * a - a * i ∈ I :=
      I.sub_mem (I.mul_mem_right i a hi) (I.mul_mem_left a i hi)
    have hdiffJ : i * a - a * i ∈ J := by
      rw [hdifference]
      exact J.sub_mem (J.mul_mem_left a j hj) (J.mul_mem_right j a hj)
    exact sub_eq_zero.mp (hintersection hdiffI hdiffJ)
  have hiNe : i ≠ 0 := by
    intro hzero
    apply brauerIrrepProjectiveIdempotent_ne_zero φ
    calc
      brauerIrrepProjectiveIdempotent φ =
          e * brauerIrrepProjectiveIdempotent φ :=
        (hleftComponent hφMem).symm
      _ = (i + j) * brauerIrrepProjectiveIdempotent φ := by rw [hsum]
      _ = i * brauerIrrepProjectiveIdempotent φ +
          j * brauerIrrepProjectiveIdempotent φ := by rw [add_mul]
      _ = 0 := by
        rw [hzero, zero_mul, hcomplementComponent hj hφMem, add_zero]
  have hjNe : j ≠ 0 := by
    intro hzero
    apply brauerIrrepProjectiveIdempotent_ne_zero ψ
    calc
      brauerIrrepProjectiveIdempotent ψ =
          e * brauerIrrepProjectiveIdempotent ψ :=
        (hleftComplement hψMem).symm
      _ = (i + j) * brauerIrrepProjectiveIdempotent ψ := by rw [hsum]
      _ = i * brauerIrrepProjectiveIdempotent ψ +
          j * brauerIrrepProjectiveIdempotent ψ := by rw [add_mul]
      _ = 0 := by
        rw [hcomponentComplement hi hψMem, hzero, zero_mul, add_zero]
  have hiSubordinate : i * e = i := by
    calc
      i * e = e * i := (hecentral i).symm
      _ = i := hleftComponent hi
  rcases hprimitive.2.2.2 i hiIdempotent hiCentral hiSubordinate with
    hiZero | hiEq
  · exact hiNe hiZero
  · apply hjNe
    rw [hiEq] at hsum
    exact add_eq_left.mp hsum

theorem brauerCartanRelated_iff_blockIdempotent_eq
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    BrauerCartanRelated φ ψ ↔
      brauerIrrepBlockIdempotent φ = brauerIrrepBlockIdempotent ψ := by
  constructor
  · exact brauerIrrepBlockIdempotent_eq_of_cartanRelated
  · exact brauerCartanRelated_of_blockIdempotent_eq φ ψ

theorem blockRelated_of_brauerIrrepBlockIdempotent_eq
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G)
    (hblock : brauerIrrepBlockIdempotent φ =
      brauerIrrepBlockIdempotent ψ) :
    BlockRelated (Sum.inr φ : BlockVertex G) (Sum.inr ψ : BlockVertex G) :=
  blockRelated_of_brauerCartanRelated
    (brauerCartanRelated_of_blockIdempotent_eq φ ψ hblock)

theorem brauerIrrepBlockIdempotent_eq_iff_blockRelated
    {G : Type} [Group G] [Finite G] (φ ψ : BrauerIrrep G) :
    brauerIrrepBlockIdempotent φ = brauerIrrepBlockIdempotent ψ ↔
      BlockRelated (Sum.inr φ : BlockVertex G) (Sum.inr ψ : BlockVertex G) := by
  constructor
  · exact blockRelated_of_brauerIrrepBlockIdempotent_eq φ ψ
  · exact brauerIrrepBlockIdempotent_eq_of_blockRelated φ ψ

end

end Submission
