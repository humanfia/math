import Mathlib

/-!
# Finite-prime front end for the Shafarevich--Koch bound

This file converts the selected theorem's pointwise unramifiedness hypothesis
into the ideal-theoretic facts used by the local arithmetic argument.  In
particular, every prime above a nonzero base prime has ramification index one
and trivial inertia in the relative Galois group.
-/

namespace Submission.ShafarevichKoch

open NumberField
open scoped Pointwise

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable (F L : Type)
  [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [IsGalois F L]

noncomputable local instance ringOfIntegersGaloisAction :
    MulSemiringAction (L ≃ₐ[F] L) (𝓞 L) :=
  IsIntegralClosure.MulSemiringAction (𝓞 F) F L (𝓞 L)

local instance ringOfIntegersIsGaloisGroup :
    IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) :=
  IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) F L

/-- The finite-prime hypothesis appearing verbatim in the frozen theorem. -/
abbrev FinitePrimeUnramified : Prop :=
  ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsPrime → 𝔭 ≠ ⊥ →
    Algebra.IsUnramifiedIn (𝓞 L) 𝔭

/-- The pointwise hypothesis gives unramifiedness at each chosen prime above
the base prime. -/
theorem finitePrime_isUnramifiedAt
    (hunramified : FinitePrimeUnramified F L)
    (𝔭 : Ideal (𝓞 F)) (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (𝓞 L)) (h𝔓 : 𝔓.IsPrime) (h𝔓over : 𝔓.LiesOver 𝔭) :
    Algebra.IsUnramifiedAt (𝓞 F) 𝔓 :=
  hunramified 𝔭 h𝔭 h𝔭0 𝔓 h𝔓 h𝔓over

/-- Every prime above a nonzero base prime has ramification index one. -/
theorem finitePrime_ramificationIdx_eq_one
    (hunramified : FinitePrimeUnramified F L)
    (𝔭 : Ideal (𝓞 F)) (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (𝓞 L)) (h𝔓 : 𝔓.IsPrime) (h𝔓over : 𝔓.LiesOver 𝔭) :
    𝔓.ramificationIdx (𝓞 F) = 1 := by
  letI : 𝔓.IsPrime := h𝔓
  exact (hunramified 𝔭 h𝔭 h𝔭0).ramificationIdx_eq_one h𝔓over

/-- For a Galois action on a finite extension of Dedekind domains, the
inertia subgroup has cardinality equal to the ramification index at the
chosen prime. -/
private theorem inertia_card_eq_ramificationIdx
    {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain R] [IsDomain S] [Module.Finite R S] [Module.Flat R S]
    [Group G] [Finite G] [MulSemiringAction G S] [IsGaloisGroup G R S]
    (𝔓 : Ideal S) [𝔓.IsPrime]
    [PerfectField (𝔓.under R).ResidueField] :
    Nat.card (𝔓.inertia G) = 𝔓.ramificationIdx R :=
  (Ideal.card_inertia_eq_ramificationIdxIn
      (G := G) (𝔓.under R) 𝔓).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx
      (𝔓.under R) 𝔓 G)

/-- At every prime covered by the frozen hypothesis, the inertia subgroup in
`Gal(L/F)` is trivial. -/
theorem finitePrime_inertia_eq_bot
    (hunramified : FinitePrimeUnramified F L)
    (𝔭 : Ideal (𝓞 F)) (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (𝓞 L)) (h𝔓 : 𝔓.IsPrime) (h𝔓over : 𝔓.LiesOver 𝔭) :
    𝔓.inertia (L ≃ₐ[F] L) = ⊥ := by
  letI : 𝔭.IsPrime := h𝔭
  letI : 𝔓.IsPrime := h𝔓
  letI : 𝔓.LiesOver 𝔭 := h𝔓over
  letI : 𝔭.IsMaximal := h𝔭.isMaximal h𝔭0
  letI : Finite (𝓞 F ⧸ 𝔭) :=
    Ideal.finiteQuotientOfFreeOfNeBot 𝔭 h𝔭0
  letI : Finite 𝔭.ResidueField := inferInstance
  letI : PerfectField 𝔭.ResidueField := PerfectField.ofFinite
  rw [← Subgroup.card_eq_one]
  exact (inertia_card_eq_ramificationIdx
      (G := L ≃ₐ[F] L) 𝔓).trans
    (finitePrime_ramificationIdx_eq_one F L hunramified
      𝔭 h𝔭 h𝔭0 𝔓 h𝔓 h𝔓over)

/-- With inertia removed, the decomposition-group cardinality is precisely
the residue degree.  This is the ideal-theoretic local Galois datum available
at the pinned Mathlib revision. -/
theorem finitePrime_stabilizer_card_eq_inertiaDeg
    (hunramified : FinitePrimeUnramified F L)
    (𝔭 : Ideal (𝓞 F)) (h𝔭 : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (𝓞 L)) (h𝔓 : 𝔓.IsPrime) (h𝔓over : 𝔓.LiesOver 𝔭) :
    Nat.card (MulAction.stabilizer (L ≃ₐ[F] L) 𝔓) =
      𝔓.inertiaDeg (𝓞 F) := by
  letI : 𝔭.IsPrime := h𝔭
  letI : 𝔓.IsPrime := h𝔓
  letI : 𝔓.LiesOver 𝔭 := h𝔓over
  letI : 𝔭.IsMaximal := h𝔭.isMaximal h𝔭0
  letI : Finite (𝓞 F ⧸ 𝔭) :=
    Ideal.finiteQuotientOfFreeOfNeBot 𝔭 h𝔭0
  letI : Finite 𝔭.ResidueField := inferInstance
  letI : PerfectField 𝔭.ResidueField := PerfectField.ofFinite
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank 𝔭 𝔓,
    finitePrime_inertia_eq_bot F L hunramified
      𝔭 h𝔭 h𝔭0 𝔓 h𝔓 h𝔓over]
  simp

end

end Submission.ShafarevichKoch
