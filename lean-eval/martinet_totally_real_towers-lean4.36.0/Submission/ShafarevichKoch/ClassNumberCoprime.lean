import Mathlib
import Submission.ShafarevichKoch.EquivariantQuotient

/-!
# Coprimality supplied by the terminal class-number hypothesis

For a finite three-group G, the frozen hypothesis that three does not divide
the class number of L makes the orders of G and the ideal class group of L
coprime. Consequently the group-order power map on the class group is a
bijection.

The Galois action is constructed on Mathlib's canonical presentation of the
class group as invertible fractional ideals modulo principal ideals. This
makes the representation definitionally compatible with the short exact
ideal-class quotient sequence used in the Tate-cohomology chase.
-/

namespace Submission.ShafarevichKoch

open NumberField
open CommRing
open scoped nonZeroDivisors

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable (F L : Type)
  [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]

/-! ## The natural Galois action on the fractional-ideal quotient -/

/-- Restriction of a relative Galois automorphism to the ring of integers. -/
def ringOfIntegersEquiv (sigma : L ≃ₐ[F] L) :
    NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L :=
  NumberField.RingOfIntegers.mapRingEquiv sigma.toRingEquiv

theorem ringOfIntegersEquiv_one :
    ringOfIntegersEquiv F L (1 : L ≃ₐ[F] L) =
      RingEquiv.refl (NumberField.RingOfIntegers L) := by
  ext
  rfl

theorem ringOfIntegersEquiv_mul (sigma tau : L ≃ₐ[F] L) :
    ringOfIntegersEquiv F L (sigma * tau) =
      (ringOfIntegersEquiv F L tau).trans
        (ringOfIntegersEquiv F L sigma) := by
  ext
  rfl

/-- The group of invertible fractional ideals in the canonical fraction
field of the ring of integers. -/
abbrev FractionalIdealGroup :=
  (FractionalIdeal
    (NumberField.RingOfIntegers L)⁰
    (FractionRing (NumberField.RingOfIntegers L)))ˣ

/-- The fractional-ideal automorphism induced by a relative Galois
automorphism. -/
def fractionalIdealEquiv (sigma : L ≃ₐ[F] L) :
    FractionalIdealGroup L ≃* FractionalIdealGroup L :=
  Units.mapEquiv
    (FractionalIdeal.ringEquivOfRingEquiv
      (FractionRing (NumberField.RingOfIntegers L))
      (FractionRing (NumberField.RingOfIntegers L))
      (ringOfIntegersEquiv F L sigma)).toMulEquiv

/-- The natural Galois action on invertible fractional ideals. -/
@[reducible]
def fractionalIdealAction :
    MulDistribMulAction (L ≃ₐ[F] L) (FractionalIdealGroup L) where
  smul sigma I := fractionalIdealEquiv F L sigma I
  one_smul I := by
    apply Units.ext
    change FractionalIdeal.ringEquivOfRingEquiv
      (FractionRing (NumberField.RingOfIntegers L))
      (FractionRing (NumberField.RingOfIntegers L))
      (ringOfIntegersEquiv F L (1 : L ≃ₐ[F] L)) I = I
    rw [ringOfIntegersEquiv_one,
      FractionalIdeal.ringEquivOfRingEquiv_refl]
    rfl
  mul_smul sigma tau I := by
    apply Units.ext
    change FractionalIdeal.ringEquivOfRingEquiv
      (FractionRing (NumberField.RingOfIntegers L))
      (FractionRing (NumberField.RingOfIntegers L))
      (ringOfIntegersEquiv F L (sigma * tau)) I =
      FractionalIdeal.ringEquivOfRingEquiv
        (FractionRing (NumberField.RingOfIntegers L))
        (FractionRing (NumberField.RingOfIntegers L))
        (ringOfIntegersEquiv F L sigma)
        (FractionalIdeal.ringEquivOfRingEquiv
          (FractionRing (NumberField.RingOfIntegers L))
          (FractionRing (NumberField.RingOfIntegers L))
          (ringOfIntegersEquiv F L tau) I)
    rw [ringOfIntegersEquiv_mul]
    exact FractionalIdeal.ringEquivOfRingEquiv_trans_apply
      (K := FractionRing (NumberField.RingOfIntegers L))
      (L := FractionRing (NumberField.RingOfIntegers L))
      (FractionRing (NumberField.RingOfIntegers L))
      (ringOfIntegersEquiv F L tau)
      (ringOfIntegersEquiv F L sigma) I
  smul_one sigma := map_one (fractionalIdealEquiv F L sigma)
  smul_mul sigma I J := map_mul (fractionalIdealEquiv F L sigma) I J

/-- The subgroup of principal fractional ideals. -/
abbrev principalFractionalIdealSubgroup :
    Subgroup (FractionalIdealGroup L) :=
  (toPrincipalIdeal
    (NumberField.RingOfIntegers L)
    (FractionRing (NumberField.RingOfIntegers L))).range

/-- Principal fractional ideals are stable under Galois conjugation. -/
theorem principalFractionalIdeal_stable
    (sigma : L ≃ₐ[F] L) (I : FractionalIdealGroup L)
    (hI : I ∈ principalFractionalIdealSubgroup L) :
    letI := fractionalIdealAction F L
    sigma • I ∈ principalFractionalIdealSubgroup L := by
  letI := fractionalIdealAction F L
  change Units.mapEquiv
      (FractionalIdeal.ringEquivOfRingEquiv
        (FractionRing (NumberField.RingOfIntegers L))
        (FractionRing (NumberField.RingOfIntegers L))
        (ringOfIntegersEquiv F L sigma)).toMulEquiv I ∈
    (toPrincipalIdeal
      (NumberField.RingOfIntegers L)
      (FractionRing (NumberField.RingOfIntegers L))).range
  rw [← FractionalIdeal.map_ringEquivOfRingEquiv_toPrincipalIdeal
    (K := FractionRing (NumberField.RingOfIntegers L))
    (L := FractionRing (NumberField.RingOfIntegers L))
    (ringOfIntegersEquiv F L sigma)]
  exact ⟨I, hI, rfl⟩

/-- The natural action of the relative Galois group on the ideal class group. -/
@[reducible]
def classGroupAction :
    MulDistribMulAction (L ≃ₐ[F] L)
      (ClassGroup (NumberField.RingOfIntegers L)) := by
  letI := fractionalIdealAction F L
  exact EquivariantQuotient.quotientAction
    (principalFractionalIdealSubgroup L)
    (principalFractionalIdeal_stable F L)

/-- The integral representation on the ideal class group. -/
def classGroupRep : Rep ℤ (L ≃ₐ[F] L) := by
  letI : MulDistribMulAction (L ≃ₐ[F] L)
      (ClassGroup (NumberField.RingOfIntegers L)) :=
    classGroupAction F L
  exact Rep.ofMulDistribMulAction
    (L ≃ₐ[F] L) (ClassGroup (NumberField.RingOfIntegers L))

/-! ## Coprimality -/

/-- A finite three-group has order coprime to the class number as soon as the
class number is not divisible by three. -/
theorem pGroup_card_coprime_classNumber
    (G L : Type) [Group G] [Finite G]
    [Field L] [NumberField L]
    (hP : IsPGroup 3 G)
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    (Nat.card G).Coprime (NumberField.classNumber L) := by
  obtain ⟨n, hn⟩ := hP.exists_card_eq
  rw [hn]
  exact ((Nat.prime_three.coprime_iff_not_dvd).2 hclass).pow_left n

/-- Raising ideal classes to the order of the finite three-group is bijective
under the terminal class-number hypothesis. -/
theorem classGroup_pow_card_bijective
    (G L : Type) [Group G] [Finite G]
    [Field L] [NumberField L]
    (hP : IsPGroup 3 G)
    (hclass : ¬ 3 ∣ NumberField.classNumber L) :
    Function.Bijective
      (fun c : ClassGroup (NumberField.RingOfIntegers L) => c ^ Nat.card G) := by
  apply Nat.Coprime.pow_left_bijective
  simpa [NumberField.classNumber, Nat.card_eq_fintype_card] using
    (pGroup_card_coprime_classNumber G L hP hclass).symm

end

end Submission.ShafarevichKoch
