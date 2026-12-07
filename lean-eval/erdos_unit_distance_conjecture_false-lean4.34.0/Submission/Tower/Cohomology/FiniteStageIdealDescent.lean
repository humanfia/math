import Submission.Tower.Cohomology.FiniteStageHilbert90
import Mathlib.RingTheory.FractionalIdeal.Extended

/-!
# Descent of the finite-stage Hilbert-90 ideal

The Hilbert-90 principal fractional ideal attached to a finite-stage unit
cocycle is Galois invariant.  Its exponent is consequently constant on the
primes above each base prime.  This file packages those common exponents as
a finitely supported exponent function, and hence as a nonzero fractional
ideal of the base field.
-/

namespace Submission.Tower.TowerUnits

open NumberField
open scoped NumberField nonZeroDivisors

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- A chosen prime of a finite stage above a base height-one prime. -/
noncomputable def chosenPrimeOver
    (L : FiniteStageUnitNorms.Stage F)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    p.asIdeal.primesOver (𝓞 L.field) :=
  Classical.choice (Ideal.nonempty_primesOver p.asIdeal)

/-- The chosen prime above `p`, bundled in the height-one spectrum. -/
noncomputable def chosenHeightOnePrimeOver
    (L : FiniteStageUnitNorms.Stage F)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 L.field) :=
  ⟨(chosenPrimeOver F L p).1,
    (chosenPrimeOver F L p).2.1,
    Ideal.ne_bot_of_mem_primesOver p.ne_bot
      (chosenPrimeOver F L p).2⟩

/-- Pulling the chosen prime back to the base recovers the original prime. -/
@[simp]
theorem chosenHeightOnePrimeOver_under
    (L : FiniteStageUnitNorms.Stage F)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (chosenHeightOnePrimeOver F L p).under (𝓞 F) = p := by
  apply IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr
  let P := chosenPrimeOver F L p
  letI : P.1.IsPrime := P.2.1
  letI : P.1.LiesOver p.asIdeal := P.2.2
  exact (Ideal.over_def P.1 p.asIdeal).symm

/-- Choosing one prime above every base prime gives an injective map: the
base prime can be recovered by contraction. -/
theorem chosenHeightOnePrimeOver_injective
    (L : FiniteStageUnitNorms.Stage F) :
    Function.Injective (chosenHeightOnePrimeOver F L) := by
  intro p q hpq
  have h := congrArg
    (IsDedekindDomain.HeightOneSpectrum.under (𝓞 F)) hpq
  simpa only [chosenHeightOnePrimeOver_under] using h

/-- The common exponent above each base prime, packaged as a finitely
supported integer-valued function. -/
noncomputable def finiteStageHilbert90BaseExponent
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 F) →₀ ℤ :=
  (Submission.Tower.FractionalIdealExponents.exponent
      (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues)).comapDomain
    (chosenHeightOnePrimeOver F L)
    (chosenHeightOnePrimeOver_injective F L).injOn

@[simp]
theorem finiteStageHilbert90BaseExponent_apply
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    finiteStageHilbert90BaseExponent F hcubic f hf L hvalues p =
      FractionalIdeal.count L.field (chosenHeightOnePrimeOver F L p)
        (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues :
          FractionalIdeal (𝓞 L.field)⁰ L.field) :=
  rfl

/-- The base exponent can be computed using any stage prime above the given
base prime, not only the chosen one. -/
theorem finiteStageHilbert90BaseExponent_eq_count
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (P : p.asIdeal.primesOver (𝓞 L.field)) :
    finiteStageHilbert90BaseExponent F hcubic f hf L hvalues p =
      FractionalIdeal.count L.field
        ⟨P.1, P.2.1,
          Ideal.ne_bot_of_mem_primesOver p.ne_bot P.2⟩
        (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues :
          FractionalIdeal (𝓞 L.field)⁰ L.field) := by
  rw [finiteStageHilbert90BaseExponent_apply]
  exact count_finiteStageHilbert90PrincipalIdeal_constant_over
    F hcubic f hf L hvalues p (chosenPrimeOver F L p) P

/-- The base fractional ideal reconstructed from the common prime
exponents of the invariant Hilbert-90 ideal. -/
noncomputable def finiteStageHilbert90DescendedIdeal
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    FractionalIdeal (𝓞 F)⁰ F :=
  Submission.Tower.FractionalIdealExponents.ofExponent
    (finiteStageHilbert90BaseExponent F hcubic f hf L hvalues)

theorem finiteStageHilbert90DescendedIdeal_ne_zero
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    finiteStageHilbert90DescendedIdeal F hcubic f hf L hvalues ≠ 0 :=
  Submission.Tower.FractionalIdealExponents.ofExponent_ne_zero _

@[simp]
theorem count_finiteStageHilbert90DescendedIdeal
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    FractionalIdeal.count F p
        (finiteStageHilbert90DescendedIdeal F hcubic f hf L hvalues) =
      finiteStageHilbert90BaseExponent F hcubic f hf L hvalues p :=
  Submission.Tower.FractionalIdealExponents.count_ofExponent _ _

/-- Extending the descended base ideal back to the finite stage recovers the
Galois-invariant principal ideal produced by Hilbert 90. -/
theorem extendedHom_finiteStageHilbert90DescendedIdeal
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    FractionalIdeal.extendedHom L.field (𝓞 L.field)
        (finiteStageHilbert90DescendedIdeal F hcubic f hf L hvalues) =
      (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues :
        FractionalIdeal (𝓞 L.field)⁰ L.field) := by
  apply Submission.Tower.FractionalIdealExponents.eq_of_count_eq
  · exact (FractionalIdeal.extendedHom_eq_zero_iff
      L.field (𝓞 L.field)).not.mpr
        (finiteStageHilbert90DescendedIdeal_ne_zero
          F hcubic f hf L hvalues)
  · exact (finiteStageHilbert90PrincipalIdeal
      F hcubic f hf L hvalues).ne_zero
  · intro v
    let p : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
      v.under (𝓞 F)
    let P : p.asIdeal.primesOver (𝓞 L.field) := by
      refine ⟨v.asIdeal, v.isPrime, ?_⟩
      change v.asIdeal.LiesOver (v.asIdeal.under (𝓞 F))
      exact inferInstance
    have hunr : v.asIdeal.ramificationIdx (𝓞 F) = 1 := by
      exact finite_galois_subextension_of_maximalUnramified_locally_unramified
        F 3 p.asIdeal p.isPrime p.ne_bot L.field v.asIdeal P.2
    change FractionalIdeal.count L.field v
        (FractionalIdeal.extendedHom L.field (𝓞 L.field)
          (Submission.Tower.FractionalIdealExponents.ofExponent
            (finiteStageHilbert90BaseExponent
              F hcubic f hf L hvalues))) = _
    rw [Submission.Tower.FractionalIdealExponents.count_extendedHom_ofExponent
      (finiteStageHilbert90BaseExponent F hcubic f hf L hvalues) v hunr]
    change finiteStageHilbert90BaseExponent F hcubic f hf L hvalues p = _
    exact finiteStageHilbert90BaseExponent_eq_count
      F hcubic f hf L hvalues p P

end Submission.Tower.TowerUnits
