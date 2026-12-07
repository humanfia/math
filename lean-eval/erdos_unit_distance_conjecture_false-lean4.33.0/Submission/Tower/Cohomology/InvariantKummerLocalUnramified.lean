import Submission.Tower.Cohomology.UnramifiedInvariantKummerDivisor
import Submission.Tower.Cohomology.KummerDivisorLocalUnramified

/-!
# Local unramifiedness from invariant Kummer divisor descent

The divisor of a cube-invariant radicand differs from an extended base
divisor by a multiple of three.  Consequently, wherever the extended base
divisor also has exponent divisible by three, a simple cubic root extension
is unramified (away from the places above three).

This statement deliberately retains the extended-base-divisor hypothesis:
discarding it would erase the global ideal/idèle obstruction.
-/

namespace Submission.Tower.Cohomology

open NumberField IsDedekindDomain
open HilbertRamification
open scoped NumberField nonZeroDivisors

noncomputable section

variable (K E : Type) [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]

/-- At a prime where both `3` and the descended base-divisor contribution
are locally trivial modulo three, adjoining a cube root of the invariant
radicand is unramified. -/
theorem invariantKummer_simpleExtension_unramified_of_extendedBase_count_dvd
    {L : Type}
    [Field L] [NumberField L] [Algebra E L]
    [FiniteDimensional E L] [IsGalois E L]
    (hunram : IsEverywhereUnramified K E)
    (a : Eˣ)
    (hinv : ∀ sigma : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map sigma a / a = b ^ 3)
    (beta : Lˣ)
    (hbeta : beta ^ 3 = Units.map (algebraMap E L).toMonoidHom a)
    (hgen : IntermediateField.adjoin E ({(beta : L)} : Set L) = ⊤)
    (v : HeightOneSpectrum (𝓞 E))
    (hbase :
      (3 : ℤ) ∣
        FractionalIdeal.count E v
          (FractionalIdeal.extendedHom E (𝓞 E)
            (unramifiedKummerBaseIdeal K E a)))
    (hthree : v.valuation E (3 : E) = 1) :
    ChosenFinitePlaceIsUnramified (K := E) (L := L) v := by
  have hdiff :
      (3 : ℤ) ∣
        FractionalIdeal.count E v
            (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) -
          FractionalIdeal.count E v
            (FractionalIdeal.extendedHom E (𝓞 E)
              (unramifiedKummerBaseIdeal K E a)) :=
    unramifiedKummer_three_dvd_discrepancy
      K E hunram a hinv v
  have hcount :
      (3 : ℤ) ∣
        FractionalIdeal.count E v
          (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) := by
    obtain ⟨x, hx⟩ := hdiff
    obtain ⟨y, hy⟩ := hbase
    refine ⟨x + y, ?_⟩
    omega
  exact
    kummerGeneratedExtension_chosenFinitePlaceIsUnramified_of_count_dvd
      (⟨3, by norm_num⟩ : ℕ+) a beta hbeta hgen v hcount hthree

end

end Submission.Tower.Cohomology
