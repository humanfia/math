import Submission.Tower.CyclicCubicBase
import Submission.Tower.ElementaryQuotientRank
import Submission.Tower.FixedPrimeNumerics

namespace Submission.Tower

open NumberField

set_option linter.style.haveILetI false

/-- The explicit prime certificate, cyclic-cubic construction, generator-rank
bridge, and both fixed numerical estimates packaged into one unconditional
base-field theorem. -/
theorem exists_fixed_cyclic_cubic_base :
    ∃ (F M : Type)
      (_ : Field F) (_ : Field M)
      (_ : CharZero F) (_ : CharZero M)
      (_ : NumberField F) (_ : NumberField M)
      (_ : IsTotallyReal F) (_ : IsTotallyReal M)
      (_ : IsGalois ℚ F) (_ : IsGalois ℚ M)
      (_ : Algebra F M) (_ : IsGalois F M),
      Module.finrank ℚ F = 3 ∧
      Module.finrank F M = 3 ^ (ExplicitPrimeFamily.ell - 1) ∧
      (NumberField.discr F).natAbs =
        (∏ i, ExplicitPrimeFamily.r i) ^ 2 ∧
      Nonempty ((M ≃ₐ[F] M) ≃*
        Multiplicative (Fin (ExplicitPrimeFamily.ell - 1) → ZMod 3)) ∧
      IsPGroup 3 (M ≃ₐ[F] M) ∧
      IsEverywhereUnramified F M ∧
      ExplicitPrimeFamily.ell - 1 ≤
        generatorRank (MaxUnramifiedProPGaloisGroup F 3) ∧
      4 * (Nat.clog 3 (NumberField.classNumber F) + 2 +
        3 * FixedPrimeNumerics.t) ≤
          (ExplicitPrimeFamily.ell - 1) ^ 2 ∧
      0 < (FixedPrimeNumerics.t : ℝ) * Real.log 2 -
        Real.log ((max 2 (2 * NumberField.rootDiscr F)) ^ (8 : ℝ)) := by
  letI : Fact (Nat.Prime 3) := Nat.fact_prime_three
  rcases proposition_3_2 ExplicitPrimeFamily.ell
      ExplicitPrimeFamily.ell_pos ExplicitPrimeFamily.r
      ExplicitPrimeFamily.r_prime ExplicitPrimeFamily.r_injective
      ExplicitPrimeFamily.r_mod_three with
    ⟨F, M, hFieldF, hFieldM, hCharZeroF, hCharZeroM,
      hNumberFieldF, hNumberFieldM, hTotallyRealF, hTotallyRealM,
      hGaloisQF, hGaloisQM, hAlgebraFM, hGaloisFM, hcubic, hdegree,
      hdiscF, _hdiscM, _hpowRel, _hpowAbs, _hcommRel, _hcommAbs,
      _hcard, helem, hpgroup, hunramified⟩
  letI : Field F := hFieldF
  letI : Field M := hFieldM
  letI : CharZero F := hCharZeroF
  letI : CharZero M := hCharZeroM
  letI : NumberField F := hNumberFieldF
  letI : NumberField M := hNumberFieldM
  letI : IsTotallyReal F := hTotallyRealF
  letI : IsTotallyReal M := hTotallyRealM
  letI : IsGalois ℚ F := hGaloisQF
  letI : IsGalois ℚ M := hGaloisQM
  letI : Algebra F M := hAlgebraFM
  letI : IsGalois F M := hGaloisFM
  have hgen : ExplicitPrimeFamily.ell - 1 ≤
      generatorRank (MaxUnramifiedProPGaloisGroup F 3) :=
    generatorRank_ge_of_unramified_elementary_quotient
      F 3 M hunramified hpgroup (ExplicitPrimeFamily.ell - 1) helem
  have hnumeric :=
    FixedPrimeNumerics.fixed_gs_numeric F hcubic hdiscF
  have hgamma :=
    FixedPrimeNumerics.fixed_gamma_positive F hcubic hdiscF
  exact ⟨F, M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    hcubic, hdegree, hdiscF, helem, hpgroup, hunramified,
    hgen, hnumeric, hgamma⟩

end Submission.Tower
