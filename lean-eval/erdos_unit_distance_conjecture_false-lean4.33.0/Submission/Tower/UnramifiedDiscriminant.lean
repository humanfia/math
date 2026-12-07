/-
Adapted from `logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/NumberFields/UnramifiedDiscriminant.lean`.
-/

import Submission.Tower.IsEverywhereUnramified
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified

set_option linter.style.haveILetI false

namespace Submission.Tower

open NumberField

theorem disc_eq_of_unramified
    (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] [FiniteDimensional F M]
    (h_finite : ∀ (𝔭 : Ideal (𝓞 F)) (𝔓 : Ideal (𝓞 M)),
        𝔭.IsPrime → 𝔭 ≠ ⊥ →
        𝔓 ∈ 𝔭.primesOver (𝓞 M) →
        𝔓.ramificationIdx (𝓞 F) = 1) :
    (NumberField.discr M).natAbs =
      (NumberField.discr F).natAbs ^ Module.finrank F M := by
  have h_main :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      F (𝓞 F) M (𝓞 M)
  have h_diff_top : differentIdeal (𝓞 F) (𝓞 M) = ⊤ := by
    by_contra h_ne_top
    obtain ⟨P, hPmax, hPle⟩ :=
      Ideal.exists_le_maximal (differentIdeal (𝓞 F) (𝓞 M)) h_ne_top
    have hPdvd : P ∣ differentIdeal (𝓞 F) (𝓞 M) := Ideal.dvd_iff_le.mpr hPle
    have hPprime : P.IsPrime := hPmax.isPrime
    have hPne_bot : P ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hPmax
        (RingOfIntegers.not_isField M)
    have hUne_bot : P.under (𝓞 F) ≠ ⊥ :=
      Ideal.under_ne_bot (𝓞 F) hPne_bot
    have hUprime : (P.under (𝓞 F)).IsPrime :=
      Ideal.IsPrime.under (𝓞 F) P
    have hLies : P.LiesOver (P.under (𝓞 F)) := Ideal.over_under _
    have hPmem : P ∈ (P.under (𝓞 F)).primesOver (𝓞 M) :=
      ⟨hPprime, hLies⟩
    have h_ram_one : P.ramificationIdx (𝓞 F) = 1 :=
      h_finite (P.under (𝓞 F)) P hUprime hUne_bot hPmem
    letI : P.IsPrime := hPprime
    have h_unram : Algebra.IsUnramifiedAt (𝓞 F) P :=
      Ideal.ramificationIdx_eq_one_iff.mp h_ram_one
    have h_not_dvd : ¬ P ∣ differentIdeal (𝓞 F) (𝓞 M) := by
      rw [not_dvd_differentIdeal_iff]
      exact h_unram
    exact h_not_dvd hPdvd
  rw [h_diff_top, Ideal.absNorm_top, one_mul] at h_main
  exact h_main

theorem IsEverywhereUnramified.discr_eq
    {F M : Type} [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] [FiniteDimensional F M]
    (h : IsEverywhereUnramified F M) :
    (NumberField.discr M).natAbs =
      (NumberField.discr F).natAbs ^ Module.finrank F M :=
  disc_eq_of_unramified F M h.1

/-- If the relative different is trivial, every finite prime is unramified. -/
theorem differentIdeal_eq_top_implies_unramified_at_finite
    (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] [FiniteDimensional F M] [IsScalarTower ℚ F M]
    (hDiff : differentIdeal (𝓞 F) (𝓞 M) = ⊤) :
    ∀ (𝔭 : Ideal (𝓞 F)) (𝔓 : Ideal (𝓞 M)),
      𝔭.IsPrime → 𝔭 ≠ ⊥ →
      𝔓 ∈ 𝔭.primesOver (𝓞 M) →
      𝔓.ramificationIdx (𝓞 F) = 1 := by
  intro 𝔭 𝔓 hp hne h𝔓
  rcases h𝔓 with ⟨hPprime, hPover⟩
  letI : Fact 𝔭.IsPrime := ⟨hp⟩
  letI : 𝔓.IsPrime := hPprime
  letI : 𝔓.LiesOver 𝔭 := hPover
  have hPneTop : 𝔓 ≠ ⊤ := hPprime.ne_top
  have hnotDvd : ¬ 𝔓 ∣ differentIdeal (𝓞 F) (𝓞 M) := by
    rw [hDiff, Ideal.dvd_iff_le]
    simpa using hPneTop
  have hunram : Algebra.IsUnramifiedAt (𝓞 F) 𝔓 :=
    (not_dvd_differentIdeal_iff (A := 𝓞 F) (B := 𝓞 M)
      (P := 𝔓)).mp hnotDvd
  letI : Algebra.IsUnramifiedAt (𝓞 F) 𝔓 := hunram
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
    (R := 𝓞 F) (p := 𝔓)

/-- Equality in the discriminant tower formula forces the relative different
to be trivial. -/
theorem discr_eq_implies_differentIdeal_eq_top
    (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] [FiniteDimensional F M] [IsScalarTower ℚ F M]
    (hDisc : (NumberField.discr M).natAbs =
      (NumberField.discr F).natAbs ^ Module.finrank F M) :
    differentIdeal (𝓞 F) (𝓞 M) = ⊤ := by
  let d := (NumberField.discr F).natAbs ^ Module.finrank F M
  have hmain :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
      F (𝓞 F) M (𝓞 M)
  rw [hDisc] at hmain
  have hd : d ≠ 0 := by
    dsimp [d]
    exact pow_ne_zero _
      (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero (K := F)))
  have hnorm : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 M)) = 1 := by
    have hcancel :
        Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 M)) * d = 1 * d := by
      simpa [d, Nat.mul_comm] using hmain.symm
    exact (mul_right_cancel₀ hd hcancel)
  exact Ideal.absNorm_eq_one_iff.mp hnorm

/-- A totally real top field supplies the archimedean clause of
everywhere-unramifiedness. -/
theorem totallyReal_lifts_real
    (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] [NumberField.IsTotallyReal M] :
    ∀ w : NumberField.InfinitePlace F, w.IsReal →
      ∀ w' : NumberField.InfinitePlace M,
        w'.comap (algebraMap F M) = w → w'.IsReal := by
  intro _w _hw w' _hw'
  simpa [NumberField.InfinitePlace.isReal_iff] using
    (NumberField.IsTotallyReal.complexEmbedding_isReal w'.embedding)

/-- The converse discriminant criterion used in the cyclic-cubic
construction. -/
theorem IsEverywhereUnramified.of_discr_eq_and_totallyReal
    (F M : Type) [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] [FiniteDimensional F M] [IsScalarTower ℚ F M]
    [NumberField.IsTotallyReal F] [NumberField.IsTotallyReal M]
    (_hOdd : Odd (Module.finrank F M))
    (hDisc : (NumberField.discr M).natAbs =
      (NumberField.discr F).natAbs ^ Module.finrank F M) :
    IsEverywhereUnramified F M := by
  refine ⟨?_, totallyReal_lifts_real F M⟩
  exact differentIdeal_eq_top_implies_unramified_at_finite F M
    (discr_eq_implies_differentIdeal_eq_top F M hDisc)

/-- Root discriminant is constant in a finite everywhere-unramified
extension. -/
theorem IsEverywhereUnramified.rootDiscr_eq
    {F M : Type} [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] (h : IsEverywhereUnramified F M) :
    NumberField.rootDiscr M = NumberField.rootDiscr F := by
  have hdiscNat := h.discr_eq
  have hdisc :
      ((|NumberField.discr M| : ℤ) : ℝ) =
        (((|NumberField.discr F| : ℤ) : ℝ) ^ Module.finrank F M) := by
    calc
      ((|NumberField.discr M| : ℤ) : ℝ) =
          ((NumberField.discr M).natAbs : ℝ) := by
        rw [Nat.cast_natAbs]
      _ = (((NumberField.discr F).natAbs : ℝ) ^
          Module.finrank F M) := by
        exact_mod_cast hdiscNat
      _ = (((|NumberField.discr F| : ℤ) : ℝ) ^
          Module.finrank F M) := by
        rw [Nat.cast_natAbs]
  rw [NumberField.rootDiscr_def, NumberField.rootDiscr_def, hdisc]
  rw [← Real.rpow_natCast_mul
    (by positivity : 0 ≤ ((|NumberField.discr F| : ℤ) : ℝ))]
  congr 1
  have hmul :
      (Module.finrank ℚ F : ℝ) * Module.finrank F M =
        Module.finrank ℚ M := by
    exact_mod_cast Module.finrank_mul_finrank ℚ F M
  have hF : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (ne_of_gt Module.finrank_pos)
  have hFM : (Module.finrank F M : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (ne_of_gt Module.finrank_pos)
  calc
    (Module.finrank F M : ℝ) * (Module.finrank ℚ M : ℝ)⁻¹ =
        (Module.finrank F M : ℝ) / Module.finrank ℚ M := by
      rw [div_eq_mul_inv]
    _ = (Module.finrank F M : ℝ) /
        ((Module.finrank ℚ F : ℝ) * Module.finrank F M) := by
      rw [← hmul]
    _ = (Module.finrank ℚ F : ℝ)⁻¹ := by
      field_simp [hF, hFM]

/-- The archimedean clause in everywhere-unramifiedness makes every finite
extension of a totally real base totally real. -/
theorem IsEverywhereUnramified.isTotallyReal
    {F M : Type} [Field F] [Field M] [NumberField F] [NumberField M]
    [Algebra F M] [NumberField.IsTotallyReal F]
    (h : IsEverywhereUnramified F M) :
    NumberField.IsTotallyReal M := by
  refine ⟨?_⟩
  intro w
  let v : NumberField.InfinitePlace F := w.comap (algebraMap F M)
  have hv : v.IsReal := NumberField.IsTotallyReal.isReal v
  exact h.2 v hv w rfl

end Submission.Tower
