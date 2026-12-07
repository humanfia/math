import Submission.SieveSelbergNormalization
import Mathlib.NumberTheory.LSeries.DirichletContinuation

open scoped ArithmeticFunction.Moebius LSeries.notation Topology

namespace Submission.SieveMoebiusLSeries

open Filter

noncomputable def coprimeMoebiusCoefficient (modulus value : ℕ) : ℂ :=
  (1 : DirichletCharacter ℂ modulus) value *
    (ArithmeticFunction.moebius value : ℂ)

lemma coprimeMoebiusCoefficient_eq_ite (modulus value : ℕ) :
    coprimeMoebiusCoefficient modulus value =
      if modulus.Coprime value then
        (ArithmeticFunction.moebius value : ℂ) else 0 := by
  by_cases hCoprime : modulus.Coprime value
  · have hUnit : IsUnit (value : ZMod modulus) :=
      (ZMod.isUnit_iff_coprime value modulus).mpr hCoprime.symm
    rw [coprimeMoebiusCoefficient, MulChar.one_apply hUnit, one_mul,
      if_pos hCoprime]
  · have hNotUnit : ¬IsUnit (value : ZMod modulus) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h => hCoprime h.symm
    rw [coprimeMoebiusCoefficient, MulChar.map_nonunit _ hNotUnit,
      zero_mul, if_neg hCoprime]

noncomputable def coprimeMoebiusLSeries (modulus : ℕ) (s : ℂ) : ℂ :=
  LSeries (coprimeMoebiusCoefficient modulus) s

noncomputable def trivialCharacterResidue (modulus : ℕ) : ℂ :=
  ∏ prime ∈ modulus.primeFactors, (1 - (prime : ℂ)⁻¹)

lemma trivialCharacterResidue_eq_totient_div
    {modulus : ℕ} (hModulus : modulus ≠ 0) :
    trivialCharacterResidue modulus =
      (Nat.totient modulus : ℂ) / modulus := by
  have hEulerQ := Nat.totient_eq_mul_prod_factors modulus
  have hEuler := congrArg (algebraMap ℚ ℂ) hEulerQ
  simp only [map_mul, map_prod, map_sub, map_one, map_inv₀,
    map_natCast] at hEuler
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hModulus)).mpr
  rw [trivialCharacterResidue]
  simpa [mul_comm] using hEuler.symm

lemma coprimeMoebiusLSeries_summable
    (modulus : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (coprimeMoebiusCoefficient modulus) s := by
  unfold coprimeMoebiusCoefficient
  change LSeriesSummable
    ((fun value : ℕ =>
      (1 : DirichletCharacter ℂ modulus) (value : ZMod modulus)) *
      (fun value : ℕ => (ArithmeticFunction.moebius value : ℂ))) s
  exact DirichletCharacter.LSeriesSummable_mul
    (1 : DirichletCharacter ℂ modulus)
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)

lemma trivialCharacterResidue_ne_zero (modulus : ℕ) :
    trivialCharacterResidue modulus ≠ 0 := by
  rw [trivialCharacterResidue, Finset.prod_ne_zero_iff]
  intro prime hPrime
  rw [sub_ne_zero]
  intro hInv
  have hPrimeNat := Nat.prime_of_mem_primeFactors hPrime
  have hPrimeComplex : (prime : ℂ) ≠ 0 := by exact_mod_cast hPrimeNat.ne_zero
  have h := congr_arg (fun value : ℂ => value * prime) hInv
  field_simp at h
  apply hPrimeNat.ne_one
  exact_mod_cast h

lemma trivialLFunction_mul_coprimeMoebiusLSeries
    (modulus : ℕ) [NeZero modulus] {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunctionTrivChar modulus s *
        coprimeMoebiusLSeries modulus s = 1 := by
  rw [DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_eq_LSeries _ hs]
  unfold coprimeMoebiusLSeries coprimeMoebiusCoefficient
  change LSeries (fun value : ℕ =>
      (1 : DirichletCharacter ℂ modulus) (value : ZMod modulus)) s *
    LSeries ((fun value : ℕ =>
      (1 : DirichletCharacter ℂ modulus) (value : ZMod modulus)) *
      (fun value : ℕ => (ArithmeticFunction.moebius value : ℂ))) s = 1
  exact DirichletCharacter.LSeries.mul_mu_eq_one
    (1 : DirichletCharacter ℂ modulus) hs

lemma coprimeMoebiusLSeries_eq_inv_trivialLFunction
    (modulus : ℕ) [NeZero modulus] {s : ℂ} (hs : 1 < s.re) :
    coprimeMoebiusLSeries modulus s =
      (DirichletCharacter.LFunctionTrivChar modulus s)⁻¹ :=
  eq_inv_of_mul_eq_one_right
    (trivialLFunction_mul_coprimeMoebiusLSeries modulus hs)

theorem tendsto_coprimeMoebiusLSeries_div_sub_one
    (modulus : ℕ) [NeZero modulus] :
    Tendsto (fun s : ℂ => coprimeMoebiusLSeries modulus s / (s - 1))
      (nhdsWithin 1 {s : ℂ | 1 < s.re})
      (𝓝 (trivialCharacterResidue modulus)⁻¹) := by
  have hSubset : {s : ℂ | 1 < s.re} ⊆ ({1} : Set ℂ)ᶜ := by
    rintro s hs rfl
    norm_num at hs
  have hResidue :
      Tendsto
        (fun s : ℂ => (s - 1) *
          DirichletCharacter.LFunctionTrivChar modulus s)
        (nhdsWithin 1 {s : ℂ | 1 < s.re})
        (𝓝 (trivialCharacterResidue modulus)) := by
    apply tendsto_nhdsWithin_mono_left hSubset
    exact DirichletCharacter.LFunctionTrivChar_residue_one
  apply (hResidue.inv₀ (trivialCharacterResidue_ne_zero modulus)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsRe : 1 < s.re := hs
  rw [coprimeMoebiusLSeries_eq_inv_trivialLFunction modulus hsRe]
  rw [div_eq_mul_inv, mul_inv]
  ac_rfl

theorem tendsto_coprimeMoebiusLSeries_div_sub_one_totient
    (modulus : ℕ) [NeZero modulus] :
    Tendsto (fun s : ℂ => coprimeMoebiusLSeries modulus s / (s - 1))
      (nhdsWithin 1 {s : ℂ | 1 < s.re})
      (𝓝 ((modulus : ℂ) / Nat.totient modulus)) := by
  have hModulus : modulus ≠ 0 := NeZero.ne modulus
  have hTotient : Nat.totient modulus ≠ 0 :=
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hModulus)).ne'
  convert tendsto_coprimeMoebiusLSeries_div_sub_one modulus using 1
  rw [trivialCharacterResidue_eq_totient_div hModulus]
  field_simp

lemma trivialCharacterResidue_one : trivialCharacterResidue 1 = 1 := by
  simp [trivialCharacterResidue]

lemma coprimeMoebiusCoefficient_one (value : ℕ) :
    coprimeMoebiusCoefficient 1 value =
      (ArithmeticFunction.moebius value : ℂ) := by
  simp [coprimeMoebiusCoefficient_eq_ite]

theorem tendsto_moebiusLSeries_div_sub_one :
    Tendsto (fun s : ℂ => coprimeMoebiusLSeries 1 s / (s - 1))
      (nhdsWithin 1 {s : ℂ | 1 < s.re}) (𝓝 1) := by
  simpa using tendsto_coprimeMoebiusLSeries_div_sub_one_totient 1

end Submission.SieveMoebiusLSeries
