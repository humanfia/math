import Submission.IdealClass
import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Span
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Root discriminant after adjoining a square root of minus one

This proof is adapted from `logical-intelligence/erdos-unit-distance`,
commit `b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e`, file
`ErdosUnitDistance/Internal/NumberFields/RootDiscrAdjoinI.lean`, under the
Apache-2.0 license.
-/

namespace Submission.RootDiscriminant

open Submission.IdealClass

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

theorem admissibleDatum_finrankK_eq_two_mul_f (𝒟 : AdmissibleDatum) :
  Module.finrank ℚ 𝒟.K = 2 * AdmissibleDatum.f 𝒟 := by
  calc
    Module.finrank ℚ 𝒟.K = Module.finrank ℚ 𝒟.L * Module.finrank 𝒟.L 𝒟.K := by
      symm
      exact Module.finrank_mul_finrank ℚ 𝒟.L 𝒟.K
    _ = AdmissibleDatum.f 𝒟 * 2 := by
      rw [AdmissibleDatum.f, Algebra.IsQuadraticExtension.finrank_eq_two 𝒟.L 𝒟.K]
    _ = 2 * AdmissibleDatum.f 𝒟 := by
      ring

theorem admissibleDatum_finrankK_eq_two_mul_f_anyAlg (𝒟 : AdmissibleDatum) [hAlg : Algebra ℚ 𝒟.K] :
  Module.finrank ℚ 𝒟.K = 2 * AdmissibleDatum.f 𝒟 := by
  have hinst : hAlg = 𝒟.algebra_ℚK := by
    exact Subsingleton.elim _ _
  cases hinst
  exact admissibleDatum_finrankK_eq_two_mul_f 𝒟

def admissibleDatum_iO (𝒟 : AdmissibleDatum) : NumberField.RingOfIntegers 𝒟.K :=
  ⟨𝒟.i_K, by
    refine ⟨(Polynomial.X ^ 2 + Polynomial.C (1 : ℤ) : Polynomial ℤ), ?_, ?_⟩
    · simpa using
        (Polynomial.monic_X_pow_add_C (a := (1 : ℤ)) (n := 2) (by decide))
    · rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simpa [pow_two, 𝒟.i_K_sq]⟩

theorem admissibleDatum_iO_field_minpoly_eq (𝒟 : AdmissibleDatum) :
  minpoly 𝒟.L (((admissibleDatum_iO 𝒟 : NumberField.RingOfIntegers 𝒟.K) : 𝒟.K)) =
    Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L) := by
  classical
  let x : 𝒟.K := ((admissibleDatum_iO 𝒟 : NumberField.RingOfIntegers 𝒟.K) : 𝒟.K)
  change minpoly 𝒟.L x = Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L)
  have hx : x = 𝒟.i_K := by
    rfl
  have hx_int : IsIntegral 𝒟.L x := by
    letI : Algebra.IsIntegral 𝒟.L 𝒟.K := Algebra.IsIntegral.of_finite 𝒟.L 𝒟.K
    exact (Algebra.isIntegral_def.mp inferInstance) x
  have hnat : (minpoly 𝒟.L x).natDegree = 2 := by
    have hadjoin : Algebra.adjoin 𝒟.L ({x} : Set 𝒟.K) = ⊤ := by
      rw [hx]
      exact 𝒟.adjoin_i_K_eq_top
    have hprim : IntermediateField.adjoin 𝒟.L ({x} : Set 𝒟.K) = ⊤ :=
      IntermediateField.adjoin_eq_top_of_algebra (F := 𝒟.L) (S := ({x} : Set 𝒟.K)) hadjoin
    simpa [Algebra.IsQuadraticExtension.finrank_eq_two 𝒟.L 𝒟.K] using
      (Field.primitive_element_iff_minpoly_natDegree_eq (F := 𝒟.L) (E := 𝒟.K) x).1 (by simpa using hprim)
  have hdiv : minpoly 𝒟.L x ∣ Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L) := by
    refine minpoly.dvd (A := 𝒟.L) (x := x) ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    have hsq : x ^ 2 = (-1 : 𝒟.K) := by
      simpa [hx, pow_two] using 𝒟.i_K_sq
    rw [hsq]
    simpa
  have hmonic_min : (minpoly 𝒟.L x).Monic := minpoly.monic hx_int
  have hmonic_poly : (Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L)).Monic := by
    simpa using (Polynomial.monic_X_pow_add_C (a := (1 : 𝒟.L)) (n := 2) (by decide))
  have hdeg_poly : (Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L)).natDegree = 2 := by
    simpa using (Polynomial.natDegree_X_pow_add_C (R := 𝒟.L) (n := 2) (r := (1 : 𝒟.L)))
  have hne_poly : (Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L)) ≠ 0 := by
    exact hmonic_poly.ne_zero
  have hassoc : Associated (minpoly 𝒟.L x) (Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L)) := by
    apply Polynomial.associated_of_dvd_of_natDegree_le hdiv hne_poly
    rw [hdeg_poly, hnat]
  have hnorm : normalize (minpoly 𝒟.L x) = normalize (Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L)) :=
    (normalize_eq_normalize_iff_associated).2 hassoc
  rw [hmonic_min.normalize_eq_self] at hnorm
  rw [hmonic_poly.normalize_eq_self] at hnorm
  exact hnorm

theorem admissibleDatum_iO_minpoly_eq (𝒟 : AdmissibleDatum) :
  minpoly (NumberField.RingOfIntegers 𝒟.L) (admissibleDatum_iO 𝒟) =
    Polynomial.X ^ 2 + Polynomial.C (1 : NumberField.RingOfIntegers 𝒟.L) := by
  classical
  let x : NumberField.RingOfIntegers 𝒟.K := admissibleDatum_iO 𝒟
  change minpoly (NumberField.RingOfIntegers 𝒟.L) x =
    Polynomial.X ^ 2 + Polynomial.C (1 : NumberField.RingOfIntegers 𝒟.L)
  have hx_field :
      minpoly 𝒟.L ((x : NumberField.RingOfIntegers 𝒟.K) : 𝒟.K) =
        Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L) := by
    simpa [x] using admissibleDatum_iO_field_minpoly_eq 𝒟
  have hfrac :=
    minpoly.isIntegrallyClosed_eq_field_fractions
      (R := NumberField.RingOfIntegers 𝒟.L)
      (S := NumberField.RingOfIntegers 𝒟.K)
      (K := 𝒟.L)
      (L := 𝒟.K)
      (s := x)
      (hs := by
        exact (Algebra.isIntegral_def.mp
          (NumberField.RingOfIntegers.extension_algebra_isIntegral
            (K := 𝒟.L) (L := 𝒟.K))) x)
  have hmap_rhs :
      (Polynomial.X ^ 2 + Polynomial.C (1 : NumberField.RingOfIntegers 𝒟.L)).map
          (algebraMap (NumberField.RingOfIntegers 𝒟.L) 𝒟.L) =
        Polynomial.X ^ 2 + Polynomial.C (1 : 𝒟.L) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      RingHom.map_one, Polynomial.map_one]
  apply (Polynomial.map_injective
    (f := algebraMap (NumberField.RingOfIntegers 𝒟.L) 𝒟.L)
    (hf := IsFractionRing.injective (NumberField.RingOfIntegers 𝒟.L) 𝒟.L))
  exact hfrac.symm.trans (hx_field.trans hmap_rhs.symm)

theorem admissibleDatum_two_iO_mem_differentIdeal (𝒟 : AdmissibleDatum) :
  2 * admissibleDatum_iO 𝒟 ∈
    differentIdeal (NumberField.RingOfIntegers 𝒟.L) (NumberField.RingOfIntegers 𝒟.K) := by
  have h :=
    aeval_derivative_mem_differentIdeal
      (A := NumberField.RingOfIntegers 𝒟.L)
      (K := 𝒟.L)
      (L := 𝒟.K)
      (B := NumberField.RingOfIntegers 𝒟.K)
      (x := admissibleDatum_iO 𝒟)
      (by
        have hi : algebraMap (NumberField.RingOfIntegers 𝒟.K) 𝒟.K
            (admissibleDatum_iO 𝒟) = 𝒟.i_K := rfl
        rw [hi]
        exact 𝒟.adjoin_i_K_eq_top)
  simpa [admissibleDatum_iO_minpoly_eq,
    show (1 + 1 : NumberField.RingOfIntegers 𝒟.K) = 2 by norm_num] using h

theorem admissibleDatum_differentIdeal_absNorm_le_four_pow_f (𝒟 : AdmissibleDatum) :
  Ideal.absNorm
      (differentIdeal (NumberField.RingOfIntegers 𝒟.L) (NumberField.RingOfIntegers 𝒟.K))
    ≤ 4 ^ (AdmissibleDatum.f 𝒟) := by
  let A := NumberField.RingOfIntegers 𝒟.K
  let I : Ideal A :=
    differentIdeal (NumberField.RingOfIntegers 𝒟.L) A
  have hiO_unit : IsUnit (admissibleDatum_iO 𝒟) := by
    refine ⟨⟨admissibleDatum_iO 𝒟, -admissibleDatum_iO 𝒟, ?_, ?_⟩, rfl⟩
    · ext
      change 𝒟.i_K * (-𝒟.i_K) = 1
      calc
        𝒟.i_K * (-𝒟.i_K) = -(𝒟.i_K * 𝒟.i_K) := by ring
        _ = -(-1) := by rw [𝒟.i_K_sq]
        _ = 1 := by norm_num
    · ext
      change (-𝒟.i_K) * 𝒟.i_K = 1
      calc
        (-𝒟.i_K) * 𝒟.i_K = -(𝒟.i_K * 𝒟.i_K) := by ring
        _ = -(-1) := by rw [𝒟.i_K_sq]
        _ = 1 := by norm_num
  have hspan_le : Ideal.span ({2 * admissibleDatum_iO 𝒟} : Set A) ≤ I := by
    rw [Ideal.span_singleton_le_iff_mem]
    simpa [I, A] using admissibleDatum_two_iO_mem_differentIdeal 𝒟
  have hdiv : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span ({2 * admissibleDatum_iO 𝒟} : Set A)) := by
    exact Ideal.absNorm_dvd_absNorm_of_le hspan_le
  have hspan_eq : Ideal.span ({2 * admissibleDatum_iO 𝒟} : Set A) = Ideal.span ({(2 : A)} : Set A) := by
    simpa [A, mul_comm] using
      (Ideal.span_singleton_mul_right_unit (a := admissibleDatum_iO 𝒟) hiO_unit (x := (2 : A)))
  have hrank0 : Module.finrank ℤ A = Module.finrank ℚ 𝒟.K := by
    simpa [A] using (IsIntegralClosure.rank ℤ ℚ 𝒟.K A)
  have hfinrankK : Module.finrank ℚ 𝒟.K = 2 * AdmissibleDatum.f 𝒟 := by
    calc
      Module.finrank ℚ 𝒟.K = Module.finrank ℚ 𝒟.L * Module.finrank 𝒟.L 𝒟.K := by
        symm
        exact Module.finrank_mul_finrank ℚ 𝒟.L 𝒟.K
      _ = AdmissibleDatum.f 𝒟 * 2 := by
        rw [AdmissibleDatum.f, Algebra.IsQuadraticExtension.finrank_eq_two 𝒟.L 𝒟.K]
      _ = 2 * AdmissibleDatum.f 𝒟 := by ring
  have hrank : Module.finrank ℤ A = 2 * AdmissibleDatum.f 𝒟 := by
    rw [hrank0, hfinrankK]
  have hnorm2Q : ((Algebra.norm ℤ (2 : A) : ℤ) : ℚ) = ((2 : ℚ) ^ (2 * AdmissibleDatum.f 𝒟)) := by
    calc
      ((Algebra.norm ℤ (2 : A) : ℤ) : ℚ) = algebraMap ℤ ℚ (Algebra.intNorm ℤ A (2 : A)) := by
        rw [Algebra.intNorm_eq_norm]
        rfl
      _ = Algebra.norm ℚ (((2 : A) : 𝒟.K)) := by
        simpa [A] using (Algebra.algebraMap_intNorm (A := ℤ) (K := ℚ) (L := 𝒟.K) (B := A) (x := (2 : A)))
      _ = Algebra.norm ℚ (2 : 𝒟.K) := by rfl
      _ = (2 : ℚ) ^ Module.finrank ℚ 𝒟.K := by
        simpa using (Algebra.norm_algebraMap
          (R := ℚ) (S := 𝒟.K) (x := (2 : ℚ)))
      _ = ((2 : ℚ) ^ (2 * AdmissibleDatum.f 𝒟)) := by rw [hfinrankK]
  have hnorm2 : Algebra.norm ℤ (2 : A) = (2 : ℤ) ^ (2 * AdmissibleDatum.f 𝒟) := by
    apply Int.cast_injective (α := ℚ)
    calc
      ((Algebra.norm ℤ (2 : A) : ℤ) : ℚ) = (2 : ℚ) ^ (2 * AdmissibleDatum.f 𝒟) := hnorm2Q
      _ = (((2 : ℤ) ^ (2 * AdmissibleDatum.f 𝒟) : ℤ) : ℚ) := by norm_num
  have hspan_norm : Ideal.absNorm (Ideal.span ({(2 : A)} : Set A)) = 4 ^ AdmissibleDatum.f 𝒟 := by
    rw [Ideal.absNorm_span_singleton, hnorm2]
    norm_num [pow_mul]
  have hdiv' : Ideal.absNorm I ∣ 4 ^ AdmissibleDatum.f 𝒟 := by
    rw [hspan_eq, hspan_norm] at hdiv
    exact hdiv
  exact Nat.le_of_dvd (by positivity) hdiv'

theorem admissibleDatum_natAbs_discr_K_le_four_pow_f_mul_natAbs_discr_L_sq (𝒟 : AdmissibleDatum) :
  (NumberField.discr 𝒟.K).natAbs ≤
    4 ^ (AdmissibleDatum.f 𝒟) * (NumberField.discr 𝒟.L).natAbs ^ 2 := by
  let D := Ideal.absNorm
    (differentIdeal (NumberField.RingOfIntegers 𝒟.L) (NumberField.RingOfIntegers 𝒟.K))
  have hD : D ≤ 4 ^ (AdmissibleDatum.f 𝒟) := by
    simpa [D] using admissibleDatum_differentIdeal_absNorm_le_four_pow_f 𝒟
  have hdisc_nat : (NumberField.discr 𝒟.K).natAbs =
      D * (NumberField.discr 𝒟.L).natAbs ^ 2 := by
    simpa [D, Algebra.IsQuadraticExtension.finrank_eq_two 𝒟.L 𝒟.K] using
      (NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        𝒟.L (NumberField.RingOfIntegers 𝒟.L) 𝒟.K (NumberField.RingOfIntegers 𝒟.K))
  calc
    (NumberField.discr 𝒟.K).natAbs = D * (NumberField.discr 𝒟.L).natAbs ^ 2 := hdisc_nat
    _ ≤ 4 ^ (AdmissibleDatum.f 𝒟) * (NumberField.discr 𝒟.L).natAbs ^ 2 :=
      Nat.mul_le_mul_right ((NumberField.discr 𝒟.L).natAbs ^ 2) hD

theorem rootDiscr_adjoin_i_bound (𝒟 : AdmissibleDatum) :
  NumberField.rootDiscr 𝒟.K ≤ 2 * NumberField.rootDiscr 𝒟.L := by
  have hdisc : ((NumberField.discr 𝒟.K).natAbs : ℝ) ≤ (4 : ℝ) ^ (AdmissibleDatum.f 𝒟) *
      ((NumberField.discr 𝒟.L).natAbs : ℝ) ^ 2 := by
    exact_mod_cast admissibleDatum_natAbs_discr_K_le_four_pow_f_mul_natAbs_discr_L_sq 𝒟
  let n : ℕ := 2 * AdmissibleDatum.f 𝒟
  have hfinrankK' := by
    letI : Algebra ℚ 𝒟.K := DivisionRing.toRatAlgebra
    show ((Module.finrank ℚ 𝒟.K : ℕ) : ℝ) = (n : ℝ)
    exact_mod_cast admissibleDatum_finrankK_eq_two_mul_f_anyAlg (𝒟 := 𝒟)
  have hfinrankK_inv := by
    letI : Algebra ℚ 𝒟.K := DivisionRing.toRatAlgebra
    show (((Module.finrank ℚ 𝒟.K : ℕ) : ℝ)⁻¹) = ((n : ℝ)⁻¹)
    simpa using congrArg Inv.inv hfinrankK'
  have hrootK : NumberField.rootDiscr 𝒟.K = ((NumberField.discr 𝒟.K).natAbs : ℝ) ^ ((n : ℝ)⁻¹) := by
    rw [NumberField.rootDiscr_def, ← Nat.cast_natAbs]
    exact congrArg (fun t : ℝ => ((NumberField.discr 𝒟.K).natAbs : ℝ) ^ t) hfinrankK_inv
  have hrootL : NumberField.rootDiscr 𝒟.L =
      ((NumberField.discr 𝒟.L).natAbs : ℝ) ^ ((AdmissibleDatum.f 𝒟 : ℝ)⁻¹) := by
    rw [NumberField.rootDiscr_def, AdmissibleDatum.f, ← Nat.cast_natAbs]
  have hn : n ≠ 0 := by
    dsimp [n]
    exact Nat.mul_ne_zero (by decide) (Nat.ne_of_gt 𝒟.f_pos)
  have hexp_nonneg : 0 ≤ ((n : ℝ)⁻¹) := by
    positivity
  have hpow := Real.rpow_le_rpow (by positivity) hdisc hexp_nonneg
  have hpow4 : (4 : ℝ) ^ (AdmissibleDatum.f 𝒟) = (2 : ℝ) ^ n := by
    dsimp [n]
    rw [pow_mul]
    norm_num
  have hfour : ((4 : ℝ) ^ (AdmissibleDatum.f 𝒟)) ^ ((n : ℝ)⁻¹) = 2 := by
    rw [hpow4]
    exact Real.pow_rpow_inv_natCast (by positivity) hn
  have hf_ne : (AdmissibleDatum.f 𝒟 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt 𝒟.f_pos)
  have hn_cast : (n : ℝ) = 2 * (AdmissibleDatum.f 𝒟 : ℝ) := by
    dsimp [n]
    norm_num [Nat.cast_mul]
  have hLfactor : ((((NumberField.discr 𝒟.L).natAbs : ℝ) ^ 2) ^ ((n : ℝ)⁻¹)) =
      ((NumberField.discr 𝒟.L).natAbs : ℝ) ^ ((AdmissibleDatum.f 𝒟 : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast_mul
      (show 0 ≤ ((NumberField.discr 𝒟.L).natAbs : ℝ) by positivity) 2 ((n : ℝ)⁻¹)]
    have hmul : (2 : ℝ) * ((n : ℝ)⁻¹) = (AdmissibleDatum.f 𝒟 : ℝ)⁻¹ := by
      rw [hn_cast]
      field_simp [hf_ne]
    simpa using congrArg (fun t : ℝ => ((NumberField.discr 𝒟.L).natAbs : ℝ) ^ t) hmul
  calc
    NumberField.rootDiscr 𝒟.K = ((NumberField.discr 𝒟.K).natAbs : ℝ) ^ ((n : ℝ)⁻¹) := hrootK
    _ ≤ ((4 : ℝ) ^ (AdmissibleDatum.f 𝒟) * ((NumberField.discr 𝒟.L).natAbs : ℝ) ^ 2) ^ ((n : ℝ)⁻¹) := hpow
    _ = ((4 : ℝ) ^ (AdmissibleDatum.f 𝒟)) ^ ((n : ℝ)⁻¹) *
          ((((NumberField.discr 𝒟.L).natAbs : ℝ) ^ 2) ^ ((n : ℝ)⁻¹)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
    _ = 2 * ((NumberField.discr 𝒟.L).natAbs : ℝ) ^ ((AdmissibleDatum.f 𝒟 : ℝ)⁻¹) := by
          rw [hfour, hLfactor]
    _ = 2 * NumberField.rootDiscr 𝒟.L := by rw [hrootL]


end Submission.RootDiscriminant
