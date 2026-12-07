import Submission.Tower.CyclotomicBaseChange
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# A coarse discriminant bound after adjoining a cube root of unity

For a cubic number field `F`, the extension `F(μ₃) / F` is quadratic.  The
different contains the derivative `2ζ₃ + 1`, whose square is `-3`.  Bounding
its absolute norm very coarsely gives

`|disc F(μ₃)| ≤ 3^6 * |disc F|^2`.

The deliberately non-sharp exponent is exactly what the fixed numerical
argument needs, and keeps the proof independent of a relative discriminant
formula for cyclotomic composita.
-/

open Polynomial NumberField

namespace Submission.Tower

noncomputable def cyclotomicThreeZetaInteger
    (F : Type) [Field F] [NumberField F] :
    𝓞 (CyclotomicField 3 F) :=
  (IsCyclotomicExtension.zeta_spec 3 F (CyclotomicField 3 F)).toInteger

@[simp] theorem cyclotomicThreeZetaInteger_coe
    (F : Type) [Field F] [NumberField F] :
    ((cyclotomicThreeZetaInteger F : 𝓞 (CyclotomicField 3 F)) :
      CyclotomicField 3 F) =
      IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F) :=
  rfl

theorem cyclotomicThree_zeta_relation
    (F : Type) [Field F] [NumberField F] :
    let z := IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F)
    z ^ 2 + z + 1 = 0 := by
  let K := CyclotomicField 3 F
  let z := IsCyclotomicExtension.zeta 3 F K
  have hz := IsCyclotomicExtension.zeta_isRoot 3 F K
  have hpoly : Polynomial.cyclotomic 3 K =
      (Polynomial.X ^ 2 + Polynomial.X + 1 : K[X]) := by
    norm_num
  rw [hpoly] at hz
  simpa [Polynomial.IsRoot] using hz

theorem cyclotomicThreeZetaInteger_minpoly
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    minpoly (𝓞 F) (cyclotomicThreeZetaInteger F) =
      Polynomial.X ^ 2 + Polynomial.X + 1 := by
  let K := CyclotomicField 3 F
  let z := IsCyclotomicExtension.zeta 3 F K
  let zO : 𝓞 K := cyclotomicThreeZetaInteger F
  have hz : IsPrimitiveRoot z 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  have hfield : minpoly F (zO : K) =
      Polynomial.X ^ 2 + Polynomial.X + 1 := by
    have hcyc : Polynomial.cyclotomic 3 F = minpoly F z :=
      hz.minpoly_eq_cyclotomic_of_irreducible
        (cyclotomicThree_irreducible_of_cubic F hcubic)
    have hpoly : Polynomial.cyclotomic 3 F =
        (Polynomial.X ^ 2 + Polynomial.X + 1 : F[X]) := by
      norm_num
    change minpoly F z = Polynomial.X ^ 2 + Polynomial.X + 1
    exact hcyc.symm.trans hpoly
  have hfrac :=
    minpoly.isIntegrallyClosed_eq_field_fractions
      (R := 𝓞 F) (S := 𝓞 K) (K := F) (L := K) (s := zO)
      (hs := Algebra.IsIntegral.isIntegral zO)
  have hmap :
      (Polynomial.X ^ 2 + Polynomial.X + 1 : (𝓞 F)[X]).map
          (algebraMap (𝓞 F) F) =
        (Polynomial.X ^ 2 + Polynomial.X + 1 : F[X]) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
  exact (Polynomial.map_injective
    (f := algebraMap (𝓞 F) F)
    (IsFractionRing.injective (𝓞 F) F)) (by
      calc
        (minpoly (𝓞 F) zO).map (algebraMap (𝓞 F) F) =
            minpoly F (zO : K) := hfrac.symm
        _ = Polynomial.X ^ 2 + Polynomial.X + 1 := hfield
        _ = ((Polynomial.X ^ 2 + Polynomial.X + 1 : (𝓞 F)[X])).map
            (algebraMap (𝓞 F) F) := hmap.symm)

theorem cyclotomicThree_derivative_mem_different
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    2 * cyclotomicThreeZetaInteger F + 1 ∈
      differentIdeal (𝓞 F) (𝓞 (CyclotomicField 3 F)) := by
  let K := CyclotomicField 3 F
  let z := IsCyclotomicExtension.zeta 3 F K
  let zO : 𝓞 K := cyclotomicThreeZetaInteger F
  have hz : IsPrimitiveRoot z 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  have h := aeval_derivative_mem_differentIdeal
    (A := 𝓞 F) (K := F) (L := K) (B := 𝓞 K) zO (by
      change Algebra.adjoin F {z} = ⊤
      exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hz)
  simpa [zO, cyclotomicThreeZetaInteger_minpoly F hcubic,
    show (1 + 1 : 𝓞 K) = 2 by norm_num] using h

theorem cyclotomicThree_derivative_sq
    (F : Type) [Field F] [NumberField F] :
    (2 * cyclotomicThreeZetaInteger F + 1) ^ 2 =
      (-3 : 𝓞 (CyclotomicField 3 F)) := by
  apply Subtype.ext
  change
    (2 * IsCyclotomicExtension.zeta 3 F (CyclotomicField 3 F) + 1) ^ 2 =
      (-3 : CyclotomicField 3 F)
  have hz := cyclotomicThree_zeta_relation F
  dsimp only at hz
  linear_combination 4 * hz

theorem cyclotomicThree_absolute_finrank
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    Module.finrank ℚ (CyclotomicField 3 F) = 6 := by
  rw [← Module.finrank_mul_finrank ℚ F (CyclotomicField 3 F),
    hcubic, cyclotomicThree_finrank_of_cubic F hcubic]

theorem cyclotomicThree_derivative_intNorm_natAbs_le
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    (Algebra.norm ℤ
        (2 * cyclotomicThreeZetaInteger F + 1)).natAbs ≤ 3 ^ 6 := by
  let K := CyclotomicField 3 F
  let A := 𝓞 K
  let d : A := 2 * cyclotomicThreeZetaInteger F + 1
  have hrank : Module.finrank ℤ A = 6 := by
    calc
      Module.finrank ℤ A = Module.finrank ℚ K := by
        simpa [A] using (IsIntegralClosure.rank ℤ ℚ K A)
      _ = 6 := cyclotomicThree_absolute_finrank F hcubic
  have hdsq : d ^ 2 = (-3 : A) := by
    simpa [d, A, K] using cyclotomicThree_derivative_sq F
  have hnormsq : (Algebra.norm ℤ d) ^ 2 = (-3 : ℤ) ^ 6 := by
    calc
      (Algebra.norm ℤ d) ^ 2 = Algebra.norm ℤ (d ^ 2) := by
        exact (map_pow (Algebra.norm ℤ) d 2).symm
      _ = Algebra.norm ℤ (-3 : A) := by rw [hdsq]
      _ = (-3 : ℤ) ^ Module.finrank ℤ A := by
        simpa using (Algebra.norm_algebraMap (R := ℤ) (S := A) (-3 : ℤ))
      _ = (-3 : ℤ) ^ 6 := by rw [hrank]
  have habssq : (Algebra.norm ℤ d).natAbs ^ 2 = 3 ^ 6 := by
    rw [← Int.natAbs_pow, hnormsq]
    norm_num
  change (Algebra.norm ℤ d).natAbs ≤ 3 ^ 6
  nlinarith [Nat.zero_le (Algebra.norm ℤ d).natAbs]

theorem cyclotomicThree_different_absNorm_le
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    Ideal.absNorm
        (differentIdeal (𝓞 F) (𝓞 (CyclotomicField 3 F))) ≤ 3 ^ 6 := by
  let K := CyclotomicField 3 F
  let A := 𝓞 K
  let d : A := 2 * cyclotomicThreeZetaInteger F + 1
  let I : Ideal A := differentIdeal (𝓞 F) A
  have hspan : Ideal.span ({d} : Set A) ≤ I := by
    rw [Ideal.span_singleton_le_iff_mem]
    simpa [d, I, A, K] using
      cyclotomicThree_derivative_mem_different F hcubic
  have hdiv : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span ({d} : Set A)) :=
    Ideal.absNorm_dvd_absNorm_of_le hspan
  have hspanNorm : Ideal.absNorm (Ideal.span ({d} : Set A)) ≤ 3 ^ 6 := by
    rw [Ideal.absNorm_span_singleton]
    simpa [d, A, K] using
      cyclotomicThree_derivative_intNorm_natAbs_le F hcubic
  have hdne : d ≠ 0 := by
    intro hd
    have hdsq : d ^ 2 = (-3 : A) := by
      simpa [d, A, K] using cyclotomicThree_derivative_sq F
    rw [hd] at hdsq
    norm_num at hdsq
  have hspanNe : Ideal.span ({d} : Set A) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hdne
  have hspanNormNe : Ideal.absNorm (Ideal.span ({d} : Set A)) ≠ 0 := by
    intro hzero
    exact hspanNe (Ideal.absNorm_eq_zero_iff.mp hzero)
  have hspanPos : 0 < Ideal.absNorm (Ideal.span ({d} : Set A)) :=
    Nat.pos_of_ne_zero hspanNormNe
  exact (Nat.le_of_dvd hspanPos hdiv).trans hspanNorm

theorem cyclotomicThree_natAbs_discr_le
    (F : Type) [Field F] [NumberField F]
    (hcubic : Module.finrank ℚ F = 3) :
    (NumberField.discr (CyclotomicField 3 F)).natAbs ≤
      3 ^ 6 * (NumberField.discr F).natAbs ^ 2 := by
  let K := CyclotomicField 3 F
  have hdegree : Module.finrank F K = 2 :=
    cyclotomicThree_finrank_of_cubic F hcubic
  have htower : (NumberField.discr K).natAbs =
      Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) *
        (NumberField.discr F).natAbs ^ 2 := by
    simpa [hdegree] using
      (NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        F (𝓞 F) K (𝓞 K))
  calc
    (NumberField.discr K).natAbs =
        Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) *
          (NumberField.discr F).natAbs ^ 2 := htower
    _ ≤ 3 ^ 6 * (NumberField.discr F).natAbs ^ 2 :=
      Nat.mul_le_mul_right _ (cyclotomicThree_different_absNorm_le F hcubic)

end Submission.Tower
