/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_neg_fund_disc_finset
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.T1

/-
# Bridge Proof of `Cl3SecondMoment.davenport_heilbronn_upper`

Discharges the Davenport–Heilbronn linear upper bound on the first moment of
`3`-torsion in ideal class groups of imaginary quadratic fields from the
zero-custom-axiom asymptotic `Cl3DhN2Lattice.davenport_heilbronn_main`.

The bridge establishes:
1. Equivalence of the two negative fundamental discriminant predicates
   `Cl3SecondMoment.IsNegFundDisc` and `Cl3DhN2Lattice.IsNegFundDisc`, plus
   the lower bound `D ≥ 3` for every negative fundamental discriminant `-D`.
2. A ring isomorphism `ImagQuadField D ≃+* Cl3DhN2Lattice.quadField D` mapping
   `⟨a, b⟩ ↦ a + b * (I * √D)` in `ℂ`.
3. Induced ring isomorphism on rings of integers and multiplicative group
   isomorphism on ideal class groups via `ClassGroup.mk0` and `Ideal.map`,
   yielding `clTorsionCard D 3 = Nat.card (Cl3DhN2Lattice.cl3Subgroup D)`.
4. Linear upper bound for all real `X ≥ 1` using part (1) of
   `Cl3DhN2Lattice.davenport_heilbronn_main` on `X ≥ 2`, the elementary bound
   `Real.log X ≤ 1600 * X ^ (1 / 1600 : ℝ)`, and emptiness of
   `negFundDiscFinset X` on `1 ≤ X < 2`.
-/

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma isNegFundDisc_iff (D : ℕ) :
    IsNegFundDisc D ↔ Cl3DhN2Lattice.IsNegFundDisc D := by
  constructor
  · rintro ⟨_, ⟨hsq, hmod⟩ | ⟨⟨m, rfl⟩, hsq, hm⟩⟩
    · exact Or.inl ⟨hmod, hsq⟩
    · have hdiv : 4 * m / 4 = m := Nat.mul_div_cancel_left m (by omega)
      rw [hdiv] at hsq hm
      exact Or.inr ⟨m, rfl, hm, hsq⟩
  · rintro (⟨hmod, hsq⟩ | ⟨m, rfl, hm, hsq⟩)
    · exact ⟨by omega, Or.inl ⟨hsq, hmod⟩⟩
    · refine ⟨by omega, Or.inr ⟨⟨m, rfl⟩, ?_, ?_⟩⟩
      · rw [Nat.mul_div_cancel_left m (by omega)]
        exact hsq
      · rw [Nat.mul_div_cancel_left m (by omega)]
        exact hm

private lemma isNegFundDisc_ge_three {D : ℕ} (hD : IsNegFundDisc D) : 3 ≤ D := by
  rcases hD.2 with ⟨_, hmod⟩ | ⟨⟨m, rfl⟩, _, hm⟩
  · omega
  · have hdiv : 4 * m / 4 = m := Nat.mul_div_cancel_left m (by omega)
    rw [hdiv] at hm
    omega

private lemma quadAlpha_sq (D : ℕ) :
    (Complex.I * (Real.sqrt D : ℂ)) ^ 2 = -(D : ℂ) := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D),
    Complex.ofReal_natCast, neg_one_mul]

private def imagQuadToComplex (D : ℕ) : ImagQuadField D →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (Real.sqrt D : ℂ))
  map_one' := by
    change ((1 : ImagQuadField D).re : ℂ) +
      ((1 : ImagQuadField D).im : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) = 1
    rw [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    simp
  map_mul' z w := by
    set α : ℂ := Complex.I * (Real.sqrt D : ℂ)
    have hmul :
        ((z.re : ℂ) + (z.im : ℂ) * α) * ((w.re : ℂ) + (w.im : ℂ) * α) =
          (z.re : ℂ) * (w.re : ℂ) + (z.im : ℂ) * (w.im : ℂ) * α ^ 2 +
            ((z.re : ℂ) * (w.im : ℂ) + (z.im : ℂ) * (w.re : ℂ)) * α := by
      ring
    change ((z * w).re : ℂ) + ((z * w).im : ℂ) * α =
      ((z.re : ℂ) + (z.im : ℂ) * α) * ((w.re : ℂ) + (w.im : ℂ) * α)
    rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, hmul,
      show α ^ 2 = -(D : ℂ) from quadAlpha_sq D]
    push_cast
    ring
  map_zero' := by
    change ((0 : ImagQuadField D).re : ℂ) +
      ((0 : ImagQuadField D).im : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) = 0
    simp
  map_add' z w := by
    change ((z + w).re : ℂ) +
      ((z + w).im : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) = _
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

private lemma imagQuadToComplex_mem (D : ℕ) (z : ImagQuadField D) :
    imagQuadToComplex D z ∈ Cl3DhN2Lattice.quadField D := by
  have hp : (z.re : ℂ) ∈ Cl3DhN2Lattice.quadField D := by simp
  have hq : (z.im : ℂ) ∈ Cl3DhN2Lattice.quadField D := by simp
  have hα : Complex.I * (Real.sqrt D : ℂ) ∈ Cl3DhN2Lattice.quadField D :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  exact add_mem hp (mul_mem hq hα)

private lemma imagQuadToComplex_injective (D : ℕ) (hD : 0 < D) :
    Function.Injective (imagQuadToComplex D) := by
  intro z w h
  have hc : (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
      (w.re : ℂ) + (w.im : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) := h
  have hre : (z.re : ℝ) = (w.re : ℝ) := by
    have := congr_arg Complex.re hc
    rw [← Complex.ofReal_ratCast z.re, ← Complex.ofReal_ratCast z.im,
      ← Complex.ofReal_ratCast w.re, ← Complex.ofReal_ratCast w.im] at this
    simpa using this
  have him : (z.im : ℝ) * Real.sqrt D = (w.im : ℝ) * Real.sqrt D := by
    have := congr_arg Complex.im hc
    rw [← Complex.ofReal_ratCast z.re, ← Complex.ofReal_ratCast z.im,
      ← Complex.ofReal_ratCast w.re, ← Complex.ofReal_ratCast w.im] at this
    simpa using this
  have hsqrt_ne : Real.sqrt (D : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hD))
  exact QuadraticAlgebra.ext (Rat.cast_injective hre)
    (Rat.cast_injective (mul_right_cancel₀ hsqrt_ne him))

private def imagQuadRingEquiv (D : ℕ) [hD : Fact (IsNegFundDisc D)] :
    ImagQuadField D ≃+* Cl3DhN2Lattice.quadField D := by
  let f : ImagQuadField D →+* Cl3DhN2Lattice.quadField D :=
    { toFun := fun z => ⟨imagQuadToComplex D z, imagQuadToComplex_mem D z⟩
      map_one' := Subtype.ext (map_one (imagQuadToComplex D))
      map_mul' := fun z w => Subtype.ext (map_mul (imagQuadToComplex D) z w)
      map_zero' := Subtype.ext (map_zero (imagQuadToComplex D))
      map_add' := fun z w => Subtype.ext (map_add (imagQuadToComplex D) z w) }
  refine RingEquiv.ofBijective f ⟨?_, ?_⟩
  · intro z w h
    exact imagQuadToComplex_injective D hD.out.1 (congr_arg Subtype.val h)
  · intro y
    let F : IntermediateField ℚ ℂ :=
      { carrier := Set.range (imagQuadToComplex D)
        zero_mem' := ⟨0, map_zero _⟩
        one_mem' := ⟨1, map_one _⟩
        add_mem' := by
          rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
          exact ⟨z + w, map_add _ z w⟩
        mul_mem' := by
          rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
          exact ⟨z * w, map_mul _ z w⟩
        inv_mem' := by
          rintro _ ⟨z, rfl⟩
          by_cases hz : z.re = 0 ∧ z.im = 0
          · rcases hz with ⟨hre, him⟩
            refine ⟨0, ?_⟩
            simp [imagQuadToComplex, hre, him]
          · have hD_ge : (1 : ℚ) ≤ (D : ℚ) := by
              exact_mod_cast hD.out.1
            have hd_pos : (0 : ℚ) < z.re ^ 2 + (D : ℚ) * z.im ^ 2 := by
              by_cases hp : z.re = 0
              · have hq : z.im ≠ 0 := fun hq => hz ⟨hp, hq⟩
                have hq2 : (0 : ℚ) < z.im ^ 2 := sq_pos_of_ne_zero hq
                nlinarith
              · have hp2 : (0 : ℚ) < z.re ^ 2 := sq_pos_of_ne_zero hp
                have hq2 : (0 : ℚ) ≤ z.im ^ 2 := sq_nonneg z.im
                nlinarith
            have hd_ne : ((z.re ^ 2 + (D : ℚ) * z.im ^ 2 : ℚ) : ℂ) ≠ 0 :=
              Rat.cast_ne_zero.mpr hd_pos.ne'
            have hd_ne' : (z.re : ℂ) ^ 2 + (D : ℂ) * (z.im : ℂ) ^ 2 ≠ 0 := by
              push_cast at hd_ne
              exact hd_ne
            let d : ℚ := z.re ^ 2 + (D : ℚ) * z.im ^ 2
            refine ⟨⟨z.re / d, -z.im / d⟩, ?_⟩
            have hmul :
                imagQuadToComplex D z * imagQuadToComplex D ⟨z.re / d, -z.im / d⟩ = 1 := by
              change ((z.re : ℂ) + (z.im : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) *
                (((z.re / d : ℚ) : ℂ) +
                  ((-z.im / d : ℚ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) = 1
              dsimp only [d]
              push_cast
              calc
                ((z.re : ℂ) + (z.im : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) *
                    ((z.re : ℂ) / ((z.re : ℂ) ^ 2 + (D : ℂ) * (z.im : ℂ) ^ 2) +
                      -(z.im : ℂ) / ((z.re : ℂ) ^ 2 + (D : ℂ) * (z.im : ℂ) ^ 2) *
                        (Complex.I * (Real.sqrt D : ℂ)))
                    = ((z.re : ℂ) ^ 2 -
                        (z.im : ℂ) ^ 2 * (Complex.I * (Real.sqrt D : ℂ)) ^ 2) /
                        ((z.re : ℂ) ^ 2 + (D : ℂ) * (z.im : ℂ) ^ 2) := by ring
                _ = ((z.re : ℂ) ^ 2 + (D : ℂ) * (z.im : ℂ) ^ 2) /
                      ((z.re : ℂ) ^ 2 + (D : ℂ) * (z.im : ℂ) ^ 2) := by
                    rw [quadAlpha_sq D]; ring
                _ = 1 := div_self hd_ne'
            exact (inv_eq_of_mul_eq_one_right hmul).symm
        algebraMap_mem' := fun q => ⟨⟨q, 0⟩, by
          change (q : ℂ) + ((0 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) = algebraMap ℚ ℂ q
          simp⟩ }
    have hle : Cl3DhN2Lattice.quadField D ≤ F := by
      rw [Cl3DhN2Lattice.quadField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨⟨0, 1⟩, by
        change ((0 : ℚ) : ℂ) + ((1 : ℚ) : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) =
          Complex.I * (Real.sqrt D : ℂ)
        simp⟩
    obtain ⟨z, hz⟩ := hle y.2
    exact ⟨z, Subtype.ext hz⟩

private lemma ringOfIntegers_map_exists {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L)
    (x : NumberField.RingOfIntegers K) :
    ∃ y : NumberField.RingOfIntegers L,
      algebraMap (NumberField.RingOfIntegers L) L y =
        e (algebraMap (NumberField.RingOfIntegers K) K x) := by
  have hiffK : ∀ {z : K},
      IsIntegral ℤ z ↔
        ∃ y : NumberField.RingOfIntegers K,
          algebraMap (NumberField.RingOfIntegers K) K y = z :=
    fun {_} => IsIntegralClosure.isIntegral_iff
  have hiffL : ∀ {z : L},
      IsIntegral ℤ z ↔
        ∃ y : NumberField.RingOfIntegers L,
          algebraMap (NumberField.RingOfIntegers L) L y = z :=
    fun {_} => IsIntegralClosure.isIntegral_iff
  have hx : IsIntegral ℤ (algebraMap (NumberField.RingOfIntegers K) K x) :=
    hiffK.mpr ⟨x, rfl⟩
  exact hiffL.mp (IsIntegral.map e.toRingHom.toIntAlgHom hx)

private def liftRingOfIntegersAux {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L)
    (x : NumberField.RingOfIntegers K) : NumberField.RingOfIntegers L :=
  (ringOfIntegers_map_exists e x).choose

private lemma liftRingOfIntegersAux_spec {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L)
    (x : NumberField.RingOfIntegers K) :
    algebraMap (NumberField.RingOfIntegers L) L (liftRingOfIntegersAux e x) =
      e (algebraMap (NumberField.RingOfIntegers K) K x) :=
  (ringOfIntegers_map_exists e x).choose_spec

private def ringOfIntegersEquivOfRingEquiv {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃+* L) :
    NumberField.RingOfIntegers K ≃+* NumberField.RingOfIntegers L where
  toFun := liftRingOfIntegersAux e
  invFun := liftRingOfIntegersAux e.symm
  left_inv x := by
    apply IsFractionRing.injective (NumberField.RingOfIntegers K) K
    rw [liftRingOfIntegersAux_spec, liftRingOfIntegersAux_spec, e.symm_apply_apply]
  right_inv y := by
    apply IsFractionRing.injective (NumberField.RingOfIntegers L) L
    rw [liftRingOfIntegersAux_spec, liftRingOfIntegersAux_spec, e.apply_symm_apply]
  map_mul' x y := by
    apply IsFractionRing.injective (NumberField.RingOfIntegers L) L
    rw [map_mul, liftRingOfIntegersAux_spec, liftRingOfIntegersAux_spec,
      liftRingOfIntegersAux_spec, map_mul, map_mul]
  map_add' x y := by
    apply IsFractionRing.injective (NumberField.RingOfIntegers L) L
    rw [map_add, liftRingOfIntegersAux_spec, liftRingOfIntegersAux_spec,
      liftRingOfIntegersAux_spec, map_add, map_add]

private lemma ideal_ne_bot_of_mem_nzd {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} (hI : I ∈ nonZeroDivisors (Ideal R)) : I ≠ ⊥ := by
  intro hbot
  have h1 : (⊤ : Ideal R) * I = 0 := by
    rw [hbot]
    exact mul_zero _
  have htop : (⊤ : Ideal R) = 0 := (mem_nonZeroDivisors_iff.mp hI).2 _ h1
  exact top_ne_bot htop

private lemma ideal_mem_nzd_of_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) : I ∈ nonZeroDivisors (Ideal R) := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases Ideal.mul_eq_bot.mp hx with h | h
    · exact (hI h).elim
    · exact h
  · rcases Ideal.mul_eq_bot.mp hx with h | h
    · exact h
    · exact (hI h).elim

private def mapIdeal0 {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) (I : nonZeroDivisors (Ideal R)) : nonZeroDivisors (Ideal S) :=
  ⟨Ideal.map e.toRingHom I.1, ideal_mem_nzd_of_ne_bot (by
    intro hbot
    apply ideal_ne_bot_of_mem_nzd I.2
    ext x
    simp only [Submodule.mem_bot]
    refine ⟨fun hx => ?_, fun hx => hx ▸ I.1.zero_mem⟩
    have hmem : e.toRingHom x ∈ Ideal.map e.toRingHom I.1 :=
      Ideal.mem_map_of_mem e.toRingHom hx
    rw [hbot, Submodule.mem_bot] at hmem
    exact e.injective (hmem.trans (map_zero e).symm))⟩

private lemma mapIdeal0_mul {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) (I J : nonZeroDivisors (Ideal R)) :
    mapIdeal0 e (I * J) = mapIdeal0 e I * mapIdeal0 e J :=
  Subtype.ext (Ideal.map_mul e.toRingHom I.1 J.1)

private lemma mapIdeal0_symm_mapIdeal0 {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (e : R ≃+* S) (I : nonZeroDivisors (Ideal R)) :
    mapIdeal0 e.symm (mapIdeal0 e I) = I := by
  apply Subtype.ext
  change Ideal.map e.symm.toRingHom (Ideal.map e.toRingHom I.1) = I.1
  rw [Ideal.map_map]
  have hcomp : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by
    ext x
    exact e.symm_apply_apply x
  rw [hcomp, Ideal.map_id]

private lemma mk0_mapIdeal0_eq_one {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] (e : R ≃+* S)
    {I : nonZeroDivisors (Ideal R)} (hI : ClassGroup.mk0 I = 1) :
    ClassGroup.mk0 (mapIdeal0 e I) = 1 := by
  have hprinc : I.1.IsPrincipal := by rwa [ClassGroup.mk0_eq_one_iff] at hI
  rcases hprinc.principal with ⟨ξ, hξ⟩
  change I.1 = Ideal.span {ξ} at hξ
  rw [ClassGroup.mk0_eq_one_iff]
  change (Ideal.map e.toRingHom I.1).IsPrincipal
  rw [hξ, Ideal.map_span, Set.image_singleton]
  exact ⟨⟨e ξ, rfl⟩⟩

private lemma mk0_mapIdeal0_congr {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] (e : R ≃+* S)
    {I J : nonZeroDivisors (Ideal R)} (hIJ : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (mapIdeal0 e I) = ClassGroup.mk0 (mapIdeal0 e J) := by
  obtain ⟨K, hK⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 J)⁻¹
  have hIK : ClassGroup.mk0 (I * K) = 1 := by
    rw [map_mul, hIJ, hK, mul_inv_cancel]
  have hJK : ClassGroup.mk0 (J * K) = 1 := by
    rw [map_mul, hK, mul_inv_cancel]
  have h1 : ClassGroup.mk0 (mapIdeal0 e I) * ClassGroup.mk0 (mapIdeal0 e K) = 1 := by
    rw [← map_mul, ← mapIdeal0_mul]
    exact mk0_mapIdeal0_eq_one e hIK
  have h2 : ClassGroup.mk0 (mapIdeal0 e J) * ClassGroup.mk0 (mapIdeal0 e K) = 1 := by
    rw [← map_mul, ← mapIdeal0_mul]
    exact mk0_mapIdeal0_eq_one e hJK
  exact mul_right_cancel (h1.trans h2.symm)

private def classGroupMapFun {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] (e : R ≃+* S) (c : ClassGroup R) : ClassGroup S :=
  ClassGroup.mk0 (mapIdeal0 e (ClassGroup.mk0_surjective c).choose)

private lemma classGroupMapFun_mk0 {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] (e : R ≃+* S) (I : nonZeroDivisors (Ideal R)) :
    classGroupMapFun e (ClassGroup.mk0 I) = ClassGroup.mk0 (mapIdeal0 e I) :=
  mk0_mapIdeal0_congr e (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose_spec

private def classGroupEquivOfRingEquiv {R S : Type*} [CommRing R] [IsDedekindDomain R]
    [CommRing S] [IsDedekindDomain S] (e : R ≃+* S) :
    ClassGroup R ≃* ClassGroup S where
  toFun := classGroupMapFun e
  invFun := classGroupMapFun e.symm
  left_inv c := by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    rw [classGroupMapFun_mk0, classGroupMapFun_mk0, mapIdeal0_symm_mapIdeal0]
  right_inv c := by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    rw [classGroupMapFun_mk0, classGroupMapFun_mk0]
    exact congrArg ClassGroup.mk0 (mapIdeal0_symm_mapIdeal0 e.symm I)
  map_mul' c₁ c₂ := by
    obtain ⟨I₁, rfl⟩ := ClassGroup.mk0_surjective c₁
    obtain ⟨I₂, rfl⟩ := ClassGroup.mk0_surjective c₂
    rw [← map_mul, classGroupMapFun_mk0, mapIdeal0_mul, map_mul,
      classGroupMapFun_mk0, classGroupMapFun_mk0]

private lemma clTorsionCard_three_eq (D : ℕ) (hD : IsNegFundDisc D) :
    clTorsionCard D 3 = Nat.card (Cl3DhN2Lattice.cl3Subgroup D) := by
  haveI : Fact (IsNegFundDisc D) := ⟨hD⟩
  rw [clTorsionCard_eq_natCard]
  let eO : NumberField.RingOfIntegers (ImagQuadField D) ≃+* Cl3DhN2Lattice.quadInt D :=
    ringOfIntegersEquivOfRingEquiv (imagQuadRingEquiv D)
  let eCl : ClassGroup (NumberField.RingOfIntegers (ImagQuadField D)) ≃*
      ClassGroup (Cl3DhN2Lattice.quadInt D) :=
    classGroupEquivOfRingEquiv eO
  let eTor : clTorsion D 3 ≃ Cl3DhN2Lattice.cl3Subgroup D :=
    { toFun := fun c => ⟨eCl c.1, by
        change (eCl c.1) ^ 3 = 1
        rw [← map_pow, show c.1 ^ 3 = 1 from c.2, map_one]⟩
      invFun := fun c => ⟨eCl.symm c.1, by
        change (eCl.symm c.1) ^ 3 = 1
        rw [← map_pow, show c.1 ^ 3 = 1 from c.2, map_one]⟩
      left_inv := fun c => Subtype.ext (eCl.symm_apply_apply c.1)
      right_inv := fun c => Subtype.ext (eCl.apply_symm_apply c.1) }
  exact Nat.card_congr eTor

private lemma FMinus_eq_image (X : ℝ) :
    Cl3DhN2Lattice.FMinus X = (negFundDiscFinset X).image (fun D : ℕ => -(D : ℤ)) := by
  ext z
  simp [Cl3DhN2Lattice.FMinus, negFundDiscFinset, isNegFundDisc_iff, bind, pure]

private lemma sum_clTorsionCard_eq_sum_FMinus (X : ℝ) :
    ∑ D ∈ negFundDiscFinset X, (clTorsionCard D 3 : ℝ) =
      ∑ d ∈ Cl3DhN2Lattice.FMinus X, (Nat.card (Cl3DhN2Lattice.cl3Subgroup d.natAbs) : ℝ) := by
  rw [FMinus_eq_image X, Finset.sum_image (fun D₁ _ D₂ _ h => by omega)]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hmem : IsNegFundDisc D := by
    simp only [negFundDiscFinset, Finset.mem_filter] at hD
    exact hD.2
  have hnat : (-(D : ℤ)).natAbs = D := by simp
  rw [hnat, clTorsionCard_three_eq D hmem]

/-- Davenport–Heilbronn linear upper bound on the first moment of `3`-torsion in ideal class groups
of imaginary quadratic fields (Davenport–Heilbronn 1971, Theorem 3): there exists an absolute
constant `C₁ > 0` such that `∑_{-D ∈ ℱ⁻(X)} #Cl(K_{-D})[3] ≤ C₁ * X` for all real `X ≥ 1`. -/
theorem davenport_heilbronn_upper :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ X : ℝ, 1 ≤ X →
        ∑ D ∈ negFundDiscFinset X, (clTorsionCard D 3 : ℝ) ≤ C₁ * X := by
  obtain ⟨C, _, _, hC_pos, _, _, hpart1, _, _, _⟩ := Cl3DhN2Lattice.davenport_heilbronn_main
  refine ⟨3 / Real.pi ^ 2 + 1 + 1600 * C, by positivity, ?_⟩
  intro X hX
  by_cases hX2 : 2 ≤ X
  · have hX_pos : 0 < X := by linarith
    have hsum_eq := sum_clTorsionCard_eq_sum_FMinus X
    have hsub :
        ∑ d ∈ Cl3DhN2Lattice.FMinus X,
            ((Nat.card (Cl3DhN2Lattice.cl3Subgroup d.natAbs) : ℝ) - 1) =
          (∑ d ∈ Cl3DhN2Lattice.FMinus X,
            (Nat.card (Cl3DhN2Lattice.cl3Subgroup d.natAbs) : ℝ)) -
            ((Cl3DhN2Lattice.FMinus X).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbd1 :
        (∑ d ∈ Cl3DhN2Lattice.FMinus X,
            ((Nat.card (Cl3DhN2Lattice.cl3Subgroup d.natAbs) : ℝ) - 1)) -
          (3 / Real.pi ^ 2) * X ≤
          C * X ^ (1 - 1 / 1600 : ℝ) * Real.log X :=
      (abs_sub_le_iff.mp (hpart1 X hX2)).1
    have hcard_le : ((Cl3DhN2Lattice.FMinus X).card : ℝ) ≤ X := by
      have h1 : (Cl3DhN2Lattice.FMinus X).card ≤ (negFundDiscFinset X).card := by
        rw [FMinus_eq_image X]
        exact Finset.card_image_le
      have h2 : (negFundDiscFinset X).card ≤ (Finset.Icc 1 ⌊X⌋₊).card := by
        refine Finset.card_le_card fun D hD => ?_
        simp only [negFundDiscFinset, Finset.mem_filter] at hD
        exact hD.1
      have h3 : (Finset.Icc 1 ⌊X⌋₊).card = ⌊X⌋₊ := by
        rw [Nat.card_Icc]
        omega
      exact (Nat.cast_le.mpr ((h1.trans h2).trans h3.le)).trans (Nat.floor_le hX_pos.le)
    have hlog_bound : X ^ (1 - 1 / 1600 : ℝ) * Real.log X ≤ 1600 * X := by
      have hu_pos : 0 < X ^ (1 / 1600 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      have h1 : Real.log (X ^ (1 / 1600 : ℝ)) ≤ X ^ (1 / 1600 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hu_pos
      rw [Real.log_rpow hX_pos] at h1
      have hlog_le : Real.log X ≤ 1600 * X ^ (1 / 1600 : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hlog_le
        (Real.rpow_nonneg hX_pos.le (1 - 1 / 1600 : ℝ))
      have hpow : X ^ (1 - 1 / 1600 : ℝ) * X ^ (1 / 1600 : ℝ) = X := by
        rw [← Real.rpow_add hX_pos,
          show (1 - 1 / 1600 : ℝ) + (1 / 1600 : ℝ) = 1 by ring,
          Real.rpow_one]
      calc
        X ^ (1 - 1 / 1600 : ℝ) * Real.log X
            ≤ X ^ (1 - 1 / 1600 : ℝ) * (1600 * X ^ (1 / 1600 : ℝ)) := hmul
        _ = 1600 * (X ^ (1 - 1 / 1600 : ℝ) * X ^ (1 / 1600 : ℝ)) := by ring
        _ = 1600 * X := by rw [hpow]
    have hCerr : C * X ^ (1 - 1 / 1600 : ℝ) * Real.log X ≤ (1600 * C) * X := by
      rw [mul_assoc]
      calc
        C * (X ^ (1 - 1 / 1600 : ℝ) * Real.log X)
            ≤ C * (1600 * X) := mul_le_mul_of_nonneg_left hlog_bound hC_pos.le
        _ = (1600 * C) * X := by ring
    have hlin :
        (3 / Real.pi ^ 2 + 1 + 1600 * C) * X =
          (3 / Real.pi ^ 2) * X + X + (1600 * C) * X := by
      ring
    rw [hsum_eq]
    linarith
  · have hXlt : X < 2 := lt_of_not_ge hX2
    have hzero : ∑ D ∈ negFundDiscFinset X, (clTorsionCard D 3 : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun D hD => ?_
      exfalso
      simp only [negFundDiscFinset, Finset.mem_filter, Finset.mem_Icc] at hD
      rcases hD with ⟨⟨_, hD_le⟩, hfund⟩
      have hfloor_lt : ⌊X⌋₊ < 2 :=
        (Nat.floor_lt (by linarith)).mpr (show X < ((2 : ℕ) : ℝ) by simpa using hXlt)
      have hD_ge : 3 ≤ D := isNegFundDisc_ge_three hfund
      omega
    rw [hzero]
    have hX_nn : 0 ≤ X := by linarith
    positivity

end Cl3SecondMoment
end
