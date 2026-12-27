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
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.D_adm_spec
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.L1_euler_prod_sum
import Formal.Cl3SecondMoment.L1_unit_cube_roots
import Formal.Cl3SecondMoment.L6_5a
import Formal.Cl3SecondMoment.L6_5b
import Formal.Cl3SecondMoment.L7_box_count
import Formal.Cl3SecondMoment.L7_div_mult
import Formal.Cl3SecondMoment.L7_master_fiber
import Formal.Cl3SecondMoment.L7_tuple_counts
import Formal.Cl3SecondMoment.L7_step2_euler
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_parallelepiped_Kn

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private abbrev eta2 : ℝ := (2 : ℝ) * (10 : ℝ) ^ (-9 : ℤ)

private abbrev M1of (q : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3

private lemma log_le_rpow_div {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  have h1 : Real.log (x ^ c) ≤ x ^ c - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)
  rw [Real.log_rpow hx c] at h1
  rw [le_div_iff₀' hc]
  linarith

private lemma biUnion_finite_and_ncard_le {α β : Type*}
    (F : Finset β) (G : β → Set α) (hfin : ∀ b ∈ F, (G b).Finite) :
    (⋃ b ∈ F, G b).Finite ∧ (⋃ b ∈ F, G b).ncard ≤ ∑ b ∈ F, (G b).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp
  | @insert b F hb ih =>
    have hGb : (G b).Finite := hfin b (Finset.mem_insert_self b F)
    have hrest := ih (fun c hc => hfin c (Finset.mem_insert_of_mem hc))
    have heq : (⋃ c ∈ insert b F, G c) = G b ∪ (⋃ c ∈ F, G c) := by
      ext x
      simp
    rw [heq, Finset.sum_insert hb]
    exact ⟨hGb.union hrest.1,
      (Set.ncard_union_le (G b) _).trans (Nat.add_le_add_left hrest.2 _)⟩

private lemma set_finite_and_ncard_biUnion_le {α β : Type*}
    {S : Set α} {F : Finset β} {G : β → Set α}
    (hsub : S ⊆ ⋃ b ∈ F, G b) (hfin : ∀ b ∈ F, (G b).Finite) :
    S.Finite ∧ S.ncard ≤ ∑ b ∈ F, (G b).ncard := by
  have hU := biUnion_finite_and_ncard_le F G hfin
  exact ⟨hU.1.subset hsub, (Set.ncard_le_ncard hsub hU.1).trans hU.2⟩

private lemma card_filter_le_ncard_of_inj {α β : Type*} [DecidableEq β]
    (F : Finset α) (P : α → Prop) [DecidablePred P]
    (f : α → β) (hf : Function.Injective f)
    (U : Set β) (hU : U.Finite) (hmem : ∀ a ∈ F, P a → f a ∈ U) :
    (∑ a ∈ F, if P a then (1 : ℝ) else 0) ≤ (U.ncard : ℝ) := by
  have hsum : (∑ a ∈ F, if P a then (1 : ℝ) else 0) = ((F.filter P).card : ℝ) := by
    simp [Finset.sum_boole]
  rw [hsum]
  norm_cast
  calc (F.filter P).card
      = ((F.filter P).image f).card := (Finset.card_image_of_injective _ hf).symm
    _ = (((F.filter P).image f : Set β)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ U.ncard := Set.ncard_le_ncard (by
        intro b hb
        rw [Finset.mem_coe, Finset.mem_image] at hb
        rcases hb with ⟨a, ha, rfl⟩
        exact hmem a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2) hU

private lemma imagQuad_algebra_norm (D : ℕ) [Fact (IsNegFundDisc D)] (z : ImagQuadField D) :
    Algebra.norm ℚ z = z.re ^ 2 + (D : ℚ) * z.im ^ 2 := by
  let e : ImagQuadField D ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun w => ![w.re, w.im]
      invFun := fun f => ⟨f 0, f 1⟩
      left_inv := fun w => by ext <;> rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun w1 w2 => by ext i; fin_cases i <;> simp
      map_smul' := fun c w => by ext i; fin_cases i <;> simp }
  let b : Module.Basis (Fin 2) ℚ (ImagQuadField D) := Module.Basis.ofEquivFun e
  have hrepr : ∀ (w : ImagQuadField D) (i : Fin 2), b.repr w i = (e w) i :=
    fun w i => Module.Basis.ofEquivFun_repr_apply e w i
  have hb0 : b 0 = (⟨1, 0⟩ : ImagQuadField D) := by
    apply e.injective
    ext i
    rw [← hrepr, Module.Basis.repr_self]
    fin_cases i <;> simp [e] <;> rfl
  have hb1 : b 1 = (⟨0, 1⟩ : ImagQuadField D) := by
    apply e.injective
    ext i
    rw [← hrepr, Module.Basis.repr_self]
    fin_cases i <;> simp [e]
  have hmat : ∀ i j : Fin 2, Algebra.leftMulMatrix b z i j = (e (z * b j)) i := by
    intro i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hrepr]
  rw [Algebra.norm_eq_matrix_det b z, Matrix.det_fin_two,
    hmat 0 0, hmat 1 1, hmat 0 1, hmat 1 0, hb0, hb1]
  simp [e]
  ring

private lemma ringOfIntegers_mkHalf_norm {D : ℕ} [Fact (IsNegFundDisc D)]
    (x : NumberField.RingOfIntegers (ImagQuadField D)) (a b : ℤ)
    (hx : (x : ImagQuadField D) = ImagQuadField.mkHalf D (a : ℚ) (b : ℚ)) :
    a ^ 2 + (D : ℤ) * b ^ 2 = 4 * (idealNorm (Ideal.span {x}) : ℤ) := by
  have h1 : idealNorm (Ideal.span {x}) = (Algebra.norm ℤ x).natAbs :=
    Ideal.absNorm_span_singleton x
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : ImagQuadField D) :=
    Algebra.coe_norm_int x
  rw [hx, imagQuad_algebra_norm] at h2
  simp only [ImagQuadField.mkHalf] at h2
  have hq : 4 * ((Algebra.norm ℤ x : ℤ) : ℚ) = (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 := by
    rw [h2]; ring
  have hz : 4 * (Algebra.norm ℤ x : ℤ) = a ^ 2 + (D : ℤ) * b ^ 2 := by
    exact_mod_cast hq
  have hnn : 0 ≤ (Algebra.norm ℤ x : ℤ) := by
    have : (0 : ℤ) ≤ a ^ 2 + (D : ℤ) * b ^ 2 := by positivity
    omega
  rw [h1, Int.natAbs_of_nonneg hnn]
  linarith

private lemma nat_fourth_pow_lt_two_B {B : ℝ} (hB : 0 < B) {D x ya yb yc : ℕ}
    (hDpos : 0 < D) (hDlt : (D : ℝ) < 2 * B ^ 4)
    (hya : 3 * ya ^ 2 ≤ D) (hyb : 3 * yb ^ 2 ≤ D) (hyc : 3 * yc ^ 2 ≤ D)
    (hx : D * x ^ 2 ≤ 4 * ya * yb * yc) :
    (x : ℝ) < 2 * B := by
  have hsq : 27 * (D * x ^ 2) ^ 2 ≤ 16 * D ^ 3 := by
    calc 27 * (D * x ^ 2) ^ 2
        ≤ 27 * (4 * ya * yb * yc) ^ 2 := Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left hx 2)
      _ = 16 * (3 * ya ^ 2) * (3 * yb ^ 2) * (3 * yc ^ 2) := by ring
      _ ≤ 16 * D * D * D := by gcongr
      _ = 16 * D ^ 3 := by ring
  have h4 : 27 * x ^ 4 ≤ 16 * D := by
    have hD2 : 0 < D ^ 2 := pow_pos hDpos 2
    have hsq' : D ^ 2 * (27 * x ^ 4) ≤ D ^ 2 * (16 * D) := by linarith
    exact Nat.le_of_mul_le_mul_left hsq' hD2
  have h4r : (x : ℝ) ^ 4 < (2 * B) ^ 4 := by
    have h4r' : (27 : ℝ) * (x : ℝ) ^ 4 ≤ 16 * (D : ℝ) := by exact_mod_cast h4
    have hB4 : 0 < B ^ 4 := pow_pos hB 4
    nlinarith
  by_contra hge
  push Not at hge
  have : (2 * B) ^ 4 ≤ (x : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hge 4
  linarith

private lemma datum_coord_bounds {B : ℝ} (hB : 0 < B) {p : Rank2Pair} (d : Rank2Datum p)
    (hD : (p.D : ℝ) < 2 * B ^ 4) :
    (d.v1.natAbs : ℝ) < 2 * B ∧
    (d.q2.natAbs : ℝ) < 2 * B ∧
    (d.q3.natAbs : ℝ) < 2 * B ∧
    (d.q4.natAbs : ℝ) < 2 * B ∧
    (d.M1.natAbs : ℝ) < 16 * B ^ 3 := by
  have hDpos : 0 < p.D := by linarith [p.hD_gt]
  have hb1 : p.D * d.v1.natAbs ^ 2 ≤ 4 * d.y2 * d.y3 * d.y4 := by
    have hn := ringOfIntegers_mkHalf_norm d.beta1 d.u1 d.v1 d.hbeta1_eq
    rw [d.hbeta1_span] at hn
    have hmul : idealNorm (d.a2 * d.a3 * d.a4) = d.y2 * d.y3 * d.y4 := by
      rw [d.hy2_def, d.hy3_def, d.hy4_def]
      simp only [idealNorm, map_mul]
    rw [hmul] at hn
    have hle : (p.D : ℤ) * d.v1 ^ 2 ≤ 4 * ((d.y2 * d.y3 * d.y4 : ℕ) : ℤ) := by
      have : (0 : ℤ) ≤ d.u1 ^ 2 := sq_nonneg _
      linarith
    rw [← Int.natAbs_sq d.v1] at hle
    exact Int.ofNat_le.mp (by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hle ⊢
      linarith)
  have hq_aux : ∀ (alpha : NumberField.RingOfIntegers (ImagQuadField p.D))
      (w q : ℤ) (a : Ideal (NumberField.RingOfIntegers (ImagQuadField p.D))) (y : ℕ),
      (alpha : ImagQuadField p.D) = ImagQuadField.mkHalf p.D (w : ℚ) (q : ℚ) →
      Ideal.span {alpha} = a ^ 3 → y = idealNorm a → 3 * y ^ 2 ≤ p.D →
      (q.natAbs : ℝ) < 2 * B := by
    intro alpha w q a y heq hspan hy hysq
    have hn := ringOfIntegers_mkHalf_norm alpha w q heq
    rw [hspan] at hn
    have hpow : idealNorm (a ^ 3) = y ^ 3 := by
      rw [hy]
      simp only [idealNorm, map_pow]
    rw [hpow] at hn
    have hle : (p.D : ℤ) * q ^ 2 ≤ 4 * ((y ^ 3 : ℕ) : ℤ) := by
      have : (0 : ℤ) ≤ w ^ 2 := sq_nonneg _
      linarith
    rw [← Int.natAbs_sq q] at hle
    have hnat : p.D * q.natAbs ^ 2 ≤ 4 * y * y * y :=
      Int.ofNat_le.mp (by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hle ⊢
        ring_nf at hle ⊢
        linarith)
    exact nat_fourth_pow_lt_two_B hB hDpos hD hysq hysq hysq hnat
  have hv1 := nat_fourth_pow_lt_two_B hB hDpos hD d.hy2_sq d.hy3_sq d.hy4_sq hb1
  have hq2 := hq_aux d.alpha2 d.w2 d.q2 d.a2 d.y2 d.halpha2_eq d.halpha2_span d.hy2_def d.hy2_sq
  have hq3 := hq_aux d.alpha3 d.w3 d.q3 d.a3 d.y3 d.halpha3_eq d.halpha3_span d.hy3_def d.hy3_sq
  have hq4 := hq_aux d.alpha4 d.w4 d.q4 d.a4 d.y4 d.halpha4_eq d.halpha4_span d.hy4_def d.hy4_sq
  have hM1 : (d.M1.natAbs : ℝ) < 16 * B ^ 3 := by
    have habs : (d.M1.natAbs : ℝ) = |(d.M1 : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    have htri : |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) - (d.v1 : ℝ) ^ 3| ≤
        |(d.q2 : ℝ)| * |(d.q3 : ℝ)| * |(d.q4 : ℝ)| + |(d.v1 : ℝ)| ^ 3 := by
      calc |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) - (d.v1 : ℝ) ^ 3|
          ≤ |(d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ)| + |(d.v1 : ℝ) ^ 3| := abs_sub _ _
        _ = |(d.q2 : ℝ)| * |(d.q3 : ℝ)| * |(d.q4 : ℝ)| + |(d.v1 : ℝ)| ^ 3 := by
            rw [abs_mul, abs_mul, abs_pow]
    have hc : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hM1eq : (d.M1 : ℝ) = (d.q2 : ℝ) * (d.q3 : ℝ) * (d.q4 : ℝ) - (d.v1 : ℝ) ^ 3 := by
      unfold Rank2Datum.M1; push_cast; rfl
    rw [hM1eq]
    rw [hc, hc, hc, hc] at htri
    have hqprod : (d.q2.natAbs : ℝ) * (d.q3.natAbs : ℝ) * (d.q4.natAbs : ℝ) <
        (2 * B) * (2 * B) * (2 * B) := by
      have h23 : (d.q2.natAbs : ℝ) * (d.q3.natAbs : ℝ) < (2 * B) * (2 * B) :=
        mul_lt_mul'' hq2 hq3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact mul_lt_mul'' h23 hq4 (by positivity) (Nat.cast_nonneg _)
    have hv3 : (d.v1.natAbs : ℝ) ^ 3 < (2 * B) ^ 3 :=
      pow_lt_pow_left₀ hv1 (Nat.cast_nonneg _) (by norm_num)
    linarith
  exact ⟨hv1, hq2, hq3, hq4, hM1⟩

private lemma datum_Mbad_dvd_M1 {p : Rank2Pair} (d : Rank2Datum p) (hM1 : d.M1 ≠ 0) :
    (d.badPrimeSpec.Mbad : ℤ) ∣ d.M1 := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  have hprod : d.badPrimeSpec.Mbad =
      ∏ q ∈ d.badPrimes, q ^ (d.M1.natAbs.factorization q) := by
    unfold BadPrimeSpec.Mbad
    rw [d.badPrimeSpec_primes]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [d.badPrimeSpec_tau hq]
    rfl
  rw [hprod]
  have hdvd : (∏ q ∈ d.badPrimes, q ^ (d.M1.natAbs.factorization q)) ∣
      (∏ q ∈ d.M1.natAbs.primeFactors, q ^ (d.M1.natAbs.factorization q)) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hself : ∏ q ∈ d.M1.natAbs.primeFactors, q ^ (d.M1.natAbs.factorization q) =
      d.M1.natAbs := by
    have h := Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hM1)
    rwa [Finsupp.prod, Nat.support_factorization] at h
  rwa [hself] at hdvd

private lemma badPrimeSpec_smallOmega_bounds (S : BadPrimeSpec) :
    smallOmega S.Mbad = S.primes.card ∧ smallOmega S.Q3Star ≤ S.primes.card := by
  have h1 : S.Mbad.primeFactors = S.primes := by
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      unfold BadPrimeSpec.Mbad at hdvd
      rw [hp.prime.dvd_finsetProd_iff] at hdvd
      rcases hdvd with ⟨q, hq, hpq⟩
      have hqp : q.Prime := S.prime_of_mem_primes hq
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
      exact hpeq ▸ hq
    · intro hp
      refine ⟨S.prime_of_mem_primes hp, ?_, S.Mbad_ne_zero⟩
      have he : 1 ≤ (S.tau p).e := (S.isCandidate_tau hp).e_pos
      have hd1 : p ∣ p ^ (S.tau p).e := dvd_pow_self p (by omega)
      have hd2 : p ^ (S.tau p).e ∣ S.Mbad := Finset.dvd_prod_of_mem _ hp
      exact dvd_trans hd1 hd2
  have h2 : S.Q3Star.primeFactors ⊆ S.primes := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
    exact ((S.dvd_Q3Star_iff hpr).mp hdvd).1
  exact ⟨by unfold smallOmega; rw [h1], by unfold smallOmega; exact Finset.card_le_card h2⟩

private lemma rho3PrimeCount_le_three {p : ℕ} (hp : p.Prime) (C : ℤ) :
    rho3PrimeCount p C ≤ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold rho3PrimeCount
  by_cases hC : (C : ZMod p) = 0
  · have : IsEmpty {r : (ZMod p)ˣ // (r : ZMod p) ^ 3 = (C : ZMod p)} := by
      refine ⟨fun r => ?_⟩
      have h0 : (r.1 : ZMod p) ^ 3 = 0 := r.2.trans hC
      have hmul : (r.1 : ZMod p) * ((r.1 : ZMod p) * (r.1 : ZMod p)) = 0 := by
        linear_combination h0
      simp [r.1.ne_zero] at hmul
    simp
  · let U : (ZMod p)ˣ := Units.mk0 (C : ZMod p) hC
    let e1 : (ZMod p)ˣ ≃* (ZMod (p ^ 1))ˣ :=
      Units.mapEquiv (ZMod.ringEquivCongr (pow_one p).symm)
    have hcard := (card_unit_cube_roots_prime_pow hp (le_refl 1) (e1 U)).1
    let eqv : {r : (ZMod p)ˣ // (r : ZMod p) ^ 3 = (C : ZMod p)} ≃
        {x : (ZMod (p ^ 1))ˣ // x ^ 3 = e1 U} :=
      { toFun := fun r => ⟨e1 r.1, by
          rw [← map_pow]
          congr 1
          apply Units.ext
          simpa [U] using r.2⟩
        invFun := fun x => ⟨e1.symm x.1, by
          have hx : e1 (e1.symm x.1) ^ 3 = e1 U := by simpa using x.2
          rw [← map_pow] at hx
          have h := e1.injective hx
          simpa [U] using congrArg Units.val h⟩
        left_inv := fun r => Subtype.ext (e1.symm_apply_apply r.1)
        right_inv := fun x => Subtype.ext (e1.apply_symm_apply x.1) }
    rw [Nat.card_congr eqv]
    exact hcard

private lemma rho3Count_le_three_pow_omega (m : ℕ) (C : ℤ) :
    rho3Count m C ≤ 3 ^ smallOmega m := by
  unfold rho3Count smallOmega
  calc ∏ p ∈ m.primeFactors.filter (fun p => p % 3 = 1), rho3PrimeCount p C
      ≤ ∏ _p ∈ m.primeFactors.filter (fun p => p % 3 = 1), 3 :=
        Finset.prod_le_prod' fun p hp =>
          rho3PrimeCount_le_three (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1 C
    _ = 3 ^ (m.primeFactors.filter (fun p => p % 3 = 1)).card := by simp
    _ ≤ 3 ^ m.primeFactors.card :=
        Nat.pow_le_pow_right (by norm_num) (Finset.card_filter_le _ _)

private lemma three_pow_omega_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → ∀ m : ℕ, 1 ≤ m → (m : ℝ) < 32 * B ^ 3 →
      (3 : ℝ) ^ smallOmega m ≤ C * B ^ η := by
  obtain ⟨Ctau, hCtau_pos, hCtau⟩ := tau_le_const_mul_rpow (η / 6) (by positivity)
  refine ⟨Ctau ^ 2 * (32 : ℝ) ^ (η / 3), by positivity, fun B hB m hm hmlt => ?_⟩
  have h1 : 3 ^ smallOmega m ≤ tau m ^ 2 :=
    pow_omega_le_tau_pow.1 m 3 2 hm (by norm_num) (by norm_num)
  have h1r : (3 : ℝ) ^ smallOmega m ≤ (tau m : ℝ) ^ 2 := by exact_mod_cast h1
  have h2 : (tau m : ℝ) ≤ Ctau * (m : ℝ) ^ (η / 6) := hCtau m hm
  have h3 : (tau m : ℝ) ^ 2 ≤ Ctau ^ 2 * (m : ℝ) ^ (η / 3) := by
    calc (tau m : ℝ) ^ 2
        ≤ (Ctau * (m : ℝ) ^ (η / 6)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      _ = Ctau ^ 2 * ((m : ℝ) ^ (η / 6)) ^ (2 : ℝ) := by rw [mul_pow]; norm_cast
      _ = Ctau ^ 2 * (m : ℝ) ^ (η / 3) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg m)]; ring_nf
  have h4 : (m : ℝ) ^ (η / 3) ≤ (32 : ℝ) ^ (η / 3) * B ^ η := by
    calc (m : ℝ) ^ (η / 3)
        ≤ (32 * B ^ 3) ^ (η / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hmlt.le (by positivity)
      _ = (32 : ℝ) ^ (η / 3) * (B ^ (3 : ℝ)) ^ (η / 3) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; norm_cast
      _ = (32 : ℝ) ^ (η / 3) * B ^ η := by
          rw [← Real.rpow_mul (by linarith)]; ring_nf
  calc (3 : ℝ) ^ smallOmega m
      ≤ Ctau ^ 2 * (m : ℝ) ^ (η / 3) := h1r.trans h3
    _ ≤ Ctau ^ 2 * ((32 : ℝ) ^ (η / 3) * B ^ η) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = Ctau ^ 2 * (32 : ℝ) ^ (η / 3) * B ^ η := by ring

private lemma finset_sum_eq_tsum_subtype {α : Type*} (F : Finset α) (P : α → Prop)
    (hF : ∀ a, a ∈ F ↔ P a) (f : α → ℝ) :
    (∑ a ∈ F, f a) = ∑' x : {a : α // P a}, f x.1 := by
  let e : {a : α // a ∈ F} ≃ {a : α // P a} := Equiv.subtypeEquivRight hF
  rw [← e.tsum_eq (fun x => f x.1), tsum_fintype]
  exact (Finset.sum_coe_sort F f).symm

private def localTypeBox (E : ℕ) : Finset LocalType :=
  let R := Finset.range (E + 1)
  (Finset.Icc 1 E).biUnion fun e =>
    R.biUnion fun a =>
      R.biUnion fun b2 =>
        R.biUnion fun b3 =>
          R.biUnion fun b4 =>
            R.biUnion fun f2 =>
              R.biUnion fun f3 =>
                R.biUnion fun f4 =>
                  R.image fun extra => ⟨e, a, b2, b3, b4, f2, f3, f4, extra⟩

private lemma mem_localTypeBox_iff (E : ℕ) (τ : LocalType) :
    τ ∈ localTypeBox E ↔
      1 ≤ τ.e ∧ τ.e ≤ E ∧ τ.a ≤ E ∧ τ.b2 ≤ E ∧ τ.b3 ≤ E ∧ τ.b4 ≤ E ∧
      τ.f2 ≤ E ∧ τ.f3 ≤ E ∧ τ.f4 ≤ E ∧ τ.extra ≤ E := by
  rcases τ with ⟨e, a, b2, b3, b4, f2, f3, f4, extra⟩
  simp only [localTypeBox, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_range, Nat.lt_succ_iff, LocalType.mk.injEq]
  constructor
  · rintro ⟨e', he', a', ha', b2', hb2', b3', hb3', b4', hb4',
      f2', hf2', f3', hf3', f4', hf4', ex', hex', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨he'.1, he'.2, ha', hb2', hb3', hb4', hf2', hf3', hf4', hex'⟩
  · rintro ⟨he1, he2, ha, hb2, hb3, hb4, hf2, hf3, hf4, hex⟩
    exact ⟨e, ⟨he1, he2⟩, a, ha, b2, hb2, b3, hb3, b4, hb4,
      f2, hf2, f3, hf3, f4, hf4, extra, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def admTypes (E p : ℕ) : Finset LocalType :=
  open scoped Classical in
  (localTypeBox E).filter (fun τ => IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E)

private lemma mem_admTypes_iff (E p : ℕ) (τ : LocalType) :
    τ ∈ admTypes E p ↔ IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E := by
  classical
  unfold admTypes
  rw [Finset.mem_filter, mem_localTypeBox_iff]
  refine ⟨fun h => h.2, fun ⟨hadm, he, hex⟩ => ⟨?_, hadm, he, hex⟩⟩
  have hv := hadm.isValid
  exact ⟨hv.e_pos, he, hv.a_le.trans he, hv.b2_le.trans he, hv.b3_le.trans he,
    hv.b4_le.trans he, hv.f2_le.trans he, hv.f3_le.trans he, hv.f4_le.trans he, hex⟩

private abbrev isRedTuple (E p : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  1 ≤ t.1 ∧ t.1 ≤ E ∧ t.2.1 ≤ t.1 ∧
  t.2.2.1 ≤ t.1 ∧ t.2.2.2.1 ≤ t.1 ∧ t.2.2.2.2 ≤ t.1 ∧
  min (3 * t.2.1) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) ≤ t.1 ∧
  (min (3 * t.2.1) (t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) < t.1 →
    3 * t.2.1 = t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) ∧
  (2 < p → (t.1, t.2.1, t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) ≠ (1, 0, 0))

private def redTuples (E p : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let R := Finset.range (E + 1)
  ((Finset.Icc 1 E).biUnion fun e =>
    R.biUnion fun a =>
      R.biUnion fun b2 =>
        R.biUnion fun b3 =>
          R.image fun b4 => (e, a, b2, b3, b4)).filter (isRedTuple E p)

private lemma mem_redTuples_iff (E p : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) :
    t ∈ redTuples E p ↔ isRedTuple E p t := by
  unfold redTuples
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun ht => ⟨?_, ht⟩⟩
  rcases t with ⟨e, a, b2, b3, b4⟩
  rcases ht with ⟨he1, he2, ha, hb2, hb3, hb4, _⟩
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Finset.mem_range,
    Nat.lt_succ_iff, Prod.mk.injEq]
  exact ⟨e, ⟨he1, he2⟩, a, ha.trans he2, b2, hb2.trans he2, b3, hb3.trans he2,
    b4, hb4.trans he2, rfl, rfl, rfl, rfl, rfl⟩

private def redLocal (τ : LocalType) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (τ.e, τ.a, τ.b2, τ.b3, τ.b4)

private lemma isRedTuple_redLocal {E p : ℕ} {τ : LocalType}
    (hv : τ.IsValid p) (he : τ.e ≤ E) : isRedTuple E p (redLocal τ) :=
  ⟨hv.e_pos, he, hv.a_le, hv.b2_le, hv.b3_le, hv.b4_le, hv.m_le, hv.eq_of_m_lt, hv.odd_prime⟩

private lemma badPrimeSpec_Q3Star_cast (S : BadPrimeSpec) :
    (S.Q3Star : ℝ) = ∏ p ∈ S.primes, (p : ℝ) ^ (if p ∣ S.Q3Star then (1 : ℝ) else 0) := by
  conv_lhs => unfold BadPrimeSpec.Q3Star BadPrimeSpec.primesQ3Star
  rw [Nat.cast_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hiff : p ∣ S.Q3Star ↔ IsTypeQ3Star p (S.tau p) := by
    rw [S.dvd_Q3Star_iff (S.prime_of_mem_primes hp)]
    exact and_iff_right hp
  by_cases h : IsTypeQ3Star p (S.tau p)
  · rw [if_pos h, if_pos (hiff.mpr h), Real.rpow_one]
  · rw [if_neg h, if_neg (fun hd => h (hiff.mp hd)), Real.rpow_zero]

private lemma spec_s2_factor_eq (S : BadPrimeSpec) :
    (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) /
        ((S.A0 : ℝ) *
          (∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) *
      ((S.A0 : ℝ) * (S.Mbad : ℝ)) ^ (1 / 48 : ℝ) =
    ∏ p ∈ S.primes,
      (p : ℝ) ^ (-s2Star p (S.tau p) + (((S.tau p).e : ℝ) + ((S.tau p).a : ℝ)) / 48) := by
  have hQ : (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) =
      ∏ p ∈ S.primes, ((p : ℝ) ^ (if p ∣ S.Q3Star then (1 : ℝ) else 0)) ^ (-(1 / 4 : ℝ)) := by
    rw [badPrimeSpec_Q3Star_cast S, Real.finsetProd_rpow]
    intro p _
    exact Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hA0 : (S.A0 : ℝ) = ∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).a := by
    unfold BadPrimeSpec.A0; rw [Nat.cast_prod]; simp [Nat.cast_pow]
  have hMb : (S.Mbad : ℝ) = ∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).e := by
    unfold BadPrimeSpec.Mbad; rw [Nat.cast_prod]; simp [Nat.cast_pow]
  have hAM : ((S.A0 : ℝ) * (S.Mbad : ℝ)) ^ (1 / 48 : ℝ) =
      ∏ p ∈ S.primes, ((p : ℝ) ^ (S.tau p).a * (p : ℝ) ^ (S.tau p).e) ^ (1 / 48 : ℝ) := by
    rw [hA0, hMb, ← Finset.prod_mul_distrib, Real.finsetProd_rpow]
    intro p _
    positivity
  rw [hQ, hAM, hA0, ← Finset.prod_mul_distrib, div_eq_mul_inv, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos
  have ha_le : (S.tau p).a ≤ (S.tau p).s2 := by unfold LocalType.s2; omega
  rw [← Real.rpow_mul hp_pos.le,
    ← Real.rpow_natCast (p : ℝ) (S.tau p).a,
    ← Real.rpow_natCast (p : ℝ) ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then 1 else 0)),
    ← Real.rpow_natCast (p : ℝ) (S.tau p).e,
    ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos,
    ← Real.rpow_neg hp_pos.le, ← Real.rpow_mul hp_pos.le,
    ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
  congr 1
  rw [s2Star_tau_eq S hp]
  push_cast [Nat.cast_sub ha_le]
  split_ifs <;> ring

private lemma spec_s3_factor_eq (S : BadPrimeSpec) :
    (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) /
        ((S.A0 : ℝ) *
          (∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) *
      ((S.A0 : ℝ) * (S.Mbad : ℝ)) ^ (1 / 48 : ℝ) =
    ∏ p ∈ S.primes,
      (p : ℝ) ^ (-s3Star p (S.tau p) + (((S.tau p).e : ℝ) + ((S.tau p).a : ℝ)) / 48) := by
  have hQ : (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) =
      ∏ p ∈ S.primes, ((p : ℝ) ^ (if p ∣ S.Q3Star then (1 : ℝ) else 0)) ^ (-(1 / 4 : ℝ)) := by
    rw [badPrimeSpec_Q3Star_cast S, Real.finsetProd_rpow]
    intro p _
    exact Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hA0 : (S.A0 : ℝ) = ∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).a := by
    unfold BadPrimeSpec.A0; rw [Nat.cast_prod]; simp [Nat.cast_pow]
  have hMb : (S.Mbad : ℝ) = ∏ p ∈ S.primes, (p : ℝ) ^ (S.tau p).e := by
    unfold BadPrimeSpec.Mbad; rw [Nat.cast_prod]; simp [Nat.cast_pow]
  have hAM : ((S.A0 : ℝ) * (S.Mbad : ℝ)) ^ (1 / 48 : ℝ) =
      ∏ p ∈ S.primes, ((p : ℝ) ^ (S.tau p).a * (p : ℝ) ^ (S.tau p).e) ^ (1 / 48 : ℝ) := by
    rw [hA0, hMb, ← Finset.prod_mul_distrib, Real.finsetProd_rpow]
    intro p _
    positivity
  rw [hQ, hAM, hA0, ← Finset.prod_mul_distrib, div_eq_mul_inv, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos
  rw [← Real.rpow_mul hp_pos.le,
    ← Real.rpow_natCast (p : ℝ) (S.tau p).a,
    ← Real.rpow_intCast (p : ℝ) ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then 1 else 0)),
    ← Real.rpow_natCast (p : ℝ) (S.tau p).e,
    ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos,
    ← Real.rpow_neg hp_pos.le, ← Real.rpow_mul hp_pos.le,
    ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
  congr 1
  rw [s3Star_tau_eq S hp]
  push_cast
  split_ifs <;> ring

private abbrev primesUpTo (X : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime

private lemma prime_of_mem_primesUpTo {X : ℝ} {p : ℕ} (hp : p ∈ primesUpTo X) : p.Prime :=
  (Finset.mem_filter.mp hp).2

private def sigmaAdm (X : ℝ) (E : ℕ) :
    Finset (Σ Q : Finset ℕ, (p : ℕ) → p ∈ Q → LocalType) :=
  (primesUpTo X).powerset.sigma (fun Q => Q.pi (admTypes E))

private def sigmaToSpec (X : ℝ) (E : ℕ)
    (x : Σ Q : Finset ℕ, (p : ℕ) → p ∈ Q → LocalType) : BadPrimeSpec :=
  if hx : x ∈ sigmaAdm X E then
    BadPrimeSpec.ofPrimes x.1
      (fun p => if hp : p ∈ x.1 then x.2 p hp else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
      (fun p hp => prime_of_mem_primesUpTo
        (Finset.mem_powerset.mp (Finset.mem_sigma.mp hx).1 hp))
      (fun p hp => by
        rw [dif_pos hp]
        have hm := Finset.mem_pi.mp (Finset.mem_sigma.mp hx).2 p hp
        exact ((mem_admTypes_iff E p _).mp hm).1.isValid.isCandidate)
  else ∅

private lemma sigmaToSpec_primes {X : ℝ} {E : ℕ}
    {x : Σ Q : Finset ℕ, (p : ℕ) → p ∈ Q → LocalType} (hx : x ∈ sigmaAdm X E) :
    (sigmaToSpec X E x).primes = x.1 := by
  unfold sigmaToSpec
  rw [dif_pos hx, BadPrimeSpec.ofPrimes_primes]

private lemma sigmaToSpec_tau {X : ℝ} {E : ℕ}
    {x : Σ Q : Finset ℕ, (p : ℕ) → p ∈ Q → LocalType} (hx : x ∈ sigmaAdm X E)
    {p : ℕ} (hp : p ∈ x.1) :
    (sigmaToSpec X E x).tau p = x.2 p hp := by
  unfold sigmaToSpec
  rw [dif_pos hx, BadPrimeSpec.ofPrimes_tau _ _ _ _ hp, dif_pos hp]

private lemma sigmaToSpec_injOn (X : ℝ) (E : ℕ) :
    Set.InjOn (sigmaToSpec X E) (sigmaAdm X E : Set _) := by
  rintro ⟨Q1, f1⟩ hx1 ⟨Q2, f2⟩ hx2 heq
  have hQ : Q1 = Q2 := by
    have hp1 := sigmaToSpec_primes hx1
    have hp2 := sigmaToSpec_primes hx2
    rw [heq] at hp1
    exact hp1.symm.trans hp2
  subst hQ
  congr 1
  funext p hp
  have ht1 := sigmaToSpec_tau hx1 hp
  have ht2 := sigmaToSpec_tau hx2 hp
  rw [heq] at ht1
  exact ht1.symm.trans ht2

private def admSpecs (X : ℝ) (E : ℕ) : Finset BadPrimeSpec :=
  (sigmaAdm X E).image (sigmaToSpec X E)

private lemma mem_admSpecs_of_props {X : ℝ} {E : ℕ} {S : BadPrimeSpec}
    (hadm : IsAdmissibleSpec S)
    (hsub : S.primes ⊆ primesUpTo X)
    (he : ∀ p ∈ S.primes, (S.tau p).e ≤ E)
    (hex : ∀ p ∈ S.primes, (S.tau p).extra ≤ E) :
    S ∈ admSpecs X E := by
  let x : Σ Q : Finset ℕ, (p : ℕ) → p ∈ Q → LocalType := ⟨S.primes, fun p _ => S.tau p⟩
  have hx : x ∈ sigmaAdm X E := by
    rw [sigmaAdm, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_pi]
    exact ⟨hsub, fun p hp => (mem_admTypes_iff E p _).mpr ⟨hadm p hp, he p hp, hex p hp⟩⟩
  rw [admSpecs, Finset.mem_image]
  refine ⟨x, hx, ?_⟩
  apply BadPrimeSpec.ext_primes
  · exact sigmaToSpec_primes hx
  · intro p hp
    rw [sigmaToSpec_primes hx] at hp
    exact sigmaToSpec_tau hx hp

private lemma datum_badPrimeSpec_mem_admSpecs {B : ℝ} (hB : 2 ≤ B)
    {p : Rank2Pair} (d : Rank2Datum p)
    (hD1 : B ^ 4 ≤ (p.D : ℝ)) (hD2 : (p.D : ℝ) < 2 * B ^ 4) (hnd : d.IsNondeg) :
    d.badPrimeSpec ∈ admSpecs (16 * B ^ 3) ⌈16 * B ^ 3⌉₊ ∧
      d.g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊ := by
  have hdiv := datum_divisibilities_and_mult.1 B hB d hD1 hD2 hnd
  obtain ⟨hadm, hMbad_lt, hD0_eq, hD0_lt, _⟩ := hdiv
  have hEext_lt : (d.Eext : ℝ) < 16 * B ^ 3 := by
    have h1 : d.Eext ≤ d.D0 := by
      rw [hD0_eq]
      exact Nat.le_mul_of_pos_left _ d.g0_pos
    have h1r : (d.Eext : ℝ) ≤ (d.D0 : ℝ) := Nat.cast_le.mpr h1
    nlinarith
  have hg0_le : d.g0 ≤ ⌊2 * B ^ 2⌋₊ := by
    apply Nat.le_floor
    have h1 : d.g0 ≤ d.D0 := by
      rw [hD0_eq]
      exact Nat.le_mul_of_pos_right _ d.badPrimeSpec.Eext_pos
    exact (Nat.cast_le.mpr h1).trans hD0_lt.le
  refine ⟨mem_admSpecs_of_props hadm ?_ ?_ ?_, Finset.mem_Icc.mpr ⟨d.g0_pos, hg0_le⟩⟩
  · intro q hq
    have hqpr : q.Prime := d.badPrimeSpec.prime_of_mem_primes hq
    have hqe : 1 ≤ (d.badPrimeSpec.tau q).e := (d.badPrimeSpec.isCandidate_tau hq).e_pos
    have hqle : q ≤ d.badPrimeSpec.Mbad :=
      Nat.le_of_dvd d.badPrimeSpec.Mbad_pos
        (dvd_trans (dvd_pow_self q (by omega)) (Finset.dvd_prod_of_mem _ hq))
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hqpr.two_le, Nat.le_floor ?_⟩, hqpr⟩
    exact (Nat.cast_le.mpr hqle).trans hMbad_lt.le
  · intro q hq
    have hqpr : q.Prime := d.badPrimeSpec.prime_of_mem_primes hq
    have hpow : q ^ (d.badPrimeSpec.tau q).e ≤ d.badPrimeSpec.Mbad :=
      Nat.le_of_dvd d.badPrimeSpec.Mbad_pos (Finset.dvd_prod_of_mem _ hq)
    have hlt : (d.badPrimeSpec.tau q).e < q ^ (d.badPrimeSpec.tau q).e :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hqpr.two_le _)
    have hr : ((d.badPrimeSpec.tau q).e : ℝ) ≤ 16 * B ^ 3 :=
      (Nat.cast_le.mpr (hlt.le.trans hpow)).trans hMbad_lt.le
    exact_mod_cast hr.trans (Nat.le_ceil _)
  · intro q hq
    have hqpr : q.Prime := d.badPrimeSpec.prime_of_mem_primes hq
    have hpow : q ^ (d.badPrimeSpec.tau q).extra ≤ d.Eext :=
      Nat.le_of_dvd d.badPrimeSpec.Eext_pos (Finset.dvd_prod_of_mem _ hq)
    have hlt : (d.badPrimeSpec.tau q).extra < q ^ (d.badPrimeSpec.tau q).extra :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hqpr.two_le _)
    have hr : ((d.badPrimeSpec.tau q).extra : ℝ) ≤ 16 * B ^ 3 :=
      (Nat.cast_le.mpr (hlt.le.trans hpow)).trans hEext_lt.le
    exact_mod_cast hr.trans (Nat.le_ceil _)

private lemma sum_admSpecs_sStar_le {C_eul X : ℝ} {E : ℕ}
    (sStar : ℕ → LocalType → ℝ)
    (heul : ∏ p ∈ primesUpTo X,
      (1 + 21 *
        (∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E},
          (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48))) ≤ C_eul) :
    (∑ S ∈ admSpecs X E,
      (21 : ℝ) ^ S.primes.card *
        ∏ p ∈ S.primes,
          (p : ℝ) ^ (-sStar p (S.tau p) + (((S.tau p).e : ℝ) + ((S.tau p).a : ℝ)) / 48)) ≤
      C_eul := by
  let w : (p : ℕ) → LocalType → ℝ := fun p τ =>
    21 * (p : ℝ) ^ (-sStar p τ + ((τ.e : ℝ) + (τ.a : ℝ)) / 48)
  have hw : ∀ p ∈ primesUpTo X, ∀ τ ∈ admTypes E p, 0 ≤ w p τ := by
    intro p _ τ _
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  rw [admSpecs, Finset.sum_image (sigmaToSpec_injOn X E)]
  have hrew : (∑ x ∈ sigmaAdm X E,
      (21 : ℝ) ^ (sigmaToSpec X E x).primes.card *
        ∏ p ∈ (sigmaToSpec X E x).primes,
          (p : ℝ) ^ (-sStar p ((sigmaToSpec X E x).tau p) +
            ((((sigmaToSpec X E x).tau p).e : ℝ) + (((sigmaToSpec X E x).tau p).a : ℝ)) / 48)) =
      ∑ x ∈ sigmaAdm X E, ∏ p ∈ x.1.attach, w p.1 (x.2 p.1 p.2) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [sigmaToSpec_primes hx]
    have h21 : (21 : ℝ) ^ x.1.card = ∏ _p ∈ x.1, (21 : ℝ) := by simp
    rw [h21, ← Finset.prod_mul_distrib, ← Finset.prod_attach x.1]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [sigmaToSpec_tau hx p.2]
  rw [hrew, sigmaAdm, (spec_sum_eq_euler_prod (primesUpTo X)
    (fun _ hp => prime_of_mem_primesUpTo hp) (admTypes E) w hw).1]
  refine le_trans (le_of_eq ?_) heul
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1
  simp only [w, ← Finset.mul_sum]
  congr 1
  exact finset_sum_eq_tsum_subtype (admTypes E p) _ (mem_admTypes_iff E p) _

private abbrev RedSigma := Σ Q : Finset ℕ, (p : ℕ) → p ∈ Q → ℕ × ℕ × ℕ × ℕ × ℕ

private def redSpecs (X : ℝ) (E : ℕ) : Finset RedSigma :=
  (primesUpTo X).powerset.sigma (fun Q => Q.pi (redTuples E))

private def specToRed (S : BadPrimeSpec) : RedSigma :=
  ⟨S.primes, fun p _ => redLocal (S.tau p)⟩

private def redA0 (x : RedSigma) : ℕ :=
  ∏ p ∈ x.1.attach, p.1 ^ (x.2 p.1 p.2).2.1

private def redMbad (x : RedSigma) : ℕ :=
  ∏ p ∈ x.1.attach, p.1 ^ (x.2 p.1 p.2).1

private abbrev redQ3Cond (p : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  7 ≤ p ∧ t.1 = 3 ∧ t.2.1 = 1 ∧ 1 ≤ min t.2.2.1 (min t.2.2.2.1 t.2.2.2.2)

private def redQ3Max (x : RedSigma) : ℝ :=
  ∏ p ∈ x.1.attach, (p.1 : ℝ) ^ (if redQ3Cond p.1 (x.2 p.1 p.2) then (1 : ℝ) else 0)

private lemma specToRed_mem {X : ℝ} {E : ℕ} {S : BadPrimeSpec} (hS : S ∈ admSpecs X E) :
    specToRed S ∈ redSpecs X E := by
  rw [admSpecs, Finset.mem_image] at hS
  rcases hS with ⟨y, hy, rfl⟩
  have hy' := hy
  rw [sigmaAdm, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_pi] at hy'
  rw [redSpecs, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_pi]
  refine ⟨by simpa [specToRed, sigmaToSpec_primes hy] using hy'.1, fun p hp => ?_⟩
  change p ∈ (sigmaToSpec X E y).primes at hp
  rw [sigmaToSpec_primes hy] at hp
  rw [mem_redTuples_iff]
  have hm := (mem_admTypes_iff E p _).mp (hy'.2 p hp)
  have htau : (sigmaToSpec X E y).tau p = y.2 p hp := sigmaToSpec_tau hy hp
  change isRedTuple E p (redLocal ((sigmaToSpec X E y).tau p))
  rw [htau]
  exact isRedTuple_redLocal hm.1.isValid hm.2.1

private lemma redA0_specToRed (S : BadPrimeSpec) : redA0 (specToRed S) = S.A0 := by
  unfold redA0 specToRed redLocal BadPrimeSpec.A0
  exact Finset.prod_attach S.primes (fun p => p ^ (S.tau p).a)

private lemma redMbad_specToRed (S : BadPrimeSpec) : redMbad (specToRed S) = S.Mbad := by
  unfold redMbad specToRed redLocal BadPrimeSpec.Mbad
  exact Finset.prod_attach S.primes (fun p => p ^ (S.tau p).e)

private lemma Q3Star_le_redQ3Max (S : BadPrimeSpec) :
    (S.Q3Star : ℝ) ≤ redQ3Max (specToRed S) := by
  rw [badPrimeSpec_Q3Star_cast S]
  unfold redQ3Max specToRed redLocal
  dsimp only
  rw [Finset.prod_attach S.primes (fun p =>
    (p : ℝ) ^ (if redQ3Cond p ((S.tau p).e, (S.tau p).a, (S.tau p).b2, (S.tau p).b3, (S.tau p).b4)
      then (1 : ℝ) else 0))]
  refine Finset.prod_le_prod₀ (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _) fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (S.prime_of_mem_primes hp).one_le
  by_cases hq : p ∣ S.Q3Star
  · have ht : IsTypeQ3Star p (S.tau p) := ((S.dvd_Q3Star_iff (S.prime_of_mem_primes hp)).mp hq).2
    have hcond : redQ3Cond p ((S.tau p).e, (S.tau p).a, (S.tau p).b2, (S.tau p).b3, (S.tau p).b4) := by
      rcases ht with ⟨h7, he, ha, _, _, _, _, hb2, hb3, hb4⟩
      exact ⟨h7, he, ha, by dsimp only; omega⟩
    rw [if_pos hq, if_pos hcond]
  · rw [if_neg hq, Real.rpow_zero]
    split_ifs
    · rw [Real.rpow_one]; exact hp1
    · rw [Real.rpow_zero]

private lemma redA0_pos {X : ℝ} {E : ℕ} {x : RedSigma} (hx : x ∈ redSpecs X E) :
    1 ≤ redA0 x := by
  rw [redSpecs, Finset.mem_sigma, Finset.mem_powerset] at hx
  unfold redA0
  exact Finset.one_le_prod' fun p _ =>
    Nat.one_le_pow _ _ (prime_of_mem_primesUpTo (hx.1 p.2)).pos

private lemma redMbad_pos {X : ℝ} {E : ℕ} {x : RedSigma} (hx : x ∈ redSpecs X E) :
    1 ≤ redMbad x := by
  rw [redSpecs, Finset.mem_sigma, Finset.mem_powerset] at hx
  unfold redMbad
  exact Finset.one_le_prod' fun p _ =>
    Nat.one_le_pow _ _ (prime_of_mem_primesUpTo (hx.1 p.2)).pos

private lemma sum_redSpecs_0D_le {C_eul X : ℝ} {E : ℕ}
    (heul : ∏ p ∈ primesUpTo X,
      (1 + (∑' τ0 : {t : ℕ × ℕ × ℕ × ℕ × ℕ // isRedTuple E p t},
        (p : ℝ) ^ (2 * (if redQ3Cond p τ0.1 then (1 : ℝ) else 0) -
          (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ))))) ≤ C_eul) :
    (∑ x ∈ redSpecs X E,
      (redQ3Max x) ^ 2 / ((redA0 x : ℝ) * (redMbad x : ℝ)) *
        ((redA0 x : ℝ) * (redMbad x : ℝ)) ^ (1 / 8 : ℝ)) ≤ C_eul := by
  let w0 : (p : ℕ) → (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ := fun p t =>
    (p : ℝ) ^ (2 * (if redQ3Cond p t then (1 : ℝ) else 0) -
      (7 / 8 : ℝ) * ((t.1 : ℝ) + (t.2.1 : ℝ)))
  have hw0 : ∀ p ∈ primesUpTo X, ∀ t ∈ redTuples E p, 0 ≤ w0 p t :=
    fun p _ t _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hrew : (∑ x ∈ redSpecs X E,
      (redQ3Max x) ^ 2 / ((redA0 x : ℝ) * (redMbad x : ℝ)) *
        ((redA0 x : ℝ) * (redMbad x : ℝ)) ^ (1 / 8 : ℝ)) =
      ∑ x ∈ redSpecs X E, ∏ p ∈ x.1.attach, w0 p.1 (x.2 p.1 p.2) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsub := Finset.mem_powerset.mp (Finset.mem_sigma.mp hx).1
    have hQ : (redQ3Max x) ^ 2 =
        ∏ p ∈ x.1.attach, ((p.1 : ℝ) ^ (if redQ3Cond p.1 (x.2 p.1 p.2) then (1 : ℝ) else 0)) ^ 2 := by
      unfold redQ3Max
      rw [Finset.prod_pow]
    have hA : (redA0 x : ℝ) = ∏ p ∈ x.1.attach, (p.1 : ℝ) ^ (x.2 p.1 p.2).2.1 := by
      unfold redA0; rw [Nat.cast_prod]; simp [Nat.cast_pow]
    have hM : (redMbad x : ℝ) = ∏ p ∈ x.1.attach, (p.1 : ℝ) ^ (x.2 p.1 p.2).1 := by
      unfold redMbad; rw [Nat.cast_prod]; simp [Nat.cast_pow]
    have hAM : ((redA0 x : ℝ) * (redMbad x : ℝ)) ^ (1 / 8 : ℝ) =
        ∏ p ∈ x.1.attach,
          ((p.1 : ℝ) ^ (x.2 p.1 p.2).2.1 * (p.1 : ℝ) ^ (x.2 p.1 p.2).1) ^ (1 / 8 : ℝ) := by
      rw [hA, hM, ← Finset.prod_mul_distrib, Real.finsetProd_rpow]
      intro p _
      positivity
    rw [hQ, hAM, hA, hM, ← Finset.prod_mul_distrib, div_eq_mul_inv, ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) :=
      Nat.cast_pos.mpr (prime_of_mem_primesUpTo (hsub p.2)).pos
    dsimp only [w0]
    rw [← Real.rpow_natCast ((p.1 : ℝ) ^ _) 2,
      ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast (p.1 : ℝ) (x.2 p.1 p.2).2.1,
      ← Real.rpow_natCast (p.1 : ℝ) (x.2 p.1 p.2).1,
      ← Real.rpow_add hp_pos,
      ← Real.rpow_neg hp_pos.le,
      ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_add hp_pos,
      ← Real.rpow_add hp_pos]
    congr 1
    push_cast
    ring
  rw [hrew, redSpecs, (spec_sum_eq_euler_prod (primesUpTo X)
    (fun _ hp => prime_of_mem_primesUpTo hp) (redTuples E) w0 hw0).1]
  refine le_trans (le_of_eq ?_) heul
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1
  exact finset_sum_eq_tsum_subtype (redTuples E p) _ (mem_redTuples_iff E p) _

private lemma dyadic_interval_of_dyadExp {z m : ℕ} (hz : z ≠ 0) (hm : dyadExp z = m) :
    2 ^ m ≤ z ∧ z < 2 * 2 ^ m := by
  unfold dyadExp at hm
  subst hm
  refine ⟨Nat.pow_log_le_self 2 hz, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) z
  rwa [pow_succ'] at h

private lemma harmonic_g0_bound {B : ℝ} (hB : 2 ≤ B) :
    (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊, (1 : ℝ) / (g0 : ℝ)) ≤
      (1 + (2 : ℝ) ^ (eta2 / 2) / (eta2 / 2)) * B ^ eta2 := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hη2 : 0 < eta2 := by norm_num [eta2]
  have h1 := (harmonic_and_power_sum_bounds.1 (2 * B ^ 2) (by nlinarith)).2
  have h2 : Real.log (2 * B ^ 2) ≤ (2 * B ^ 2) ^ (eta2 / 2) / (eta2 / 2) :=
    log_le_rpow_div (by positivity) (by positivity)
  have h3 : (2 * B ^ 2) ^ (eta2 / 2) = (2 : ℝ) ^ (eta2 / 2) * B ^ eta2 := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    calc (B ^ 2) ^ (eta2 / 2) = (B ^ (2 : ℝ)) ^ (eta2 / 2) := by norm_cast
      _ = B ^ eta2 := by rw [← Real.rpow_mul hBpos.le]; ring_nf
  rw [h3] at h2
  have h4 : (1 : ℝ) ≤ B ^ eta2 := Real.one_le_rpow hB1 hη2.le
  calc (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊, (1 : ℝ) / (g0 : ℝ))
      ≤ 1 + Real.log (2 * B ^ 2) := h1
    _ ≤ B ^ eta2 + ((2 : ℝ) ^ (eta2 / 2) * B ^ eta2) / (eta2 / 2) := add_le_add h4 h2
    _ = (1 + (2 : ℝ) ^ (eta2 / 2) / (eta2 / 2)) * B ^ eta2 := by ring

private lemma rankin_factor_ge_one {B x α : ℝ} (hB : 0 < B) (hx : 0 ≤ x) (hα : 0 ≤ α)
    (hlt : B ^ ((10 : ℝ) ^ (-6 : ℤ)) < x) :
    (1 : ℝ) ≤ B ^ (-((10 : ℝ) ^ (-6 : ℤ) * α)) * x ^ α := by
  have hgt : 1 < x / B ^ ((10 : ℝ) ^ (-6 : ℤ)) :=
    (one_lt_div (Real.rpow_pos_of_pos hB _)).mpr hlt
  have hr1 : (1 : ℝ) ≤ (x / B ^ ((10 : ℝ) ^ (-6 : ℤ))) ^ α :=
    Real.one_le_rpow hgt.le hα
  rw [Real.div_rpow hx (Real.rpow_nonneg hB.le _),
    ← Real.rpow_mul hB.le, div_eq_mul_inv, ← Real.rpow_neg hB.le] at hr1
  linarith

private def term2D (C_mf C_omega C_geom B : ℝ) (b0 : BoxR1)
    (S : BadPrimeSpec) (g0 : ℕ) (q : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  if (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q then
    C_mf * (C_omega * B ^ eta2) * (21 : ℝ) ^ S.primes.card *
      (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) *
      ((S.Mbad : ℝ) / ((g0 : ℝ) *
        ∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))))
  else 0

private def term3D (C_mf C_omega C_geom B : ℝ) (b0 : BoxR1)
    (S : BadPrimeSpec) (g0 : ℕ) (q : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  if (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q then
    C_mf * (C_omega * B ^ eta2) * (21 : ℝ) ^ S.primes.card *
      (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) *
      ((S.Mbad : ℝ) / ((g0 : ℝ) *
        ∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))))
  else 0

private lemma sum2D_step2_bound
    {C_geom C_mf C_omega C_tup C_eul B X : ℝ} {E : ℕ}
    (hC_geom : 0 < C_geom) (hC_mf : 0 < C_mf) (hC_omega : 0 < C_omega)
    (hC_tup : 0 < C_tup) (hC_eul : 0 < C_eul) (hB : 2 ≤ B)
    (b0 : BoxR1) (S_four : Finset (ℤ × ℤ × ℤ × ℤ))
    (hS_four_filt : ∀ (A0 Mbad : ℕ), 1 ≤ A0 → 1 ≤ Mbad →
      ((S_four.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
          (A0 : ℤ) ∣ t.1 ∧ (Mbad : ℤ) ∣ M1of t)).card : ℝ) ≤
        C_tup * B ^ eta2 * (((b0.V : ℝ) * (b0.M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))))
    (heul2 : ∏ p ∈ primesUpTo X,
      (1 + 21 *
        (∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E},
          (p : ℝ) ^ (-s2Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48))) ≤ C_eul) :
    (∑ S ∈ (admSpecs X E).filter (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ)),
      ∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊,
        ∑ q ∈ S_four, term2D C_mf C_omega C_geom B b0 S g0 q) ≤
      (C_mf * C_omega * C_tup * C_geom *
        (1 + (2 : ℝ) ^ (eta2 / 2) / (eta2 / 2)) * C_eul) *
        B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hη2 : 0 < eta2 := by norm_num [eta2]
  set C_log : ℝ := 1 + (2 : ℝ) ^ (eta2 / 2) / (eta2 / 2)
  have hC_log : 0 < C_log := by positivity
  have hharm := harmonic_g0_bound hB
  have hbV : (0 : ℝ) < (b0.V : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
  have hbM : (0 : ℝ) < (b0.M : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
  have hBexp : B ^ eta2 * B ^ 4 * B ^ eta2 * B ^ eta2 * B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))) =
      B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2) := by
    calc B ^ eta2 * B ^ 4 * B ^ eta2 * B ^ eta2 * B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ)))
        = B ^ eta2 * B ^ (4 : ℝ) * B ^ eta2 * B ^ eta2 *
            B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))) := by norm_cast
      _ = B ^ (eta2 + 4 + eta2 + eta2 + -((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))) := by
          rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos,
            ← Real.rpow_add hBpos]
      _ = _ := by ring_nf
  have hstep1 : ∀ S ∈ (admSpecs X E).filter
      (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ)),
      (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊,
        ∑ q ∈ S_four, term2D C_mf C_omega C_geom B b0 S g0 q) ≤
        (C_mf * C_omega * C_tup * C_geom * C_log *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2)) *
        ((21 : ℝ) ^ S.primes.card *
          ∏ p ∈ S.primes,
            (p : ℝ) ^ (-s2Star p (S.tau p) + (((S.tau p).e : ℝ) + ((S.tau p).a : ℝ)) / 48)) := by
    intro S hS
    have hlarge : B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ) :=
      (Finset.mem_filter.mp hS).2
    have hVM_ne : (b0.V : ℝ) * (b0.M : ℝ) ≠ 0 := by positivity
    have hMb_ne : (S.Mbad : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.Mbad_ne_zero
    have hA0_ne : (S.A0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.A0_pos.ne'
    have hP2_pos : 0 < ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)) :=
      Finset.prod_pos fun p hp => pow_pos (Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos) _
    set cS : ℝ := C_mf * (C_omega * B ^ eta2) * (21 : ℝ) ^ S.primes.card *
      (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) *
      ((S.Mbad : ℝ) /
        ∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))
    have hcS_nn : 0 ≤ cS := by
      have : 0 ≤ (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    have hrew : (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊,
        ∑ q ∈ S_four, term2D C_mf C_omega C_geom B b0 S g0 q) =
        cS * (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊, (1 : ℝ) / (g0 : ℝ)) *
          ((S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q)).card : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g0 _ => ?_
      have hinner : (∑ q ∈ S_four, term2D C_mf C_omega C_geom B b0 S g0 q) =
          ((S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q)).card : ℝ) *
            (cS * ((1 : ℝ) / (g0 : ℝ))) := by
        unfold term2D
        rw [← Finset.sum_filter]
        calc (∑ _q ∈ S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q),
                C_mf * (C_omega * B ^ eta2) * (21 : ℝ) ^ S.primes.card *
                  (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
                  (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) *
                  ((S.Mbad : ℝ) / ((g0 : ℝ) *
                    ∏ p ∈ S.primes,
                      (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))))
            = ∑ _q ∈ S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q),
                (cS * ((1 : ℝ) / (g0 : ℝ))) := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              dsimp only [cS]; ring
          _ = _ := by simp [nsmul_eq_mul]
      rw [hinner]; ring
    rw [hrew]
    have hfilt := hS_four_filt S.A0 S.Mbad S.A0_pos S.Mbad_pos
    have hrankin := rankin_factor_ge_one hBpos (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 48) hlarge
    calc cS * (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊, (1 : ℝ) / (g0 : ℝ)) *
          ((S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q)).card : ℝ)
        ≤ cS * (C_log * B ^ eta2) *
            (C_tup * B ^ eta2 * (((b0.V : ℝ) * (b0.M : ℝ)) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hharm hcS_nn) hfilt (Nat.cast_nonneg _) (by positivity)
      _ ≤ cS * (C_log * B ^ eta2) *
            (C_tup * B ^ eta2 * (((b0.V : ℝ) * (b0.M : ℝ)) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) *
            (B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))) *
              ((S.A0 : ℝ) * (S.Mbad : ℝ)) ^ (1 / 48 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hrankin
      _ = (C_mf * C_omega * C_tup * C_geom * C_log *
            (B ^ eta2 * B ^ 4 * B ^ eta2 * B ^ eta2 *
              B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))))) *
          ((21 : ℝ) ^ S.primes.card *
            ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) /
              ((S.A0 : ℝ) *
                ∏ p ∈ S.primes,
                  (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))) *
              ((S.A0 : ℝ) * (S.Mbad : ℝ)) ^ (1 / 48 : ℝ))) := by
            dsimp only [cS]; field_simp [hVM_ne, hMb_ne, hA0_ne, hP2_pos.ne']
      _ = _ := by rw [hBexp, spec_s2_factor_eq S]
  calc (∑ S ∈ (admSpecs X E).filter (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ)),
          ∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊,
            ∑ q ∈ S_four, term2D C_mf C_omega C_geom B b0 S g0 q)
      ≤ (C_mf * C_omega * C_tup * C_geom * C_log *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2)) *
        (∑ S ∈ (admSpecs X E).filter (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ)),
          (21 : ℝ) ^ S.primes.card *
            ∏ p ∈ S.primes,
              (p : ℝ) ^ (-s2Star p (S.tau p) + (((S.tau p).e : ℝ) + ((S.tau p).a : ℝ)) / 48)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep1
    _ ≤ (C_mf * C_omega * C_tup * C_geom * C_log *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2)) *
        (∑ S ∈ admSpecs X E,
          (21 : ℝ) ^ S.primes.card *
            ∏ p ∈ S.primes,
              (p : ℝ) ^ (-s2Star p (S.tau p) + (((S.tau p).e : ℝ) + ((S.tau p).a : ℝ)) / 48)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun S _ _ => mul_nonneg (by positivity)
            (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)) (by positivity)
    _ ≤ (C_mf * C_omega * C_tup * C_geom * C_log *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2)) * C_eul :=
        mul_le_mul_of_nonneg_left (sum_admSpecs_sStar_le s2Star heul2) (by positivity)
    _ = (C_mf * C_omega * C_tup * C_geom * C_log * C_eul) *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2) := by ring
    _ ≤ (C_mf * C_omega * C_tup * C_geom * C_log * C_eul) *
          B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num [eta2])) (by positivity)

private lemma sum3D_step2_bound
    {C_geom C_mf C_omega C_tup C_eul B X : ℝ} {E : ℕ}
    (hC_geom : 0 < C_geom) (hC_mf : 0 < C_mf) (hC_omega : 0 < C_omega)
    (hC_tup : 0 < C_tup) (hC_eul : 0 < C_eul) (hB : 2 ≤ B)
    (b0 : BoxR1) (S_four : Finset (ℤ × ℤ × ℤ × ℤ))
    (hS_four_filt : ∀ (A0 Mbad : ℕ), 1 ≤ A0 → 1 ≤ Mbad →
      ((S_four.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
          (A0 : ℤ) ∣ t.1 ∧ (Mbad : ℤ) ∣ M1of t)).card : ℝ) ≤
        C_tup * B ^ eta2 * (((b0.V : ℝ) * (b0.M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))))
    (heul3 : ∏ p ∈ primesUpTo X,
      (1 + 21 *
        (∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E},
          (p : ℝ) ^ (-s3Star p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48))) ≤ C_eul) :
    (∑ S ∈ (admSpecs X E).filter (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ)),
      ∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊,
        ∑ q ∈ S_four, term3D C_mf C_omega C_geom B b0 S g0 q) ≤
      (C_mf * C_omega * C_tup * C_geom *
        (1 + (2 : ℝ) ^ (eta2 / 2) / (eta2 / 2)) * C_eul) *
        B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hη2 : 0 < eta2 := by norm_num [eta2]
  set C_log : ℝ := 1 + (2 : ℝ) ^ (eta2 / 2) / (eta2 / 2)
  have hC_log : 0 < C_log := by positivity
  have hharm := harmonic_g0_bound hB
  have hbV : (0 : ℝ) < (b0.V : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
  have hbM : (0 : ℝ) < (b0.M : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
  have hBexp : B ^ eta2 * B ^ 4 * B ^ eta2 * B ^ eta2 * B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))) =
      B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2) := by
    calc B ^ eta2 * B ^ 4 * B ^ eta2 * B ^ eta2 * B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ)))
        = B ^ eta2 * B ^ (4 : ℝ) * B ^ eta2 * B ^ eta2 *
            B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))) := by norm_cast
      _ = B ^ (eta2 + 4 + eta2 + eta2 + -((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))) := by
          rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos, ← Real.rpow_add hBpos,
            ← Real.rpow_add hBpos]
      _ = _ := by ring_nf
  have hstep1 : ∀ S ∈ (admSpecs X E).filter
      (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ)),
      (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊,
        ∑ q ∈ S_four, term3D C_mf C_omega C_geom B b0 S g0 q) ≤
        (C_mf * C_omega * C_tup * C_geom * C_log *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2)) *
        ((21 : ℝ) ^ S.primes.card *
          ∏ p ∈ S.primes,
            (p : ℝ) ^ (-s3Star p (S.tau p) + (((S.tau p).e : ℝ) + ((S.tau p).a : ℝ)) / 48)) := by
    intro S hS
    have hlarge : B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ) :=
      (Finset.mem_filter.mp hS).2
    have hVM_ne : (b0.V : ℝ) * (b0.M : ℝ) ≠ 0 := by positivity
    have hMb_ne : (S.Mbad : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.Mbad_ne_zero
    have hA0_ne : (S.A0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr S.A0_pos.ne'
    have hP3_pos : 0 < ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)) :=
      Finset.prod_pos fun p hp => zpow_pos (Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos) _
    set cS : ℝ := C_mf * (C_omega * B ^ eta2) * (21 : ℝ) ^ S.primes.card *
      (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
      (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) *
      ((S.Mbad : ℝ) /
        ∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))
    have hcS_nn : 0 ≤ cS := by
      have : 0 ≤ (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    have hrew : (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊,
        ∑ q ∈ S_four, term3D C_mf C_omega C_geom B b0 S g0 q) =
        cS * (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊, (1 : ℝ) / (g0 : ℝ)) *
          ((S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q)).card : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g0 _ => ?_
      have hinner : (∑ q ∈ S_four, term3D C_mf C_omega C_geom B b0 S g0 q) =
          ((S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q)).card : ℝ) *
            (cS * ((1 : ℝ) / (g0 : ℝ))) := by
        unfold term3D
        rw [← Finset.sum_filter]
        calc (∑ _q ∈ S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q),
                C_mf * (C_omega * B ^ eta2) * (21 : ℝ) ^ S.primes.card *
                  (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
                  (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) *
                  ((S.Mbad : ℝ) / ((g0 : ℝ) *
                    ∏ p ∈ S.primes,
                      (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))))
            = ∑ _q ∈ S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q),
                (cS * ((1 : ℝ) / (g0 : ℝ))) := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              dsimp only [cS]; ring
          _ = _ := by simp [nsmul_eq_mul]
      rw [hinner]; ring
    rw [hrew]
    have hfilt := hS_four_filt S.A0 S.Mbad S.A0_pos S.Mbad_pos
    have hrankin := rankin_factor_ge_one hBpos (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 48) hlarge
    calc cS * (∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊, (1 : ℝ) / (g0 : ℝ)) *
          ((S_four.filter (fun q => (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q)).card : ℝ)
        ≤ cS * (C_log * B ^ eta2) *
            (C_tup * B ^ eta2 * (((b0.V : ℝ) * (b0.M : ℝ)) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hharm hcS_nn) hfilt (Nat.cast_nonneg _) (by positivity)
      _ ≤ cS * (C_log * B ^ eta2) *
            (C_tup * B ^ eta2 * (((b0.V : ℝ) * (b0.M : ℝ)) / ((S.A0 : ℝ) * (S.Mbad : ℝ)))) *
            (B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))) *
              ((S.A0 : ℝ) * (S.Mbad : ℝ)) ^ (1 / 48 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hrankin
      _ = (C_mf * C_omega * C_tup * C_geom * C_log *
            (B ^ eta2 * B ^ 4 * B ^ eta2 * B ^ eta2 *
              B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 48 : ℝ))))) *
          ((21 : ℝ) ^ S.primes.card *
            ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) /
              ((S.A0 : ℝ) *
                ∏ p ∈ S.primes,
                  (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))) *
              ((S.A0 : ℝ) * (S.Mbad : ℝ)) ^ (1 / 48 : ℝ))) := by
            dsimp only [cS]; field_simp [hVM_ne, hMb_ne, hA0_ne, hP3_pos.ne']
      _ = _ := by rw [hBexp, spec_s3_factor_eq S]
  calc (∑ S ∈ (admSpecs X E).filter (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ)),
          ∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊,
            ∑ q ∈ S_four, term3D C_mf C_omega C_geom B b0 S g0 q)
      ≤ (C_mf * C_omega * C_tup * C_geom * C_log *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2)) *
        (∑ S ∈ (admSpecs X E).filter (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ)),
          (21 : ℝ) ^ S.primes.card *
            ∏ p ∈ S.primes,
              (p : ℝ) ^ (-s3Star p (S.tau p) + (((S.tau p).e : ℝ) + ((S.tau p).a : ℝ)) / 48)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hstep1
    _ ≤ (C_mf * C_omega * C_tup * C_geom * C_log *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2)) *
        (∑ S ∈ admSpecs X E,
          (21 : ℝ) ^ S.primes.card *
            ∏ p ∈ S.primes,
              (p : ℝ) ^ (-s3Star p (S.tau p) + (((S.tau p).e : ℝ) + ((S.tau p).a : ℝ)) / 48)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun S _ _ => mul_nonneg (by positivity)
            (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _)) (by positivity)
    _ ≤ (C_mf * C_omega * C_tup * C_geom * C_log *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2)) * C_eul :=
        mul_le_mul_of_nonneg_left (sum_admSpecs_sStar_le s3Star heul3) (by positivity)
    _ = (C_mf * C_omega * C_tup * C_geom * C_log * C_eul) *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 48 + 3 * eta2) := by ring
    _ ≤ (C_mf * C_omega * C_tup * C_geom * C_log * C_eul) *
          B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num [eta2])) (by positivity)

private lemma sum_active_le_mult
    {C_mult B : ℝ} (b0 : BoxR1)
    (hV_lt : (b0.V : ℝ) < 2 * B) (hQ2_lt : (b0.Q2' : ℝ) < 2 * B)
    (hQ3_lt : (b0.Q3' : ℝ) < 2 * B) (hQ4_lt : (b0.Q4' : ℝ) < 2 * B)
    (hM_lt : (b0.M : ℝ) < 16 * B ^ 3)
    (q : ℤ × ℤ × ℤ × ℤ)
    (hqn : (b0.V : ℤ) ≤ q.1 ∧ q.1 < 2 * (b0.V : ℤ) ∧
      b0.Q2' ≤ q.2.1.natAbs ∧ q.2.1.natAbs < 2 * b0.Q2' ∧
      b0.Q3' ≤ q.2.2.1.natAbs ∧ q.2.2.1.natAbs < 2 * b0.Q3' ∧
      b0.Q4' ≤ q.2.2.2.natAbs ∧ q.2.2.2.natAbs < 2 * b0.Q4' ∧
      b0.M ≤ (M1of q).natAbs ∧ (M1of q).natAbs < 2 * b0.M)
    (hmult : ∀ (v1 q2 q3 q4 : ℤ),
      1 ≤ v1 → q2 * q3 * q4 ≠ 0 → q2 * q3 * q4 - v1 ^ 3 ≠ 0 →
      ((v1.natAbs * (q2 * q3 * q4).natAbs : ℕ) : ℝ) < 256 * B ^ 4 →
      ((q2 * q3 * q4 - v1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 →
      (Set.ncard
        {x : ℕ × BadPrimeSpec |
          ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
            d.Realizes x.1 x.2 v1 q2 q3 q4} : ℝ) ≤ C_mult * B ^ eta2)
    (Sx : Finset BadPrimeSpec) (G0_fin : Finset ℕ)
    (Active : BadPrimeSpec → ℕ → ℤ × ℤ × ℤ × ℤ → Prop) [∀ S g0 q, Decidable (Active S g0 q)]
    (hact : ∀ {S g0}, Active S g0 q →
      ∃ (p : Rank2Pair) (d : Rank2Datum p), d.Realizes g0 S q.1 q.2.1 q.2.2.1 q.2.2.2) :
    (∑ y ∈ Sx ×ˢ G0_fin, if Active y.1 y.2 q then (1 : ℝ) else 0) ≤ C_mult * B ^ eta2 := by
  have hv1_pos : 1 ≤ b0.V := Nat.one_le_two_pow
  have hq2_pos : 1 ≤ b0.Q2' := Nat.one_le_two_pow
  have hq3_pos : 1 ≤ b0.Q3' := Nat.one_le_two_pow
  have hq4_pos : 1 ≤ b0.Q4' := Nat.one_le_two_pow
  have hM_pos : 1 ≤ b0.M := Nat.one_le_two_pow
  have hv1_ge : 1 ≤ q.1 := by omega
  have hqprod_ne : q.2.1 * q.2.2.1 * q.2.2.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  have hM1_nz : (M1of q).natAbs ≠ 0 := by omega
  have hM1_ne : q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3 ≠ 0 :=
    Int.natAbs_ne_zero.mp hM1_nz
  have hprod_lt : ((q.1.natAbs * (q.2.1 * q.2.2.1 * q.2.2.2).natAbs : ℕ) : ℝ) <
      256 * B ^ 4 := by
    have hv1_lt : (q.1.natAbs : ℝ) < 4 * B := by
      have h1 : (q.1.natAbs : ℤ) < 2 * (b0.V : ℤ) := by
        rw [Int.natAbs_of_nonneg (by omega)]; exact hqn.2.1
      have h1r : (q.1.natAbs : ℝ) < 2 * (b0.V : ℝ) := by exact_mod_cast h1
      linarith
    have hq2_lt' : (q.2.1.natAbs : ℝ) < 4 * B := by
      have : (q.2.1.natAbs : ℝ) < 2 * (b0.Q2' : ℝ) := by exact_mod_cast hqn.2.2.2.1
      linarith
    have hq3_lt' : (q.2.2.1.natAbs : ℝ) < 4 * B := by
      have : (q.2.2.1.natAbs : ℝ) < 2 * (b0.Q3' : ℝ) := by exact_mod_cast hqn.2.2.2.2.2.1
      linarith
    have hq4_lt' : (q.2.2.2.natAbs : ℝ) < 4 * B := by
      have : (q.2.2.2.natAbs : ℝ) < 2 * (b0.Q4' : ℝ) := by exact_mod_cast hqn.2.2.2.2.2.2.2.1
      linarith
    simp only [Int.natAbs_mul, Nat.cast_mul]
    have h12 : (q.1.natAbs : ℝ) * (q.2.1.natAbs : ℝ) < (4 * B) * (4 * B) :=
      mul_lt_mul'' hv1_lt hq2_lt' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h34 : (q.2.2.1.natAbs : ℝ) * (q.2.2.2.natAbs : ℝ) < (4 * B) * (4 * B) :=
      mul_lt_mul'' hq3_lt' hq4_lt' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1234 := mul_lt_mul'' h12 h34
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    linarith
  have hM1_lt : ((q.2.1 * q.2.2.1 * q.2.2.2 - q.1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 := by
    have : ((M1of q).natAbs : ℝ) < 2 * (b0.M : ℝ) := by exact_mod_cast hqn.2.2.2.2.2.2.2.2.2
    linarith
  have hUfin := (datum_divisibilities_and_mult.2.1 q.1 q.2.1 q.2.2.1 q.2.2.2
    hv1_ge hqprod_ne hM1_ne).1
  have hUcard := hmult q.1 q.2.1 q.2.2.1 q.2.2.2 hv1_ge hqprod_ne hM1_ne hprod_lt hM1_lt
  exact (card_filter_le_ncard_of_inj (Sx ×ˢ G0_fin)
    (fun y => Active y.1 y.2 q)
    (fun y => (y.2, y.1))
    (fun a b hab => by cases a; cases b; simp at hab; exact Prod.ext hab.2 hab.1)
    _ hUfin (fun _ _ hy => hact hy)).trans hUcard

set_option maxHeartbeats 400000 in
private lemma sum0D_step2_bound
    {C_mf C_omega C_tup C_mult C_eul B X : ℝ} {E : ℕ}
    (hC_mf : 0 < C_mf) (hC_omega : 0 < C_omega)
    (hC_tup : 0 < C_tup) (hC_mult : 0 < C_mult) (hC_eul : 0 < C_eul) (hB : 2 ≤ B)
    (b0 : BoxR1)
    (hV_lt : (b0.V : ℝ) < 2 * B) (hQ2_lt : (b0.Q2' : ℝ) < 2 * B)
    (hQ3_lt : (b0.Q3' : ℝ) < 2 * B) (hQ4_lt : (b0.Q4' : ℝ) < 2 * B)
    (hM_lt : (b0.M : ℝ) < 16 * B ^ 3)
    (S_four : Finset (ℤ × ℤ × ℤ × ℤ))
    (hS_four_nat : ∀ q ∈ S_four,
      (b0.V : ℤ) ≤ q.1 ∧ q.1 < 2 * (b0.V : ℤ) ∧
      b0.Q2' ≤ q.2.1.natAbs ∧ q.2.1.natAbs < 2 * b0.Q2' ∧
      b0.Q3' ≤ q.2.2.1.natAbs ∧ q.2.2.1.natAbs < 2 * b0.Q3' ∧
      b0.Q4' ≤ q.2.2.2.natAbs ∧ q.2.2.2.natAbs < 2 * b0.Q4' ∧
      b0.M ≤ (M1of q).natAbs ∧ (M1of q).natAbs < 2 * b0.M)
    (hS_four_filt : ∀ (A0 Mbad : ℕ), 1 ≤ A0 → 1 ≤ Mbad →
      ((S_four.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
          (A0 : ℤ) ∣ t.1 ∧ (Mbad : ℤ) ∣ M1of t)).card : ℝ) ≤
        C_tup * B ^ eta2 * (((b0.V : ℝ) * (b0.M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))))
    (hmult : ∀ (v1 q2 q3 q4 : ℤ),
      1 ≤ v1 → q2 * q3 * q4 ≠ 0 → q2 * q3 * q4 - v1 ^ 3 ≠ 0 →
      ((v1.natAbs * (q2 * q3 * q4).natAbs : ℕ) : ℝ) < 256 * B ^ 4 →
      ((q2 * q3 * q4 - v1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 →
      (Set.ncard
        {x : ℕ × BadPrimeSpec |
          ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
            d.Realizes x.1 x.2 v1 q2 q3 q4} : ℝ) ≤ C_mult * B ^ eta2)
    (heul0 : ∏ p ∈ primesUpTo X,
      (1 + (∑' τ0 : {t : ℕ × ℕ × ℕ × ℕ × ℕ // isRedTuple E p t},
        (p : ℝ) ^ (2 * (if redQ3Cond p τ0.1 then (1 : ℝ) else 0) -
          (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ))))) ≤ C_eul)
    (Active : BadPrimeSpec → ℕ → ℤ × ℤ × ℤ × ℤ → Prop) [∀ S g0 q, Decidable (Active S g0 q)]
    (hact_dvd : ∀ {S g0 q}, Active S g0 q →
      (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q ∧
      (∃ (p : Rank2Pair) (d : Rank2Datum p), d.Realizes g0 S q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    (∑ S ∈ (admSpecs X E).filter (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ)),
      ∑ g0 ∈ Finset.Icc 1 ⌊2 * B ^ 2⌋₊,
        ∑ q ∈ S_four,
          if Active S g0 q then
            C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2) * (S.Q3Star : ℝ) ^ 2
          else 0) ≤
      (C_mf * C_omega ^ 2 * C_mult * (32 * C_tup) * C_eul) *
        B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  set LargeSpecs : Finset BadPrimeSpec :=
    (admSpecs X E).filter (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ))
  set G0_fin : Finset ℕ := Finset.Icc 1 ⌊2 * B ^ 2⌋₊
  set LargeRed : Finset RedSigma :=
    (redSpecs X E).filter (fun x => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (redA0 x : ℝ) * (redMbad x : ℝ))
  have hmap : ∀ S ∈ LargeSpecs, specToRed S ∈ LargeRed := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨specToRed_mem hS.1, ?_⟩
    rw [redA0_specToRed, redMbad_specToRed]
    exact hS.2
  have hpref_fact : (∑ S ∈ LargeSpecs, ∑ g0 ∈ G0_fin, ∑ q ∈ S_four,
      if Active S g0 q then
        C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2) * (S.Q3Star : ℝ) ^ 2
      else 0) =
      (C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2)) *
        ∑ S ∈ LargeSpecs, ∑ g0 ∈ G0_fin, ∑ q ∈ S_four,
          if Active S g0 q then (S.Q3Star : ℝ) ^ 2 else 0 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun g0 _ =>
      Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [hpref_fact, ← Finset.sum_fiberwise_of_maps_to hmap]
  have hper_red : ∀ x ∈ LargeRed,
      (∑ S ∈ LargeSpecs.filter (fun S => specToRed S = x),
        ∑ g0 ∈ G0_fin, ∑ q ∈ S_four,
          if Active S g0 q then (S.Q3Star : ℝ) ^ 2 else 0) ≤
      (C_mult * (32 * C_tup) * B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 8 + 2 * eta2)) *
        ((redQ3Max x) ^ 2 / ((redA0 x : ℝ) * (redMbad x : ℝ)) *
          ((redA0 x : ℝ) * (redMbad x : ℝ)) ^ (1 / 8 : ℝ)) := by
    intro x hx
    have hx_mem : x ∈ redSpecs X E := (Finset.mem_filter.mp hx).1
    have hlarge : B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (redA0 x : ℝ) * (redMbad x : ℝ) :=
      (Finset.mem_filter.mp hx).2
    let Sx : Finset BadPrimeSpec := LargeSpecs.filter (fun S => specToRed S = x)
    let Qx : Finset (ℤ × ℤ × ℤ × ℤ) :=
      S_four.filter (fun q => (redA0 x : ℤ) ∣ q.1 ∧ (redMbad x : ℤ) ∣ M1of q)
    have h1 : (∑ S ∈ Sx, ∑ g0 ∈ G0_fin, ∑ q ∈ S_four,
        if Active S g0 q then (S.Q3Star : ℝ) ^ 2 else 0) ≤
        (redQ3Max x) ^ 2 *
          (∑ q ∈ Qx, ∑ y ∈ Sx ×ˢ G0_fin, if Active y.1 y.2 q then (1 : ℝ) else 0) := by
      calc (∑ S ∈ Sx, ∑ g0 ∈ G0_fin, ∑ q ∈ S_four,
            if Active S g0 q then (S.Q3Star : ℝ) ^ 2 else 0)
          ≤ ∑ S ∈ Sx, ∑ g0 ∈ G0_fin, ∑ q ∈ Qx,
              (redQ3Max x) ^ 2 * (if Active S g0 q then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun g0 _ => ?_
            have hSeq : specToRed S = x := (Finset.mem_filter.mp hS).2
            have hQle : (S.Q3Star : ℝ) ^ 2 ≤ (redQ3Max x) ^ 2 := by
              rw [← hSeq]
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Q3Star_le_redQ3Max S) 2
            dsimp only [Qx]
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun q _ => ?_
            by_cases hact : Active S g0 q
            · have hd := hact_dvd hact
              have hqd : (redA0 x : ℤ) ∣ q.1 ∧ (redMbad x : ℤ) ∣ M1of q := by
                rw [← hSeq, redA0_specToRed, redMbad_specToRed]
                exact ⟨hd.1, hd.2.1⟩
              rw [if_pos hact, if_pos hqd, if_pos hact, mul_one]
              exact hQle
            · rw [if_neg hact]
              split_ifs <;> simp
        _ = (redQ3Max x) ^ 2 *
              (∑ S ∈ Sx, ∑ g0 ∈ G0_fin, ∑ q ∈ Qx,
                if Active S g0 q then (1 : ℝ) else 0) := by
            simp only [Finset.mul_sum]
        _ = (redQ3Max x) ^ 2 *
              (∑ y ∈ Sx ×ˢ G0_fin, ∑ q ∈ Qx,
                if Active y.1 y.2 q then (1 : ℝ) else 0) := by
            congr 1
            exact (Finset.sum_product Sx G0_fin
              (fun y => ∑ q ∈ Qx, if Active y.1 y.2 q then (1 : ℝ) else 0)).symm
        _ = (redQ3Max x) ^ 2 *
              (∑ q ∈ Qx, ∑ y ∈ Sx ×ˢ G0_fin,
                if Active y.1 y.2 q then (1 : ℝ) else 0) := by
            congr 1
            exact Finset.sum_comm
    have hmult_q : ∀ q ∈ Qx,
        (∑ y ∈ Sx ×ˢ G0_fin, if Active y.1 y.2 q then (1 : ℝ) else 0) ≤
          C_mult * B ^ eta2 :=
      fun q hq => sum_active_le_mult b0 hV_lt hQ2_lt hQ3_lt hQ4_lt hM_lt q
        (hS_four_nat q (Finset.mem_filter.mp hq).1) hmult Sx G0_fin Active
        (fun hy => (hact_dvd hy).2.2)
    have hQx_card : (Qx.card : ℝ) ≤
        32 * C_tup * B ^ (4 + eta2) / ((redA0 x : ℝ) * (redMbad x : ℝ)) := by
      have hf := hS_four_filt (redA0 x) (redMbad x) (redA0_pos hx_mem) (redMbad_pos hx_mem)
      have hVM_lt : (b0.V : ℝ) * (b0.M : ℝ) < 32 * B ^ 4 := by
        have := mul_lt_mul'' hV_lt hM_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      have hB4 : B ^ eta2 * B ^ 4 = B ^ (4 + eta2) := by
        calc B ^ eta2 * B ^ 4 = B ^ eta2 * B ^ (4 : ℝ) := by norm_cast
          _ = B ^ (eta2 + 4) := (Real.rpow_add hBpos _ _).symm
          _ = B ^ (4 + eta2) := by ring_nf
      refine hf.trans ?_
      calc C_tup * B ^ eta2 * (((b0.V : ℝ) * (b0.M : ℝ)) / ((redA0 x : ℝ) * (redMbad x : ℝ)))
          ≤ C_tup * B ^ eta2 * ((32 * B ^ 4) / ((redA0 x : ℝ) * (redMbad x : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hVM_lt.le (by positivity))
              (by positivity)
        _ = 32 * C_tup * (B ^ eta2 * B ^ 4) / ((redA0 x : ℝ) * (redMbad x : ℝ)) := by ring
        _ = _ := by rw [hB4]
    have hrankin := rankin_factor_ge_one hBpos (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 8) hlarge
    have hBexp : B ^ eta2 * B ^ (4 + eta2) * B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 8 : ℝ))) =
        B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 8 + 2 * eta2) := by
      rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
      congr 1; ring
    have hinner_le :
        (∑ q ∈ Qx, ∑ y ∈ Sx ×ˢ G0_fin, if Active y.1 y.2 q then (1 : ℝ) else 0) ≤
          (Qx.card : ℝ) * (C_mult * B ^ eta2) := by
      calc (∑ q ∈ Qx, ∑ y ∈ Sx ×ˢ G0_fin, if Active y.1 y.2 q then (1 : ℝ) else 0)
          ≤ ∑ _q ∈ Qx, (C_mult * B ^ eta2) := Finset.sum_le_sum hmult_q
        _ = (Qx.card : ℝ) * (C_mult * B ^ eta2) := by simp [nsmul_eq_mul]
    refine h1.trans ?_
    calc (redQ3Max x) ^ 2 *
          (∑ q ∈ Qx, ∑ y ∈ Sx ×ˢ G0_fin, if Active y.1 y.2 q then (1 : ℝ) else 0)
        ≤ (redQ3Max x) ^ 2 * ((Qx.card : ℝ) * (C_mult * B ^ eta2)) :=
          mul_le_mul_of_nonneg_left hinner_le (sq_nonneg _)
      _ ≤ (redQ3Max x) ^ 2 *
            ((32 * C_tup * B ^ (4 + eta2) / ((redA0 x : ℝ) * (redMbad x : ℝ))) *
              (C_mult * B ^ eta2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hQx_card (by positivity)) (sq_nonneg _)
      _ ≤ (redQ3Max x) ^ 2 *
            ((32 * C_tup * B ^ (4 + eta2) / ((redA0 x : ℝ) * (redMbad x : ℝ))) *
              (C_mult * B ^ eta2)) *
            (B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 8 : ℝ))) *
              ((redA0 x : ℝ) * (redMbad x : ℝ)) ^ (1 / 8 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hrankin
      _ = (C_mult * (32 * C_tup) *
            (B ^ eta2 * B ^ (4 + eta2) * B ^ (-((10 : ℝ) ^ (-6 : ℤ) * (1 / 8 : ℝ))))) *
          ((redQ3Max x) ^ 2 / ((redA0 x : ℝ) * (redMbad x : ℝ)) *
            ((redA0 x : ℝ) * (redMbad x : ℝ)) ^ (1 / 8 : ℝ)) := by ring
      _ = _ := by rw [hBexp]
  have hBexp0 : B ^ eta2 * B ^ eta2 * B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 8 + 2 * eta2) =
      B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 8 + 4 * eta2) := by
    rw [← Real.rpow_add hBpos, ← Real.rpow_add hBpos]
    congr 1; ring
  calc (C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2)) *
        (∑ x ∈ LargeRed, ∑ S ∈ LargeSpecs.filter (fun S => specToRed S = x),
          ∑ g0 ∈ G0_fin, ∑ q ∈ S_four,
            if Active S g0 q then (S.Q3Star : ℝ) ^ 2 else 0)
      ≤ (C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2)) *
        ((C_mult * (32 * C_tup) * B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 8 + 2 * eta2)) *
          (∑ x ∈ LargeRed,
            (redQ3Max x) ^ 2 / ((redA0 x : ℝ) * (redMbad x : ℝ)) *
              ((redA0 x : ℝ) * (redMbad x : ℝ)) ^ (1 / 8 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hper_red
    _ ≤ (C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2)) *
        ((C_mult * (32 * C_tup) * B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 8 + 2 * eta2)) *
          (∑ x ∈ redSpecs X E,
            (redQ3Max x) ^ 2 / ((redA0 x : ℝ) * (redMbad x : ℝ)) *
              ((redA0 x : ℝ) * (redMbad x : ℝ)) ^ (1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ => mul_nonneg (div_nonneg (sq_nonneg _) (by positivity))
              (Real.rpow_nonneg (by positivity) _)) (by positivity)) (by positivity)
    _ ≤ (C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2)) *
        ((C_mult * (32 * C_tup) * B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 8 + 2 * eta2)) * C_eul) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_redSpecs_0D_le heul0) (by positivity)) (by positivity)
    _ = (C_mf * C_omega ^ 2 * C_mult * (32 * C_tup) * C_eul) *
          (B ^ eta2 * B ^ eta2 * B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 8 + 2 * eta2)) := by ring
    _ = (C_mf * C_omega ^ 2 * C_mult * (32 * C_tup) * C_eul) *
          B ^ (4 - (10 : ℝ) ^ (-6 : ℤ) / 8 + 4 * eta2) := by rw [hBexp0]
    _ ≤ (C_mf * C_omega ^ 2 * C_mult * (32 * C_tup) * C_eul) *
          B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num [eta2])) (by positivity)

set_option maxHeartbeats 400000 in
private lemma pointwise_fiber_split
    {C_geom C_mf C_omega B A2D A3D : ℝ}
    (hC_geom : 0 < C_geom) (hC_mf : 0 < C_mf) (hC_omega : 0 < C_omega)
    (hB : 2 ≤ B) (b0 : BoxR1) (S : BadPrimeSpec) (g0 : ℕ) (q : ℤ × ℤ × ℤ × ℤ)
    (hg0 : 1 ≤ g0) (hA2D : A2D ≤ C_geom * B ^ 4) (hA3D : A3D ≤ C_geom * B ^ 4)
    (hM1_pos : 1 ≤ (M1of q).natAbs) (hM1_lt : ((M1of q).natAbs : ℝ) < 32 * B ^ 3)
    (hdvdA : (S.A0 : ℤ) ∣ q.1) (hdvdM : (S.Mbad : ℤ) ∣ M1of q)
    (homega : ∀ m : ℕ, 1 ≤ m → (m : ℝ) < 32 * B ^ 3 → (3 : ℝ) ^ smallOmega m ≤ C_omega * B ^ eta2) :
    C_mf * (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) *
      (3 : ℝ) ^ smallOmega S.Mbad *
      ((S.Q3Star : ℝ) ^ 2 +
        (7 : ℝ) ^ smallOmega S.Q3Star * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
          (A2D / ((b0.V : ℝ) * (b0.M : ℝ))) *
          ((S.Mbad : ℝ) / ((g0 : ℝ) *
            ∏ p ∈ S.primes,
              (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) +
        (7 : ℝ) ^ smallOmega S.Q3Star * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
          (A3D / ((b0.V : ℝ) * (b0.M : ℝ))) *
          ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 *
            ∏ p ∈ S.primes,
              (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))))) ≤
      C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2) * (S.Q3Star : ℝ) ^ 2 +
      term2D C_mf C_omega C_geom B b0 S g0 q +
      term3D C_mf C_omega C_geom B b0 S g0 q := by
  have hBpos : 0 < B := by linarith
  have hbV : (0 : ℝ) < (b0.V : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
  have hbM : (0 : ℝ) < (b0.M : ℝ) := Nat.cast_pos.mpr Nat.one_le_two_pow
  have hMb_dvd : S.Mbad ∣ (M1of q).natAbs := by
    rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hdvdM
  have hMg_pos : 1 ≤ S.Mgood (M1of q) := by
    unfold BadPrimeSpec.Mgood
    exact Nat.div_pos (Nat.le_of_dvd hM1_pos hMb_dvd) S.Mbad_pos
  have hMg_lt : (S.Mgood (M1of q) : ℝ) < 32 * B ^ 3 :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans_lt hM1_lt
  have hMb_lt : (S.Mbad : ℝ) < 32 * B ^ 3 :=
    (Nat.cast_le.mpr (Nat.le_of_dvd hM1_pos hMb_dvd)).trans_lt hM1_lt
  have hrho1 : (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) ≤
      (3 : ℝ) ^ smallOmega (S.Mgood (M1of q)) := by
    have h := Nat.cast_le (α := ℝ).mpr
      (rho3Count_le_three_pow_omega (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hrho : (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) ≤
      C_omega * B ^ eta2 :=
    hrho1.trans (homega _ hMg_pos hMg_lt)
  have h3Mb : (3 : ℝ) ^ smallOmega S.Mbad ≤ C_omega * B ^ eta2 :=
    homega _ S.Mbad_pos hMb_lt
  have hom := badPrimeSpec_smallOmega_bounds S
  have h21 : (3 : ℝ) ^ smallOmega S.Mbad * (7 : ℝ) ^ smallOmega S.Q3Star ≤
      (21 : ℝ) ^ S.primes.card := by
    rw [hom.1, show (21 : ℝ) = 3 * 7 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hom.2) (by positivity)
  have hpref : C_mf * (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) *
      ((3 : ℝ) ^ smallOmega S.Mbad * (7 : ℝ) ^ smallOmega S.Q3Star) ≤
      C_mf * (C_omega * B ^ eta2) * (21 : ℝ) ^ S.primes.card := by
    have h1 := mul_le_mul hrho h21 (by positivity) (by positivity)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hC_mf.le
  have hVM_pos : 0 < (b0.V : ℝ) * (b0.M : ℝ) := by positivity
  rw [mul_add, mul_add]
  unfold term2D term3D
  rw [if_pos ⟨hdvdA, hdvdM⟩, if_pos ⟨hdvdA, hdvdM⟩]
  apply add_le_add
  · apply add_le_add
    · have h0a : C_mf * (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) *
          (3 : ℝ) ^ smallOmega S.Mbad ≤ C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2) := by
        have h1 := mul_le_mul hrho h3Mb (by positivity) (by positivity)
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 hC_mf.le
      exact mul_le_mul_of_nonneg_right h0a (by positivity)
    · have hP2_pos : 0 < ∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)) :=
        Finset.prod_pos fun p hp => pow_pos (Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos) _
      have hA : A2D / ((b0.V : ℝ) * (b0.M : ℝ)) ≤
          C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ)) :=
        div_le_div_of_nonneg_right hA2D hVM_pos.le
      have htail_nn : 0 ≤ (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((S.Mbad : ℝ) / ((g0 : ℝ) *
            ∏ p ∈ S.primes,
              (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)))) :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      calc _ = (C_mf * (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) *
              ((3 : ℝ) ^ smallOmega S.Mbad * (7 : ℝ) ^ smallOmega S.Q3Star)) *
            ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
              ((S.Mbad : ℝ) / ((g0 : ℝ) *
                ∏ p ∈ S.primes,
                  (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))))) *
            (A2D / ((b0.V : ℝ) * (b0.M : ℝ))) := by ring
        _ ≤ (C_mf * (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) *
              ((3 : ℝ) ^ smallOmega S.Mbad * (7 : ℝ) ^ smallOmega S.Q3Star)) *
            ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
              ((S.Mbad : ℝ) / ((g0 : ℝ) *
                ∏ p ∈ S.primes,
                  (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))))) *
            (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) :=
              mul_le_mul_of_nonneg_left hA (mul_nonneg (by positivity) htail_nn)
        _ ≤ (C_mf * (C_omega * B ^ eta2) * (21 : ℝ) ^ S.primes.card) *
            ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
              ((S.Mbad : ℝ) / ((g0 : ℝ) *
                ∏ p ∈ S.primes,
                  (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0))))) *
            (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref htail_nn) (by positivity)
        _ = _ := by ring
  · have hP3_pos : 0 < ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)) :=
      Finset.prod_pos fun p hp => zpow_pos (Nat.cast_pos.mpr (S.prime_of_mem_primes hp).pos) _
    have hA : A3D / ((b0.V : ℝ) * (b0.M : ℝ)) ≤
        C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ)) :=
      div_le_div_of_nonneg_right hA3D hVM_pos.le
    have hg0_le : (g0 : ℝ) ≤ (g0 : ℝ) ^ 3 := by
      have h := Nat.cast_le (α := ℝ).mpr (Nat.le_self_pow (by norm_num : 3 ≠ 0) g0)
      simpa only [Nat.cast_pow] using h
    have hdiv_g0 : (S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 *
        ∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))) ≤
        (S.Mbad : ℝ) / ((g0 : ℝ) *
        ∏ p ∈ S.primes,
          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_right hg0_le hP3_pos.le)
    have htail3_nn : 0 ≤ (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 *
          ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    have htail1_nn : 0 ≤ (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
        ((S.Mbad : ℝ) / ((g0 : ℝ) *
          ∏ p ∈ S.primes,
            (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)))) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    calc _ = (C_mf * (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) *
            ((3 : ℝ) ^ smallOmega S.Mbad * (7 : ℝ) ^ smallOmega S.Q3Star)) *
          ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 *
              ∏ p ∈ S.primes,
                (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))))) *
          (A3D / ((b0.V : ℝ) * (b0.M : ℝ))) := by ring
      _ ≤ (C_mf * (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) *
            ((3 : ℝ) ^ smallOmega S.Mbad * (7 : ℝ) ^ smallOmega S.Q3Star)) *
          ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / ((g0 : ℝ) ^ 3 *
              ∏ p ∈ S.primes,
                (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))))) *
          (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) :=
            mul_le_mul_of_nonneg_left hA (mul_nonneg (by positivity) htail3_nn)
      _ ≤ (C_mf * (rho3Count (S.Mgood (M1of q)) (q.2.2.1 * q.2.1 ^ 2) : ℝ) *
            ((3 : ℝ) ^ smallOmega S.Mbad * (7 : ℝ) ^ smallOmega S.Q3Star)) *
          ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / ((g0 : ℝ) *
              ∏ p ∈ S.primes,
                (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))))) *
          (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdiv_g0 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
                (by positivity))
              (by positivity)
      _ ≤ (C_mf * (C_omega * B ^ eta2) * (21 : ℝ) ^ S.primes.card) *
          ((S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
            ((S.Mbad : ℝ) / ((g0 : ℝ) *
              ∏ p ∈ S.primes,
                (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0))))) *
          (C_geom * B ^ 4 / ((b0.V : ℝ) * (b0.M : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref htail1_nn) (by positivity)
      _ = _ := by ring

private lemma term2D_nonneg {C_mf C_omega C_geom B : ℝ}
    (h1 : 0 < C_mf) (h2 : 0 < C_omega) (h3 : 0 < C_geom) (hB : 0 < B)
    (b0 : BoxR1) (S : BadPrimeSpec) (g0 : ℕ) (q : ℤ × ℤ × ℤ × ℤ) :
    0 ≤ term2D C_mf C_omega C_geom B b0 S g0 q := by
  unfold term2D
  split_ifs
  · have hP : 0 ≤ ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a + (if p ∣ S.Plin then (1 : ℕ) else 0)) :=
      Finset.prod_nonneg fun p _ => pow_nonneg (Nat.cast_nonneg p) _
    have hQ : 0 ≤ (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  · rfl

private lemma term3D_nonneg {C_mf C_omega C_geom B : ℝ}
    (h1 : 0 < C_mf) (h2 : 0 < C_omega) (h3 : 0 < C_geom) (hB : 0 < B)
    (b0 : BoxR1) (S : BadPrimeSpec) (g0 : ℕ) (q : ℤ × ℤ × ℤ × ℤ) :
    0 ≤ term3D C_mf C_omega C_geom B b0 S g0 q := by
  unfold term3D
  split_ifs
  · have hP : 0 ≤ ∏ p ∈ S.primes,
        (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) + (if p ∣ S.Plin then (1 : ℤ) else 0)) :=
      Finset.prod_nonneg fun p _ => zpow_nonneg (Nat.cast_nonneg p) _
    have hQ : 0 ≤ (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  · rfl

private lemma per_box_step2_bound
    (C_geom C_mf C_omega C_tup C_mult C_eul : ℝ)
    (hC_geom : 0 < C_geom) (hC_mf : 0 < C_mf) (hC_omega : 0 < C_omega)
    (hC_tup : 0 < C_tup) (hC_mult : 0 < C_mult) (hC_eul : 0 < C_eul) :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ (B : ℝ), 2 ≤ B →
      ∀ (b0 : BoxR1) (A2D A3D : ℝ) (RealizesBox : ∀ {p : Rank2Pair}, Rank2Datum p → Prop),
        (∃ (p : Rank2Pair) (d : Rank2Datum p), RealizesBox d) →
        (∀ {p : Rank2Pair} (d : Rank2Datum p), RealizesBox d →
          B ^ 4 ≤ (p.D : ℝ) ∧ (p.D : ℝ) < 2 * B ^ 4 ∧ d.IsNondeg ∧ d.toBoxR1 = b0) →
        A2D ≤ C_geom * B ^ 4 →
        A3D ≤ C_geom * B ^ 4 →
        (∀ (v1 q2 q3 q4 : ℤ),
          (b0.V : ℤ) ≤ v1 → v1 < 2 * (b0.V : ℤ) →
          b0.Q2' ≤ q2.natAbs → q2.natAbs < 2 * b0.Q2' →
          b0.Q3' ≤ q3.natAbs → q3.natAbs < 2 * b0.Q3' →
          b0.Q4' ≤ q4.natAbs → q4.natAbs < 2 * b0.Q4' →
          b0.M ≤ (q2 * q3 * q4 - v1 ^ 3).natAbs →
          (q2 * q3 * q4 - v1 ^ 3).natAbs < 2 * b0.M →
          ∀ (g0 : ℕ), 1 ≤ g0 → ∀ (S : BadPrimeSpec),
            Set.Finite
              {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
                RealizesBox d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} ∧
            (Set.ncard
              {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
                RealizesBox d ∧ d.Realizes g0 S v1 q2 q3 q4 ∧ d.nVec = n} : ℝ) ≤
              C_mf * (rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) : ℝ) *
                (3 : ℝ) ^ (smallOmega S.Mbad) *
                ((S.Q3Star : ℝ) ^ 2 +
                  (7 : ℝ) ^ (smallOmega S.Q3Star) * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
                    (A2D / ((b0.V : ℝ) * (b0.M : ℝ))) *
                    ((S.Mbad : ℝ) /
                      ((g0 : ℝ) *
                        (∏ p ∈ S.primes,
                          (p : ℝ) ^ ((S.tau p).s2 - (S.tau p).a +
                            (if p ∣ S.Plin then (1 : ℕ) else 0))))) +
                  (7 : ℝ) ^ (smallOmega S.Q3Star) * (S.Q3Star : ℝ) ^ (-(1 / 4 : ℝ)) *
                    (A3D / ((b0.V : ℝ) * (b0.M : ℝ))) *
                    ((S.Mbad : ℝ) /
                      ((g0 : ℝ) ^ 3 *
                        (∏ p ∈ S.primes,
                          (p : ℝ) ^ ((S.tau p).s3 - ((S.tau p).a : ℤ) +
                            (if p ∣ S.Plin then (1 : ℤ) else 0))))))) →
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) < 32 * B ^ 3 →
          (3 : ℝ) ^ smallOmega m ≤ C_omega * B ^ eta2) →
        (∀ (V Q2' Q3' Q4' M : ℕ),
          1 ≤ V → 1 ≤ Q2' → 1 ≤ Q3' → 1 ≤ Q4' → 1 ≤ M →
          (V : ℝ) < 2 * B → (Q2' : ℝ) < 2 * B → (Q3' : ℝ) < 2 * B →
          (Q4' : ℝ) < 2 * B → (M : ℝ) < 16 * B ^ 3 →
          ∃ S : Finset (ℤ × ℤ × ℤ × ℤ),
            (∀ v1 q2 q3 q4 : ℤ,
              (v1, q2, q3, q4) ∈ S ↔
                (V : ℤ) ≤ v1 ∧ v1 < 2 * (V : ℤ) ∧
                (Q2' : ℤ) ≤ |q2| ∧ |q2| < 2 * (Q2' : ℤ) ∧
                (Q3' : ℤ) ≤ |q3| ∧ |q3| < 2 * (Q3' : ℤ) ∧
                (Q4' : ℤ) ≤ |q4| ∧ |q4| < 2 * (Q4' : ℤ) ∧
                (M : ℤ) ≤ |q2 * q3 * q4 - v1 ^ 3| ∧
                |q2 * q3 * q4 - v1 ^ 3| < 2 * (M : ℤ)) ∧
            ∀ (A0 Mbad : ℕ), 1 ≤ A0 → 1 ≤ Mbad →
              ((S.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
                  (A0 : ℤ) ∣ t.1 ∧
                  (Mbad : ℤ) ∣ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))).card : ℝ) ≤
                C_tup * B ^ eta2 *
                  (((V : ℝ) * (M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ)))) →
        (∀ (v1 q2 q3 q4 : ℤ),
          1 ≤ v1 → q2 * q3 * q4 ≠ 0 → q2 * q3 * q4 - v1 ^ 3 ≠ 0 →
          ((v1.natAbs * (q2 * q3 * q4).natAbs : ℕ) : ℝ) < 256 * B ^ 4 →
          ((q2 * q3 * q4 - v1 ^ 3).natAbs : ℝ) < 32 * B ^ 3 →
          (Set.ncard
            {x : ℕ × BadPrimeSpec |
              ∃ (pair : Rank2Pair) (d : Rank2Datum pair),
                d.Realizes x.1 x.2 v1 q2 q3 q4} : ℝ) ≤
            C_mult * B ^ eta2) →
        (∀ (X : ℝ), 2 ≤ X → ∀ (E : ℕ), 1 ≤ E →
          (∀ sStar : ℕ → LocalType → ℝ, (sStar = s2Star ∨ sStar = s3Star) →
            ∏ p ∈ primesUpTo X,
              (1 + 21 *
                (∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E},
                  (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48))) ≤ C_eul) ∧
          ∏ p ∈ primesUpTo X,
            (1 + (∑' τ0 : {t : ℕ × ℕ × ℕ × ℕ × ℕ // isRedTuple E p t},
              (p : ℝ) ^ (2 * (if redQ3Cond p τ0.1 then (1 : ℝ) else 0) -
                (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ))))) ≤ C_eul) →
        Set.Finite
          {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
            ∃ (p : Rank2Pair) (d : Rank2Datum p),
              RealizesBox d ∧
              B ^ ((10 : ℝ) ^ (-6 : ℤ)) <
                (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ∧
              d.sevenTuple = t} ∧
        (Set.ncard
          {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
            ∃ (p : Rank2Pair) (d : Rank2Datum p),
              RealizesBox d ∧
              B ^ ((10 : ℝ) ^ (-6 : ℤ)) <
                (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ∧
              d.sevenTuple = t} : ℝ) ≤
          C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) := by
  classical
  have hη2 : 0 < eta2 := by norm_num [eta2]
  set C_log : ℝ := 1 + (2 : ℝ) ^ (eta2 / 2) / (eta2 / 2)
  have hC_log : 0 < C_log := by positivity
  set C_0D : ℝ := C_mf * C_omega ^ 2 * C_mult * (32 * C_tup) * C_eul
  set C_23 : ℝ := C_mf * C_omega * C_tup * C_geom * C_log * C_eul
  refine ⟨C_0D + C_23 + C_23, by positivity, ?_⟩
  intro B hB b0 A2D A3D RealizesBox hne hreal hA2D hA3D hmf homega htup hmult heul
  have hBpos : 0 < B := by linarith
  set T_box : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
      ∃ (p : Rank2Pair) (d : Rank2Datum p),
        RealizesBox d ∧
        B ^ ((10 : ℝ) ^ (-6 : ℤ)) <
          (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ∧
        d.sevenTuple = t}
  obtain ⟨pw, dw, hdw⟩ := hne
  obtain ⟨hwD1, hwD2, hwnd, hwbox⟩ := hreal dw hdw
  have hwdiv := datum_divisibilities_and_mult.1 B hB dw hwD1 hwD2 hwnd
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, q2w, q3w, q4w, _, hq2w, hq3w, hq4w, _, hq2wnz, hq3wnz, hq4wnz, _⟩⟩ := hwdiv
  have hwcoords := datum_coord_bounds hBpos dw hwD2
  have hb0_pos : 1 ≤ b0.V ∧ 1 ≤ b0.Q2' ∧ 1 ≤ b0.Q3' ∧ 1 ≤ b0.Q4' ∧ 1 ≤ b0.M :=
    ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow⟩
  have hw_toBox := (dw.toBoxR1_eq_iff b0).mp hwbox
  have hw_v1nz : dw.v1.natAbs ≠ 0 := by have := hwnd.1; omega
  have hw_q2nz : dw.q2.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by rw [hq2w]; exact mul_ne_zero (by exact_mod_cast dw.badPrimeSpec.B2_pos.ne') hq2wnz)
  have hw_q3nz : dw.q3.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by rw [hq3w]; exact mul_ne_zero (by exact_mod_cast dw.badPrimeSpec.B3_pos.ne') hq3wnz)
  have hw_q4nz : dw.q4.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by rw [hq4w]; exact mul_ne_zero (by exact_mod_cast dw.badPrimeSpec.B4_pos.ne') hq4wnz)
  have hw_M1nz : dw.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hwnd.2.1
  have hV_lt : (b0.V : ℝ) < 2 * B :=
    (Nat.cast_le.mpr (dyadic_interval_of_dyadExp hw_v1nz hw_toBox.2.2.2.2.1).1).trans_lt hwcoords.1
  have hQ2_lt : (b0.Q2' : ℝ) < 2 * B :=
    (Nat.cast_le.mpr (dyadic_interval_of_dyadExp hw_q2nz hw_toBox.2.2.2.2.2.1).1).trans_lt hwcoords.2.1
  have hQ3_lt : (b0.Q3' : ℝ) < 2 * B :=
    (Nat.cast_le.mpr (dyadic_interval_of_dyadExp hw_q3nz hw_toBox.2.2.2.2.2.2.1).1).trans_lt hwcoords.2.2.1
  have hQ4_lt : (b0.Q4' : ℝ) < 2 * B :=
    (Nat.cast_le.mpr (dyadic_interval_of_dyadExp hw_q4nz hw_toBox.2.2.2.2.2.2.2.1).1).trans_lt hwcoords.2.2.2.1
  have hM_lt : (b0.M : ℝ) < 16 * B ^ 3 :=
    (Nat.cast_le.mpr (dyadic_interval_of_dyadExp hw_M1nz hw_toBox.2.2.2.2.2.2.2.2.1).1).trans_lt hwcoords.2.2.2.2
  obtain ⟨S_four, hS_four_mem, hS_four_filt⟩ :=
    htup b0.V b0.Q2' b0.Q3' b0.Q4' b0.M
      hb0_pos.1 hb0_pos.2.1 hb0_pos.2.2.1 hb0_pos.2.2.2.1 hb0_pos.2.2.2.2
      hV_lt hQ2_lt hQ3_lt hQ4_lt hM_lt
  set X : ℝ := 16 * B ^ 3
  set E : ℕ := ⌈16 * B ^ 3⌉₊
  have hX2 : 2 ≤ X := by dsimp [X]; nlinarith
  have hE1 : 1 ≤ E := Nat.ceil_pos.mpr (by positivity)
  set G0_fin : Finset ℕ := Finset.Icc 1 ⌊2 * B ^ 2⌋₊
  set LargeSpecs : Finset BadPrimeSpec :=
    (admSpecs X E).filter (fun S => B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (S.A0 : ℝ) * (S.Mbad : ℝ))
  let Fiber : BadPrimeSpec → ℕ → ℤ × ℤ × ℤ × ℤ → Set (ℤ × ℤ × ℤ) := fun S g0 q =>
    {n : ℤ × ℤ × ℤ | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBox d ∧ d.Realizes g0 S q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ d.nVec = n}
  let liftTuple : (ℤ × ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
    fun q n => (q.1, q.2.1, q.2.2.1, q.2.2.2, n.1, n.2.1, n.2.2)
  set Idx : Finset (BadPrimeSpec × ℕ × (ℤ × ℤ × ℤ × ℤ)) :=
    LargeSpecs ×ˢ (G0_fin ×ˢ S_four)
  have hS_four_nat : ∀ q ∈ S_four,
      (b0.V : ℤ) ≤ q.1 ∧ q.1 < 2 * (b0.V : ℤ) ∧
      b0.Q2' ≤ q.2.1.natAbs ∧ q.2.1.natAbs < 2 * b0.Q2' ∧
      b0.Q3' ≤ q.2.2.1.natAbs ∧ q.2.2.1.natAbs < 2 * b0.Q3' ∧
      b0.Q4' ≤ q.2.2.2.natAbs ∧ q.2.2.2.natAbs < 2 * b0.Q4' ∧
      b0.M ≤ (M1of q).natAbs ∧ (M1of q).natAbs < 2 * b0.M := by
    rintro ⟨v1, q2, q3, q4⟩ hq
    have hm := (hS_four_mem v1 q2 q3 q4).mp hq
    simp only [Int.abs_eq_natAbs] at hm
    dsimp only [M1of]
    refine ⟨hm.1, hm.2.1, Int.ofNat_le.mp hm.2.2.1, ?_,
      Int.ofNat_le.mp hm.2.2.2.2.1, ?_,
      Int.ofNat_le.mp hm.2.2.2.2.2.2.1, ?_,
      Int.ofNat_le.mp hm.2.2.2.2.2.2.2.2.1, ?_⟩
    · exact Int.ofNat_lt.mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm.2.2.2.1)
    · exact Int.ofNat_lt.mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm.2.2.2.2.2.1)
    · exact Int.ofNat_lt.mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm.2.2.2.2.2.2.2.1)
    · exact Int.ofNat_lt.mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hm.2.2.2.2.2.2.2.2.2)
  have hsub : T_box ⊆ ⋃ idx ∈ Idx, liftTuple idx.2.2 '' Fiber idx.1 idx.2.1 idx.2.2 := by
    rintro t ⟨p, d, hd, hlarge, rfl⟩
    obtain ⟨hD1, hD2, hnd, hbox⟩ := hreal d hd
    have hmemSG := datum_badPrimeSpec_mem_admSpecs hB d hD1 hD2 hnd
    have hdiv := datum_divisibilities_and_mult.1 B hB d hD1 hD2 hnd
    obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, q2', q3', q4', _, hq2, hq3, hq4, _, hq2nz, hq3nz, hq4nz, _⟩⟩ := hdiv
    have htb := (d.toBoxR1_eq_iff b0).mp hbox
    have hv1i := dyadic_interval_of_dyadExp (by have := hnd.1; omega) htb.2.2.2.2.1
    have hq2i := dyadic_interval_of_dyadExp (Int.natAbs_ne_zero.mpr (by rw [hq2]; exact mul_ne_zero (by exact_mod_cast d.badPrimeSpec.B2_pos.ne') hq2nz)) htb.2.2.2.2.2.1
    have hq3i := dyadic_interval_of_dyadExp (Int.natAbs_ne_zero.mpr (by rw [hq3]; exact mul_ne_zero (by exact_mod_cast d.badPrimeSpec.B3_pos.ne') hq3nz)) htb.2.2.2.2.2.2.1
    have hq4i := dyadic_interval_of_dyadExp (Int.natAbs_ne_zero.mpr (by rw [hq4]; exact mul_ne_zero (by exact_mod_cast d.badPrimeSpec.B4_pos.ne') hq4nz)) htb.2.2.2.2.2.2.2.1
    have hM1i := dyadic_interval_of_dyadExp (Int.natAbs_ne_zero.mpr hnd.2.1) htb.2.2.2.2.2.2.2.2.1
    have hqmem : (d.v1, d.q2, d.q3, d.q4) ∈ S_four := by
      rw [hS_four_mem]
      have hv1eq : (d.v1.natAbs : ℤ) = d.v1 := Int.natAbs_of_nonneg (by linarith [hnd.1])
      simp only [Int.abs_eq_natAbs]
      change (b0.V : ℤ) ≤ d.v1 ∧ d.v1 < 2 * (b0.V : ℤ) ∧
        (b0.Q2' : ℤ) ≤ (d.q2.natAbs : ℤ) ∧ (d.q2.natAbs : ℤ) < 2 * (b0.Q2' : ℤ) ∧
        (b0.Q3' : ℤ) ≤ (d.q3.natAbs : ℤ) ∧ (d.q3.natAbs : ℤ) < 2 * (b0.Q3' : ℤ) ∧
        (b0.Q4' : ℤ) ≤ (d.q4.natAbs : ℤ) ∧ (d.q4.natAbs : ℤ) < 2 * (b0.Q4' : ℤ) ∧
        (b0.M : ℤ) ≤ (d.M1.natAbs : ℤ) ∧ (d.M1.natAbs : ℤ) < 2 * (b0.M : ℤ)
      rw [← hv1eq]
      refine ⟨by exact_mod_cast hv1i.1, by exact_mod_cast hv1i.2,
        by exact_mod_cast hq2i.1, by exact_mod_cast hq2i.2,
        by exact_mod_cast hq3i.1, by exact_mod_cast hq3i.2,
        by exact_mod_cast hq4i.1, by exact_mod_cast hq4i.2,
        by exact_mod_cast hM1i.1, by exact_mod_cast hM1i.2⟩
    have hidx : (d.badPrimeSpec, d.g0, (d.v1, d.q2, d.q3, d.q4)) ∈ Idx :=
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hmemSG.1, hlarge⟩,
        Finset.mem_product.mpr ⟨hmemSG.2, hqmem⟩⟩
    exact Set.mem_biUnion hidx ⟨d.nVec, ⟨p, d, hd, d.realizes_self hnd, rfl⟩, rfl⟩
  have hfib_fin : ∀ idx ∈ Idx, (Fiber idx.1 idx.2.1 idx.2.2).Finite := by
    rintro ⟨S, g0, q⟩ hidx
    have hg0 : 1 ≤ g0 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).1).1
    have hq := hS_four_nat q (Finset.mem_product.mp (Finset.mem_product.mp hidx).2).2
    exact (hmf q.1 q.2.1 q.2.2.1 q.2.2.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1
      hq.2.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.1
      hq.2.2.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.2.2 g0 hg0 S).1
  have hunion := set_finite_and_ncard_biUnion_le hsub (fun idx hidx => (hfib_fin idx hidx).image _)
  refine ⟨hunion.1, ?_⟩
  have hact_dvd : ∀ {S g0 q}, (Fiber S g0 q).Nonempty →
      (S.A0 : ℤ) ∣ q.1 ∧ (S.Mbad : ℤ) ∣ M1of q ∧
      (∃ (p : Rank2Pair) (d : Rank2Datum p), d.Realizes g0 S q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    rintro S g0 ⟨v1, q2, q3, q4⟩ ⟨n, p, d, hd, hr, _⟩
    obtain ⟨hD1, hD2, hnd, _⟩ := hreal d hd
    have hdiv := datum_divisibilities_and_mult.1 B hB d hD1 hD2 hnd
    obtain ⟨_, _, _, _, _, _, _, _, _, ⟨v1', _, _, _, hv1', _⟩⟩ := hdiv
    have hMb := datum_Mbad_dvd_M1 d hnd.2.1
    rcases hr with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨v1', hv1'⟩, hMb, ⟨p, d, d.realizes_self hnd⟩⟩
  have hsplit : (T_box.ncard : ℝ) ≤
      (∑ S ∈ LargeSpecs, ∑ g0 ∈ G0_fin, ∑ q ∈ S_four,
        if (Fiber S g0 q).Nonempty then
          C_mf * (C_omega * B ^ eta2) * (C_omega * B ^ eta2) * (S.Q3Star : ℝ) ^ 2
        else 0) +
      (∑ S ∈ LargeSpecs, ∑ g0 ∈ G0_fin, ∑ q ∈ S_four, term2D C_mf C_omega C_geom B b0 S g0 q) +
      (∑ S ∈ LargeSpecs, ∑ g0 ∈ G0_fin, ∑ q ∈ S_four, term3D C_mf C_omega C_geom B b0 S g0 q) := by
    have h1 : (T_box.ncard : ℝ) ≤
        ∑ idx ∈ Idx, ((liftTuple idx.2.2 '' Fiber idx.1 idx.2.1 idx.2.2).ncard : ℝ) := by
      exact_mod_cast hunion.2
    refine h1.trans ?_
    simp only [← Finset.sum_add_distrib]
    rw [show Idx = LargeSpecs ×ˢ (G0_fin ×ˢ S_four) from rfl, Finset.sum_product]
    refine Finset.sum_le_sum fun S hS => ?_
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun g0 hg0 => Finset.sum_le_sum fun q hq => ?_
    by_cases hact : (Fiber S g0 q).Nonempty
    · rw [if_pos hact]
      have hidx : (S, g0, q) ∈ Idx := Finset.mem_product.mpr ⟨hS, Finset.mem_product.mpr ⟨hg0, hq⟩⟩
      have him : ((liftTuple q '' Fiber S g0 q).ncard : ℝ) ≤ ((Fiber S g0 q).ncard : ℝ) := by
        exact_mod_cast Set.ncard_image_le (hfib_fin _ hidx)
      have hg0_pos : 1 ≤ g0 := (Finset.mem_Icc.mp hg0).1
      have hqn := hS_four_nat q hq
      have hmb := (hmf q.1 q.2.1 q.2.2.1 q.2.2.2 hqn.1 hqn.2.1 hqn.2.2.1 hqn.2.2.2.1
        hqn.2.2.2.2.1 hqn.2.2.2.2.2.1 hqn.2.2.2.2.2.2.1 hqn.2.2.2.2.2.2.2.1
        hqn.2.2.2.2.2.2.2.2.1 hqn.2.2.2.2.2.2.2.2.2 g0 hg0_pos S).2
      have hM1_pos : 1 ≤ (M1of q).natAbs := hb0_pos.2.2.2.2.trans hqn.2.2.2.2.2.2.2.2.1
      have hM1_lt : ((M1of q).natAbs : ℝ) < 32 * B ^ 3 := by
        have : ((M1of q).natAbs : ℝ) < 2 * (b0.M : ℝ) := by exact_mod_cast hqn.2.2.2.2.2.2.2.2.2
        linarith
      have hdvd := hact_dvd hact
      exact (him.trans hmb).trans
        (pointwise_fiber_split hC_geom hC_mf hC_omega hB b0 S g0 q hg0_pos hA2D hA3D
          hM1_pos hM1_lt hdvd.1 hdvd.2.1 homega)
    · rw [if_neg hact]
      have hemp : Fiber S g0 q = ∅ := Set.not_nonempty_iff_eq_empty.mp hact
      simp only [hemp, Set.image_empty, Set.ncard_empty, Nat.cast_zero, zero_add]
      exact add_nonneg
        (term2D_nonneg hC_mf hC_omega hC_geom hBpos b0 S g0 q)
        (term3D_nonneg hC_mf hC_omega hC_geom hBpos b0 S g0 q)
  have hS0 := sum0D_step2_bound hC_mf hC_omega hC_tup hC_mult hC_eul hB b0
    hV_lt hQ2_lt hQ3_lt hQ4_lt hM_lt S_four hS_four_nat hS_four_filt hmult
    (heul X hX2 E hE1).2 (fun S g0 q => (Fiber S g0 q).Nonempty) hact_dvd
  have hS2 := sum2D_step2_bound hC_geom hC_mf hC_omega hC_tup hC_eul hB b0
    S_four hS_four_filt ((heul X hX2 E hE1).1 s2Star (Or.inl rfl))
  have hS3 := sum3D_step2_bound hC_geom hC_mf hC_omega hC_tup hC_eul hB b0
    S_four hS_four_filt ((heul X hX2 E hE1).1 s3Star (Or.inr rfl))
  calc (T_box.ncard : ℝ)
      ≤ _ := hsplit
    _ ≤ C_0D * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) +
        C_23 * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) +
        C_23 * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) := add_le_add (add_le_add hS0 hS2) hS3
    _ = (C_0D + C_23 + C_23) * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) := by ring

theorem nondeg_step2_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, thresholdB1 ≤ B →
        Set.Finite
          {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
            ∃ (p : Rank2Pair) (d : Rank2Datum p),
              ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d) ∨
                (∃ b2 : BoxR2, RealizesBoxR2 B b2 d)) ∧
              B ^ ((10 : ℝ) ^ (-6 : ℤ)) <
                (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ∧
              d.sevenTuple = t} ∧
        (Set.ncard
          {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
            ∃ (p : Rank2Pair) (d : Rank2Datum p),
              ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d) ∨
                (∃ b2 : BoxR2, RealizesBoxR2 B b2 d)) ∧
              B ^ ((10 : ℝ) ^ (-6 : ℤ)) <
                (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ∧
              d.sevenTuple = t} : ℝ) ≤ C * B ^ 4 := by
  have hη2 : 0 < eta2 := by norm_num [eta2]
  obtain ⟨Cg1, hCg1_pos, hCg1⟩ := geometric_decay_regime1
  obtain ⟨Cg2, hCg2_pos, hCg2⟩ := geometric_decay_regime2
  let C_geom : ℝ := max Cg1 Cg2
  have hC_geom_pos : 0 < C_geom := lt_max_of_lt_left hCg1_pos
  obtain ⟨C_mf, hC_mf_pos, hmf1, hmf2⟩ := master_fiber_bound
  obtain ⟨C_omega, hC_omega_pos, homega⟩ := three_pow_omega_bound eta2 hη2
  obtain ⟨C_tup, hC_tup_pos, htup⟩ := box_four_tuple_counts eta2 hη2
  obtain ⟨C_mult, hC_mult_pos, hmult⟩ := datum_divisibilities_and_mult.2.2 eta2 hη2
  obtain ⟨C_eul, hC_eul_pos, heul⟩ := step2_euler_products_bounded
  obtain ⟨C_bc, hC_bc_pos, hbc⟩ := dyadic_box_count_and_geom_sum
  obtain ⟨C_box, hC_box_pos, hbox⟩ :=
    per_box_step2_bound C_geom C_mf C_omega C_tup C_mult C_eul
      hC_geom_pos hC_mf_pos hC_omega_pos hC_tup_pos hC_mult_pos hC_eul_pos
  let c_log : ℝ := (10 : ℝ) ^ (-8 : ℤ) / 12
  have hc_log : 0 < c_log := by norm_num [c_log]
  let C_tot : ℝ := C_bc * (1 / c_log) ^ 12 * C_box
  refine ⟨C_tot, by positivity, fun B hB => ?_⟩
  set T_all : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
    {t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ |
      ∃ (p : Rank2Pair) (d : Rank2Datum p),
        ((∃ b1 : BoxR1, RealizesBoxR1 B b1 d) ∨
          (∃ b2 : BoxR2, RealizesBoxR2 B b2 d)) ∧
        B ^ ((10 : ℝ) ^ (-6 : ℤ)) <
          (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ∧
        d.sevenTuple = t}
  have hB2 : 2 ≤ B := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 1 ≤ thresholdB1 := by
      unfold thresholdB1
      apply Real.exp_le_exp.mpr
      norm_num
    linarith
  have hBpos : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  obtain ⟨S1, S2, hS1, hS2, hS_card, _, _⟩ := hbc B hB2
  have hDelta_pow : ∀ (b : BoxR1) (e : ℝ), e ≤ 0 → (b.Delta B) ^ e ≤ 1 := fun b e he =>
    Real.rpow_le_one_of_one_le_of_nonpos (le_max_left 1 _) he
  have htup' : ∀ (V Q2' Q3' Q4' M : ℕ),
      1 ≤ V → 1 ≤ Q2' → 1 ≤ Q3' → 1 ≤ Q4' → 1 ≤ M →
      (V : ℝ) < 2 * B → (Q2' : ℝ) < 2 * B → (Q3' : ℝ) < 2 * B →
      (Q4' : ℝ) < 2 * B → (M : ℝ) < 16 * B ^ 3 →
      ∃ S : Finset (ℤ × ℤ × ℤ × ℤ),
        (∀ v1 q2 q3 q4 : ℤ,
          (v1, q2, q3, q4) ∈ S ↔
            (V : ℤ) ≤ v1 ∧ v1 < 2 * (V : ℤ) ∧
            (Q2' : ℤ) ≤ |q2| ∧ |q2| < 2 * (Q2' : ℤ) ∧
            (Q3' : ℤ) ≤ |q3| ∧ |q3| < 2 * (Q3' : ℤ) ∧
            (Q4' : ℤ) ≤ |q4| ∧ |q4| < 2 * (Q4' : ℤ) ∧
            (M : ℤ) ≤ |q2 * q3 * q4 - v1 ^ 3| ∧
            |q2 * q3 * q4 - v1 ^ 3| < 2 * (M : ℤ)) ∧
        ∀ (A0 Mbad : ℕ), 1 ≤ A0 → 1 ≤ Mbad →
          ((S.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
              (A0 : ℤ) ∣ t.1 ∧
              (Mbad : ℤ) ∣ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))).card : ℝ) ≤
            C_tup * B ^ eta2 * (((V : ℝ) * (M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))) := by
    intro V Q2' Q3' Q4' M h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    obtain ⟨S, hm, _, _, hf⟩ := htup B hB2 V Q2' Q3' Q4' M h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨S, hm, hf⟩
  have heul' : ∀ (X : ℝ), 2 ≤ X → ∀ (E : ℕ), 1 ≤ E →
      (∀ sStar : ℕ → LocalType → ℝ, (sStar = s2Star ∨ sStar = s3Star) →
        ∏ p ∈ primesUpTo X,
          (1 + 21 *
            (∑' τ : {τ : LocalType // IsAdmissibleLocalType p τ ∧ τ.e ≤ E ∧ τ.extra ≤ E},
              (p : ℝ) ^ (-sStar p τ.1 + ((τ.1.e : ℝ) + (τ.1.a : ℝ)) / 48))) ≤ C_eul) ∧
      ∏ p ∈ primesUpTo X,
        (1 + (∑' τ0 : {t : ℕ × ℕ × ℕ × ℕ × ℕ // isRedTuple E p t},
          (p : ℝ) ^ (2 * (if redQ3Cond p τ0.1 then (1 : ℝ) else 0) -
            (7 / 8 : ℝ) * ((τ0.1.1 : ℝ) + (τ0.1.2.1 : ℝ))))) ≤ C_eul := by
    intro X hX E hE
    exact ⟨fun sStar hs => ((heul X hX E hE).1 sStar hs).2.1, (heul X hX E hE).2⟩
  let G1 : BoxR1 → Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun b1 =>
    {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBoxR1 B b1 d ∧
      B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ∧
      d.sevenTuple = t}
  let G2 : BoxR2 → Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := fun b2 =>
    {t | ∃ (p : Rank2Pair) (d : Rank2Datum p),
      RealizesBoxR2 B b2 d ∧
      B ^ ((10 : ℝ) ^ (-6 : ℤ)) < (d.badPrimeSpec.A0 : ℝ) * (d.badPrimeSpec.Mbad : ℝ) ∧
      d.sevenTuple = t}
  have hG1 : ∀ b1 ∈ S1, (G1 b1).Finite ∧ ((G1 b1).ncard : ℝ) ≤ C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) := by
    intro b1 hb1
    have hne1 : NonemptyR1 B b1 := (hS1 b1).mp hb1
    have hg := hCg1 B hB2 b1 hne1
    have hA2 : b1.A1_2D ≤ C_geom * B ^ 4 := by
      calc b1.A1_2D ≤ Cg1 * B ^ 4 * (b1.Delta B) ^ (-(1 / 2) : ℝ) := hg.1
        _ ≤ Cg1 * B ^ 4 * 1 := mul_le_mul_of_nonneg_left (hDelta_pow b1 _ (by norm_num)) (by positivity)
        _ ≤ C_geom * B ^ 4 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hA3 : b1.A1_3D ≤ C_geom * B ^ 4 := by
      calc b1.A1_3D ≤ Cg1 * B ^ 4 * (b1.Delta B) ^ (-(1 / 14) : ℝ) := hg.2.1
        _ ≤ Cg1 * B ^ 4 * 1 := mul_le_mul_of_nonneg_left (hDelta_pow b1 _ (by norm_num)) (by positivity)
        _ ≤ C_geom * B ^ 4 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact hbox B hB2 b1 b1.A1_2D b1.A1_3D (fun d => RealizesBoxR1 B b1 d)
      hne1 (fun d hd => ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1⟩)
      hA2 hA3
      (fun v1 q2 q3 q4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g0 hg0 S =>
        hmf1 B hB2 b1 hne1 v1 q2 q3 q4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g0 hg0 S S.Q3Star (Or.inr rfl))
      (homega B hB2) htup' (hmult B hB2) heul'
  have hG2 : ∀ b2 ∈ S2, (G2 b2).Finite ∧ ((G2 b2).ncard : ℝ) ≤ C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) := by
    intro b2 hb2
    have hne2 : NonemptyR2 B b2 := (hS2 b2).mp hb2
    have hg := hCg2 B hB2 b2 hne2
    have hA2 : b2.A2_2D ≤ C_geom * B ^ 4 := by
      calc b2.A2_2D ≤ Cg2 * B ^ 4 * (b2.Delta B) ^ (-(1 / 2 : ℝ)) := hg.1
        _ ≤ Cg2 * B ^ 4 * 1 := mul_le_mul_of_nonneg_left (hDelta_pow b2.toBoxR1 _ (by norm_num)) (by positivity)
        _ ≤ C_geom * B ^ 4 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hA3 : b2.A2_3D ≤ C_geom * B ^ 4 := by
      calc b2.A2_3D ≤ Cg2 * B ^ 4 * (b2.Delta B) ^ (-(1 / 14 : ℝ)) := hg.2.1
        _ ≤ Cg2 * B ^ 4 * 1 := mul_le_mul_of_nonneg_left (hDelta_pow b2.toBoxR1 _ (by norm_num)) (by positivity)
        _ ≤ C_geom * B ^ 4 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact hbox B hB2 b2.toBoxR1 b2.A2_2D b2.A2_3D (fun d => RealizesBoxR2 B b2 d)
      hne2 (fun d hd => ⟨hd.1, hd.2.1, hd.2.2.1, by rw [← hd.2.2.2.1]; rfl⟩)
      hA2 hA3
      (fun v1 q2 q3 q4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g0 hg0 S =>
        hmf2 B hB2 b2 hne2 v1 q2 q3 q4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 g0 hg0 S S.Q3Star (Or.inr rfl))
      (homega B hB2) htup' (hmult B hB2) heul'
  have hsub : T_all ⊆ (⋃ b1 ∈ S1, G1 b1) ∪ (⋃ b2 ∈ S2, G2 b2) := by
    rintro t ⟨p, d, ⟨b1, hb1⟩ | ⟨b2, hb2⟩, hlarge, rfl⟩
    · exact Or.inl (Set.mem_biUnion ((hS1 b1).mpr ⟨p, d, hb1⟩) ⟨p, d, hb1, hlarge, rfl⟩)
    · exact Or.inr (Set.mem_biUnion ((hS2 b2).mpr ⟨p, d, hb2⟩) ⟨p, d, hb2, hlarge, rfl⟩)
  have hU1 := biUnion_finite_and_ncard_le S1 G1 (fun b1 hb1 => (hG1 b1 hb1).1)
  have hU2 := biUnion_finite_and_ncard_le S2 G2 (fun b2 hb2 => (hG2 b2 hb2).1)
  have hUfin : ((⋃ b1 ∈ S1, G1 b1) ∪ (⋃ b2 ∈ S2, G2 b2)).Finite := hU1.1.union hU2.1
  refine ⟨hUfin.subset hsub, ?_⟩
  have hnc_nat : T_all.ncard ≤ (∑ b1 ∈ S1, (G1 b1).ncard) + (∑ b2 ∈ S2, (G2 b2).ncard) :=
    (Set.ncard_le_ncard hsub hUfin).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add hU1.2 hU2.2))
  have hnc_real : (T_all.ncard : ℝ) ≤
      ((S1.card : ℝ) + (S2.card : ℝ)) * (C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ))) := by
    have hr : (T_all.ncard : ℝ) ≤
        (∑ b1 ∈ S1, ((G1 b1).ncard : ℝ)) + (∑ b2 ∈ S2, ((G2 b2).ncard : ℝ)) := by
      exact_mod_cast hnc_nat
    have hs1 : (∑ b1 ∈ S1, ((G1 b1).ncard : ℝ)) ≤
        (S1.card : ℝ) * (C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ))) := by
      calc (∑ b1 ∈ S1, ((G1 b1).ncard : ℝ))
          ≤ ∑ _b1 ∈ S1, (C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ))) :=
            Finset.sum_le_sum fun b1 hb1 => (hG1 b1 hb1).2
        _ = _ := by simp [nsmul_eq_mul]
    have hs2 : (∑ b2 ∈ S2, ((G2 b2).ncard : ℝ)) ≤
        (S2.card : ℝ) * (C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ))) := by
      calc (∑ b2 ∈ S2, ((G2 b2).ncard : ℝ))
          ≤ ∑ _b2 ∈ S2, (C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ))) :=
            Finset.sum_le_sum fun b2 hb2 => (hG2 b2 hb2).2
        _ = _ := by simp [nsmul_eq_mul]
    linarith
  have hlog12 : (Real.log B) ^ 12 ≤ (1 / c_log) ^ 12 * B ^ ((10 : ℝ) ^ (-8 : ℤ)) := by
    have hlog_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
    have hl : Real.log B ≤ (1 / c_log) * B ^ c_log := by
      have := log_le_rpow_div hBpos hc_log
      linarith [show B ^ c_log / c_log = (1 / c_log) * B ^ c_log by ring]
    calc (Real.log B) ^ 12
        ≤ ((1 / c_log) * B ^ c_log) ^ 12 := pow_le_pow_left₀ hlog_nn hl 12
      _ = (1 / c_log) ^ 12 * (B ^ c_log) ^ (12 : ℝ) := by rw [mul_pow]; norm_cast
      _ = (1 / c_log) ^ 12 * B ^ ((10 : ℝ) ^ (-8 : ℤ)) := by
          rw [← Real.rpow_mul hBpos.le]; congr 2; dsimp [c_log]; ring
  have hBpow : B ^ ((10 : ℝ) ^ (-8 : ℤ)) * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ)) = B ^ 4 := by
    rw [← Real.rpow_add hBpos]
    norm_num
  calc (T_all.ncard : ℝ)
      ≤ ((S1.card : ℝ) + (S2.card : ℝ)) * (C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ))) := hnc_real
    _ ≤ (C_bc * (Real.log B) ^ 12) * (C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_right hS_card (by positivity)
    _ ≤ (C_bc * ((1 / c_log) ^ 12 * B ^ ((10 : ℝ) ^ (-8 : ℤ)))) *
          (C_box * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog12 hC_bc_pos.le) (by positivity)
    _ = C_tot * (B ^ ((10 : ℝ) ^ (-8 : ℤ)) * B ^ (4 - (10 : ℝ) ^ (-8 : ℤ))) := by
        dsimp [C_tot]; ring
    _ = C_tot * B ^ 4 := by rw [hBpow]

end Cl3SecondMoment
end
