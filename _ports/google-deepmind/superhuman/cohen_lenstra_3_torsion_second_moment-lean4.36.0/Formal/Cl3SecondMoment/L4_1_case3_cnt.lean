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
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_v1_zero_tuple
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L1_mult_ineq
import Formal.Cl3SecondMoment.L2_2
import Formal.Cl3SecondMoment.L4_1_red
import Formal.Cl3SecondMoment.L4_1_case3_lat
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma rpow_two (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_three (x : ℝ) : x ^ (3 : ℝ) = x ^ 3 := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_four (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma natAbs_cast_eq_abs_cast (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rcases Int.natAbs_eq z with h | h
  · have hR : (z : ℝ) = (z.natAbs : ℝ) := by
      calc (z : ℝ) = ((z.natAbs : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) h
        _ = (z.natAbs : ℝ) := Int.cast_natCast _
    rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hR : (z : ℝ) = -(z.natAbs : ℝ) := by
      calc (z : ℝ) = ((-(z.natAbs : ℤ) : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) h
        _ = -((z.natAbs : ℤ) : ℝ) := Int.cast_neg _
        _ = -(z.natAbs : ℝ) := by rw [Int.cast_natCast]
    rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma exists_two_pow_gt (x : ℝ) : ∃ n : ℕ, x < (2 : ℝ) ^ n := by
  have hle : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      push_cast
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, lt_of_lt_of_le hn (hle n)⟩

private lemma geom_sum_two_pow_inv_sq_le {X : ℝ} (hX : 0 < X) {m0 M : ℕ}
    (hm0 : X < (2 : ℝ) ^ m0) :
    ∑ m ∈ Finset.Ico m0 M, ((2 : ℝ) ^ m)⁻¹ ^ 2 ≤ (4 / 3 : ℝ) * X⁻¹ ^ 2 := by
  have hterm : ∀ m : ℕ, ((2 : ℝ) ^ m)⁻¹ ^ 2 = (1 / 4 : ℝ) ^ m := by
    intro m
    rw [← inv_pow, ← pow_mul, mul_comm, pow_mul]
    norm_num
  simp_rw [hterm]
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.range (M - m0), (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
    have hdiv : ((1 / 4 : ℝ) ^ (M - m0) - 1) / (1 / 4 - 1) =
        (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (M - m0)) := by ring
    rw [hdiv]
    have hnn : 0 ≤ (1 / 4 : ℝ) ^ (M - m0) := by positivity
    linarith
  have hpow : (1 / 4 : ℝ) ^ m0 ≤ X⁻¹ ^ 2 := by
    rw [← hterm m0]
    have hinv : ((2 : ℝ) ^ m0)⁻¹ ≤ X⁻¹ := inv_anti₀ hX hm0.le
    nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m0)]
  calc (1 / 4 : ℝ) ^ m0 * ∑ k ∈ Finset.range (M - m0), (1 / 4 : ℝ) ^ k
      ≤ X⁻¹ ^ 2 * (4 / 3 : ℝ) :=
        mul_le_mul hpow hgeom (by positivity) (by positivity)
    _ = (4 / 3 : ℝ) * X⁻¹ ^ 2 := by ring

/-! ### Cube convex body and its volume -/

private def cubeK (R : ℝ) : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | ∀ j : Fin 3, x j ∈ Set.Icc (-R) R}

private lemma cubeK_eq_pi (R : ℝ) :
    cubeK R = Set.univ.pi (fun _ : Fin 3 => Set.Icc (-R) R) := by
  ext x
  simp only [cubeK, Set.mem_pi, Set.mem_univ, forall_true_left]
  rfl

private lemma isSymmConvexBody_cubeK {R : ℝ} (hR : 0 < R) :
    IsSymmConvexBody (cubeK R) where
  isCompact := by
    rw [cubeK_eq_pi]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  convex := by
    rw [cubeK_eq_pi]
    exact convex_pi (fun _ _ => convex_Icc (-R) R)
  symm x hx j := by
    have h := hx j
    simp only [Set.mem_Icc, Pi.neg_apply] at h ⊢
    constructor <;> linarith
  interior_nonempty := by
    refine ⟨0, ?_⟩
    have hopen : IsOpen (Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-R) R)) :=
      isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
    have hsub : Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-R) R) ⊆ cubeK R := by
      intro x hx j
      have h := hx j (Set.mem_univ j)
      exact Set.Ioo_subset_Icc_self h
    have h0 : (0 : Fin 3 → ℝ) ∈ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-R) R) := by
      intro j _
      simp only [Pi.zero_apply, Set.mem_Ioo]
      constructor <;> linarith
    exact interior_maximal hsub hopen h0

private lemma volume_cubeK_toReal {R : ℝ} (hR : 0 < R) :
    (MeasureTheory.volume (cubeK R)).toReal = 8 * R ^ 3 := by
  rw [cubeK_eq_pi, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  ring

/-! ### `Fin 3` and `v1ZeroQssAux` helpers -/

private lemma fin3_eq_of_cyclic {α : Type*} (j : Fin 3) (f g : Fin 3 → α)
    (h0 : f j = g j) (h1 : f (j + 1) = g (j + 1)) (h2 : f (j + 2) = g (j + 2)) :
    f = g := by
  funext i
  fin_cases j <;> fin_cases i <;> assumption

private lemma fin3_exists_cyclic_of_ne {a b : Fin 3} (hab : a ≠ b) :
    ∃ j : Fin 3, (j + 1 = a ∧ j + 2 = b) ∨ (j + 1 = b ∧ j + 2 = a) := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hab
  · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl hab

private def qssOf (q : Fin 3 → ℤ) (j : Fin 3) : ℕ :=
  v1ZeroQssAux (q j) (q (j + 1))

private def cTildeOf (q : Fin 3 → ℤ) (j : Fin 3) : ℤ :=
  q j / (qssOf q j : ℤ)

private def exprE (j : Fin 3) (d : Fin 3 → ℕ) (q : Fin 3 → ℤ) (z : Fin 3 → ℤ) : ℤ :=
  (d (j + 2) : ℤ) * (cTildeOf q (j + 2)) ^ 2 * (qssOf q (j + 1) : ℤ) * (z (j + 1)) ^ 3 +
    (d (j + 1) : ℤ) * (cTildeOf q (j + 1)) ^ 2 * (qssOf q (j + 2) : ℤ) * (z (j + 2)) ^ 3

private lemma qss_eq_qssOf (t : V1ZeroTuple) (j : Fin 3) : t.qss j = qssOf t.q j := by
  fin_cases j <;> rfl

private lemma cTilde_eq_cTildeOf (t : V1ZeroTuple) (j : Fin 3) : t.cTilde j = cTildeOf t.q j := by
  fin_cases j <;> rfl

private lemma one_le_v1ZeroQssAux (a b : ℤ) : 1 ≤ v1ZeroQssAux a b := by
  unfold v1ZeroQssAux
  apply Finset.one_le_prod'
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)
  exact Nat.one_le_pow _ _ hprime.pos

private lemma v1ZeroQssAux_dvd_natAbs {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    v1ZeroQssAux a b ∣ a.natAbs := by
  have hne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hprod : ∏ p ∈ a.natAbs.primeFactors, p ^ (a.natAbs.factorization p) = a.natAbs := by
    have h := Nat.prod_factorization_pow_eq_self hne
    rwa [Finsupp.prod, Nat.support_factorization] at h
  rw [← hprod]
  unfold v1ZeroQssAux
  have hsub := Finset.filter_subset
    (fun p : ℕ => 2 * b.natAbs.factorization p < a.natAbs.factorization p)
    a.natAbs.primeFactors
  refine dvd_trans ?_
    (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p ^ (a.natAbs.factorization p)) hsub)
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.pow_dvd_pow p (Nat.sub_le _ _))

private lemma q_eq_cTildeOf_mul_qssOf {q : Fin 3 → ℤ} {j : Fin 3} (hq : q j ≠ 0) :
    q j = cTildeOf q j * (qssOf q j : ℤ) := by
  have hdvd : (qssOf q j : ℤ) ∣ q j := Int.natCast_dvd.mpr (v1ZeroQssAux_dvd_natAbs hq (q (j + 1)))
  exact (Int.ediv_mul_cancel hdvd).symm

private lemma qssOf_le_natAbs {q : Fin 3 → ℤ} {j : Fin 3} (hq : q j ≠ 0) :
    qssOf q j ≤ (q j).natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (v1ZeroQssAux_dvd_natAbs hq (q (j + 1)))

/-! ### Elementary bounds from `IsV1ZeroCase3` -/

private lemma case3_d_le {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t) (j : Fin 3) :
    (t.d j : ℝ) ≤ B ^ (0.002 : ℝ) := by
  have h0 : (1 : ℝ) ≤ (t.d2 : ℝ) := by exact_mod_cast ht.valid.d_pos 0
  have h1 : (1 : ℝ) ≤ (t.d3 : ℝ) := by exact_mod_cast ht.valid.d_pos 1
  have h2 : (1 : ℝ) ≤ (t.d4 : ℝ) := by exact_mod_cast ht.valid.d_pos 2
  have hprod := ht.d_prod_le
  have h23 : (t.d2 : ℝ) ≤ (t.d2 : ℝ) * (t.d3 : ℝ) := by nlinarith
  have h32 : (t.d3 : ℝ) ≤ (t.d2 : ℝ) * (t.d3 : ℝ) := by nlinarith
  have h123 : (1 : ℝ) ≤ (t.d2 : ℝ) * (t.d3 : ℝ) := by nlinarith
  have h234_ge_23 : (t.d2 : ℝ) * (t.d3 : ℝ) ≤ (t.d2 : ℝ) * (t.d3 : ℝ) * (t.d4 : ℝ) := by
    nlinarith
  have h234_ge_4 : (t.d4 : ℝ) ≤ (t.d2 : ℝ) * (t.d3 : ℝ) * (t.d4 : ℝ) := by nlinarith
  fin_cases j <;> dsimp [V1ZeroTuple.d] <;> linarith

private lemma case3_q_natAbs_lt {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t) (j : Fin 3) :
    ((t.q j).natAbs : ℝ) < 2 * B := by
  have hne1 : j ≠ j + 1 := by fin_cases j <;> decide
  have hne2 : j ≠ j + 2 := by fin_cases j <;> decide
  have hne3 : j + 1 ≠ j + 2 := by fin_cases j <;> decide
  have hlt := ht.valid.ddq_lt j (j + 1) (j + 2) hne1 hne2 hne3
  have hd1 : (1 : ℝ) ≤ (t.d (j + 1) : ℝ) := by exact_mod_cast ht.valid.d_pos (j + 1)
  have hd2 : (1 : ℝ) ≤ (t.d (j + 2) : ℝ) := by exact_mod_cast ht.valid.d_pos (j + 2)
  have hd12 : (1 : ℝ) ≤ (t.d (j + 1) : ℝ) * (t.d (j + 2) : ℝ) := by nlinarith
  have hqnn : (0 : ℝ) ≤ ((t.q j).natAbs : ℝ) := Nat.cast_nonneg _
  have hle : ((t.q j).natAbs : ℝ) ≤
      ((t.d (j + 1) : ℝ) * (t.d (j + 2) : ℝ)) * ((t.q j).natAbs : ℝ) := by nlinarith
  linarith

private lemma case3_g0_pos {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t) :
    1 ≤ v1ZeroG0 t := by
  have hm4 : 0 < t.m4 := ht.valid.m_pos 2
  exact Nat.gcd_pos_of_pos_right _ hm4

private lemma case3_g0_le {B : ℝ} {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t) :
    (v1ZeroG0 t : ℝ) ≤ B ^ (0.002 : ℝ) := by
  have hle : v1ZeroG0 t ≤ Nat.gcd t.m2 t.m3 :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (ht.valid.m_pos 0)) (Nat.gcd_dvd_left _ _)
  have hgcd : (Nat.gcd t.m2 t.m3 : ℝ) ≤ B ^ (0.002 : ℝ) :=
    ht.m_gcd_le 0 1 (by decide)
  exact le_trans (by exact_mod_cast hle) hgcd

private lemma case3_g0_dvd_m {t : V1ZeroTuple} (j : Fin 3) : v1ZeroG0 t ∣ t.m j := by
  fin_cases j
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

private lemma case3_qssProd_pos (t : V1ZeroTuple) : 1 ≤ v1ZeroQssProd t := by
  unfold v1ZeroQssProd v1ZeroQss2 v1ZeroQss3 v1ZeroQss4
  have h2 := one_le_v1ZeroQssAux t.q2 t.q3
  have h3 := one_le_v1ZeroQssAux t.q3 t.q4
  have h4 := one_le_v1ZeroQssAux t.q4 t.q2
  exact Nat.mul_pos (Nat.mul_pos h2 h3) h4

private lemma case3_qssProd_le {B : ℝ} (hB : 0 < B) {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t) :
    (v1ZeroQssProd t : ℝ) ≤ 8 * B ^ 3 := by
  have hq : ∀ j : Fin 3, (t.qss j : ℝ) ≤ 2 * B := fun j => by
    have h1 : (t.qss j : ℝ) ≤ ((t.q j).natAbs : ℝ) := by
      rw [qss_eq_qssOf]
      exact_mod_cast qssOf_le_natAbs (ht.valid.q_ne_zero j)
    exact le_trans h1 (case3_q_natAbs_lt ht j).le
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have hnn0 : (0 : ℝ) ≤ (v1ZeroQss2 t : ℝ) := Nat.cast_nonneg _
  have hnn1 : (0 : ℝ) ≤ (v1ZeroQss3 t : ℝ) := Nat.cast_nonneg _
  have hnn2 : (0 : ℝ) ≤ (v1ZeroQss4 t : ℝ) := Nat.cast_nonneg _
  have hprod : (v1ZeroQssProd t : ℝ) =
      (v1ZeroQss2 t : ℝ) * (v1ZeroQss3 t : ℝ) * (v1ZeroQss4 t : ℝ) := by
    unfold v1ZeroQssProd
    push_cast
    rfl
  rw [hprod]
  have h01 : (v1ZeroQss2 t : ℝ) * (v1ZeroQss3 t : ℝ) ≤ (2 * B) * (2 * B) :=
    mul_le_mul h0 h1 hnn1 (by positivity)
  calc (v1ZeroQss2 t : ℝ) * (v1ZeroQss3 t : ℝ) * (v1ZeroQss4 t : ℝ)
      ≤ ((2 * B) * (2 * B)) * (2 * B) := mul_le_mul h01 h2 hnn2 (by positivity)
    _ = 8 * B ^ 3 := by ring

/-! ### Finite boxes and fiber counting -/

private def boxNat (X : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊X⌋₊

private lemma mem_boxNat {X : ℝ} {n : ℕ} (h1 : 1 ≤ n) (hle : (n : ℝ) ≤ X) :
    n ∈ boxNat X :=
  Finset.mem_Icc.mpr ⟨h1, Nat.le_floor hle⟩

private lemma card_boxNat_le {X : ℝ} (hX : 0 ≤ X) :
    ((boxNat X).card : ℝ) ≤ X := by
  unfold boxNat
  rw [Nat.card_Icc]
  have hsub : ⌊X⌋₊ + 1 - 1 = ⌊X⌋₊ := by omega
  rw [hsub]
  exact Nat.floor_le hX

private def boxInt (X : ℝ) : Finset ℤ :=
  Finset.Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ)

private lemma mem_boxInt {X : ℝ} {z : ℤ} (hz : |(z : ℝ)| ≤ X) :
    z ∈ boxInt X := by
  have habs : ((z.natAbs : ℕ) : ℝ) ≤ X := by
    rwa [natAbs_cast_eq_abs_cast]
  have hle : z.natAbs ≤ ⌊X⌋₊ := Nat.le_floor habs
  refine Finset.mem_Icc.mpr ?_
  omega

private lemma card_boxInt_le {X : ℝ} (hX : 1 ≤ X) :
    ((boxInt X).card : ℝ) ≤ 3 * X := by
  unfold boxInt
  rw [Int.card_Icc]
  have htoNat : ((⌊X⌋₊ : ℤ) + 1 - -(⌊X⌋₊ : ℤ)).toNat = 2 * ⌊X⌋₊ + 1 := by omega
  rw [htoNat]
  push_cast
  have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  linarith

private def boxD (B : ℝ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset (fun _ : Fin 3 => boxNat (B ^ (0.002 : ℝ)))

private def boxG (B : ℝ) : Finset ℕ :=
  boxNat (B ^ (0.002 : ℝ))

private def boxQ (B : ℝ) : Finset ℤ :=
  boxInt (2 * B)

private def boxQ3 (B : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => boxQ B)

private def boxC (B : ℝ) : Finset ℤ :=
  boxInt (B ^ (0.004 : ℝ))

private def boxZ (B T : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => boxInt (8 * B / T))

private lemma card_boxD_le {B : ℝ} (hB : 0 < B) :
    ((boxD B).card : ℝ) ≤ B ^ (0.006 : ℝ) := by
  unfold boxD
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  have h1 : ((boxNat (B ^ (0.002 : ℝ))).card : ℝ) ≤ B ^ (0.002 : ℝ) :=
    card_boxNat_le (Real.rpow_nonneg hB.le _)
  calc ((boxNat (B ^ (0.002 : ℝ))).card : ℝ) ^ 3
      ≤ (B ^ (0.002 : ℝ)) ^ 3 := by gcongr
    _ = (B ^ (0.002 : ℝ)) ^ (3 : ℝ) := (rpow_three _).symm
    _ = B ^ (0.006 : ℝ) := by rw [← Real.rpow_mul hB.le]; norm_num

private lemma card_boxG_le {B : ℝ} (hB : 0 < B) :
    ((boxG B).card : ℝ) ≤ B ^ (0.002 : ℝ) :=
  card_boxNat_le (Real.rpow_nonneg hB.le _)

private lemma card_boxQ_le {B : ℝ} (hB : 1 ≤ B) :
    ((boxQ B).card : ℝ) ≤ 6 * B := by
  have h := card_boxInt_le (show (1 : ℝ) ≤ 2 * B by linarith)
  simpa [boxQ, mul_assoc] using h.trans (by linarith)

private lemma card_boxQ3_le {B : ℝ} (hB : 1 ≤ B) :
    ((boxQ3 B).card : ℝ) ≤ 216 * B ^ 3 := by
  unfold boxQ3
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  have hq := card_boxQ_le hB
  calc ((boxQ B).card : ℝ) ^ 3
      ≤ (6 * B) ^ 3 := by gcongr
    _ = 216 * B ^ 3 := by ring

private lemma card_boxC_le {B : ℝ} (hB : 1 ≤ B) :
    ((boxC B).card : ℝ) ≤ 3 * B ^ (0.004 : ℝ) :=
  card_boxInt_le (Real.one_le_rpow hB (by norm_num))

private lemma card_boxZ_le {B T : ℝ} (hT : 0 < T) (hTB : T < 8 * B) :
    ((boxZ B T).card : ℝ) ≤ 13824 * B ^ 3 * T⁻¹ ^ 3 := by
  unfold boxZ
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  have h1 : (1 : ℝ) ≤ 8 * B / T := (one_le_div hT).mpr hTB.le
  have hz : ((boxInt (8 * B / T)).card : ℝ) ≤ 3 * (8 * B / T) := card_boxInt_le h1
  calc ((boxInt (8 * B / T)).card : ℝ) ^ 3
      ≤ (3 * (8 * B / T)) ^ 3 := by gcongr
    _ = 13824 * B ^ 3 * T⁻¹ ^ 3 := by rw [div_eq_mul_inv]; ring

private lemma card_le_of_injOn {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) (hinj : Set.InjOn f (s : Set α)) :
    (s.card : ℝ) ≤ (t.card : ℝ) := by
  have hsub : s.image f ⊆ t := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact hf a ha
  rw [← Finset.card_image_of_injOn hinj]
  exact_mod_cast Finset.card_le_card hsub

private lemma card_le_of_fiber_bound' {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ t) {M : ℝ} (hM : 0 ≤ M)
    (hfib : ∀ b ∈ t, (s.filter (fun a => f a = b)).Nonempty →
      ((s.filter (fun a => f a = b)).card : ℝ) ≤ M) :
    (s.card : ℝ) ≤ (t.card : ℝ) * M := by
  have hsub : s ⊆ t.biUnion (fun b => s.filter (fun a => f a = b)) := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨f a, hf a ha, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hcard : (s.card : ℝ) ≤ ∑ b ∈ t, ((s.filter (fun a => f a = b)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  calc (s.card : ℝ)
      ≤ ∑ b ∈ t, ((s.filter (fun a => f a = b)).card : ℝ) := hcard
    _ ≤ ∑ _b ∈ t, M := by
        apply Finset.sum_le_sum
        intro b hb
        by_cases hne : (s.filter (fun a => f a = b)).Nonempty
        · exact hfib b hb hne
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
          exact hM
    _ = (t.card : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]

/-! ### Finiteness of Case 3 tuples -/

private lemma toTriple_injective :
    Function.Injective (fun t : V1ZeroTuple => (t.d, t.m, t.q)) := by
  intro t₁ t₂ h
  have hd : t₁.d = t₂.d := congrArg Prod.fst h
  have hm : t₁.m = t₂.m := congrArg (fun x => x.2.1) h
  have hq : t₁.q = t₂.q := congrArg (fun x => x.2.2) h
  ext
  · exact congrFun hd 0
  · exact congrFun hd 1
  · exact congrFun hd 2
  · exact congrFun hm 0
  · exact congrFun hm 1
  · exact congrFun hm 2
  · exact congrFun hq 0
  · exact congrFun hq 1
  · exact congrFun hq 2

private lemma finite_v1ZeroCase3 {B : ℝ} (hB : 100 < B) :
    Set.Finite {t : V1ZeroTuple | IsV1ZeroCase3 B t} := by
  let boxM : Finset (Fin 3 → ℕ) :=
    Fintype.piFinset (fun _ : Fin 3 => boxNat (B ^ (1.002 : ℝ)))
  let bigBox : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ) × (Fin 3 → ℤ)) :=
    boxD B ×ˢ (boxM ×ˢ boxQ3 B)
  refine Set.Finite.of_finite_image ?_ (toTriple_injective.injOn)
  refine bigBox.finite_toSet.subset ?_
  rintro _ ⟨t, ht, rfl⟩
  have hlat := (v1_zero_case3_lattice hB ht).1
  simp only [Finset.mem_coe, bigBox, Finset.mem_product, boxD, boxM, boxQ3, Fintype.mem_piFinset]
  refine ⟨fun j => mem_boxNat (ht.valid.d_pos j) (case3_d_le ht j),
    fun j => mem_boxNat (ht.valid.m_pos j) (hlat.1 j).2,
    fun j => mem_boxInt ?_⟩
  rw [← natAbs_cast_eq_abs_cast]
  exact (case3_q_natAbs_lt ht j).le

/-! ### Uniform divisor bound and `3 ^ smallOmega` bound -/

private lemma exists_uniform_tau_bound :
    ∃ K_div : ℝ, 0 < K_div ∧ ∀ B : ℝ, 100 < B →
      ∀ m : ℕ, (m : ℝ) ≤ 8192 * B ^ 4 → (tau m : ℝ) ≤ K_div * B ^ (0.001 : ℝ) := by
  obtain ⟨C_tau, hCpos, hC⟩ := tau_le_const_mul_rpow (0.00025 : ℝ) (by norm_num)
  refine ⟨C_tau * 8192, by positivity, fun B hB m hm => ?_⟩
  have hB0 : 0 < B := by linarith
  by_cases hm0 : m = 0
  · subst hm0
    have : tau 0 = 0 := by simp [tau]
    rw [this, Nat.cast_zero]
    positivity
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have h8192 : (8192 : ℝ) ^ (0.00025 : ℝ) ≤ 8192 := by
      calc (8192 : ℝ) ^ (0.00025 : ℝ)
          ≤ (8192 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 8192 := Real.rpow_one _
    have hBpow : (B ^ 4) ^ (0.00025 : ℝ) = B ^ (0.001 : ℝ) := by
      rw [← rpow_four B, ← Real.rpow_mul hB0.le]
      norm_num
    calc (tau m : ℝ)
        ≤ C_tau * (m : ℝ) ^ (0.00025 : ℝ) := hC m hm1
      _ ≤ C_tau * (8192 * B ^ 4) ^ (0.00025 : ℝ) := by gcongr
      _ = C_tau * ((8192 : ℝ) ^ (0.00025 : ℝ) * (B ^ 4) ^ (0.00025 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ C_tau * (8192 * B ^ (0.001 : ℝ)) := by
          rw [hBpow]
          gcongr
      _ = (C_tau * 8192) * B ^ (0.001 : ℝ) := by ring

private lemma three_pow_omega_qssProd_le {B K_div : ℝ} (hB : 100 < B)
    (hK : ∀ m : ℕ, (m : ℝ) ≤ 8192 * B ^ 4 → (tau m : ℝ) ≤ K_div * B ^ (0.001 : ℝ))
    {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t) :
    ((3 ^ smallOmega (v1ZeroQssProd t) : ℕ) : ℝ) ≤ K_div ^ 2 * B ^ (0.002 : ℝ) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have h1 : 1 ≤ v1ZeroQssProd t := case3_qssProd_pos t
  have hle_nat : 3 ^ smallOmega (v1ZeroQssProd t) ≤ tau (v1ZeroQssProd t) ^ 2 :=
    pow_omega_le_tau_pow.1 (v1ZeroQssProd t) 3 2 h1 (by norm_num) (by norm_num)
  have hle_real : ((3 ^ smallOmega (v1ZeroQssProd t) : ℕ) : ℝ) ≤
      (tau (v1ZeroQssProd t) : ℝ) ^ 2 := by
    exact_mod_cast hle_nat
  have hprod_le : (v1ZeroQssProd t : ℝ) ≤ 8192 * B ^ 4 := by
    have h1' := case3_qssProd_le hB0 ht
    have hB34 : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
    have hB4 : (0 : ℝ) ≤ B ^ 4 := by positivity
    linarith
  have htau := hK (v1ZeroQssProd t) hprod_le
  calc ((3 ^ smallOmega (v1ZeroQssProd t) : ℕ) : ℝ)
      ≤ (tau (v1ZeroQssProd t) : ℝ) ^ 2 := hle_real
    _ ≤ (K_div * B ^ (0.001 : ℝ)) ^ 2 := by gcongr
    _ = K_div ^ 2 * (B ^ (0.001 : ℝ)) ^ 2 := by ring
    _ = K_div ^ 2 * B ^ (0.002 : ℝ) := by
        rw [← rpow_two (B ^ (0.001 : ℝ)), ← Real.rpow_mul hB0.le]; norm_num

/-! ### Dyadic bad-parameter counting (Cases A and B) -/

private abbrev Param := (Fin 3 → ℕ) × (Fin 3 → ℤ) × ℕ

private lemma abs_exprE_le {B T : ℝ} (hB : 100 < B) (hTlb : B ^ (0.9 : ℝ) < T)
    {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t)
    {z : Fin 3 → ℤ} (hz : ∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T) (j : Fin 3) :
    ((exprE j t.d t.q z).natAbs : ℝ) ≤ 8192 * B ^ 4 := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hB4 : (0 : ℝ) ≤ B ^ 4 := by positivity
  have hlat := (v1_zero_case3_lattice hB ht).1
  have hz_bound : ∀ i : Fin 3, |(z i : ℝ)| ≤ 8 * B ^ (0.1 : ℝ) := fun i => by
    have h1 : 8 * B / T ≤ 8 * B / B ^ (0.9 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hB0 _) hTlb.le
    have hdiv : B / B ^ (0.9 : ℝ) = B ^ (0.1 : ℝ) := by
      have hsub : B ^ (1 : ℝ) / B ^ (0.9 : ℝ) = B ^ (0.1 : ℝ) := by
        rw [← Real.rpow_sub hB0]; norm_num
      rwa [Real.rpow_one] at hsub
    have h2 : 8 * B / B ^ (0.9 : ℝ) = 8 * B ^ (0.1 : ℝ) := by rw [mul_div_assoc, hdiv]
    linarith [hz i]
  have hterm : ∀ a b : Fin 3,
      |(t.d b : ℝ) * (cTildeOf t.q b : ℝ) ^ 2 * (qssOf t.q a : ℝ) * (z a : ℝ) ^ 3| ≤
        1024 * B ^ (1.31 : ℝ) := by
    intro a b
    have hd : (t.d b : ℝ) ≤ B ^ (0.002 : ℝ) := case3_d_le ht b
    have hc : |(cTildeOf t.q b : ℝ)| ≤ B ^ (0.004 : ℝ) := by
      rw [← cTilde_eq_cTildeOf]; exact (hlat.2.2.1 b).2
    have hqs : (qssOf t.q a : ℝ) ≤ 2 * B := by
      have h1 : (qssOf t.q a : ℝ) ≤ ((t.q a).natAbs : ℝ) := by
        exact_mod_cast qssOf_le_natAbs (ht.valid.q_ne_zero a)
      exact le_trans h1 (case3_q_natAbs_lt ht a).le
    have hza : |(z a : ℝ)| ≤ 8 * B ^ (0.1 : ℝ) := hz_bound a
    have habs_eq :
        |(t.d b : ℝ) * (cTildeOf t.q b : ℝ) ^ 2 * (qssOf t.q a : ℝ) * (z a : ℝ) ^ 3| =
        (t.d b : ℝ) * |(cTildeOf t.q b : ℝ)| ^ 2 * (qssOf t.q a : ℝ) * |(z a : ℝ)| ^ 3 := by
      simp only [abs_mul, abs_pow]
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (t.d b)),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (qssOf t.q a))]
    rw [habs_eq]
    have hc2 : |(cTildeOf t.q b : ℝ)| ^ 2 ≤ B ^ (0.008 : ℝ) := by
      calc |(cTildeOf t.q b : ℝ)| ^ 2
          ≤ (B ^ (0.004 : ℝ)) ^ 2 := by gcongr
        _ = (B ^ (0.004 : ℝ)) ^ (2 : ℝ) := (rpow_two _).symm
        _ = B ^ (0.008 : ℝ) := by rw [← Real.rpow_mul hB0.le]; norm_num
    have hz3 : |(z a : ℝ)| ^ 3 ≤ 512 * B ^ (0.3 : ℝ) := by
      calc |(z a : ℝ)| ^ 3
          ≤ (8 * B ^ (0.1 : ℝ)) ^ 3 := by gcongr
        _ = 512 * (B ^ (0.1 : ℝ)) ^ 3 := by ring
        _ = 512 * (B ^ (0.1 : ℝ)) ^ (3 : ℝ) := by rw [rpow_three]
        _ = 512 * B ^ (0.3 : ℝ) := by rw [← Real.rpow_mul hB0.le]; norm_num
    have h12 : (t.d b : ℝ) * |(cTildeOf t.q b : ℝ)| ^ 2 ≤ B ^ (0.002 : ℝ) * B ^ (0.008 : ℝ) :=
      mul_le_mul hd hc2 (by positivity) (by positivity)
    have h123 : (t.d b : ℝ) * |(cTildeOf t.q b : ℝ)| ^ 2 * (qssOf t.q a : ℝ) ≤
        B ^ (0.002 : ℝ) * B ^ (0.008 : ℝ) * (2 * B) :=
      mul_le_mul h12 hqs (by positivity) (by positivity)
    calc (t.d b : ℝ) * |(cTildeOf t.q b : ℝ)| ^ 2 * (qssOf t.q a : ℝ) * |(z a : ℝ)| ^ 3
        ≤ (B ^ (0.002 : ℝ) * B ^ (0.008 : ℝ) * (2 * B)) * (512 * B ^ (0.3 : ℝ)) :=
          mul_le_mul h123 hz3 (by positivity) (by positivity)
      _ = 1024 * (B ^ (0.002 : ℝ) * B ^ (0.008 : ℝ) * B ^ (1 : ℝ) * B ^ (0.3 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 1024 * B ^ (1.31 : ℝ) := by
          rw [← Real.rpow_add hB0, ← Real.rpow_add hB0, ← Real.rpow_add hB0]; norm_num
  rw [natAbs_cast_eq_abs_cast]
  unfold exprE
  push_cast
  have htri := abs_add_le
    ((t.d (j + 2) : ℝ) * (cTildeOf t.q (j + 2) : ℝ) ^ 2 * (qssOf t.q (j + 1) : ℝ) *
      (z (j + 1) : ℝ) ^ 3)
    ((t.d (j + 1) : ℝ) * (cTildeOf t.q (j + 1) : ℝ) ^ 2 * (qssOf t.q (j + 2) : ℝ) *
      (z (j + 2) : ℝ) ^ 3)
  have ht1 := hterm (j + 1) (j + 2)
  have ht2 := hterm (j + 2) (j + 1)
  have hB131 : B ^ (1.31 : ℝ) ≤ B ^ 4 := by
    rw [← rpow_four B]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  linarith

private lemma caseB_M_le {B T : ℝ} (hB : 100 < B) (hTlb : B ^ (0.9 : ℝ) < T)
    {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t)
    {z : Fin 3 → ℤ} (hz : ∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T) (a b : Fin 3) :
    ((t.d a * (cTildeOf t.q a).natAbs ^ 2 * (z b).natAbs ^ 3 : ℕ) : ℝ) ≤ 8192 * B ^ 4 := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hB4 : (0 : ℝ) ≤ B ^ 4 := by positivity
  have hlat := (v1_zero_case3_lattice hB ht).1
  have hd : (t.d a : ℝ) ≤ B ^ (0.002 : ℝ) := case3_d_le ht a
  have hc : ((cTildeOf t.q a).natAbs : ℝ) ≤ B ^ (0.004 : ℝ) := by
    rw [natAbs_cast_eq_abs_cast, ← cTilde_eq_cTildeOf]; exact (hlat.2.2.1 a).2
  have hzb : ((z b).natAbs : ℝ) ≤ 8 * B ^ (0.1 : ℝ) := by
    rw [natAbs_cast_eq_abs_cast]
    have h1 : 8 * B / T ≤ 8 * B / B ^ (0.9 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hB0 _) hTlb.le
    have hdiv : B / B ^ (0.9 : ℝ) = B ^ (0.1 : ℝ) := by
      have hsub : B ^ (1 : ℝ) / B ^ (0.9 : ℝ) = B ^ (0.1 : ℝ) := by
        rw [← Real.rpow_sub hB0]; norm_num
      rwa [Real.rpow_one] at hsub
    have h2 : 8 * B / B ^ (0.9 : ℝ) = 8 * B ^ (0.1 : ℝ) := by rw [mul_div_assoc, hdiv]
    linarith [hz b]
  push_cast
  have hc2 : ((cTildeOf t.q a).natAbs : ℝ) ^ 2 ≤ B ^ (0.008 : ℝ) := by
    calc ((cTildeOf t.q a).natAbs : ℝ) ^ 2
        ≤ (B ^ (0.004 : ℝ)) ^ 2 := by gcongr
      _ = (B ^ (0.004 : ℝ)) ^ (2 : ℝ) := (rpow_two _).symm
      _ = B ^ (0.008 : ℝ) := by rw [← Real.rpow_mul hB0.le]; norm_num
  have hz3 : ((z b).natAbs : ℝ) ^ 3 ≤ 512 * B ^ (0.3 : ℝ) := by
    calc ((z b).natAbs : ℝ) ^ 3
        ≤ (8 * B ^ (0.1 : ℝ)) ^ 3 := by gcongr
      _ = 512 * (B ^ (0.1 : ℝ)) ^ 3 := by ring
      _ = 512 * (B ^ (0.1 : ℝ)) ^ (3 : ℝ) := by rw [rpow_three]
      _ = 512 * B ^ (0.3 : ℝ) := by rw [← Real.rpow_mul hB0.le]; norm_num
  have h12 : (t.d a : ℝ) * ((cTildeOf t.q a).natAbs : ℝ) ^ 2 ≤
      B ^ (0.002 : ℝ) * B ^ (0.008 : ℝ) :=
    mul_le_mul hd hc2 (by positivity) (by positivity)
  have hB031 : B ^ (0.31 : ℝ) ≤ B ^ 4 := by
    rw [← rpow_four B]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  calc (t.d a : ℝ) * ((cTildeOf t.q a).natAbs : ℝ) ^ 2 * ((z b).natAbs : ℝ) ^ 3
      ≤ (B ^ (0.002 : ℝ) * B ^ (0.008 : ℝ)) * (512 * B ^ (0.3 : ℝ)) :=
        mul_le_mul h12 hz3 (by positivity) (by positivity)
    _ = 512 * (B ^ (0.002 : ℝ) * B ^ (0.008 : ℝ) * B ^ (0.3 : ℝ)) := by ring
    _ = 512 * B ^ (0.31 : ℝ) := by
        rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]; norm_num
    _ ≤ 8192 * B ^ 4 := by linarith

private lemma card_dyadic_caseA_le {B K_div T : ℝ} (hB : 100 < B) (hKpos : 0 < K_div)
    (hK : ∀ m : ℕ, (m : ℝ) ≤ 8192 * B ^ 4 → (tau m : ℝ) ≤ K_div * B ^ (0.001 : ℝ))
    (hTlb : B ^ (0.9 : ℝ) < T) (hTub : T < 8 * B)
    (j : Fin 3) (S : Finset Param)
    (hS : ∀ p ∈ S,
      (∃ t : V1ZeroTuple, IsV1ZeroCase3 B t ∧ t.d = p.1 ∧ t.q = p.2.1 ∧ v1ZeroG0 t = p.2.2) ∧
      ∃ z : Fin 3 → ℤ,
        (∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T) ∧
        (qssOf p.2.1 j : ℤ) ∣ exprE j p.1 p.2.1 z ∧
        exprE j p.1 p.2.1 z ≠ 0) :
    (S.card : ℝ) ≤ 1492992 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3 := by
  classical
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hT0 : 0 < T := lt_trans (Real.rpow_pos_of_pos hB0 _) hTlb
  let zOf : Param → (Fin 3 → ℤ) := fun p =>
    if hp : p ∈ S then (hS p hp).2.choose else 0
  have hzOf_spec : ∀ p ∈ S,
      (∀ i : Fin 3, |(zOf p i : ℝ)| < 8 * B / T) ∧
      (qssOf p.2.1 j : ℤ) ∣ exprE j p.1 p.2.1 (zOf p) ∧
      exprE j p.1 p.2.1 (zOf p) ≠ 0 := by
    intro p hp
    simp only [zOf, dif_pos hp]
    exact (hS p hp).2.choose_spec
  let T1 := boxZ B T ×ˢ (boxD B ×ˢ (boxG B ×ˢ (boxQ B ×ˢ boxQ B)))
  let f1 : Param → (Fin 3 → ℤ) × (Fin 3 → ℕ) × ℕ × ℤ × ℤ := fun p =>
    (zOf p, p.1, p.2.2, p.2.1 (j + 1), p.2.1 (j + 2))
  have hT1_card : (T1.card : ℝ) ≤ 497664 * B ^ (5.008 : ℝ) * T⁻¹ ^ 3 := by
    have hZ := card_boxZ_le hT0 hTub
    have hD := card_boxD_le hB0
    have hG := card_boxG_le hB0
    have hQ := card_boxQ_le hB1
    have hQQ : ((boxQ B).card : ℝ) * ((boxQ B).card : ℝ) ≤ (6 * B) * (6 * B) :=
      mul_le_mul hQ hQ (Nat.cast_nonneg _) (by positivity)
    have hGQQ : ((boxG B).card : ℝ) * (((boxQ B).card : ℝ) * ((boxQ B).card : ℝ)) ≤
        B ^ (0.002 : ℝ) * ((6 * B) * (6 * B)) :=
      mul_le_mul hG hQQ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have hDGQQ : ((boxD B).card : ℝ) *
        (((boxG B).card : ℝ) * (((boxQ B).card : ℝ) * ((boxQ B).card : ℝ))) ≤
        B ^ (0.006 : ℝ) * (B ^ (0.002 : ℝ) * ((6 * B) * (6 * B))) :=
      mul_le_mul hD hGQQ
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (by positivity)
    have hmul : (T1.card : ℝ) = ((boxZ B T).card : ℝ) * (((boxD B).card : ℝ) *
        (((boxG B).card : ℝ) * (((boxQ B).card : ℝ) * ((boxQ B).card : ℝ)))) := by
      simp only [T1, Finset.card_product, Nat.cast_mul]
    rw [hmul]
    calc ((boxZ B T).card : ℝ) * (((boxD B).card : ℝ) *
            (((boxG B).card : ℝ) * (((boxQ B).card : ℝ) * ((boxQ B).card : ℝ))))
        ≤ (13824 * B ^ 3 * T⁻¹ ^ 3) * (B ^ (0.006 : ℝ) *
            (B ^ (0.002 : ℝ) * ((6 * B) * (6 * B)))) :=
          mul_le_mul hZ hDGQQ
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
            (by positivity)
      _ = 497664 * (B ^ (3 : ℝ) * B ^ (0.006 : ℝ) * B ^ (0.002 : ℝ) * B ^ (2 : ℝ)) *
            T⁻¹ ^ 3 := by rw [rpow_three, rpow_two]; ring
      _ = 497664 * B ^ (5.008 : ℝ) * T⁻¹ ^ 3 := by
          rw [← Real.rpow_add hB0, ← Real.rpow_add hB0, ← Real.rpow_add hB0]; norm_num
  have hstep1 : (S.card : ℝ) ≤ (T1.card : ℝ) * (3 * K_div ^ 2 * B ^ (0.006 : ℝ)) := by
    apply card_le_of_fiber_bound' S T1 f1
    · intro p hp
      obtain ⟨t, ht, hdt, hqt, hgt⟩ := (hS p hp).1
      dsimp only [f1]
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_,
        Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩⟩
      · simp only [boxZ, Fintype.mem_piFinset]
        exact fun i => mem_boxInt ((hzOf_spec p hp).1 i).le
      · rw [← hdt]; simp only [boxD, Fintype.mem_piFinset]
        exact fun i => mem_boxNat (ht.valid.d_pos i) (case3_d_le ht i)
      · rw [← hgt]; exact mem_boxNat (case3_g0_pos ht) (case3_g0_le ht)
      · rw [← hqt]; exact mem_boxInt (by
          rw [← natAbs_cast_eq_abs_cast]; exact (case3_q_natAbs_lt ht (j + 1)).le)
      · rw [← hqt]; exact mem_boxInt (by
          rw [← natAbs_cast_eq_abs_cast]; exact (case3_q_natAbs_lt ht (j + 2)).le)
    · positivity
    rintro ⟨z, d, g0, q1, q2⟩ _ ⟨p0, hp0⟩
    set S1 := S.filter (fun p => f1 p = (z, d, g0, q1, q2))
    have hf1_eq : ∀ p ∈ S1, zOf p = z ∧ p.1 = d ∧ p.2.2 = g0 ∧
        p.2.1 (j + 1) = q1 ∧ p.2.1 (j + 2) = q2 := by
      intro p hp
      have h := (Finset.mem_filter.mp hp).2
      rcases Prod.mk.inj h with ⟨h1, h2345⟩
      rcases Prod.mk.inj h2345 with ⟨h2, h345⟩
      rcases Prod.mk.inj h345 with ⟨h3, h45⟩
      rcases Prod.mk.inj h45 with ⟨h4, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
    have hp0S : p0 ∈ S := (Finset.mem_filter.mp hp0).1
    obtain ⟨t0, ht0, _, hq0, _⟩ := (hS p0 hp0S).1
    have hq2_eq : t0.q (j + 2) = q2 := by rw [hq0]; exact (hf1_eq p0 hp0).2.2.2.2
    have hq2_ne : q2 ≠ 0 := hq2_eq ▸ ht0.valid.q_ne_zero (j + 2)
    have hq2_le : (q2.natAbs : ℝ) ≤ 8192 * B ^ 4 := by
      rw [← hq2_eq]
      have h1 := (case3_q_natAbs_lt ht0 (j + 2)).le
      have hB14 : B ≤ B ^ 4 := by
        simpa [pow_one] using pow_le_pow_right₀ hB1 (show 1 ≤ 4 by norm_num)
      have hB4 : (0 : ℝ) ≤ B ^ 4 := by positivity
      linarith
    have hstep2 : (S1.card : ℝ) ≤ ((q2.natAbs.divisors).card : ℝ) *
        (3 * K_div * B ^ (0.005 : ℝ)) := by
      apply card_le_of_fiber_bound' S1 q2.natAbs.divisors (fun p => qssOf p.2.1 (j + 2))
      · intro p hp
        have hqeq : p.2.1 (j + 2) = q2 := (hf1_eq p hp).2.2.2.2
        rw [Nat.mem_divisors]
        refine ⟨?_, Int.natAbs_ne_zero.mpr hq2_ne⟩
        rw [← hqeq]
        exact v1ZeroQssAux_dvd_natAbs (by rw [hqeq]; exact hq2_ne) _
      · positivity
      intro qs2 _ ⟨p1, hp1⟩
      set S2 := S1.filter (fun p => qssOf p.2.1 (j + 2) = qs2)
      have hp1S1 : p1 ∈ S1 := (Finset.mem_filter.mp hp1).1
      have hp1S : p1 ∈ S := (Finset.mem_filter.mp hp1S1).1
      have hp1_f := hf1_eq p1 hp1S1
      let E_val : ℤ := exprE j p1.1 p1.2.1 z
      have hE_eq : ∀ p ∈ S2, exprE j p.1 p.2.1 (zOf p) = E_val := by
        intro p hp
        have hpS1 : p ∈ S1 := (Finset.mem_filter.mp hp).1
        have hp_f := hf1_eq p hpS1
        have hq1_eq : p.2.1 (j + 1) = p1.2.1 (j + 1) := hp_f.2.2.2.1.trans hp1_f.2.2.2.1.symm
        have hq2_eq' : p.2.1 (j + 2) = p1.2.1 (j + 2) := hp_f.2.2.2.2.trans hp1_f.2.2.2.2.symm
        have hqs2_eq : qssOf p.2.1 (j + 2) = qssOf p1.2.1 (j + 2) :=
          (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp1).2.symm
        have hqs1_eq : qssOf p.2.1 (j + 1) = qssOf p1.2.1 (j + 1) := by
          unfold qssOf
          have hadd : (j + 1) + 1 = j + 2 := by fin_cases j <;> rfl
          rw [hadd, hq1_eq, hq2_eq']
        have hct1_eq : cTildeOf p.2.1 (j + 1) = cTildeOf p1.2.1 (j + 1) := by
          unfold cTildeOf; rw [hq1_eq, hqs1_eq]
        have hct2_eq : cTildeOf p.2.1 (j + 2) = cTildeOf p1.2.1 (j + 2) := by
          unfold cTildeOf; rw [hq2_eq', hqs2_eq]
        simp only [E_val, exprE, hp_f.1, hp_f.2.1, hp1_f.2.1, hqs1_eq, hqs2_eq, hct1_eq, hct2_eq]
      have hE_ne : E_val ≠ 0 := by
        change exprE j p1.1 p1.2.1 z ≠ 0
        rw [← hp1_f.1]
        exact (hzOf_spec p1 hp1S).2.2
      have hE_le : (E_val.natAbs : ℝ) ≤ 8192 * B ^ 4 := by
        obtain ⟨t1, ht1, hd1, hq1', _⟩ := (hS p1 hp1S).1
        have hzb1 : ∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T := by
          rw [← hp1_f.1]; exact (hzOf_spec p1 hp1S).1
        have hE_t1 : E_val = exprE j t1.d t1.q z := by simp only [E_val, hd1, hq1']
        rw [hE_t1]
        exact abs_exprE_le hB hTlb ht1 hzb1 j
      have hS2_le : (S2.card : ℝ) ≤ ((E_val.natAbs.divisors ×ˢ boxC B).card : ℝ) := by
        apply card_le_of_injOn S2 (E_val.natAbs.divisors ×ˢ boxC B)
          (fun p => (qssOf p.2.1 j, cTildeOf p.2.1 j))
        · intro p hp
          have hpS : p ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          obtain ⟨t, ht, _, hqt, _⟩ := (hS p hpS).1
          refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_, Int.natAbs_ne_zero.mpr hE_ne⟩,
            ?_⟩
          · exact Int.natCast_dvd.mp (by rw [← hE_eq p hp]; exact (hzOf_spec p hpS).2.1)
          · rw [← hqt, ← cTilde_eq_cTildeOf]
            exact mem_boxInt ((v1_zero_case3_lattice hB ht).1.2.2.1 j).2
        · intro a ha b hb hab
          have ha1 : a ∈ S1 := (Finset.mem_filter.mp ha).1
          have hb1 : b ∈ S1 := (Finset.mem_filter.mp hb).1
          have ha_f := hf1_eq a ha1
          have hb_f := hf1_eq b hb1
          obtain ⟨ta, hta, _, hqa, _⟩ := (hS a (Finset.mem_filter.mp ha1).1).1
          obtain ⟨tb, htb, _, hqb, _⟩ := (hS b (Finset.mem_filter.mp hb1).1).1
          rcases Prod.mk.inj hab with ⟨hqs0, hct0⟩
          have hqa_ne : a.2.1 j ≠ 0 := by rw [← hqa]; exact hta.valid.q_ne_zero j
          have hqb_ne : b.2.1 j ≠ 0 := by rw [← hqb]; exact htb.valid.q_ne_zero j
          have hq0_ab : a.2.1 j = b.2.1 j := by
            rw [q_eq_cTildeOf_mul_qssOf hqa_ne, q_eq_cTildeOf_mul_qssOf hqb_ne, hqs0, hct0]
          have hq_ab : a.2.1 = b.2.1 := fin3_eq_of_cyclic j a.2.1 b.2.1 hq0_ab
            (ha_f.2.2.2.1.trans hb_f.2.2.2.1.symm) (ha_f.2.2.2.2.trans hb_f.2.2.2.2.symm)
          exact Prod.ext (ha_f.2.1.trans hb_f.2.1.symm)
            (Prod.ext hq_ab (ha_f.2.2.1.trans hb_f.2.2.1.symm))
      have htauE : ((E_val.natAbs.divisors).card : ℝ) ≤ K_div * B ^ (0.001 : ℝ) :=
        hK E_val.natAbs hE_le
      have hboxC := card_boxC_le hB1
      calc (S2.card : ℝ)
          ≤ ((E_val.natAbs.divisors ×ˢ boxC B).card : ℝ) := hS2_le
        _ = ((E_val.natAbs.divisors).card : ℝ) * ((boxC B).card : ℝ) := by
            rw [Finset.card_product, Nat.cast_mul]
        _ ≤ (K_div * B ^ (0.001 : ℝ)) * (3 * B ^ (0.004 : ℝ)) :=
            mul_le_mul htauE hboxC (Nat.cast_nonneg _) (by positivity)
        _ = 3 * K_div * (B ^ (0.001 : ℝ) * B ^ (0.004 : ℝ)) := by ring
        _ = 3 * K_div * B ^ (0.005 : ℝ) := by rw [← Real.rpow_add hB0]; norm_num
    have htauq2 : ((q2.natAbs.divisors).card : ℝ) ≤ K_div * B ^ (0.001 : ℝ) :=
      hK q2.natAbs hq2_le
    calc (S1.card : ℝ)
        ≤ ((q2.natAbs.divisors).card : ℝ) * (3 * K_div * B ^ (0.005 : ℝ)) := hstep2
      _ ≤ (K_div * B ^ (0.001 : ℝ)) * (3 * K_div * B ^ (0.005 : ℝ)) :=
          mul_le_mul_of_nonneg_right htauq2 (by positivity)
      _ = 3 * K_div ^ 2 * (B ^ (0.001 : ℝ) * B ^ (0.005 : ℝ)) := by ring
      _ = 3 * K_div ^ 2 * B ^ (0.006 : ℝ) := by rw [← Real.rpow_add hB0]; norm_num
  calc (S.card : ℝ)
      ≤ (T1.card : ℝ) * (3 * K_div ^ 2 * B ^ (0.006 : ℝ)) := hstep1
    _ ≤ (497664 * B ^ (5.008 : ℝ) * T⁻¹ ^ 3) * (3 * K_div ^ 2 * B ^ (0.006 : ℝ)) :=
        mul_le_mul_of_nonneg_right hT1_card (by positivity)
    _ = 1492992 * K_div ^ 2 * (B ^ (5.008 : ℝ) * B ^ (0.006 : ℝ)) * T⁻¹ ^ 3 := by ring
    _ = 1492992 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3 := by
        rw [← Real.rpow_add hB0]; norm_num

private lemma card_dyadic_caseB_le {B K_div T : ℝ} (hB : 100 < B) (hKpos : 0 < K_div)
    (hK : ∀ m : ℕ, (m : ℝ) ≤ 8192 * B ^ 4 → (tau m : ℝ) ≤ K_div * B ^ (0.001 : ℝ))
    (hTlb : B ^ (0.9 : ℝ) < T) (hTub : T < 8 * B)
    (j : Fin 3) (S : Finset Param)
    (hS : ∀ p ∈ S,
      (∃ t : V1ZeroTuple, IsV1ZeroCase3 B t ∧ t.d = p.1 ∧ t.q = p.2.1 ∧ v1ZeroG0 t = p.2.2) ∧
      ∃ z : Fin 3 → ℤ,
        (∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T) ∧
        z (j + 1) * z (j + 2) ≠ 0 ∧
        exprE j p.1 p.2.1 z = 0) :
    (S.card : ℝ) ≤ 746496 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3 := by
  classical
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hT0 : 0 < T := lt_trans (Real.rpow_pos_of_pos hB0 _) hTlb
  let zOf : Param → (Fin 3 → ℤ) := fun p =>
    if hp : p ∈ S then (hS p hp).2.choose else 0
  have hzOf_spec : ∀ p ∈ S,
      (∀ i : Fin 3, |(zOf p i : ℝ)| < 8 * B / T) ∧
      zOf p (j + 1) * zOf p (j + 2) ≠ 0 ∧
      exprE j p.1 p.2.1 (zOf p) = 0 := by
    intro p hp
    simp only [zOf, dif_pos hp]
    exact (hS p hp).2.choose_spec
  let T1 := boxZ B T ×ˢ (boxD B ×ˢ (boxG B ×ˢ (boxC B ×ˢ boxC B)))
  let f1 : Param → (Fin 3 → ℤ) × (Fin 3 → ℕ) × ℕ × ℤ × ℤ := fun p =>
    (zOf p, p.1, p.2.2, cTildeOf p.2.1 (j + 1), cTildeOf p.2.1 (j + 2))
  have hT1_card : (T1.card : ℝ) ≤ 124416 * B ^ (3.016 : ℝ) * T⁻¹ ^ 3 := by
    have hZ := card_boxZ_le hT0 hTub
    have hD := card_boxD_le hB0
    have hG := card_boxG_le hB0
    have hC := card_boxC_le hB1
    have hCC : ((boxC B).card : ℝ) * ((boxC B).card : ℝ) ≤
        (3 * B ^ (0.004 : ℝ)) * (3 * B ^ (0.004 : ℝ)) :=
      mul_le_mul hC hC (Nat.cast_nonneg _) (by positivity)
    have hGCC : ((boxG B).card : ℝ) * (((boxC B).card : ℝ) * ((boxC B).card : ℝ)) ≤
        B ^ (0.002 : ℝ) * ((3 * B ^ (0.004 : ℝ)) * (3 * B ^ (0.004 : ℝ))) :=
      mul_le_mul hG hCC (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    have hDGCC : ((boxD B).card : ℝ) *
        (((boxG B).card : ℝ) * (((boxC B).card : ℝ) * ((boxC B).card : ℝ))) ≤
        B ^ (0.006 : ℝ) * (B ^ (0.002 : ℝ) * ((3 * B ^ (0.004 : ℝ)) * (3 * B ^ (0.004 : ℝ)))) :=
      mul_le_mul hD hGCC
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (by positivity)
    have hmul : (T1.card : ℝ) = ((boxZ B T).card : ℝ) * (((boxD B).card : ℝ) *
        (((boxG B).card : ℝ) * (((boxC B).card : ℝ) * ((boxC B).card : ℝ)))) := by
      simp only [T1, Finset.card_product, Nat.cast_mul]
    rw [hmul]
    calc ((boxZ B T).card : ℝ) * (((boxD B).card : ℝ) *
            (((boxG B).card : ℝ) * (((boxC B).card : ℝ) * ((boxC B).card : ℝ))))
        ≤ (13824 * B ^ 3 * T⁻¹ ^ 3) * (B ^ (0.006 : ℝ) *
            (B ^ (0.002 : ℝ) * ((3 * B ^ (0.004 : ℝ)) * (3 * B ^ (0.004 : ℝ))))) :=
          mul_le_mul hZ hDGCC
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
            (by positivity)
      _ = 124416 * (B ^ (3 : ℝ) * B ^ (0.006 : ℝ) * B ^ (0.002 : ℝ) *
            B ^ (0.004 : ℝ) * B ^ (0.004 : ℝ)) * T⁻¹ ^ 3 := by rw [rpow_three]; ring
      _ = 124416 * B ^ (3.016 : ℝ) * T⁻¹ ^ 3 := by
          rw [← Real.rpow_add hB0, ← Real.rpow_add hB0, ← Real.rpow_add hB0, ← Real.rpow_add hB0]
          norm_num
  have hstep1 : (S.card : ℝ) ≤ (T1.card : ℝ) * (6 * K_div ^ 2 * B ^ (1.002 : ℝ)) := by
    apply card_le_of_fiber_bound' S T1 f1
    · intro p hp
      obtain ⟨t, ht, hdt, hqt, hgt⟩ := (hS p hp).1
      have hlat := (v1_zero_case3_lattice hB ht).1.2.2.1
      dsimp only [f1]
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_,
        Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩⟩
      · simp only [boxZ, Fintype.mem_piFinset]
        exact fun i => mem_boxInt ((hzOf_spec p hp).1 i).le
      · rw [← hdt]; simp only [boxD, Fintype.mem_piFinset]
        exact fun i => mem_boxNat (ht.valid.d_pos i) (case3_d_le ht i)
      · rw [← hgt]; exact mem_boxNat (case3_g0_pos ht) (case3_g0_le ht)
      · change cTildeOf p.2.1 (j + 1) ∈ boxC B
        rw [← hqt, ← cTilde_eq_cTildeOf]; exact mem_boxInt (hlat (j + 1)).2
      · change cTildeOf p.2.1 (j + 2) ∈ boxC B
        rw [← hqt, ← cTilde_eq_cTildeOf]; exact mem_boxInt (hlat (j + 2)).2
    · positivity
    rintro ⟨z, d, g0, ct1, ct2⟩ _ ⟨p0, hp0⟩
    set S1 := S.filter (fun p => f1 p = (z, d, g0, ct1, ct2))
    have hf1_eq : ∀ p ∈ S1, zOf p = z ∧ p.1 = d ∧ p.2.2 = g0 ∧
        cTildeOf p.2.1 (j + 1) = ct1 ∧ cTildeOf p.2.1 (j + 2) = ct2 := by
      intro p hp
      have h := (Finset.mem_filter.mp hp).2
      rcases Prod.mk.inj h with ⟨h1, h2345⟩
      rcases Prod.mk.inj h2345 with ⟨h2, h345⟩
      rcases Prod.mk.inj h345 with ⟨h3, h45⟩
      rcases Prod.mk.inj h45 with ⟨h4, h5⟩
      exact ⟨h1, h2, h3, h4, h5⟩
    have hp0S : p0 ∈ S := (Finset.mem_filter.mp hp0).1
    have hp0_f := hf1_eq p0 hp0
    obtain ⟨t0, ht0, hd0, hq0, _⟩ := (hS p0 hp0S).1
    have hd0_eq : t0.d = d := hd0.trans hp0_f.2.1
    have hct1_eq : cTildeOf t0.q (j + 1) = ct1 := by rw [hq0]; exact hp0_f.2.2.2.1
    have hct2_eq : cTildeOf t0.q (j + 2) = ct2 := by rw [hq0]; exact hp0_f.2.2.2.2
    let M1 : ℕ := d (j + 1) * ct1.natAbs ^ 2 * (z (j + 2)).natAbs ^ 3
    let M2 : ℕ := d (j + 2) * ct2.natAbs ^ 2 * (z (j + 1)).natAbs ^ 3
    have hzb0 : ∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T := by
      rw [← hp0_f.1]; exact (hzOf_spec p0 hp0S).1
    have hz_ne : z (j + 1) ≠ 0 ∧ z (j + 2) ≠ 0 := by
      have hmul : z (j + 1) * z (j + 2) ≠ 0 := by
        rw [← hp0_f.1]; exact (hzOf_spec p0 hp0S).2.1
      exact mul_ne_zero_iff.mp hmul
    have hct1_ne : ct1 ≠ 0 := by
      have h1 : (1 : ℝ) ≤ |(ct1 : ℝ)| := by
        rw [← hct1_eq, ← cTilde_eq_cTildeOf]
        exact ((v1_zero_case3_lattice hB ht0).1.2.2.1 (j + 1)).1
      intro h0; rw [h0] at h1; norm_num at h1
    have hct2_ne : ct2 ≠ 0 := by
      have h1 : (1 : ℝ) ≤ |(ct2 : ℝ)| := by
        rw [← hct2_eq, ← cTilde_eq_cTildeOf]
        exact ((v1_zero_case3_lattice hB ht0).1.2.2.1 (j + 2)).1
      intro h0; rw [h0] at h1; norm_num at h1
    have hM1_ne : M1 ≠ 0 := by
      have hd1 : d (j + 1) ≠ 0 := by
        rw [← hd0_eq]; exact Nat.pos_iff_ne_zero.mp (ht0.valid.d_pos (j + 1))
      exact mul_ne_zero (mul_ne_zero hd1 (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hct1_ne)))
        (pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hz_ne.2))
    have hM2_ne : M2 ≠ 0 := by
      have hd2 : d (j + 2) ≠ 0 := by
        rw [← hd0_eq]; exact Nat.pos_iff_ne_zero.mp (ht0.valid.d_pos (j + 2))
      exact mul_ne_zero (mul_ne_zero hd2 (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hct2_ne)))
        (pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hz_ne.1))
    have hM1_le : (M1 : ℝ) ≤ 8192 * B ^ 4 := by
      have h : M1 = t0.d (j + 1) * (cTildeOf t0.q (j + 1)).natAbs ^ 2 *
          (z (j + 2)).natAbs ^ 3 := by simp only [M1, hd0_eq, hct1_eq]
      rw [h]; exact caseB_M_le hB hTlb ht0 hzb0 (j + 1) (j + 2)
    have hM2_le : (M2 : ℝ) ≤ 8192 * B ^ 4 := by
      have h : M2 = t0.d (j + 2) * (cTildeOf t0.q (j + 2)).natAbs ^ 2 *
          (z (j + 1)).natAbs ^ 3 := by simp only [M2, hd0_eq, hct2_eq]
      rw [h]; exact caseB_M_le hB hTlb ht0 hzb0 (j + 2) (j + 1)
    have hS1_le : (S1.card : ℝ) ≤ ((M1.divisors ×ˢ (M2.divisors ×ˢ boxQ B)).card : ℝ) := by
      apply card_le_of_injOn S1 (M1.divisors ×ˢ (M2.divisors ×ˢ boxQ B))
        (fun p => (qssOf p.2.1 (j + 1), qssOf p.2.1 (j + 2), p.2.1 j))
      · intro p hp
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hp_f := hf1_eq p hp
        obtain ⟨t, ht, _, hqt, _⟩ := (hS p hpS).1
        have hE0 : exprE j p.1 p.2.1 z = 0 := by
          rw [← hp_f.1]; exact (hzOf_spec p hpS).2.2
        have heqZ :
            (qssOf p.2.1 (j + 1) : ℤ) * ((d (j + 2) : ℤ) * ct2 ^ 2 * (z (j + 1)) ^ 3) =
            -((qssOf p.2.1 (j + 2) : ℤ) * ((d (j + 1) : ℤ) * ct1 ^ 2 * (z (j + 2)) ^ 3)) := by
          unfold exprE at hE0
          rw [hp_f.2.1, hp_f.2.2.2.1, hp_f.2.2.2.2] at hE0
          rw [eq_neg_iff_add_eq_zero, ← hE0]
          ring
        have heqN : qssOf p.2.1 (j + 1) * M2 = qssOf p.2.1 (j + 2) * M1 := by
          have h := congrArg Int.natAbs heqZ
          simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow,
            M1, M2] using h
        have hcop : Nat.Coprime (qssOf p.2.1 (j + 1)) (qssOf p.2.1 (j + 2)) := by
          have hne : j + 1 ≠ j + 2 := by fin_cases j <;> decide
          have h := (v1_zero_case3_lattice hB ht).1.2.1 (j + 1) (j + 2) hne
          rwa [qss_eq_qssOf, qss_eq_qssOf, hqt] at h
        have hdvd1 : qssOf p.2.1 (j + 1) ∣ M1 :=
          hcop.dvd_of_dvd_mul_left ⟨M2, heqN.symm⟩
        have hdvd2 : qssOf p.2.1 (j + 2) ∣ M2 :=
          hcop.symm.dvd_of_dvd_mul_left ⟨M1, heqN⟩
        refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd1, hM1_ne⟩,
          Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd2, hM2_ne⟩, ?_⟩⟩
        rw [← hqt]
        exact mem_boxInt (by rw [← natAbs_cast_eq_abs_cast]; exact (case3_q_natAbs_lt ht j).le)
      · intro a ha b hb hab
        have ha_f := hf1_eq a ha
        have hb_f := hf1_eq b hb
        obtain ⟨ta, hta, _, hqa, _⟩ := (hS a (Finset.mem_filter.mp ha).1).1
        obtain ⟨tb, htb, _, hqb, _⟩ := (hS b (Finset.mem_filter.mp hb).1).1
        rcases Prod.mk.inj hab with ⟨hqs1, h23⟩
        rcases Prod.mk.inj h23 with ⟨hqs2, hq0_ab⟩
        have hqa1_ne : a.2.1 (j + 1) ≠ 0 := by rw [← hqa]; exact hta.valid.q_ne_zero (j + 1)
        have hqb1_ne : b.2.1 (j + 1) ≠ 0 := by rw [← hqb]; exact htb.valid.q_ne_zero (j + 1)
        have hqa2_ne : a.2.1 (j + 2) ≠ 0 := by rw [← hqa]; exact hta.valid.q_ne_zero (j + 2)
        have hqb2_ne : b.2.1 (j + 2) ≠ 0 := by rw [← hqb]; exact htb.valid.q_ne_zero (j + 2)
        have hq1_ab : a.2.1 (j + 1) = b.2.1 (j + 1) := by
          rw [q_eq_cTildeOf_mul_qssOf hqa1_ne, q_eq_cTildeOf_mul_qssOf hqb1_ne,
            ha_f.2.2.2.1, hb_f.2.2.2.1, hqs1]
        have hq2_ab : a.2.1 (j + 2) = b.2.1 (j + 2) := by
          rw [q_eq_cTildeOf_mul_qssOf hqa2_ne, q_eq_cTildeOf_mul_qssOf hqb2_ne,
            ha_f.2.2.2.2, hb_f.2.2.2.2, hqs2]
        have hq_ab : a.2.1 = b.2.1 := fin3_eq_of_cyclic j a.2.1 b.2.1 hq0_ab hq1_ab hq2_ab
        exact Prod.ext (ha_f.2.1.trans hb_f.2.1.symm)
          (Prod.ext hq_ab (ha_f.2.2.1.trans hb_f.2.2.1.symm))
    have htau1 : ((M1.divisors).card : ℝ) ≤ K_div * B ^ (0.001 : ℝ) := hK M1 hM1_le
    have htau2 : ((M2.divisors).card : ℝ) ≤ K_div * B ^ (0.001 : ℝ) := hK M2 hM2_le
    have hboxQ := card_boxQ_le hB1
    have h23 : ((M2.divisors).card : ℝ) * ((boxQ B).card : ℝ) ≤
        (K_div * B ^ (0.001 : ℝ)) * (6 * B) :=
      mul_le_mul htau2 hboxQ (Nat.cast_nonneg _) (by positivity)
    calc (S1.card : ℝ)
        ≤ ((M1.divisors ×ˢ (M2.divisors ×ˢ boxQ B)).card : ℝ) := hS1_le
      _ = ((M1.divisors).card : ℝ) * (((M2.divisors).card : ℝ) * ((boxQ B).card : ℝ)) := by
          simp only [Finset.card_product, Nat.cast_mul]
      _ ≤ (K_div * B ^ (0.001 : ℝ)) * ((K_div * B ^ (0.001 : ℝ)) * (6 * B)) :=
          mul_le_mul htau1 h23 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
      _ = 6 * K_div ^ 2 * (B ^ (0.001 : ℝ) * B ^ (0.001 : ℝ) * B ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = 6 * K_div ^ 2 * B ^ (1.002 : ℝ) := by
          rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]; norm_num
  have hB4018 : B ^ (4.018 : ℝ) ≤ B ^ (5.014 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  calc (S.card : ℝ)
      ≤ (T1.card : ℝ) * (6 * K_div ^ 2 * B ^ (1.002 : ℝ)) := hstep1
    _ ≤ (124416 * B ^ (3.016 : ℝ) * T⁻¹ ^ 3) * (6 * K_div ^ 2 * B ^ (1.002 : ℝ)) :=
        mul_le_mul_of_nonneg_right hT1_card (by positivity)
    _ = 746496 * K_div ^ 2 * (B ^ (3.016 : ℝ) * B ^ (1.002 : ℝ)) * T⁻¹ ^ 3 := by ring
    _ = 746496 * K_div ^ 2 * B ^ (4.018 : ℝ) * T⁻¹ ^ 3 := by
        rw [← Real.rpow_add hB0]; norm_num
    _ ≤ 746496 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB4018 (by positivity)) (by positivity)

private lemma card_dyadic_le {B K_div T : ℝ} (hB : 100 < B) (hKpos : 0 < K_div)
    (hK : ∀ m : ℕ, (m : ℝ) ≤ 8192 * B ^ 4 → (tau m : ℝ) ≤ K_div * B ^ (0.001 : ℝ))
    (hTlb : B ^ (0.9 : ℝ) < T) (hTub : T < 8 * B)
    (S : Finset Param)
    (hS : ∀ p ∈ S,
      (∃ t : V1ZeroTuple, IsV1ZeroCase3 B t ∧ t.d = p.1 ∧ t.q = p.2.1 ∧ v1ZeroG0 t = p.2.2) ∧
      ∃ z : Fin 3 → ℤ,
        (∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T) ∧
        (∃ a b : Fin 3, a ≠ b ∧ z a ≠ 0 ∧ z b ≠ 0) ∧
        (∀ j : Fin 3, z (j + 1) * z (j + 2) ≠ 0 →
          (qssOf p.2.1 j : ℤ) ∣ exprE j p.1 p.2.1 z)) :
    (S.card : ℝ) ≤ 6718464 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3 := by
  classical
  let SA : Fin 3 → Finset Param := fun j =>
    S.filter fun p =>
      ∃ z : Fin 3 → ℤ,
        (∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T) ∧
        (qssOf p.2.1 j : ℤ) ∣ exprE j p.1 p.2.1 z ∧
        exprE j p.1 p.2.1 z ≠ 0
  let SB : Fin 3 → Finset Param := fun j =>
    S.filter fun p =>
      ∃ z : Fin 3 → ℤ,
        (∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T) ∧
        z (j + 1) * z (j + 2) ≠ 0 ∧
        exprE j p.1 p.2.1 z = 0
  have hsub : S ⊆ Finset.univ.biUnion (fun j : Fin 3 => SA j ∪ SB j) := by
    intro p hp
    obtain ⟨_, z, hz_bd, ⟨a, b, hab, hza, hzb⟩, hzdvd⟩ := hS p hp
    obtain ⟨j, hj⟩ := fin3_exists_cyclic_of_ne hab
    have hmul : z (j + 1) * z (j + 2) ≠ 0 := by
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_ne_zero hza hzb
      · exact mul_ne_zero hzb hza
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    by_cases hE : exprE j p.1 p.2.1 z = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, z, hz_bd, hmul, hE⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp, z, hz_bd, hzdvd j hmul, hE⟩)
  have hA : ∀ j : Fin 3, ((SA j).card : ℝ) ≤ 1492992 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3 :=
    fun j => card_dyadic_caseA_le hB hKpos hK hTlb hTub j (SA j) fun p hp =>
      ⟨(hS p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
  have hB' : ∀ j : Fin 3, ((SB j).card : ℝ) ≤ 746496 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3 :=
    fun j => card_dyadic_caseB_le hB hKpos hK hTlb hTub j (SB j) fun p hp =>
      ⟨(hS p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
  have hcard : (S.card : ℝ) ≤ ∑ j : Fin 3, (((SA j).card : ℝ) + ((SB j).card : ℝ)) := by
    have h1 : S.card ≤ ∑ j : Fin 3, (SA j ∪ SB j).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have h2 : ∑ j : Fin 3, (SA j ∪ SB j).card ≤ ∑ j : Fin 3, ((SA j).card + (SB j).card) :=
      Finset.sum_le_sum fun j _ => Finset.card_union_le (SA j) (SB j)
    exact_mod_cast le_trans h1 h2
  calc (S.card : ℝ)
      ≤ ∑ j : Fin 3, (((SA j).card : ℝ) + ((SB j).card : ℝ)) := hcard
    _ ≤ ∑ _j : Fin 3,
          (1492992 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3 +
            746496 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3) :=
        Finset.sum_le_sum fun j _ => add_le_add (hA j) (hB' j)
    _ = 6718464 * K_div ^ 2 * B ^ (5.014 : ℝ) * T⁻¹ ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
        ring

/-! ### Dual first minimum lower bound -/

private lemma dualLattice_nonempty_nonzero (q2 q3 q4 : ℕ) (lam : Fin 3 → ℤ) :
    ((dualLattice (v1ZeroCongLatticeReal q2 q3 q4 (lam 0) (lam 1) (lam 2)) :
      Set (Fin 3 → ℝ)) \ {0}).Nonempty := by
  let e0 : Fin 3 → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨e0, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_dualLattice]
    rintro x ⟨u, _, rfl⟩
    refine ⟨u 0, ?_⟩
    simp [e0, dotProduct, v1ZeroIntToReal]
  · simp only [Set.mem_singleton_iff]
    intro h
    have := congrFun h 0
    simp [e0] at this

private lemma dualNorm_ge_inv_four_B {B : ℝ} (hB : 100 < B) {t : V1ZeroTuple}
    (ht : IsV1ZeroCase3 B t) (lam : Fin 3 → ℤ)
    (hcop : ∀ j : Fin 3, Nat.Coprime (lam j).natAbs (t.qss j))
    (hcong : ∀ j : Fin 3, ∀ p : ℕ, p.Prime → p ∣ t.qss j →
      Int.ModEq
        ((p : ℤ) ^
          ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
        ((t.d (j + 1) : ℤ) *
          (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
          (lam j) ^ 3)
        ((t.d (j + 2) : ℤ) *
          (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2))
    {y : Fin 3 → ℝ}
    (hy_mem : y ∈ dualLattice (v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
      (lam 0) (lam 1) (lam 2)))
    (hy_ne : y ≠ 0) :
    (4 * B)⁻¹ ≤ dualNorm (cubeK (B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ))) y := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  by_contra hlt
  have hlt' : dualNorm (cubeK (B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ))) y < 2 * (8 * B)⁻¹ := by
    have hBne : B ≠ 0 := hB0.ne'
    have heq : 2 * (8 * B)⁻¹ = (4 * B)⁻¹ := by field_simp; ring
    rw [heq]
    exact lt_of_not_ge hlt
  have hTlb : B ^ (0.9 : ℝ) < 8 * B := by
    have hle : B ^ (0.9 : ℝ) ≤ B ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
    rw [Real.rpow_one] at hle
    linarith
  obtain ⟨_, _, _, _, _, _, h8B, _, _⟩ :=
    (v1_zero_case3_lattice hB ht).2.2 lam hcop hcong y (8 * B) hy_mem hy_ne hTlb hlt'
  linarith

private lemma dualFirstMin_ge_inv_four_B {B : ℝ} (hB : 100 < B) {t : V1ZeroTuple}
    (ht : IsV1ZeroCase3 B t) (lam : Fin 3 → ℤ)
    (hcop : ∀ j : Fin 3, Nat.Coprime (lam j).natAbs (t.qss j))
    (hcong : ∀ j : Fin 3, ∀ p : ℕ, p.Prime → p ∣ t.qss j →
      Int.ModEq
        ((p : ℤ) ^
          ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
        ((t.d (j + 1) : ℤ) *
          (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
          (lam j) ^ 3)
        ((t.d (j + 2) : ℤ) *
          (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2)) :
    (4 * B)⁻¹ ≤ dualFirstMin
      (v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t) (lam 0) (lam 1) (lam 2))
      (cubeK (B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ))) := by
  unfold dualFirstMin
  apply le_csInf ((dualLattice_nonempty_nonzero _ _ _ lam).image _)
  rintro _ ⟨y, ⟨hy_mem, hy_ne⟩, rfl⟩
  exact dualNorm_ge_inv_four_B hB ht lam hcop hcong hy_mem
    (by simpa only [Set.mem_singleton_iff] using hy_ne)

private lemma dualFirstMin_lt_exists {B T : ℝ} (hB : 100 < B) {t : V1ZeroTuple}
    (ht : IsV1ZeroCase3 B t) (lam : Fin 3 → ℤ)
    (hcop : ∀ j : Fin 3, Nat.Coprime (lam j).natAbs (t.qss j))
    (hcong : ∀ j : Fin 3, ∀ p : ℕ, p.Prime → p ∣ t.qss j →
      Int.ModEq
        ((p : ℤ) ^
          ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
        ((t.d (j + 1) : ℤ) *
          (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
          (lam j) ^ 3)
        ((t.d (j + 2) : ℤ) *
          (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2))
    (hTlb : B ^ (0.9 : ℝ) < T)
    (hlt : dualFirstMin
      (v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t) (lam 0) (lam 1) (lam 2))
      (cubeK (B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ))) < 2 * T⁻¹) :
    ∃ z : Fin 3 → ℤ,
      (∀ i : Fin 3, |(z i : ℝ)| < 8 * B / T) ∧
      (∃ a b : Fin 3, a ≠ b ∧ z a ≠ 0 ∧ z b ≠ 0) ∧
      (∀ j : Fin 3, z (j + 1) * z (j + 2) ≠ 0 →
        (qssOf t.q j : ℤ) ∣ exprE j t.d t.q z) := by
  have hbdd : BddBelow (dualNorm (cubeK (B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ))) ''
      ((dualLattice (v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
        (lam 0) (lam 1) (lam 2)) : Set (Fin 3 → ℝ)) \ {0})) := by
    refine ⟨(4 * B)⁻¹, ?_⟩
    rintro _ ⟨y, ⟨hy_mem, hy_ne⟩, rfl⟩
    exact dualNorm_ge_inv_four_B hB ht lam hcop hcong hy_mem
      (by simpa only [Set.mem_singleton_iff] using hy_ne)
  obtain ⟨_, ⟨y, ⟨hy_mem, hy_ne⟩, rfl⟩, hy_lt⟩ :=
    (csInf_lt_iff hbdd ((dualLattice_nonempty_nonzero _ _ _ lam).image _)).mp hlt
  have hy_ne' : y ≠ 0 := by simpa only [Set.mem_singleton_iff] using hy_ne
  obtain ⟨z, _, _, _, _, hz_bd, _, hz_two, hz_dvd⟩ :=
    (v1_zero_case3_lattice hB ht).2.2 lam hcop hcong y T hy_mem hy_ne' hTlb hy_lt
  refine ⟨z, hz_bd, hz_two, fun j hj => ?_⟩
  have h := hz_dvd j hj
  simpa only [qss_eq_qssOf, cTilde_eq_cTildeOf, exprE] using h

/-! ### Single-lattice primitive-point bound -/

private lemma card_prim_in_lattice_le {B C_lat : ℝ} (hB : 100 < B) (hClat_pos : 0 < C_lat)
    (hClat : ∀ (Λ : Submodule ℤ (Fin 3 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
      (∀ x ∈ Λ, ∃ u : Fin 3 → ℤ, x = fun i => (u i : ℝ)) →
      ∀ (K : Set (Fin 3 → ℝ)), IsSymmConvexBody K →
      ∀ (Q : ℕ), 1 ≤ Q → Squarefree Q →
        (∀ p : ℕ, Nat.Prime p → p ∣ Q → 7 ≤ p) →
        Nat.Coprime Q (Nat.floor (latticeCovolume Λ)) →
      ∀ (F : ℕ → MvPolynomial (Fin 3) ℤ),
        (∀ (p : ℕ) [Fact (Nat.Prime p)], p ∣ Q →
          (∃ d : ℕ, (d = 2 ∨ d = 4 ∨ d = 6) ∧ MvPolynomial.IsHomogeneous (F p) d) ∧
          MvPolynomial.map (Int.castRingHom (ZMod p)) (F p) ≠ 0 ∧
          ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
            L.totalDegree = 1 →
            ¬ L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
              (MvPolynomial.map (Int.castRingHom (ZMod p)) (F p))) →
        (Set.ncard { u : Fin 3 → ℤ |
            (fun i => (u i : ℝ)) ∈ Λ ∧
            (fun i => (u i : ℝ)) ∈ K ∧
            IsPrimVec u ∧
            ∀ p : ℕ, Nat.Prime p → p ∣ Q → (p : ℤ) ∣ MvPolynomial.eval u (F p) } : ℝ) ≤
          C_lat * ((Q : ℝ) ^ 2 + (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-1 / 4 : ℝ) *
            ((if succMinima Λ K 2 ≤ 1 ∧ 1 < succMinima Λ K 3 then
                (MeasureTheory.volume K).toReal / (latticeCovolume Λ * dualFirstMin Λ K)
              else 0) +
             (if succMinima Λ K 3 ≤ 1 then
                (MeasureTheory.volume K).toReal / latticeCovolume Λ
              else 0))))
    {t : V1ZeroTuple} (ht : IsV1ZeroCase3 B t)
    {Λ : Submodule ℤ (Fin 3 → ℝ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hcov : latticeCovolume Λ = (v1ZeroQssProd t : ℝ))
    (lam : Fin 3 → ℤ)
    (hΛ : Λ = v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
      (lam 0) (lam 1) (lam 2))
    (hcop : ∀ j : Fin 3, Nat.Coprime (lam j).natAbs (t.qss j))
    (hcong : ∀ j : Fin 3, ∀ p : ℕ, p.Prime → p ∣ t.qss j →
      Int.ModEq
        ((p : ℤ) ^
          ((t.q j).natAbs.factorization p - 2 * (t.q (j + 1)).natAbs.factorization p))
        ((t.d (j + 1) : ℤ) *
          (t.q (j + 1) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2 *
          (lam j) ^ 3)
        ((t.d (j + 2) : ℤ) *
          (t.q (j + 2) / ((p : ℤ) ^ ((t.q (j + 1)).natAbs.factorization p))) ^ 2))
    {m0 M : ℕ}
    (hm0 : ∀ k : ℕ, B ^ (0.9 : ℝ) < (2 : ℝ) ^ k ↔ m0 ≤ k)
    (hM : ∀ k : ℕ, 8 * B ≤ (2 : ℝ) ^ k ↔ M ≤ k)
    (S_dyad : ℕ → Finset Param)
    (hSdyad : ∀ m ∈ Finset.Ico m0 M,
      (∃ z : Fin 3 → ℤ,
        (∀ i : Fin 3, |(z i : ℝ)| < 8 * B / (2 : ℝ) ^ m) ∧
        (∃ a b : Fin 3, a ≠ b ∧ z a ≠ 0 ∧ z b ≠ 0) ∧
        (∀ j : Fin 3, z (j + 1) * z (j + 2) ≠ 0 →
          (qssOf t.q j : ℤ) ∣ exprE j t.d t.q z)) →
      (t.d, t.q, v1ZeroG0 t) ∈ S_dyad m) :
    (Set.ncard { u : Fin 3 → ℤ |
        (fun i => (u i : ℝ)) ∈ Λ ∧
        (fun i => (u i : ℝ)) ∈ cubeK (B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ)) ∧
        IsPrimVec u } : ℝ) ≤
      C_lat * (17 * B ^ (0.930 : ℝ) +
        ∑ m ∈ Finset.Ico m0 M,
          if (t.d, t.q, v1ZeroG0 t) ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  set R : ℝ := B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ)
  have hg0_ge : (1 : ℝ) ≤ (v1ZeroG0 t : ℝ) := by exact_mod_cast case3_g0_pos ht
  have hR_pos : 0 < R := div_pos (Real.rpow_pos_of_pos hB0 _) (by linarith)
  have hInt : ∀ x ∈ Λ, ∃ u : Fin 3 → ℤ, x = fun i => (u i : ℝ) := by
    intro x hx
    rw [hΛ] at hx
    rcases hx with ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  have hcard_raw := hClat Λ hInt (cubeK R) (isSymmConvexBody_cubeK hR_pos) 1 (le_refl 1)
    squarefree_one (fun p hp hd => absurd (Nat.dvd_one.mp hd) hp.ne_one) (Nat.coprime_one_left _)
    (fun _ => 0) (by intro p hp hd; exact absurd (Nat.dvd_one.mp hd) hp.out.ne_one)
  have hset_eq :
      { u : Fin 3 → ℤ | (fun i => (u i : ℝ)) ∈ Λ ∧ (fun i => (u i : ℝ)) ∈ cubeK R ∧
          IsPrimVec u } =
      { u : Fin 3 → ℤ | (fun i => (u i : ℝ)) ∈ Λ ∧ (fun i => (u i : ℝ)) ∈ cubeK R ∧
          IsPrimVec u ∧ ∀ p : ℕ, Nat.Prime p → p ∣ 1 → (p : ℤ) ∣ MvPolynomial.eval u 0 } := by
    ext u
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ =>
        ⟨h1, h2, h3, fun p hp hd => absurd (Nat.dvd_one.mp hd) hp.ne_one⟩,
      fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩⟩
  rw [← hset_eq] at hcard_raw
  have hsm1 : smallOmega 1 = 0 := by simp [smallOmega]
  rw [hsm1, Nat.cast_one, one_pow, pow_zero, Real.one_rpow, mul_one, one_mul] at hcard_raw
  -- Volume / covolume bound
  have hvol_le : (MeasureTheory.volume (cubeK R)).toReal ≤ 8 * B ^ (3.006 : ℝ) := by
    rw [volume_cubeK_toReal hR_pos]
    have hR_le : R ≤ B ^ (1.002 : ℝ) := div_le_self (Real.rpow_nonneg hB0.le _) hg0_ge
    calc 8 * R ^ 3
        ≤ 8 * (B ^ (1.002 : ℝ)) ^ 3 := by gcongr
      _ = 8 * (B ^ (1.002 : ℝ)) ^ (3 : ℝ) := by rw [rpow_three]
      _ = 8 * B ^ (3.006 : ℝ) := by rw [← Real.rpow_mul hB0.le]; norm_num
  have hcov_ge : B ^ (2.976 : ℝ) ≤ latticeCovolume Λ := by
    rw [hcov]
    exact (v1_zero_case3_lattice hB ht).1.2.2.2.2.1
  have hvol_cov : (MeasureTheory.volume (cubeK R)).toReal / latticeCovolume Λ ≤
      8 * B ^ (0.030 : ℝ) := by
    calc (MeasureTheory.volume (cubeK R)).toReal / latticeCovolume Λ
        ≤ (8 * B ^ (3.006 : ℝ)) / B ^ (2.976 : ℝ) :=
          div_le_div₀ (by positivity) hvol_le (Real.rpow_pos_of_pos hB0 _) hcov_ge
      _ = 8 * (B ^ (3.006 : ℝ) / B ^ (2.976 : ℝ)) := by ring
      _ = 8 * B ^ (0.030 : ℝ) := by rw [← Real.rpow_sub hB0]; norm_num
  have hnu_ge : (4 * B)⁻¹ ≤ dualFirstMin Λ (cubeK R) := by
    rw [hΛ]
    exact dualFirstMin_ge_inv_four_B hB ht lam hcop hcong
  have hnu_pos : 0 < dualFirstMin Λ (cubeK R) := lt_of_lt_of_le (by positivity) hnu_ge
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico m0 M,
      if (t.d, t.q, v1ZeroG0 t) ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0 := by
    apply Finset.sum_nonneg
    intro m _
    split_ifs <;> positivity
  have hterm3 : (if succMinima Λ (cubeK R) 3 ≤ 1 then
      (MeasureTheory.volume (cubeK R)).toReal / latticeCovolume Λ else 0) ≤
      8 * B ^ (0.030 : ℝ) := by
    split_ifs
    · exact hvol_cov
    · positivity
  have hterm2 : (if succMinima Λ (cubeK R) 2 ≤ 1 ∧ 1 < succMinima Λ (cubeK R) 3 then
      (MeasureTheory.volume (cubeK R)).toReal / (latticeCovolume Λ * dualFirstMin Λ (cubeK R))
      else 0) ≤
      8 * B ^ (0.930 : ℝ) +
        ∑ m ∈ Finset.Ico m0 M,
          if (t.d, t.q, v1ZeroG0 t) ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0 := by
    split_ifs
    · rw [← div_div]
      set x := dualFirstMin Λ (cubeK R)
      rcases le_or_gt (B ^ (-0.9 : ℝ)) x with hge | hlt
      · have hmain : ((MeasureTheory.volume (cubeK R)).toReal / latticeCovolume Λ) / x ≤
            8 * B ^ (0.930 : ℝ) := by
          calc ((MeasureTheory.volume (cubeK R)).toReal / latticeCovolume Λ) / x
              ≤ (8 * B ^ (0.030 : ℝ)) / B ^ (-0.9 : ℝ) :=
                div_le_div₀ (by positivity) hvol_cov (Real.rpow_pos_of_pos hB0 _) hge
            _ = 8 * (B ^ (0.030 : ℝ) / B ^ (-0.9 : ℝ)) := by ring
            _ = 8 * B ^ (0.930 : ℝ) := by rw [← Real.rpow_sub hB0]; norm_num
        linarith
      · have hlt_inv : x < (B ^ (0.9 : ℝ))⁻¹ := by
          rwa [← Real.rpow_neg hB0.le]
        have hxinv_gt : B ^ (0.9 : ℝ) < x⁻¹ := by
          rw [← inv_inv (B ^ (0.9 : ℝ))]
          exact inv_strictAnti₀ hnu_pos hlt_inv
        have hxinv_le : x⁻¹ ≤ 4 * B := by
          rw [← inv_inv (4 * B)]
          exact inv_anti₀ (by positivity) hnu_ge
        have hex : ∃ k : ℕ, x⁻¹ ≤ (2 : ℝ) ^ k := by
          obtain ⟨k, hk⟩ := exists_two_pow_gt x⁻¹
          exact ⟨k, hk.le⟩
        let m : ℕ := Nat.find hex
        have hm_ge : x⁻¹ ≤ (2 : ℝ) ^ m := Nat.find_spec hex
        have hm_gt_B09 : B ^ (0.9 : ℝ) < (2 : ℝ) ^ m := lt_of_lt_of_le hxinv_gt hm_ge
        have hm0_le : m0 ≤ m := (hm0 m).mp hm_gt_B09
        have hm_ne0 : m ≠ 0 := by
          intro h0
          have h1lt : (1 : ℝ) < B ^ (0.9 : ℝ) :=
            Real.one_lt_rpow (by linarith) (by norm_num)
          rw [h0, pow_zero] at hm_gt_B09
          linarith
        have hm_prev : (2 : ℝ) ^ (m - 1) < x⁻¹ :=
          lt_of_not_ge (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne0) Nat.one_pos))
        have hm_lt_2xinv : (2 : ℝ) ^ m < 2 * x⁻¹ := by
          have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne0)]
          linarith
        have hm_lt_8B : (2 : ℝ) ^ m < 8 * B := by linarith
        have hm_lt_M : m < M := by
          by_contra hgeM
          have h8le : 8 * B ≤ (2 : ℝ) ^ m := (hM m).mpr (not_lt.mp hgeM)
          linarith
        have hm_mem : m ∈ Finset.Ico m0 M := Finset.mem_Ico.mpr ⟨hm0_le, hm_lt_M⟩
        have hx_lt : x < 2 * ((2 : ℝ) ^ m)⁻¹ := by
          have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          rw [← div_eq_mul_inv, lt_div_iff₀ h2m]
          have hmul := mul_lt_mul_of_pos_left hm_lt_2xinv hnu_pos
          have hrhs : x * (2 * x⁻¹) = 2 := by field_simp [hnu_pos.ne']
          linarith
        have hx_lt' : dualFirstMin
            (v1ZeroCongLatticeReal (v1ZeroQss2 t) (v1ZeroQss3 t) (v1ZeroQss4 t)
              (lam 0) (lam 1) (lam 2))
            (cubeK (B ^ (1.002 : ℝ) / (v1ZeroG0 t : ℝ))) < 2 * ((2 : ℝ) ^ m)⁻¹ := by
          rw [← hΛ]; exact hx_lt
        have hz_ex := dualFirstMin_lt_exists hB ht lam hcop hcong hm_gt_B09 hx_lt'
        have hp_mem : (t.d, t.q, v1ZeroG0 t) ∈ S_dyad m := hSdyad m hm_mem hz_ex
        have hterm_le : ((MeasureTheory.volume (cubeK R)).toReal / latticeCovolume Λ) / x ≤
            8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m := by
          rw [div_eq_mul_inv]
          exact mul_le_mul hvol_cov hm_ge (inv_nonneg.mpr hnu_pos.le) (by positivity)
        have hsingle : 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m ≤
            ∑ m' ∈ Finset.Ico m0 M,
              if (t.d, t.q, v1ZeroG0 t) ∈ S_dyad m' then
                8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m'
              else 0 := by
          have h1 := Finset.single_le_sum (f := fun m' =>
              if (t.d, t.q, v1ZeroG0 t) ∈ S_dyad m' then
                8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m'
              else 0)
            (fun m' _ => by split_ifs <;> positivity) hm_mem
          simpa only [if_pos hp_mem] using h1
        have hpos93 : 0 ≤ 8 * B ^ (0.930 : ℝ) := by positivity
        linarith
    · positivity
  have h1_le : (1 : ℝ) ≤ B ^ (0.930 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
  have h030_le : B ^ (0.030 : ℝ) ≤ B ^ (0.930 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  refine le_trans hcard_raw (mul_le_mul_of_nonneg_left ?_ hClat_pos.le)
  linarith

/-! ### Main theorem -/

theorem v1_zero_case3 :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 100 < B →
      Set.Finite {t : V1ZeroTuple | IsV1ZeroCase3 B t} ∧
        (Set.ncard {t : V1ZeroTuple | IsV1ZeroCase3 B t} : ℝ) ≤ C * B ^ (3.95 : ℝ) := by
  classical
  obtain ⟨C_lat, hClat_pos, hClat⟩ := card_prim_lattice_nl_3d
  obtain ⟨K_div, hKpos, hKall⟩ := exists_uniform_tau_bound
  refine ⟨C_lat * (3672 * K_div ^ 2 + 71663616 * K_div ^ 4), by positivity, fun B hB => ?_⟩
  have hfin := finite_v1ZeroCase3 hB
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hB0 : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hK := hKall B hB
  set S_fin : Finset V1ZeroTuple := hfin.toFinset
  let proj : V1ZeroTuple → Param := fun t => (t.d, t.q, v1ZeroG0 t)
  let P : Finset Param := S_fin.image proj
  -- Bound on P.card
  have hP_sub : P ⊆ boxD B ×ˢ (boxQ3 B ×ˢ boxG B) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht_mem, rfl⟩
    have ht : IsV1ZeroCase3 B t := by
      simpa only [S_fin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using ht_mem
    simp only [proj, Finset.mem_product, boxD, boxQ3, Fintype.mem_piFinset]
    refine ⟨fun j => mem_boxNat (ht.valid.d_pos j) (case3_d_le ht j),
      fun j => mem_boxInt (by
        rw [← natAbs_cast_eq_abs_cast]; exact (case3_q_natAbs_lt ht j).le),
      mem_boxNat (case3_g0_pos ht) (case3_g0_le ht)⟩
  have hP_card : (P.card : ℝ) ≤ 216 * B ^ (3.008 : ℝ) := by
    calc (P.card : ℝ)
        ≤ ((boxD B ×ˢ (boxQ3 B ×ˢ boxG B)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hP_sub
      _ = ((boxD B).card : ℝ) * (((boxQ3 B).card : ℝ) * ((boxG B).card : ℝ)) := by
          simp only [Finset.card_product, Nat.cast_mul]
      _ ≤ B ^ (0.006 : ℝ) * ((216 * B ^ 3) * B ^ (0.002 : ℝ)) := by
          have h1 := card_boxD_le hB0
          have h2 := card_boxQ3_le hB1
          have h3 := card_boxG_le hB0
          gcongr
      _ = 216 * (B ^ (0.006 : ℝ) * B ^ (3 : ℝ) * B ^ (0.002 : ℝ)) := by rw [rpow_three]; ring
      _ = 216 * B ^ (3.008 : ℝ) := by
          rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]; norm_num
  -- Dyadic range [m0, M)
  have hex0 : ∃ k : ℕ, B ^ (0.9 : ℝ) < (2 : ℝ) ^ k := exists_two_pow_gt (B ^ (0.9 : ℝ))
  have hexM : ∃ k : ℕ, 8 * B ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_two_pow_gt (8 * B)
    exact ⟨k, hk.le⟩
  let m0 : ℕ := Nat.find hex0
  let M : ℕ := Nat.find hexM
  have hm0_gt : B ^ (0.9 : ℝ) < (2 : ℝ) ^ m0 := Nat.find_spec hex0
  have hm0_iff : ∀ k : ℕ, B ^ (0.9 : ℝ) < (2 : ℝ) ^ k ↔ m0 ≤ k := fun k =>
    ⟨fun hk => Nat.find_min' hex0 hk, fun hk =>
      lt_of_lt_of_le hm0_gt (pow_le_pow_right₀ (by norm_num) hk)⟩
  have hM_ge : 8 * B ≤ (2 : ℝ) ^ M := Nat.find_spec hexM
  have hM_iff : ∀ k : ℕ, 8 * B ≤ (2 : ℝ) ^ k ↔ M ≤ k := fun k =>
    ⟨fun hk => Nat.find_min' hexM hk, fun hk =>
      le_trans hM_ge (pow_le_pow_right₀ (by norm_num) hk)⟩
  let S_dyad : ℕ → Finset Param := fun m =>
    P.filter fun p =>
      ∃ z : Fin 3 → ℤ,
        (∀ i : Fin 3, |(z i : ℝ)| < 8 * B / (2 : ℝ) ^ m) ∧
        (∃ a b : Fin 3, a ≠ b ∧ z a ≠ 0 ∧ z b ≠ 0) ∧
        (∀ j : Fin 3, z (j + 1) * z (j + 2) ≠ 0 →
          (qssOf p.2.1 j : ℤ) ∣ exprE j p.1 p.2.1 z)
  -- Per-fiber bound for p ∈ P
  have hfiber_bound : ∀ p ∈ P,
      ((S_fin.filter (fun t => proj t = p)).card : ℝ) ≤
        C_lat * (K_div ^ 2 * B ^ (0.002 : ℝ)) *
          (17 * B ^ (0.930 : ℝ) +
            ∑ m ∈ Finset.Ico m0 M,
              if p ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t0, ht0_mem, hproj0⟩
    have ht0 : IsV1ZeroCase3 B t0 := by
      simpa only [S_fin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using ht0_mem
    obtain ⟨L, hL_card, hL_mem, hL_ext⟩ := (v1_zero_case3_lattice hB ht0).2.1
    set F_p := S_fin.filter (fun t => proj t = p)
    set R : ℝ := B ^ (1.002 : ℝ) / (v1ZeroG0 t0 : ℝ)
    let uOf : V1ZeroTuple → (Fin 3 → ℤ) := fun t j => (t.m j : ℤ) / (v1ZeroG0 t : ℤ)
    have hu_inj : Set.InjOn uOf (F_p : Set V1ZeroTuple) := by
      intro t₁ ht₁ t₂ ht₂ hu_eq
      have hp₁ : proj t₁ = p := (Finset.mem_filter.mp ht₁).2
      have hp₂ : proj t₂ = p := (Finset.mem_filter.mp ht₂).2
      have heq : proj t₁ = proj t₂ := hp₁.trans hp₂.symm
      have hd_eq : t₁.d = t₂.d := congrArg Prod.fst heq
      have hq_eq : t₁.q = t₂.q := congrArg (fun x => x.2.1) heq
      have hg_eq : v1ZeroG0 t₁ = v1ZeroG0 t₂ := congrArg (fun x => x.2.2) heq
      have hm_eq : t₁.m = t₂.m := by
        funext j
        have hdvd₁ : (v1ZeroG0 t₁ : ℤ) ∣ (t₁.m j : ℤ) :=
          Int.natCast_dvd_natCast.mpr (case3_g0_dvd_m j)
        have hdvd₂ : (v1ZeroG0 t₂ : ℤ) ∣ (t₂.m j : ℤ) :=
          Int.natCast_dvd_natCast.mpr (case3_g0_dvd_m j)
        have hZ : (t₁.m j : ℤ) = (t₂.m j : ℤ) := by
          calc (t₁.m j : ℤ)
              = uOf t₁ j * (v1ZeroG0 t₁ : ℤ) := (Int.ediv_mul_cancel hdvd₁).symm
            _ = uOf t₂ j * (v1ZeroG0 t₂ : ℤ) := by rw [congrFun hu_eq j, hg_eq]
            _ = (t₂.m j : ℤ) := Int.ediv_mul_cancel hdvd₂
        exact Nat.cast_injective hZ
      exact toTriple_injective (Prod.ext hd_eq (Prod.ext hm_eq hq_eq))
    let U_fin : Submodule ℤ (Fin 3 → ℝ) → Finset (Fin 3 → ℤ) := fun Λ =>
      (Fintype.piFinset (fun _ : Fin 3 => boxInt R)).filter fun u =>
        (fun i => (u i : ℝ)) ∈ Λ ∧ (fun i => (u i : ℝ)) ∈ cubeK R ∧ IsPrimVec u
    have hU_sub : F_p.image uOf ⊆ L.biUnion U_fin := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨t', ht'_mem, rfl⟩
      have ht'_S : t' ∈ S_fin := (Finset.mem_filter.mp ht'_mem).1
      have ht' : IsV1ZeroCase3 B t' := by
        simpa only [S_fin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using ht'_S
      have hproj' : proj t' = proj t0 := (Finset.mem_filter.mp ht'_mem).2.trans hproj0.symm
      have hd' : t'.d = t0.d := congrArg Prod.fst hproj'
      have hq' : t'.q = t0.q := congrArg (fun x => x.2.1) hproj'
      have hg' : v1ZeroG0 t' = v1ZeroG0 t0 := congrArg (fun x => x.2.2) hproj'
      obtain ⟨hprim, Λ, hΛL, hmemΛ⟩ := hL_ext t' ht' hd' hq'
      have hcube : (fun i => (uOf t' i : ℝ)) ∈ cubeK R := by
        intro j
        have hdvd : (v1ZeroG0 t' : ℤ) ∣ (t'.m j : ℤ) :=
          Int.natCast_dvd_natCast.mpr (case3_g0_dvd_m j)
        have hmulZ : uOf t' j * (v1ZeroG0 t' : ℤ) = (t'.m j : ℤ) := Int.ediv_mul_cancel hdvd
        have hmulR : (uOf t' j : ℝ) * (v1ZeroG0 t' : ℝ) = (t'.m j : ℝ) := by
          exact_mod_cast hmulZ
        have hgpos : (0 : ℝ) < (v1ZeroG0 t' : ℝ) := by
          exact_mod_cast case3_g0_pos ht'
        have hu_eqR : (uOf t' j : ℝ) = (t'.m j : ℝ) / (v1ZeroG0 t0 : ℝ) := by
          rw [← hg', eq_div_iff hgpos.ne']
          exact hmulR
        have hm_le : (t'.m j : ℝ) ≤ B ^ (1.002 : ℝ) :=
          ((v1_zero_case3_lattice hB ht').1.1 j).2
        have hu_nn : 0 ≤ (uOf t' j : ℝ) := by
          rw [hu_eqR]; positivity
        have hu_leR : (uOf t' j : ℝ) ≤ R := by
          rw [hu_eqR]
          exact div_le_div_of_nonneg_right hm_le (by rw [← hg']; exact hgpos.le)
        exact ⟨by linarith, hu_leR⟩
      refine Finset.mem_biUnion.mpr ⟨Λ, hΛL, Finset.mem_filter.mpr ⟨?_, hmemΛ, hcube, hprim⟩⟩
      simp only [Fintype.mem_piFinset]
      intro j
      have hj := hcube j
      exact mem_boxInt (abs_le.mpr ⟨hj.1, hj.2⟩)
    have hU_card_eq : ∀ Λ : Submodule ℤ (Fin 3 → ℝ),
        ((U_fin Λ).card : ℝ) =
          (Set.ncard { u : Fin 3 → ℤ |
            (fun i => (u i : ℝ)) ∈ Λ ∧ (fun i => (u i : ℝ)) ∈ cubeK R ∧ IsPrimVec u } : ℝ) := by
      intro Λ
      have hset_eq : (U_fin Λ : Set (Fin 3 → ℤ)) =
          { u : Fin 3 → ℤ |
            (fun i => (u i : ℝ)) ∈ Λ ∧ (fun i => (u i : ℝ)) ∈ cubeK R ∧ IsPrimVec u } := by
        ext u
        simp only [Finset.mem_coe, U_fin, Finset.mem_filter, Fintype.mem_piFinset,
          Set.mem_ofPred_eq, and_iff_right_iff_imp]
        intro ⟨_, hcube, _⟩ j
        have hj := hcube j
        exact mem_boxInt (abs_le.mpr ⟨hj.1, hj.2⟩)
      rw [← hset_eq, Set.ncard_eq_toFinset_card _ (U_fin Λ).finite_toSet]
      congr 1
      congr 1
      ext u
      simp
    have hFp_le_sum : (F_p.card : ℝ) ≤ ∑ Λ ∈ L, ((U_fin Λ).card : ℝ) := by
      rw [← Finset.card_image_of_injOn hu_inj]
      exact_mod_cast le_trans (Finset.card_le_card hU_sub) Finset.card_biUnion_le
    have hΛ_bound : ∀ Λ ∈ L,
        ((U_fin Λ).card : ℝ) ≤
          C_lat * (17 * B ^ (0.930 : ℝ) +
            ∑ m ∈ Finset.Ico m0 M,
              if p ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0) := by
      intro Λ hΛL
      obtain ⟨⟨hdisc, hzlat⟩, hcov, lam, hΛeq, hcop, hcong⟩ := hL_mem Λ hΛL
      rw [hU_card_eq Λ, ← hproj0]
      exact @card_prim_in_lattice_le B C_lat hB hClat_pos hClat t0 ht0 Λ hdisc hzlat hcov lam
        hΛeq hcop hcong m0 M hm0_iff hM_iff S_dyad (fun m _ hz =>
          Finset.mem_filter.mpr ⟨by change proj t0 ∈ P; rw [hproj0]; exact hp, hz⟩)
    have hL_real : (L.card : ℝ) ≤ K_div ^ 2 * B ^ (0.002 : ℝ) :=
      le_trans (by exact_mod_cast hL_card) (three_pow_omega_qssProd_le hB hK ht0)
    have hrhs_nn : 0 ≤ C_lat * (17 * B ^ (0.930 : ℝ) +
        ∑ m ∈ Finset.Ico m0 M,
          if p ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0) := by
      apply mul_nonneg hClat_pos.le
      apply add_nonneg (by positivity)
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc (F_p.card : ℝ)
        ≤ ∑ Λ ∈ L, ((U_fin Λ).card : ℝ) := hFp_le_sum
      _ ≤ ∑ _Λ ∈ L, (C_lat * (17 * B ^ (0.930 : ℝ) +
            ∑ m ∈ Finset.Ico m0 M,
              if p ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0)) :=
          Finset.sum_le_sum hΛ_bound
      _ = (L.card : ℝ) * (C_lat * (17 * B ^ (0.930 : ℝ) +
            ∑ m ∈ Finset.Ico m0 M,
              if p ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_div ^ 2 * B ^ (0.002 : ℝ)) * (C_lat * (17 * B ^ (0.930 : ℝ) +
            ∑ m ∈ Finset.Ico m0 M,
              if p ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0)) :=
          mul_le_mul_of_nonneg_right hL_real hrhs_nn
      _ = C_lat * (K_div ^ 2 * B ^ (0.002 : ℝ)) *
            (17 * B ^ (0.930 : ℝ) +
              ∑ m ∈ Finset.Ico m0 M,
                if p ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0) := by ring
  -- Sum over p ∈ P and swap sums
  have hS_sub : S_fin ⊆ P.biUnion (fun p => S_fin.filter (fun t => proj t = p)) := by
    intro t ht
    exact Finset.mem_biUnion.mpr
      ⟨proj t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  have hS_sum : (S_fin.card : ℝ) ≤ ∑ p ∈ P, ((S_fin.filter (fun t => proj t = p)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hS_sub) Finset.card_biUnion_le
  have hswap : (∑ p ∈ P, ∑ m ∈ Finset.Ico m0 M,
      if p ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0) =
      ∑ m ∈ Finset.Ico m0 M, ((S_dyad m).card : ℝ) * (8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : P.filter (fun p => p ∈ S_dyad m) = S_dyad m := by
      ext p
      simp only [Finset.mem_filter, S_dyad, and_iff_right_iff_imp]
      exact fun h => h.1
    rw [hfilt]
  have hmain_bound : (P.card : ℝ) * (17 * B ^ (0.930 : ℝ)) ≤ 3672 * B ^ (3.938 : ℝ) := by
    calc (P.card : ℝ) * (17 * B ^ (0.930 : ℝ))
        ≤ (216 * B ^ (3.008 : ℝ)) * (17 * B ^ (0.930 : ℝ)) := by gcongr
      _ = 3672 * (B ^ (3.008 : ℝ) * B ^ (0.930 : ℝ)) := by ring
      _ = 3672 * B ^ (3.938 : ℝ) := by rw [← Real.rpow_add hB0]; norm_num
  have hSdyad_bound : ∀ m ∈ Finset.Ico m0 M,
      ((S_dyad m).card : ℝ) * (8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m) ≤
        53747712 * K_div ^ 2 * B ^ (5.044 : ℝ) * ((2 : ℝ) ^ m)⁻¹ ^ 2 := by
    intro m hm
    have hm_lb : B ^ (0.9 : ℝ) < (2 : ℝ) ^ m := (hm0_iff m).mpr (Finset.mem_Ico.mp hm).1
    have hm_ub : (2 : ℝ) ^ m < 8 * B := by
      by_contra hge
      have := (hM_iff m).mp (not_lt.mp hge)
      exact absurd (Finset.mem_Ico.mp hm).2 (not_lt.mpr this)
    have hcard := card_dyadic_le hB hKpos hK hm_lb hm_ub (S_dyad m) fun p hp => by
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      rcases Finset.mem_image.mp hpP with ⟨t, ht_mem, hpt⟩
      have ht : IsV1ZeroCase3 B t := by
        simpa only [S_fin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using ht_mem
      refine ⟨⟨t, ht, congrArg Prod.fst hpt, congrArg (fun x => x.2.1) hpt,
        congrArg (fun x => x.2.2) hpt⟩, (Finset.mem_filter.mp hp).2⟩
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    calc ((S_dyad m).card : ℝ) * (8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m)
        ≤ (6718464 * K_div ^ 2 * B ^ (5.014 : ℝ) * ((2 : ℝ) ^ m)⁻¹ ^ 3) *
            (8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m) := by gcongr
      _ = 53747712 * K_div ^ 2 * (B ^ (5.014 : ℝ) * B ^ (0.030 : ℝ)) *
            (((2 : ℝ) ^ m)⁻¹ ^ 2 * (((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m)) := by ring
      _ = 53747712 * K_div ^ 2 * B ^ (5.044 : ℝ) * ((2 : ℝ) ^ m)⁻¹ ^ 2 := by
          rw [inv_mul_cancel₀ h2m_ne, mul_one, ← Real.rpow_add hB0]; norm_num
  have hdyad_sum :
      ∑ m ∈ Finset.Ico m0 M, ((S_dyad m).card : ℝ) * (8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m) ≤
        71663616 * K_div ^ 2 * B ^ (3.244 : ℝ) := by
    have hgeom := @geom_sum_two_pow_inv_sq_le (B ^ (0.9 : ℝ))
      (Real.rpow_pos_of_pos hB0 _) m0 M hm0_gt
    calc ∑ m ∈ Finset.Ico m0 M,
          ((S_dyad m).card : ℝ) * (8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m)
        ≤ ∑ m ∈ Finset.Ico m0 M,
            (53747712 * K_div ^ 2 * B ^ (5.044 : ℝ) * ((2 : ℝ) ^ m)⁻¹ ^ 2) :=
          Finset.sum_le_sum hSdyad_bound
      _ = 53747712 * K_div ^ 2 * B ^ (5.044 : ℝ) *
            ∑ m ∈ Finset.Ico m0 M, ((2 : ℝ) ^ m)⁻¹ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 53747712 * K_div ^ 2 * B ^ (5.044 : ℝ) *
            ((4 / 3 : ℝ) * (B ^ (0.9 : ℝ))⁻¹ ^ 2) := by gcongr
      _ = 71663616 * K_div ^ 2 * (B ^ (5.044 : ℝ) * ((B ^ (0.9 : ℝ))⁻¹) ^ 2) := by ring
      _ = 71663616 * K_div ^ 2 * B ^ (3.244 : ℝ) := by
          have hinv2 : ((B ^ (0.9 : ℝ))⁻¹) ^ 2 = B ^ (-1.8 : ℝ) := by
            rw [← Real.rpow_neg hB0.le, ← rpow_two, ← Real.rpow_mul hB0.le]
            norm_num
          rw [hinv2, ← Real.rpow_add hB0]
          norm_num
  have hB3940 : B ^ (3.940 : ℝ) ≤ B ^ (3.95 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hB3246 : B ^ (3.246 : ℝ) ≤ B ^ (3.95 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  calc (S_fin.card : ℝ)
      ≤ ∑ p ∈ P, ((S_fin.filter (fun t => proj t = p)).card : ℝ) := hS_sum
    _ ≤ ∑ p ∈ P,
          (C_lat * (K_div ^ 2 * B ^ (0.002 : ℝ)) *
            (17 * B ^ (0.930 : ℝ) +
              ∑ m ∈ Finset.Ico m0 M,
                if p ∈ S_dyad m then 8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m else 0)) :=
        Finset.sum_le_sum hfiber_bound
    _ = C_lat * (K_div ^ 2 * B ^ (0.002 : ℝ)) *
          ((P.card : ℝ) * (17 * B ^ (0.930 : ℝ)) +
            ∑ m ∈ Finset.Ico m0 M,
              ((S_dyad m).card : ℝ) * (8 * B ^ (0.030 : ℝ) * (2 : ℝ) ^ m)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap]
    _ ≤ C_lat * (K_div ^ 2 * B ^ (0.002 : ℝ)) *
          (3672 * B ^ (3.938 : ℝ) + 71663616 * K_div ^ 2 * B ^ (3.244 : ℝ)) := by
        gcongr
    _ = C_lat * (3672 * K_div ^ 2 * (B ^ (0.002 : ℝ) * B ^ (3.938 : ℝ)) +
          71663616 * K_div ^ 4 * (B ^ (0.002 : ℝ) * B ^ (3.244 : ℝ))) := by ring
    _ = C_lat * (3672 * K_div ^ 2 * B ^ (3.940 : ℝ) +
          71663616 * K_div ^ 4 * B ^ (3.246 : ℝ)) := by
        rw [← Real.rpow_add hB0, ← Real.rpow_add hB0]; norm_num
    _ ≤ C_lat * (3672 * K_div ^ 2 * B ^ (3.95 : ℝ) +
          71663616 * K_div ^ 4 * B ^ (3.95 : ℝ)) := by
        gcongr
    _ = C_lat * (3672 * K_div ^ 2 + 71663616 * K_div ^ 4) * B ^ (3.95 : ℝ) := by ring

end Cl3SecondMoment
end
