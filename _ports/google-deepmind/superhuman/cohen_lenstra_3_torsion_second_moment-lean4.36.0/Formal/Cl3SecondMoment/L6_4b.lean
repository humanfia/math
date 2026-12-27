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
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_fourth_ideal
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.L3_6
import Formal.Cl3SecondMoment.L5_5a
import Formal.Cl3SecondMoment.P5_9
import Formal.Cl3SecondMoment.L6_4a
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma pow_factorization_dvd {n p : ℕ} (hp : p.Prime) :
    p ^ n.factorization p ∣ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn]
    intro q
    rw [Nat.factorization_pow, hp.factorization, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    split_ifs with hqp
    · subst hqp; exact le_rfl
    · exact Nat.zero_le _

private lemma one_le_factorization_of_prime_dvd {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hdvd : p ∣ n) : 1 ≤ n.factorization p := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  rw [Nat.factorization_mul hp.ne_zero hk, Finsupp.add_apply, hp.factorization,
    Finsupp.single_eq_same]
  omega

private lemma factorization_prod_prime_pow (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ q ∈ s, q.Prime) (p : ℕ) :
    (∏ q ∈ s, q ^ e q).factorization p = if p ∈ s then e p else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons q s hqs ih =>
    have hq : q.Prime := hs q (Finset.mem_cons_self q s)
    have hq_ne : q ^ e q ≠ 0 := pow_ne_zero _ hq.ne_zero
    have hs_ne : (∏ r ∈ s, r ^ e r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr =>
        pow_ne_zero _ (hs r (Finset.mem_cons_of_mem hr)).ne_zero
    rw [Finset.prod_cons, Nat.factorization_mul hq_ne hs_ne, Finsupp.add_apply,
      Nat.factorization_pow, hq.factorization, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply, ih (fun r hr => hs r (Finset.mem_cons_of_mem hr))]
    by_cases hpq : p = q
    · subst hpq
      simp [hqs]
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp]

private lemma factorization_prod_primes (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (p : ℕ) :
    (∏ q ∈ s, q).factorization p = if p ∈ s then 1 else 0 := by
  have h := factorization_prod_prime_pow s (fun _ => 1) hs p
  simpa using h

private lemma nat_dvd_natAbs_of_natCast_dvd {p : ℕ} {z : ℤ} (h : (p : ℤ) ∣ z) :
    p ∣ z.natAbs := by
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rwa [Int.natAbs_natCast] at h'

private lemma intCast_zmod_eq_zero_iff {p : ℕ} {a : ℤ} :
    (a : ZMod p) = 0 ↔ (p : ℤ) ∣ a := by
  constructor
  · intro h0
    rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
    · rw [Int.cast_natCast] at h0
      exact Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff n p).mp h0)
    · rw [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h0
      exact (Int.natCast_dvd_natCast.mpr ((ZMod.natCast_eq_zero_iff n p).mp h0)).neg_right
  · rintro ⟨k, rfl⟩
    simp

private lemma dvd_P1_of_mem {S : BadPrimeSpec} {q : ℕ} (hq : q ∈ S.primesP1) : q ∣ S.P1 :=
  Finset.dvd_prod_of_mem (fun x => x) hq

private lemma dvd_P2_of_mem {S : BadPrimeSpec} {q : ℕ} (hq : q ∈ S.primesP2) : q ∣ S.P2 :=
  Finset.dvd_prod_of_mem (fun x => x) hq

private lemma dvd_P2D_of_mem {S : BadPrimeSpec} {q : ℕ} (hq : q ∈ S.primesP2D) : q ∣ S.P2D :=
  Finset.dvd_prod_of_mem (fun x => x) hq

private lemma intVecToReal_natCast_zsmul (m : ℕ) (x : Fin 3 → ℤ) (i : Fin 3) :
    intVecToReal ((m : ℤ) • x) i = (m : ℝ) * (x i : ℝ) := by
  change (((m : ℤ) • x) i : ℝ) = (m : ℝ) * (x i : ℝ)
  simp [Pi.smul_apply]

private lemma zsmul_mem_refinedLattice_of_Mmid_dvd
    {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) (m : ℕ) (x : Fin 3 → ℤ)
    (hMmid : S.Mmid (q2 * q3 * q4 - v1 ^ 3) ∣ m)
    (hP1 : ∀ p, p ∈ S.primesP1 → p ∣ m ∨
      (x (S.tau p).typeP1Pair.1 = 0 ∧ x (S.tau p).typeP1Pair.2 = 0))
    (hP2 : ∀ p (hp : p ∈ S.primesP2), p ∣ m ∨
      ∑ i : Fin 3,
        (L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) * (x i : ZMod p) = 0)
    (hP2D : ∀ p, p ∈ S.primesP2D → p ∣ m ∨
      (x (S.tau p).typeP2DPair.1 = 0 ∧ x (S.tau p).typeP2DPair.2 = 0)) :
    (m : ℤ) • x ∈ L.lattice := by
  have hcast : ∀ (k : ℕ) (i : Fin 3),
      ((((m : ℤ) • x) i : ℤ) : ZMod k) = (m : ZMod k) * (x i : ZMod k) := by
    intro k i
    simp [Pi.smul_apply]
  rw [L.mem_lattice_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    dsimp only
    set k := (S.Mmid (q2 * q3 * q4 - v1 ^ 3)).factorization p
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hdvd : p ^ k ∣ m := (pow_factorization_dvd hp_prime).trans hMmid
    have hm0 : (m : ZMod (p ^ k)) = 0 := (ZMod.natCast_eq_zero_iff m (p ^ k)).mpr hdvd
    simp [hm0]
  · intro p hp
    dsimp only
    rcases hP1 p hp with hdvd | ⟨hx1, hx2⟩
    · have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hdvd
      simp [hm0]
    · simp [hx1, hx2]
  · intro p hp
    have hsum :
        (∑ i : Fin 3,
          (L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) *
            ((((m : ℤ) • x) i : ℤ) : ZMod p)) =
        (m : ZMod p) *
          ∑ i : Fin 3,
            (L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) * (x i : ZMod p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcast]
      ring
    rw [hsum]
    rcases hP2 p hp with hdvd | hzero
    · have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hdvd
      simp [hm0]
    · simp [hzero]
  · intro p hp
    dsimp only
    rcases hP2D p hp with hdvd | ⟨hx1, hx2⟩
    · have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hdvd
      simp [hm0]
    · simp [hx1, hx2]

private lemma dvd_dot_wu_of_div_smul_mem
    {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4)
    (ystar : Fin 3 → ℝ) (hy : ystar ∈ dualLattice L.realLattice)
    (wu : Fin 3 → ℤ)
    (hwu : ∀ i : Fin 3, (wu i : ℝ) = (S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℝ) * ystar i)
    {p : ℕ} (hp : p ∣ S.Mref (q2 * q3 * q4 - v1 ^ 3))
    (x : Fin 3 → ℤ)
    (hx : ((S.Mref (q2 * q3 * q4 - v1 ^ 3) / p : ℕ) : ℤ) • x ∈ L.lattice) :
    (p : ℤ) ∣ ∑ i : Fin 3, wu i * x i := by
  set Mref := S.Mref (q2 * q3 * q4 - v1 ^ 3)
  have hmem_real : intVecToReal (((Mref / p : ℕ) : ℤ) • x) ∈ L.realLattice :=
    Submodule.mem_map_of_mem hx
  obtain ⟨k, hk⟩ := mem_dualLattice.mp hy _ hmem_real
  have hMref_eq : (p : ℝ) * ((Mref / p : ℕ) : ℝ) = (Mref : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hp
  have hcast_i : ∀ i : Fin 3,
      (intVecToReal (((Mref / p : ℕ) : ℤ) • x)) i = ((Mref / p : ℕ) : ℝ) * (x i : ℝ) :=
    intVecToReal_natCast_zsmul (Mref / p) x
  have hreal_eq : (((p : ℤ) * k : ℤ) : ℝ) = ((∑ i : Fin 3, wu i * x i : ℤ) : ℝ) := by
    push_cast
    rw [← hk]
    simp only [dotProduct, hcast_i]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      (p : ℝ) * (ystar i * (((Mref / p : ℕ) : ℝ) * (x i : ℝ)))
          = ((p : ℝ) * ((Mref / p : ℕ) : ℝ)) * ystar i * (x i : ℝ) := by ring
      _ = (Mref : ℝ) * ystar i * (x i : ℝ) := by rw [hMref_eq]
      _ = (wu i : ℝ) * (x i : ℝ) := by rw [← hwu i]
  exact ⟨k, (Int.cast_injective hreal_eq).symm⟩

set_option maxHeartbeats 800000 in
theorem dual_vector_lift_mem_fourth_ideal
    {pair : Rank2Pair} {g0 : ℕ} {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (d : Rank2Datum pair)
    (hd : d.Realizes g0 S v1 q2 q3 q4)
    (L : RefinedLattice S v1 q2 q3 q4)
    (hu : d.uF ∈ L.lattice)
    (ystar : Fin 3 → ℝ)
    (hy : ystar ∈ dualLattice L.realLattice)
    (hy_ne : ystar ≠ 0)
    (hy_orth : dotProduct ystar (intVecToReal d.uF) = 0) :
    ∃ (wu : Fin 3 → ℤ) (Geff : ℕ) (w : Fin 3 → ℤ),
      (∀ i : Fin 3, (wu i : ℝ) = (S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℝ) * ystar i) ∧
      wu ≠ 0 ∧
      1 ≤ Geff ∧
      Geff * S.Plin = d.g * S.Flcm g0 ∧
      (∀ i : Fin 3, (w i : ℝ) = ((Geff : ℝ) / (S.FF g0 i : ℝ)) * (wu i : ℝ)) ∧
      w ∈ fourthIdealImage d ∧
      w ≠ 0 := by
  obtain ⟨hd_nondeg, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hd
  let S := d.badPrimeSpec
  let Mmid := S.Mmid d.M1
  let Mref := S.Mref d.M1
  have hreal : ∃ (pair' : Rank2Pair) (d' : Rank2Datum pair'),
      d'.Realizes d.g0 S d.v1 d.q2 d.q3 d.q4 := ⟨pair, d, d.realizes_self hd_nondeg⟩
  have hMmid_pos : 0 < Mmid :=
    (refined_congruence_lattices d.g0 S d.v1 d.q2 d.q3 d.q4 hreal).1.1.1
  have hMref_pos : 0 < Mref := Nat.mul_pos hMmid_pos S.Plin_pos
  obtain ⟨_, hg_val, _, hcop_g0_M1, _, _, _, _, _, _, hFF_dvd_nF, _⟩ :=
    bad_data_valid_and_local_factor d hd_nondeg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨hfourth_le_nPerp, _⟩, hnF_imp, _⟩ :=
    fourth_ideal_embedding d
  -- Nonvanishing of n_j and positivity of g
  have hn_prod : d.n2 * d.n3 * d.n4 ≠ 0 := hd_nondeg.2.2
  have hn2_ne : d.n2 ≠ 0 := fun h0 => hn_prod (by simp [h0])
  have hnF_ne : d.nF ≠ 0 := fun h0 => hn2_ne (congrFun h0 0)
  have hg_ne_zero : d.g ≠ 0 := by
    have hn2_pos : 0 < d.n2.natAbs := Int.natAbs_pos.mpr hn2_ne
    unfold Rank2Datum.g
    intro h0
    have := (Nat.gcd_eq_zero_iff.mp h0).1
    omega
  have hg_pos : 1 ≤ d.g := Nat.one_le_iff_ne_zero.mpr hg_ne_zero
  have hgcd_eq_g : Finset.gcd Finset.univ (fun i : Fin 3 => (d.nF i).natAbs) = d.g := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_univ (0 : Fin 3)))
        (Nat.dvd_gcd (Finset.gcd_dvd (Finset.mem_univ (1 : Fin 3)))
          (Finset.gcd_dvd (Finset.mem_univ (2 : Fin 3))))
    · refine Finset.dvd_gcd fun i _ => ?_
      rcases i with ⟨_ | _ | _ | n, hi⟩
      · exact Nat.gcd_dvd_left _ _
      · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
      · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
      · omega
  -- Step 1: Construct wu = Mref * ystar in Z^3 \ {0}
  have hwu_ex : ∀ i : Fin 3, ∃ k : ℤ, (k : ℝ) = (Mref : ℝ) * ystar i := by
    intro i
    let ei : Fin 3 → ℤ := fun j => if j = i then 1 else 0
    have hei_mem : (Mref : ℤ) • ei ∈ L.lattice := by
      refine zsmul_mem_refinedLattice_of_Mmid_dvd L Mref ei ⟨S.Plin, rfl⟩ ?_ ?_ ?_
      · intro p hp
        exact Or.inl ((dvd_P1_of_mem hp).trans ⟨Mmid * (S.P2 * S.P2D), by
          change Mref = S.P1 * (Mmid * (S.P2 * S.P2D))
          unfold Mref BadPrimeSpec.Mref BadPrimeSpec.Plin; ring⟩)
      · intro p hp
        exact Or.inl ((dvd_P2_of_mem hp).trans ⟨Mmid * (S.P1 * S.P2D), by
          change Mref = S.P2 * (Mmid * (S.P1 * S.P2D))
          unfold Mref BadPrimeSpec.Mref BadPrimeSpec.Plin; ring⟩)
      · intro p hp
        exact Or.inl ((dvd_P2D_of_mem hp).trans ⟨Mmid * (S.P1 * S.P2), by
          change Mref = S.P2D * (Mmid * (S.P1 * S.P2))
          unfold Mref BadPrimeSpec.Mref BadPrimeSpec.Plin; ring⟩)
    obtain ⟨k, hk⟩ := mem_dualLattice.mp hy _ (Submodule.mem_map_of_mem hei_mem)
    refine ⟨k, ?_⟩
    rw [← hk]
    have hcast_ei : ∀ j : Fin 3,
        (intVecToReal ((Mref : ℤ) • ei)) j = (Mref : ℝ) * (ei j : ℝ) :=
      intVecToReal_natCast_zsmul Mref ei
    simp only [dotProduct, hcast_ei]
    rw [Finset.sum_eq_single i]
    · simp [ei, mul_comm]
    · intro j _ hji; simp [ei, hji]
    · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
  choose wu hwu using hwu_ex
  have hwu_ne : wu ≠ 0 := by
    intro h0
    apply hy_ne
    ext i
    have hi : (0 : ℝ) = (Mref : ℝ) * ystar i := by simpa [h0] using hwu i
    have hMref_ne : (Mref : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMref_pos.ne'
    exact (mul_eq_zero.mp hi.symm).resolve_left hMref_ne
  -- Divisibility p | wu_j at P1 and P2D primes
  have hdvd_wu_P1 : ∀ p, p ∈ S.primesP1 → (p : ℤ) ∣ wu (S.tau p).typeP1Index := by
    intro p hp
    have hp_prime : p.Prime := S.prime_of_mem_primes (Finset.mem_filter.mp hp).1
    have hP1_eq : S.P1 = p * ∏ q ∈ S.primesP1.erase p, q :=
      (Finset.mul_prod_erase S.primesP1 id hp).symm
    let Q := ∏ q ∈ S.primesP1.erase p, q
    have hMref_p : Mref = p * (Mmid * (Q * S.P2 * S.P2D)) := by
      change Mmid * (S.P1 * S.P2 * S.P2D) = p * (Mmid * (Q * S.P2 * S.P2D))
      rw [hP1_eq]; ring
    have hp_dvd_Mref : p ∣ Mref := ⟨_, hMref_p⟩
    have hdiv_eq : Mref / p = Mmid * (Q * S.P2 * S.P2D) := by
      rw [hMref_p, Nat.mul_div_cancel_left _ hp_prime.pos]
    let j := (S.tau p).typeP1Index
    let ej : Fin 3 → ℤ := fun k => if k = j then 1 else 0
    have hej_mem : ((Mref / p : ℕ) : ℤ) • ej ∈ L.lattice := by
      rw [hdiv_eq]
      refine zsmul_mem_refinedLattice_of_Mmid_dvd L _ ej ⟨_, rfl⟩ ?_ ?_ ?_
      · intro q hq
        by_cases hqp : q = p
        · subst hqp
          have hspec := (Finset.mem_filter.mp hp).2.spec
          exact Or.inr ⟨if_neg hspec.2.2.2.2.2.2.2.1.symm, if_neg hspec.2.2.2.2.2.2.2.2.symm⟩
        · have hq_Q : q ∣ Q :=
            Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_erase.mpr ⟨hqp, hq⟩)
          exact Or.inl (hq_Q.trans ⟨Mmid * (S.P2 * S.P2D), by ring⟩)
      · intro q hq
        exact Or.inl ((dvd_P2_of_mem hq).trans ⟨Mmid * (Q * S.P2D), by ring⟩)
      · intro q hq
        exact Or.inl ((dvd_P2D_of_mem hq).trans ⟨Mmid * (Q * S.P2), by ring⟩)
    have hdvd := dvd_dot_wu_of_div_smul_mem L ystar hy wu hwu hp_dvd_Mref ej hej_mem
    have hsum_eq : (∑ i : Fin 3, wu i * ej i) = wu j := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij; simp [ej, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rwa [hsum_eq] at hdvd
  have hdvd_wu_P2D : ∀ p, p ∈ S.primesP2D → (p : ℤ) ∣ wu (S.tau p).typeP2DIndex := by
    intro p hp
    have hp_prime : p.Prime := S.prime_of_mem_primes (Finset.mem_filter.mp hp).1
    have hP2D_eq : S.P2D = p * ∏ q ∈ S.primesP2D.erase p, q :=
      (Finset.mul_prod_erase S.primesP2D id hp).symm
    let Q := ∏ q ∈ S.primesP2D.erase p, q
    have hMref_p : Mref = p * (Mmid * (S.P1 * S.P2 * Q)) := by
      change Mmid * (S.P1 * S.P2 * S.P2D) = p * (Mmid * (S.P1 * S.P2 * Q))
      rw [hP2D_eq]; ring
    have hp_dvd_Mref : p ∣ Mref := ⟨_, hMref_p⟩
    have hdiv_eq : Mref / p = Mmid * (S.P1 * S.P2 * Q) := by
      rw [hMref_p, Nat.mul_div_cancel_left _ hp_prime.pos]
    let j := (S.tau p).typeP2DIndex
    let ej : Fin 3 → ℤ := fun k => if k = j then 1 else 0
    have hej_mem : ((Mref / p : ℕ) : ℤ) • ej ∈ L.lattice := by
      rw [hdiv_eq]
      refine zsmul_mem_refinedLattice_of_Mmid_dvd L _ ej ⟨_, rfl⟩ ?_ ?_ ?_
      · intro q hq
        exact Or.inl ((dvd_P1_of_mem hq).trans ⟨Mmid * (S.P2 * Q), by ring⟩)
      · intro q hq
        exact Or.inl ((dvd_P2_of_mem hq).trans ⟨Mmid * (S.P1 * Q), by ring⟩)
      · intro q hq
        by_cases hqp : q = p
        · subst hqp
          have hspec := (Finset.mem_filter.mp hp).2.spec
          exact Or.inr ⟨if_neg hspec.2.2.2.2.1.symm, if_neg hspec.2.2.2.2.2.symm⟩
        · have hq_Q : q ∣ Q :=
            Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_erase.mpr ⟨hqp, hq⟩)
          exact Or.inl (hq_Q.trans ⟨Mmid * (S.P1 * S.P2), by ring⟩)
    have hdvd := dvd_dot_wu_of_div_smul_mem L ystar hy wu hwu hp_dvd_Mref ej hej_mem
    have hsum_eq : (∑ i : Fin 3, wu i * ej i) = wu j := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij; simp [ej, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rwa [hsum_eq] at hdvd
  -- Step 2: Factorizations of Plin, FF, Flcm, g, Geff, and g1
  have hP1_fac : ∀ p, S.P1.factorization p = if p ∈ S.primesP1 then 1 else 0 :=
    factorization_prod_primes S.primesP1
      (fun q hq => S.prime_of_mem_primes (Finset.mem_filter.mp hq).1)
  have hP2_fac : ∀ p, S.P2.factorization p = if p ∈ S.primesP2 then 1 else 0 :=
    factorization_prod_primes S.primesP2
      (fun q hq => S.prime_of_mem_primes (Finset.mem_filter.mp hq).1)
  have hP2D_fac : ∀ p, S.P2D.factorization p = if p ∈ S.primesP2D then 1 else 0 :=
    factorization_prod_primes S.primesP2D
      (fun q hq => S.prime_of_mem_primes (Finset.mem_filter.mp hq).1)
  have hPlin_fac : ∀ p,
      S.Plin.factorization p =
        (if p ∈ S.primesP1 then 1 else 0) +
        (if p ∈ S.primesP2 then 1 else 0) +
        (if p ∈ S.primesP2D then 1 else 0) := by
    intro p
    unfold BadPrimeSpec.Plin
    rw [Nat.factorization_mul (Nat.mul_pos S.P1_pos S.P2_pos).ne' S.P2D_pos.ne',
      Nat.factorization_mul S.P1_pos.ne' S.P2_pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, hP1_fac, hP2_fac, hP2D_fac]
  have hg0_not_dvd : ∀ p ∈ S.primes, ¬ p ∣ d.g0 := by
    intro p hp hdvd
    have hp_pf : p ∈ d.M1.natAbs.primeFactors := by
      have hp' : p ∈ d.badPrimes := by simpa [S] using hp
      exact (Finset.mem_filter.mp hp').1
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_pf).1
    have hp_M1 : p ∣ d.M1.natAbs := (Nat.mem_primeFactors.mp hp_pf).2.1
    have hp_one : p ∣ 1 := hcop_g0_M1.gcd_eq_one ▸ Nat.dvd_gcd hdvd hp_M1
    exact hp_prime.not_dvd_one hp_one
  have hg0_ne_zero : d.g0 ≠ 0 := Nat.one_le_iff_ne_zero.mp d.g0_pos
  have hFF_pos : ∀ i : Fin 3, 1 ≤ d.FF i := S.FF_pos d.g0_pos
  have hFF_ne_zero : ∀ i : Fin 3, d.FF i ≠ 0 := fun i => Nat.one_le_iff_ne_zero.mp (hFF_pos i)
  have hFF_fac_bad : ∀ (p : ℕ), p ∈ S.primes → ∀ i : Fin 3,
      (d.FF i).factorization p = (S.tau p).fF i + (S.tau p).extra := by
    intro p hp i
    change (S.FF d.g0 i).factorization p = (S.tau p).fF i + (S.tau p).extra
    rw [S.FF_eq]
    have hprod_ne : (∏ q ∈ S.primes, q ^ ((S.tau q).fF i + (S.tau q).extra)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq =>
        pow_ne_zero _ (S.prime_of_mem_primes hq).ne_zero
    rw [Nat.factorization_mul hg0_ne_zero hprod_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hg0_not_dvd p hp), zero_add,
      factorization_prod_prime_pow S.primes _ (fun q hq => S.prime_of_mem_primes hq), if_pos hp]
  have hFlcm_ne_zero : d.Flcm ≠ 0 :=
    Nat.lcm_ne_zero (hFF_ne_zero 0) (Nat.lcm_ne_zero (hFF_ne_zero 1) (hFF_ne_zero 2))
  have hFlcm_pos : 1 ≤ d.Flcm := Nat.one_le_iff_ne_zero.mpr hFlcm_ne_zero
  have hFlcm_fac : ∀ p,
      d.Flcm.factorization p =
        max (d.F2.factorization p) (max (d.F3.factorization p) (d.F4.factorization p)) := by
    intro p
    unfold Rank2Datum.Flcm BadPrimeSpec.Flcm
    have h2 : S.F2 d.g0 ≠ 0 := hFF_ne_zero 0
    have h3 : S.F3 d.g0 ≠ 0 := hFF_ne_zero 1
    have h4 : S.F4 d.g0 ≠ 0 := hFF_ne_zero 2
    rw [Nat.factorization_lcm h2 (Nat.lcm_ne_zero h3 h4), Nat.factorization_lcm h3 h4,
      Finsupp.sup_apply, Finsupp.sup_apply]
    rfl
  have hFlcm_fac_bad : ∀ p, p ∈ S.primes →
      d.Flcm.factorization p =
        max ((S.tau p).f2 + (S.tau p).extra)
          (max ((S.tau p).f3 + (S.tau p).extra) ((S.tau p).f4 + (S.tau p).extra)) := by
    intro p hp
    rw [hFlcm_fac, ← Rank2Datum.FF_zero, ← Rank2Datum.FF_one, ← Rank2Datum.FF_two,
      hFF_fac_bad p hp 0, hFF_fac_bad p hp 1, hFF_fac_bad p hp 2]
    rfl
  have hPlin_dvd : S.Plin ∣ d.g * d.Flcm := by
    have hgFlcm_ne : d.g * d.Flcm ≠ 0 := mul_ne_zero hg_ne_zero hFlcm_ne_zero
    rw [← Nat.factorization_le_iff_dvd S.Plin_pos.ne' hgFlcm_ne]
    intro p
    rw [Nat.factorization_mul hg_ne_zero hFlcm_ne_zero, Finsupp.add_apply, hPlin_fac]
    have hd12 := Finset.disjoint_left.mp S.disjoint_primesP1_primesP2
    have hd1d := Finset.disjoint_left.mp S.disjoint_primesP1_primesP2D
    have hd2d := Finset.disjoint_left.mp S.disjoint_primesP2_primesP2D
    by_cases hp1 : p ∈ S.primesP1
    · have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hp1).1
      have htype := (Finset.mem_filter.mp hp1).2
      rw [if_pos hp1, if_neg (hd12 hp1), if_neg (hd1d hp1), hg_val p hp_mem,
        hFlcm_fac_bad p hp_mem]
      rcases htype with ⟨_, _, _, hex, hf | hf | hf⟩ <;> omega
    · by_cases hp2 : p ∈ S.primesP2
      · have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hp2).1
        have htype := (Finset.mem_filter.mp hp2).2
        rw [if_neg hp1, if_pos hp2, if_neg (hd2d hp2), hg_val p hp_mem, hFlcm_fac_bad p hp_mem,
          htype.2]
        decide
      · by_cases hpd : p ∈ S.primesP2D
        · have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hpd).1
          have htype := (Finset.mem_filter.mp hpd).2
          rw [if_neg hp1, if_neg hp2, if_pos hpd, hg_val p hp_mem, hFlcm_fac_bad p hp_mem]
          rcases htype with ⟨_, _, _, hex, _, _, _, hf | hf | hf⟩ <;> omega
        · rw [if_neg hp1, if_neg hp2, if_neg hpd]
          omega
  let Geff : ℕ := (d.g * d.Flcm) / S.Plin
  have hGeff_eq : Geff * S.Plin = d.g * d.Flcm := Nat.div_mul_cancel hPlin_dvd
  have hGeff_ne_zero : Geff ≠ 0 := by
    intro h0
    have hmul0 : Geff * S.Plin = 0 := by rw [h0, zero_mul]
    exact mul_ne_zero hg_ne_zero hFlcm_ne_zero (hGeff_eq.symm.trans hmul0)
  have hGeff_pos : 1 ≤ Geff := Nat.one_le_iff_ne_zero.mpr hGeff_ne_zero
  have hGeff_fac : ∀ p,
      Geff.factorization p + S.Plin.factorization p =
        d.g.factorization p + d.Flcm.factorization p := by
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) hGeff_eq
    rwa [Nat.factorization_mul hGeff_ne_zero S.Plin_pos.ne',
      Nat.factorization_mul hg_ne_zero hFlcm_ne_zero, Finsupp.add_apply, Finsupp.add_apply] at h
  -- Factoring g = P2 * g1 with gcd(P2, g1) = 1
  have hP2_dvd_g : S.P2 ∣ d.g := by
    rw [← Nat.factorization_le_iff_dvd S.P2_pos.ne' hg_ne_zero]
    intro p
    rw [hP2_fac]
    split_ifs with hp2
    · have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hp2).1
      have htype := (Finset.mem_filter.mp hp2).2
      rw [hg_val p hp_mem, htype.2]
      decide
    · exact Nat.zero_le _
  let g1 : ℕ := d.g / S.P2
  have hg1_mul : S.P2 * g1 = d.g := Nat.mul_div_cancel' hP2_dvd_g
  have hg1_ne_zero : g1 ≠ 0 := by
    intro h0
    have hmul0 : S.P2 * g1 = 0 := by rw [h0, mul_zero]
    exact hg_ne_zero (hg1_mul.symm.trans hmul0)
  have hg1_pos : 1 ≤ g1 := Nat.one_le_iff_ne_zero.mpr hg1_ne_zero
  have hg1_fac : ∀ p,
      g1.factorization p = d.g.factorization p - (if p ∈ S.primesP2 then 1 else 0) := by
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) hg1_mul
    rw [Nat.factorization_mul S.P2_pos.ne' hg1_ne_zero, Finsupp.add_apply, hP2_fac] at h
    omega
  have hg1_not_dvd_of_P2 : ∀ p, p ∈ S.primesP2 → ¬ p ∣ g1 := by
    intro p hp2 hdvd
    have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hp2).1
    have hp_prime : p.Prime := S.prime_of_mem_primes hp_mem
    have htype := (Finset.mem_filter.mp hp2).2
    have h1 : 1 ≤ g1.factorization p :=
      one_le_factorization_of_prime_dvd hp_prime hg1_ne_zero hdvd
    have h0 : g1.factorization p = 0 := by
      rw [hg1_fac, if_pos hp2, hg_val p hp_mem, htype.2]
      decide
    omega
  have hcop_P2_g1 : Nat.Coprime S.P2 g1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd S.P2 g1).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne
    have hp_gcd : p ∣ Nat.gcd S.P2 g1 := Nat.minFac_dvd _
    have hp_P2 : p ∣ S.P2 := hp_gcd.trans (Nat.gcd_dvd_left _ _)
    have hp_g1 : p ∣ g1 := hp_gcd.trans (Nat.gcd_dvd_right _ _)
    have hp_fac : 1 ≤ S.P2.factorization p :=
      one_le_factorization_of_prime_dvd hp_prime S.P2_pos.ne' hp_P2
    rw [hP2_fac] at hp_fac
    split_ifs at hp_fac with hp_mem2
    · exact hg1_not_dvd_of_P2 p hp_mem2 hp_g1
    · omega
  -- Unified divisibility: (FF i * g1) | Geff * wu i for all i : Fin 3
  have hFF_dvd_Flcm : ∀ i : Fin 3, d.FF i ∣ d.Flcm := by
    intro i
    unfold Rank2Datum.Flcm BadPrimeSpec.Flcm
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · exact Nat.dvd_lcm_left _ _
    · exact (Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)
    · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)
    · omega
  have hw_div_ex : ∀ i : Fin 3, ∃ q : ℤ,
      (Geff : ℤ) * wu i = ((d.FF i * g1 : ℕ) : ℤ) * q := by
    intro i
    by_cases hwui : wu i = 0
    · exact ⟨0, by simp [hwui]⟩
    · have hdvd_nat : d.FF i * g1 ∣ Geff * (wu i).natAbs := by
        have hFFg1_ne : d.FF i * g1 ≠ 0 := mul_ne_zero (hFF_ne_zero i) hg1_ne_zero
        have hGwu_ne : Geff * (wu i).natAbs ≠ 0 :=
          mul_ne_zero hGeff_ne_zero (Int.natAbs_ne_zero.mpr hwui)
        rw [← Nat.factorization_le_iff_dvd hFFg1_ne hGwu_ne]
        intro p
        rw [Nat.factorization_mul (hFF_ne_zero i) hg1_ne_zero,
          Nat.factorization_mul hGeff_ne_zero (Int.natAbs_ne_zero.mpr hwui),
          Finsupp.add_apply, Finsupp.add_apply]
        have hGeff_p := hGeff_fac p
        rw [hPlin_fac] at hGeff_p
        have hd12 := Finset.disjoint_left.mp S.disjoint_primesP1_primesP2
        have hd1d := Finset.disjoint_left.mp S.disjoint_primesP1_primesP2D
        have hd2d := Finset.disjoint_left.mp S.disjoint_primesP2_primesP2D
        by_cases hp1 : p ∈ S.primesP1
        · have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hp1).1
          have hp_prime : p.Prime := S.prime_of_mem_primes hp_mem
          have htype := (Finset.mem_filter.mp hp1).2
          rw [if_pos hp1, if_neg (hd12 hp1), if_neg (hd1d hp1), hg_val p hp_mem,
            hFlcm_fac_bad p hp_mem] at hGeff_p
          rw [hFF_fac_bad p hp_mem i, hg1_fac p, if_neg (hd12 hp1), hg_val p hp_mem]
          by_cases hij : i = (S.tau p).typeP1Index
          · subst hij
            have hdvd_p : p ∣ (wu (S.tau p).typeP1Index).natAbs :=
              nat_dvd_natAbs_of_natCast_dvd (hdvd_wu_P1 p hp1)
            have h1 : 1 ≤ (wu (S.tau p).typeP1Index).natAbs.factorization p :=
              one_le_factorization_of_prime_dvd hp_prime (Int.natAbs_ne_zero.mpr hwui) hdvd_p
            have hf_eq : (S.tau p).fF (S.tau p).typeP1Index = 1 := htype.spec.2.1
            rw [hf_eq]
            rcases htype with ⟨_, _, _, hex, hf | hf | hf⟩ <;>
              (dsimp only [S] at h1 hGeff_p hex hf ⊢; omega)
          · rcases htype with ⟨_, _, _, hex, hf | hf | hf⟩ <;>
              (fin_cases i <;> simp [LocalType.typeP1Index, hf] at hij ⊢ <;> omega)
        · by_cases hp2 : p ∈ S.primesP2
          · have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hp2).1
            have htype := (Finset.mem_filter.mp hp2).2
            rw [if_neg hp1, if_pos hp2, if_neg (hd2d hp2), hg_val p hp_mem,
              hFlcm_fac_bad p hp_mem, htype.2] at hGeff_p
            rw [hFF_fac_bad p hp_mem i, hg1_fac p, if_pos hp2, hg_val p hp_mem, htype.2]
            fin_cases i <;> (dsimp at hGeff_p ⊢; omega)
          · by_cases hpd : p ∈ S.primesP2D
            · have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hpd).1
              have hp_prime : p.Prime := S.prime_of_mem_primes hp_mem
              have htype := (Finset.mem_filter.mp hpd).2
              rw [if_neg hp1, if_neg hp2, if_pos hpd, hg_val p hp_mem,
                hFlcm_fac_bad p hp_mem] at hGeff_p
              rw [hFF_fac_bad p hp_mem i, hg1_fac p, if_neg hp2, hg_val p hp_mem]
              by_cases hij : i = (S.tau p).typeP2DIndex
              · subst hij
                have hdvd_p : p ∣ (wu (S.tau p).typeP2DIndex).natAbs :=
                  nat_dvd_natAbs_of_natCast_dvd (hdvd_wu_P2D p hpd)
                have h1 : 1 ≤ (wu (S.tau p).typeP2DIndex).natAbs.factorization p :=
                  one_le_factorization_of_prime_dvd hp_prime (Int.natAbs_ne_zero.mpr hwui) hdvd_p
                have hf_eq : (S.tau p).fF (S.tau p).typeP2DIndex = 2 := htype.spec.1
                rw [hf_eq]
                rcases htype with ⟨_, _, _, hex, _, _, _, hf | hf | hf⟩ <;>
                  (dsimp only [S] at h1 hGeff_p hex hf ⊢; omega)
              · rcases htype with ⟨_, _, _, hex, _, _, _, hf | hf | hf⟩ <;>
                  (fin_cases i <;> simp [LocalType.typeP2DIndex, hf] at hij ⊢ <;> omega)
            · rw [if_neg hp1, if_neg hp2, if_neg hpd] at hGeff_p
              rw [hg1_fac p, if_neg hp2]
              have hFF_le : (d.FF i).factorization p ≤ d.Flcm.factorization p :=
                (Nat.factorization_le_iff_dvd (hFF_ne_zero i) hFlcm_ne_zero).mpr
                  (hFF_dvd_Flcm i) p
              omega
      have hdvd_int : ((d.FF i * g1 : ℕ) : ℤ) ∣ (Geff : ℤ) * wu i := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
        exact hdvd_nat
      exact hdvd_int
  choose q_vec hq_vec using hw_div_ex
  let w : Fin 3 → ℤ := fun i => (g1 : ℤ) * q_vec i
  have hw_mul : ∀ i : Fin 3, (d.FF i : ℤ) * w i = (Geff : ℤ) * wu i := by
    intro i
    calc
      (d.FF i : ℤ) * w i = ((d.FF i * g1 : ℕ) : ℤ) * q_vec i := by push_cast; ring
      _ = (Geff : ℤ) * wu i := (hq_vec i).symm
  have hg1_dvd_w : ∀ i : Fin 3, (g1 : ℤ) ∣ w i := fun i => ⟨q_vec i, rfl⟩
  have hw_real : ∀ i : Fin 3, (w i : ℝ) = ((Geff : ℝ) / (d.FF i : ℝ)) * (wu i : ℝ) := by
    intro i
    have hFF_ne : (d.FF i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hFF_ne_zero i)
    have hcast : (d.FF i : ℝ) * (w i : ℝ) = (Geff : ℝ) * (wu i : ℝ) := by
      exact_mod_cast hw_mul i
    rw [div_mul_eq_mul_div, eq_div_iff hFF_ne, mul_comm (w i : ℝ), hcast]
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hwu_ne
    ext i
    have hi : (0 : ℤ) = (Geff : ℤ) * wu i := by simpa [h0] using hw_mul i
    have hG_ne : (Geff : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hGeff_ne_zero
    exact (mul_eq_zero.mp hi.symm).resolve_left hG_ne
  -- Step 3: Orthogonality w ∈ nPerpLattice d
  have hw_nPerp : w ∈ nPerpLattice d := by
    rw [mem_nPerpLattice_iff_sum]
    apply Int.cast_injective (α := ℝ)
    push_cast
    have hnF_eq : ∀ i : Fin 3, d.nF i = (d.FF i : ℤ) * d.uF i := by
      intro i
      rcases hFF_dvd_nF i with ⟨k, hk⟩
      have hFF_ne : (d.FF i : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (hFF_ne_zero i)
      unfold Rank2Datum.uF
      rw [hk, Int.mul_ediv_cancel_left _ hFF_ne]
    have hsum : (∑ i : Fin 3, (w i : ℝ) * (d.nF i : ℝ)) =
        (Geff : ℝ) * (Mref : ℝ) * dotProduct ystar (intVecToReal d.uF) := by
      simp only [dotProduct, intVecToReal, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hFF_ne : (d.FF i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hFF_ne_zero i)
      have hnF_r : (d.nF i : ℝ) = (d.FF i : ℝ) * (d.uF i : ℝ) := by exact_mod_cast hnF_eq i
      rw [hw_real i, hnF_r, hwu i]
      field_simp [hFF_ne]
    rw [hsum, hy_orth, mul_zero]
  -- Step 4: Local alignment modulo p for each p ∈ S.primesP2
  have hP2_local : ∀ p (hp : p ∈ S.primesP2),
      ∃ wp ∈ fourthIdealImage d, ∀ i : Fin 3, (wp i : ZMod p) = (w i : ZMod p) := by
    intro p hp
    have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hp).1
    have hp_prime : p.Prime := S.prime_of_mem_primes hp_mem
    have : Fact p.Prime := ⟨hp_prime⟩
    let ctilde : Fin 3 → ZMod p :=
      fun i => (L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p)
    have hFFp_ne : ∀ i : Fin 3, (S.FFPrimeTo p i : ZMod p) ≠ 0 := by
      intro i h0
      exact S.not_dvd_FFPrimeTo hp_prime i ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    have hct_ne : ∀ i : Fin 3, ctilde i ≠ 0 :=
      fun i => mul_ne_zero (Units.ne_zero _) (hFFp_ne i)
    have hP2_eq : S.P2 = p * ∏ q ∈ S.primesP2.erase p, q :=
      (Finset.mul_prod_erase S.primesP2 id hp).symm
    let Q := ∏ q ∈ S.primesP2.erase p, q
    have hMref_p : Mref = p * (Mmid * (S.P1 * Q * S.P2D)) := by
      change Mmid * (S.P1 * S.P2 * S.P2D) = p * (Mmid * (S.P1 * Q * S.P2D))
      rw [hP2_eq]; ring
    have hp_dvd_Mref : p ∣ Mref := ⟨_, hMref_p⟩
    have hdiv_eq : Mref / p = Mmid * (S.P1 * Q * S.P2D) := by
      rw [hMref_p, Nat.mul_div_cancel_left _ hp_prime.pos]
    have hwu_orth : ∀ z : Fin 3 → ZMod p,
        (∑ i : Fin 3, ctilde i * z i) = 0 →
        (∑ i : Fin 3, (wu i : ZMod p) * z i) = 0 := by
      intro z hz
      let x : Fin 3 → ℤ := fun i => (z i).val
      have hx_cast : ∀ i : Fin 3, (x i : ZMod p) = z i := by
        intro i; simp [x]
      have hx_mem : ((Mref / p : ℕ) : ℤ) • x ∈ L.lattice := by
        rw [hdiv_eq]
        refine zsmul_mem_refinedLattice_of_Mmid_dvd L _ x ⟨_, rfl⟩ ?_ ?_ ?_
        · intro q hq
          exact Or.inl ((dvd_P1_of_mem hq).trans ⟨Mmid * (Q * S.P2D), by ring⟩)
        · intro q hq
          by_cases hqp : q = p
          · subst hqp
            refine Or.inr ?_
            simpa only [ctilde, hx_cast] using hz
          · have hq_Q : q ∣ Q :=
              Finset.dvd_prod_of_mem (fun r => r) (Finset.mem_erase.mpr ⟨hqp, hq⟩)
            exact Or.inl (hq_Q.trans ⟨Mmid * (S.P1 * S.P2D), by ring⟩)
        · intro q hq
          exact Or.inl ((dvd_P2D_of_mem hq).trans ⟨Mmid * (S.P1 * Q), by ring⟩)
      have hdvd := dvd_dot_wu_of_div_smul_mem L ystar hy wu hwu hp_dvd_Mref x hx_mem
      have h0 : ((∑ i : Fin 3, wu i * x i : ℤ) : ZMod p) = 0 :=
        intCast_zmod_eq_zero_iff.mpr hdvd
      simpa only [Int.cast_sum, Int.cast_mul, hx_cast] using h0
    have hrel1 : (wu 1 : ZMod p) * ctilde 0 = (wu 0 : ZMod p) * ctilde 1 := by
      let z1 : Fin 3 → ZMod p :=
        fun i => if i = 0 then ctilde 1 else if i = 1 then -ctilde 0 else 0
      have hz1 : (∑ i : Fin 3, ctilde i * z1 i) = 0 := by
        rw [Fin.sum_univ_three]
        have h0 : z1 0 = ctilde 1 := rfl
        have h1 : z1 1 = -ctilde 0 := rfl
        have h2 : z1 2 = 0 := rfl
        rw [h0, h1, h2]; ring
      have h := hwu_orth z1 hz1
      rw [Fin.sum_univ_three] at h
      have h0 : z1 0 = ctilde 1 := rfl
      have h1 : z1 1 = -ctilde 0 := rfl
      have h2 : z1 2 = 0 := rfl
      rw [h0, h1, h2] at h
      linear_combination -h
    have hrel2 : (wu 2 : ZMod p) * ctilde 0 = (wu 0 : ZMod p) * ctilde 2 := by
      let z2 : Fin 3 → ZMod p :=
        fun i => if i = 0 then ctilde 2 else if i = 1 then 0 else -ctilde 0
      have hz2 : (∑ i : Fin 3, ctilde i * z2 i) = 0 := by
        rw [Fin.sum_univ_three]
        have h0 : z2 0 = ctilde 2 := rfl
        have h1 : z2 1 = 0 := rfl
        have h2 : z2 2 = -ctilde 0 := rfl
        rw [h0, h1, h2]; ring
      have h := hwu_orth z2 hz2
      rw [Fin.sum_univ_three] at h
      have h0 : z2 0 = ctilde 2 := rfl
      have h1 : z2 1 = 0 := rfl
      have h2 : z2 2 = -ctilde 0 := rfl
      rw [h0, h1, h2] at h
      linear_combination -h
    let α : ZMod p := (wu 0 : ZMod p) * (ctilde 0)⁻¹
    have hwu_prop : ∀ i : Fin 3, (wu i : ZMod p) = α * ctilde i := by
      intro i
      have hct0 : ctilde 0 ≠ 0 := hct_ne 0
      have hmul : (wu i : ZMod p) * ctilde 0 = (wu 0 : ZMod p) * ctilde i := by
        rcases i with ⟨_ | _ | _ | n, hi⟩
        · rfl
        · exact hrel1
        · exact hrel2
        · omega
      calc
        (wu i : ZMod p) = ((wu i : ZMod p) * ctilde 0) * (ctilde 0)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hct0, mul_one]
        _ = ((wu 0 : ZMod p) * ctilde i) * (ctilde 0)⁻¹ := by rw [hmul]
        _ = α * ctilde i := by dsimp [α]; ring
    have hp_Geff : p ∣ Geff := by
      by_contra hndvd
      have h0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      have hGeff_p := hGeff_fac p
      have hd12 := Finset.disjoint_left.mp S.disjoint_primesP1_primesP2
      have hd2d := Finset.disjoint_left.mp S.disjoint_primesP2_primesP2D
      have htype := (Finset.mem_filter.mp hp).2
      rw [h0, zero_add, hPlin_fac, if_neg (fun h1 => hd12 h1 hp), if_pos hp,
        if_neg (hd2d hp), hg_val p hp_mem, hFlcm_fac_bad p hp_mem, htype.2] at hGeff_p
      dsimp at hGeff_p
      omega
    let Geff' := Geff / p
    have hGeff_p_eq : Geff = p * Geff' := (Nat.mul_div_cancel' hp_Geff).symm
    have hg0_ne : (d.g0 : ZMod p) ≠ 0 := by
      intro h0
      exact hg0_not_dvd p hp_mem ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    let β : ZMod p := (d.g0 : ZMod p)⁻¹ * (Geff' : ZMod p) * α
    have hw_prop : ∀ i : Fin 3, (w i : ZMod p) = β * (L.cP2 p hp i : ZMod p) := by
      intro i
      have hFF_p_eq : d.FF i = p * (d.g0 * S.FFPrimeTo p i) := by
        change S.FF d.g0 i = p * (d.g0 * S.FFPrimeTo p i)
        have h1 : S.FF d.g0 i = d.g0 * S.FF 1 i := by
          rw [S.FF_eq d.g0 i, S.FF_eq 1 i, one_mul]
        rw [h1, S.FF_one_eq_p_mul_FFPrimeTo_of_mem_primesP2 hp i]
        ring
      have hmul_int : ((d.g0 * S.FFPrimeTo p i : ℕ) : ℤ) * w i = (Geff' : ℤ) * wu i := by
        have hp_int_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        apply mul_left_cancel₀ hp_int_ne
        calc
          (p : ℤ) * (((d.g0 * S.FFPrimeTo p i : ℕ) : ℤ) * w i)
              = (d.FF i : ℤ) * w i := by rw [hFF_p_eq]; push_cast; ring
          _ = (Geff : ℤ) * wu i := hw_mul i
          _ = (p : ℤ) * ((Geff' : ℤ) * wu i) := by
                have hG : (Geff : ℤ) = (p : ℤ) * (Geff' : ℤ) := by exact_mod_cast hGeff_p_eq
                linear_combination wu i * hG
      have hmod :
          ((d.g0 : ZMod p) * (w i : ZMod p)) * (S.FFPrimeTo p i : ZMod p) =
          ((Geff' : ZMod p) * α * (L.cP2 p hp i : ZMod p)) * (S.FFPrimeTo p i : ZMod p) := by
        have hcast := congrArg (Int.cast : ℤ → ZMod p) hmul_int
        simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hwu_prop i, ctilde] at hcast
        linear_combination hcast
      have hmod' := mul_right_cancel₀ (hFFp_ne i) hmod
      calc
        (w i : ZMod p) = (d.g0 : ZMod p)⁻¹ * ((d.g0 : ZMod p) * (w i : ZMod p)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hg0_ne, one_mul]
        _ = (d.g0 : ZMod p)⁻¹ * ((Geff' : ZMod p) * α * (L.cP2 p hp i : ZMod p)) := by
          rw [hmod']
        _ = β * (L.cP2 p hp i : ZMod p) := by dsimp [β]; ring
    have hmem_span :
        (fun i : Fin 3 => (w i : ZMod p)) ∈
          (Submodule.span (ZMod p)
            ({fun i : Fin 3 => (L.cP2 p hp i : ZMod p)} : Set (Fin 3 → ZMod p)) :
            Set (Fin 3 → ZMod p)) := by
      have hw_smul :
          (fun i : Fin 3 => (w i : ZMod p)) =
            β • (fun i : Fin 3 => (L.cP2 p hp i : ZMod p)) := by
        ext i; exact hw_prop i
      rw [hw_smul]
      exact Submodule.smul_mem _ β (Submodule.subset_span (Set.mem_singleton _))
    rw [← (family2_theta3_unique hd_nondeg hp).2 L hu] at hmem_span
    rcases hmem_span with ⟨wp, hwp_mem, hwp_eq⟩
    exact ⟨wp, hwp_mem, fun i => congrFun hwp_eq i⟩
  -- Step 5: CRT lift in fourthIdealImage d and conclusion via L3_6
  choose wp hwp_mem hwp_mod using hP2_local
  let Mp : ℕ → ℕ := fun p => g1 * ∏ q ∈ S.primesP2.erase p, q
  let cp : ℕ → ℤ := fun p => (((Mp p : ZMod p)⁻¹.val : ℕ) : ℤ) * (Mp p : ℤ)
  let wcrt : Fin 3 → ℤ := ∑ p ∈ S.primesP2.attach, cp p.1 • wp p.1 p.2
  have hwcrt_mem : wcrt ∈ fourthIdealImage d :=
    sum_mem fun p _ => zsmul_mem (hwp_mem p.1 p.2) (cp p.1)
  have hwcrt_apply : ∀ i : Fin 3, wcrt i = ∑ p ∈ S.primesP2.attach, cp p.1 * wp p.1 p.2 i := by
    intro i
    dsimp only [wcrt]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Pi.smul_apply]
  have hg1_dvd_diff : ∀ i : Fin 3, (g1 : ℤ) ∣ (w i - wcrt i) := by
    intro i
    refine dvd_sub (hg1_dvd_w i) ?_
    rw [hwcrt_apply i]
    refine Finset.dvd_sum fun p _ => ?_
    have hg1_Mp : (g1 : ℤ) ∣ (Mp p.1 : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_right _ _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg1_Mp _) _
  have hP2_dvd_diff : ∀ i : Fin 3, (S.P2 : ℤ) ∣ (w i - wcrt i) := by
    intro i
    have hdvd_p : ∀ p₀ (hp₀ : p₀ ∈ S.primesP2), (p₀ : ℤ) ∣ (w i - wcrt i) := by
      intro p₀ hp₀
      have hp₀_prime : p₀.Prime := S.prime_of_mem_primes (Finset.mem_filter.mp hp₀).1
      have : Fact p₀.Prime := ⟨hp₀_prime⟩
      rw [← intCast_zmod_eq_zero_iff]
      have hwcrt_mod : (wcrt i : ZMod p₀) = (w i : ZMod p₀) := by
        rw [hwcrt_apply i, Int.cast_sum]
        simp only [Int.cast_mul]
        rw [Finset.sum_eq_single ⟨p₀, hp₀⟩]
        · have hMp_ne : (Mp p₀ : ZMod p₀) ≠ 0 := by
            intro h0
            have hdvd_Mp : p₀ ∣ Mp p₀ := (ZMod.natCast_eq_zero_iff _ _).mp h0
            rcases hp₀_prime.dvd_mul.mp hdvd_Mp with hdvd_g1 | hdvd_prod
            · exact hg1_not_dvd_of_P2 p₀ hp₀ hdvd_g1
            · have hprod_ne : (∏ q ∈ S.primesP2.erase p₀, q) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun q hq =>
                  (S.prime_of_mem_primes (Finset.mem_filter.mp
                    (Finset.mem_of_mem_erase hq)).1).ne_zero
              have h1 := one_le_factorization_of_prime_dvd hp₀_prime hprod_ne hdvd_prod
              have hnotmem : p₀ ∉ S.primesP2.erase p₀ := fun h => (Finset.mem_erase.mp h).1 rfl
              have hfac0 := factorization_prod_primes (S.primesP2.erase p₀)
                (fun q hq => S.prime_of_mem_primes (Finset.mem_filter.mp
                  (Finset.mem_of_mem_erase hq)).1) p₀
              rw [if_neg hnotmem] at hfac0
              omega
          have hcp_one : (cp p₀ : ZMod p₀) = 1 := by
            have hval : (((Mp p₀ : ZMod p₀)⁻¹.val : ℕ) : ZMod p₀) = (Mp p₀ : ZMod p₀)⁻¹ := by
              simp
            simp only [cp, Int.cast_mul, Int.cast_natCast, hval]
            exact inv_mul_cancel₀ hMp_ne
          rw [hcp_one, one_mul, hwp_mod p₀ hp₀ i]
        · intro b _ hb_ne
          have hb1_ne : b.1 ≠ p₀ := fun h => hb_ne (Subtype.ext h)
          have hdvd_Mp : p₀ ∣ Mp b.1 :=
            (Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_erase.mpr ⟨hb1_ne.symm, hp₀⟩)).trans
              (Nat.dvd_mul_left _ g1)
          have hMp0 : (Mp b.1 : ZMod p₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_Mp
          simp [cp, hMp0]
        · intro h_absurd
          exact absurd (Finset.mem_attach _ ⟨p₀, hp₀⟩) h_absurd
      rw [Int.cast_sub, hwcrt_mod, sub_self]
    by_cases hdiff0 : w i - wcrt i = 0
    · simp [hdiff0]
    · rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      rw [← Nat.factorization_le_iff_dvd S.P2_pos.ne' (Int.natAbs_ne_zero.mpr hdiff0)]
      intro p
      rw [hP2_fac]
      split_ifs with hp2
      · have hp_prime : p.Prime := S.prime_of_mem_primes (Finset.mem_filter.mp hp2).1
        have hdvd_abs : p ∣ (w i - wcrt i).natAbs :=
          nat_dvd_natAbs_of_natCast_dvd (hdvd_p p hp2)
        exact one_le_factorization_of_prime_dvd hp_prime (Int.natAbs_ne_zero.mpr hdiff0) hdvd_abs
      · exact Nat.zero_le _
  have hg_dvd_diff : ∀ i : Fin 3, (d.g : ℤ) ∣ (w i - wcrt i) := by
    intro i
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, ← hg1_mul]
    refine hcop_P2_g1.mul_dvd_of_dvd_of_dvd ?_ ?_
    · exact nat_dvd_natAbs_of_natCast_dvd (hP2_dvd_diff i)
    · exact nat_dvd_natAbs_of_natCast_dvd (hg1_dvd_diff i)
  choose w0 hw0 using hg_dvd_diff
  have hw0_nPerp : w0 ∈ nPerpLattice d := by
    have hdiff_nPerp : w - wcrt ∈ nPerpLattice d :=
      sub_mem hw_nPerp (hfourth_le_nPerp hwcrt_mem)
    rw [mem_nPerpLattice_iff_sum] at hdiff_nPerp ⊢
    have hmul : (d.g : ℤ) * (∑ i : Fin 3, w0 i * d.nF i) = 0 := by
      rw [Finset.mul_sum, ← hdiff_nPerp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, hw0 i]
      ring
    have hg_int_ne : (d.g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne_zero
    exact (mul_eq_zero.mp hmul).resolve_left hg_int_ne
  have hgw0_mem : d.g • w0 ∈ fourthIdealImage d := by
    have h := (hnF_imp hnF_ne).2.2.2 w0 hw0_nPerp
    simpa only [hgcd_eq_g] using h.1
  have hw_eq : w = wcrt + d.g • w0 := by
    ext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hw0 i]
    ring
  have hw_mem : w ∈ fourthIdealImage d := by
    rw [hw_eq]
    exact add_mem hwcrt_mem hgw0_mem
  exact ⟨wu, Geff, w, hwu, hwu_ne, hGeff_pos, hGeff_eq, hw_real, hw_mem, hw_ne⟩

end Cl3SecondMoment
end
