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
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_parallelepiped_Kn
import Formal.Cl3SecondMoment.L2_succ_minima_attained
import Formal.Cl3SecondMoment.L3_6
import Formal.Cl3SecondMoment.L5_5a
import Formal.Cl3SecondMoment.P5_9
import Formal.Cl3SecondMoment.L6_2
import Formal.Cl3SecondMoment.L6_4b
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

private lemma crt_finset_int (s : Finset ℕ) (q : ℕ → ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (q a) (q b)) (target : ℕ → ℤ) :
    ∃ x : ℤ, ∀ a ∈ s, (x : ZMod (q a)) = (target a : ZMod (q a)) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, fun _ h => by simp at h⟩
  | cons a s has ih =>
    obtain ⟨x0, hx0⟩ := ih (fun b hb c hc hbc =>
      hcop b (Finset.mem_cons_of_mem hb) c (Finset.mem_cons_of_mem hc) hbc)
    let Q : ℕ := ∏ b ∈ s, q b
    have hcop_aQ : Nat.Coprime (q a) Q :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_cons_self a s) b (Finset.mem_cons_of_mem hb)
          (fun hab => has (hab ▸ hb))
    have hbez : (q a : ℤ) * Nat.gcdA (q a) Q + (Q : ℤ) * Nat.gcdB (q a) Q = 1 := by
      have h1 := Nat.gcd_eq_gcd_ab (q a) Q
      rw [hcop_aQ.gcd_eq_one, Nat.cast_one] at h1
      exact h1.symm
    refine ⟨x0 + (target a - x0) * ((Q : ℤ) * Nat.gcdB (q a) Q), fun b hb => ?_⟩
    rcases Finset.mem_cons.mp hb with rfl | hbs
    · have hQ1 : (Q : ZMod (q b)) * (Nat.gcdB (q b) Q : ZMod (q b)) = 1 := by
        have hcast := congrArg (Int.cast : ℤ → ZMod (q b)) hbez
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
          zero_mul, zero_add, Int.cast_one] at hcast
        exact hcast
      push_cast
      rw [hQ1, mul_one, add_sub_cancel]
    · have hdvd : q b ∣ Q := Finset.dvd_prod_of_mem q hbs
      have hQ0 : ((Q : ℕ) : ZMod (q b)) = 0 := (ZMod.natCast_eq_zero_iff Q (q b)).mpr hdvd
      push_cast
      rw [hQ0, zero_mul, mul_zero, add_zero]
      exact hx0 b hbs

set_option maxHeartbeats 800000 in
private lemma refinedLattice_discrete_and_covolume
    (g0 : ℕ) (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ)
    (hreal : ∃ (pair : Rank2Pair) (d : Rank2Datum pair), d.Realizes g0 S v1 q2 q3 q4)
    (L : RefinedLattice S v1 q2 q3 q4) :
    0 < S.Mmid (q2 * q3 * q4 - v1 ^ 3) ∧
    0 < S.Mgood (q2 * q3 * q4 - v1 ^ 3) ∧
    DiscreteTopology L.realLattice ∧
    (∀ [DiscreteTopology L.realLattice], IsZLattice ℝ L.realLattice) ∧
    latticeCovolume L.realLattice =
      (S.Mmid (q2 * q3 * q4 - v1 ^ 3) : ℝ) ^ 2 * (S.Plin : ℝ) := by
  classical
  let M1 : ℤ := q2 * q3 * q4 - v1 ^ 3
  let Mmid : ℕ := S.Mmid M1
  have hP59 := (refined_congruence_lattices g0 S v1 q2 q3 q4 hreal).1
  have hMmid_pos : 0 < Mmid := hP59.1.1
  have hMgood_pos : 0 < S.Mgood M1 := by
    by_contra h0
    have h0' : S.Mgood M1 = 0 := by omega
    have hM0 : Mmid = 0 := by simp [Mmid, BadPrimeSpec.Mmid, h0']
    omega
  have hcop_M_P1 : Nat.Coprime Mmid S.P1 := hP59.2.1.1
  have hcop_M_P2 : Nat.Coprime Mmid S.P2 := hP59.2.1.2.1
  have hcop_M_P2D : Nat.Coprime Mmid S.P2D := hP59.2.1.2.2.1
  have hdisj_M_P1 : Disjoint Mmid.primeFactors S.primesP1 := by
    rw [Finset.disjoint_left]
    intro p hpM hp1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpM
    have hd1 : p ∣ Mmid := Nat.dvd_of_mem_primeFactors hpM
    have hd2 : p ∣ S.P1 := Finset.dvd_prod_of_mem _ hp1
    exact hp.not_dvd_one (hcop_M_P1.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hdisj_M_P2 : Disjoint Mmid.primeFactors S.primesP2 := by
    rw [Finset.disjoint_left]
    intro p hpM hp2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpM
    have hd1 : p ∣ Mmid := Nat.dvd_of_mem_primeFactors hpM
    have hd2 : p ∣ S.P2 := Finset.dvd_prod_of_mem _ hp2
    exact hp.not_dvd_one (hcop_M_P2.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hdisj_M_P2D : Disjoint Mmid.primeFactors S.primesP2D := by
    rw [Finset.disjoint_left]
    intro p hpM hp2D
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpM
    have hd1 : p ∣ Mmid := Nat.dvd_of_mem_primeFactors hpM
    have hd2 : p ∣ S.P2D := Finset.dvd_prod_of_mem _ hp2D
    exact hp.not_dvd_one (hcop_M_P2D.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hdisc : DiscreteTopology L.realLattice := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    rw [isOpen_induced_iff]
    refine ⟨Metric.ball (a : Fin 3 → ℝ) (1 / 2), Metric.isOpen_ball, ?_⟩
    ext b
    simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff]
    constructor
    · intro hdist
      rcases b.2 with ⟨ub, _, hub⟩
      rcases a.2 with ⟨ua, _, hua⟩
      apply Subtype.ext
      rw [← hub, ← hua]
      congr 1
      ext i
      have hi : dist ((b : Fin 3 → ℝ) i) ((a : Fin 3 → ℝ) i) ≤
          dist (b : Fin 3 → ℝ) (a : Fin 3 → ℝ) :=
        dist_le_pi_dist (b : Fin 3 → ℝ) (a : Fin 3 → ℝ) i
      have hi' : |(ub i : ℝ) - (ua i : ℝ)| < 1 / 2 := by
        have hbeq : (b : Fin 3 → ℝ) i = (ub i : ℝ) := by rw [← hub]; rfl
        have haeq : (a : Fin 3 → ℝ) i = (ua i : ℝ) := by rw [← hua]; rfl
        rw [Real.dist_eq, hbeq, haeq] at hi
        linarith
      by_contra hne
      have hge1 : (1 : ℤ) ≤ |ub i - ua i| := Int.one_le_abs (sub_ne_zero.mpr hne)
      have hge1' : (1 : ℝ) ≤ |(ub i : ℝ) - (ua i : ℝ)| := by
        have hcast : ((|ub i - ua i| : ℤ) : ℝ) = |(ub i : ℝ) - (ua i : ℝ)| := by push_cast; rfl
        rw [← hcast]
        exact_mod_cast hge1
      linarith
    · rintro rfl
      simp
  have hMref_mem : ∀ x : Fin 3 → ℤ, (S.Mref M1 : ℤ) • x ∈ L.lattice := by
    intro x
    rw [L.mem_lattice_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      dsimp only
      have hdvd : p ^ (Mmid.factorization p) ∣ S.Mref M1 :=
        dvd_trans (Nat.ordProj_dvd Mmid p) ⟨S.Plin, rfl⟩
      have h0 : ((S.Mref M1 : ℕ) : ZMod (p ^ (Mmid.factorization p))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simp [h0]
    · intro p hp
      dsimp only
      have hd_p : p ∣ S.P1 := Finset.dvd_prod_of_mem _ hp
      have hdvd : p ∣ S.Mref M1 :=
        dvd_trans hd_p ⟨Mmid * S.P2 * S.P2D, by simp [BadPrimeSpec.Mref, BadPrimeSpec.Plin, Mmid]; ring⟩
      have h0 : ((S.Mref M1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simp [h0]
    · intro p hp
      have hd_p : p ∣ S.P2 := Finset.dvd_prod_of_mem _ hp
      have hdvd : p ∣ S.Mref M1 :=
        dvd_trans hd_p ⟨Mmid * S.P1 * S.P2D, by simp [BadPrimeSpec.Mref, BadPrimeSpec.Plin, Mmid]; ring⟩
      have h0 : ((S.Mref M1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simp [h0]
    · intro p hp
      dsimp only
      have hd_p : p ∣ S.P2D := Finset.dvd_prod_of_mem _ hp
      have hdvd : p ∣ S.Mref M1 :=
        dvd_trans hd_p ⟨Mmid * S.P1 * S.P2, by simp [BadPrimeSpec.Mref, BadPrimeSpec.Plin, Mmid]; ring⟩
      have h0 : ((S.Mref M1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simp [h0]
  have hzlat : ∀ [DiscreteTopology L.realLattice], IsZLattice ℝ L.realLattice := by
    intro _
    refine ⟨top_unique fun v _ => ?_⟩
    have hMref_pos : (0 : ℝ) < (S.Mref M1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hMmid_pos S.Plin_pos)
    have hv_eq : v = ∑ i : Fin 3,
        (v i / (S.Mref M1 : ℝ)) • intVecToReal ((S.Mref M1 : ℤ) • Pi.single i 1) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intVecToReal]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
        Int.cast_natCast]
      rw [Fin.sum_univ_three]
      rcases j with ⟨_ | _ | _ | n, hj⟩
      · simp [div_mul_cancel₀ _ hMref_pos.ne']
      · simp [div_mul_cancel₀ _ hMref_pos.ne']
      · simp [div_mul_cancel₀ _ hMref_pos.ne']
      · omega
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(S.Mref M1 : ℤ) • Pi.single i 1, hMref_mem _, rfl⟩
  let _ : DiscreteTopology L.realLattice := hdisc
  let _ : IsZLattice ℝ L.realLattice := hzlat
  let _ : ∀ p : Mmid.primeFactors, NeZero (p.1 ^ (Mmid.factorization p.1)) :=
    fun p => ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  let _ : ∀ p : S.primesP1, NeZero p.1 :=
    fun p => ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp p.2).1).ne_zero⟩
  let _ : ∀ p : S.primesP2, NeZero p.1 :=
    fun p => ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp p.2).1).ne_zero⟩
  let _ : ∀ p : S.primesP2D, NeZero p.1 :=
    fun p => ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp p.2).1).ne_zero⟩
  let φM : (Fin 3 → ℤ) →+
      (∀ p : Mmid.primeFactors,
        ZMod (p.1 ^ (Mmid.factorization p.1)) × ZMod (p.1 ^ (Mmid.factorization p.1))) :=
    { toFun := fun u p =>
        ((u 1 : ZMod (p.1 ^ (Mmid.factorization p.1))) -
            (L.lam3 p.1 p.2 : ZMod (p.1 ^ (Mmid.factorization p.1))) *
              (u 0 : ZMod (p.1 ^ (Mmid.factorization p.1))),
         (u 2 : ZMod (p.1 ^ (Mmid.factorization p.1))) -
            (L.lam4 p.1 p.2 : ZMod (p.1 ^ (Mmid.factorization p.1))) *
              (u 0 : ZMod (p.1 ^ (Mmid.factorization p.1))))
      map_zero' := by ext p <;> simp
      map_add' := fun u v => by
        ext p
        · simp only [Pi.add_apply, Prod.fst_add, Int.cast_add]; ring
        · simp only [Pi.add_apply, Prod.snd_add, Int.cast_add]; ring }
  let φ1 : (Fin 3 → ℤ) →+ (∀ p : S.primesP1, ZMod p.1) :=
    { toFun := fun u p =>
        let pair := (S.tau p.1).typeP1Pair
        (u pair.2 : ZMod p.1) - (L.mu p.1 p.2 : ZMod p.1) * (u pair.1 : ZMod p.1)
      map_zero' := by ext p; simp
      map_add' := fun u v => by
        ext p
        simp only [Pi.add_apply, Int.cast_add]
        ring }
  let φ2 : (Fin 3 → ℤ) →+ (∀ p : S.primesP2, ZMod p.1) :=
    { toFun := fun u p =>
        ∑ i : Fin 3,
          ((L.cP2 p.1 p.2 i : ZMod p.1) * (S.FFPrimeTo p.1 i : ZMod p.1) * (u i : ZMod p.1))
      map_zero' := by ext p; simp
      map_add' := fun u v => by
        ext p
        simp only [Pi.add_apply, Int.cast_add]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring }
  let φ2D : (Fin 3 → ℤ) →+ (∀ p : S.primesP2D, ZMod p.1) :=
    { toFun := fun u p =>
        let pair := (S.tau p.1).typeP2DPair
        (u pair.2 : ZMod p.1) - (L.nu p.1 p.2 : ZMod p.1) * (u pair.1 : ZMod p.1)
      map_zero' := by ext p; simp
      map_add' := fun u v => by
        ext p
        simp only [Pi.add_apply, Int.cast_add]
        ring }
  let Cod :=
    (∀ p : Mmid.primeFactors,
      ZMod (p.1 ^ (Mmid.factorization p.1)) × ZMod (p.1 ^ (Mmid.factorization p.1))) ×
    (∀ p : S.primesP1, ZMod p.1) ×
    (∀ p : S.primesP2, ZMod p.1) ×
    (∀ p : S.primesP2D, ZMod p.1)
  let φ : (Fin 3 → ℤ) →+ Cod :=
    φM.prod (φ1.prod (φ2.prod φ2D))
  have hker : ∀ u : Fin 3 → ℤ, φ u = 0 ↔ u ∈ L.lattice := by
    intro u
    rw [L.mem_lattice_iff]
    dsimp only [Cod, φ, φM, φ1, φ2, φ2D, Mmid, M1, AddMonoidHom.prod_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff]
    simp only [Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply, Prod.mk_eq_zero,
      sub_eq_zero, Subtype.forall]
  have hsurj : Function.Surjective φ := by
    rintro ⟨tM, t1, t2, t2D⟩
    let allPrimes : Finset ℕ := Mmid.primeFactors ∪ S.primesP1 ∪ S.primesP2 ∪ S.primesP2D
    let q : ℕ → ℕ := fun p => if p ∈ Mmid.primeFactors then p ^ (Mmid.factorization p) else p
    have hall_prime : ∀ p ∈ allPrimes, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp2D
      · rcases Finset.mem_union.mp hp with hp | hp2
        · rcases Finset.mem_union.mp hp with hpM | hp1
          · exact Nat.prime_of_mem_primeFactors hpM
          · exact S.prime_of_mem_primes (Finset.mem_filter.mp hp1).1
        · exact S.prime_of_mem_primes (Finset.mem_filter.mp hp2).1
      · exact S.prime_of_mem_primes (Finset.mem_filter.mp hp2D).1
    have hq_cop : ∀ a ∈ allPrimes, ∀ b ∈ allPrimes, a ≠ b → Nat.Coprime (q a) (q b) := by
      intro a ha b hb hab
      have hpa := hall_prime a ha
      have hpb := hall_prime b hb
      have hcop_ab : Nat.Coprime a b := (Nat.coprime_primes hpa hpb).mpr hab
      dsimp only [q]
      split_ifs <;> [exact hcop_ab.pow _ _; exact hcop_ab.pow_left _; exact hcop_ab.pow_right _;
        exact hcop_ab]
    let locVec : ℕ → (Fin 3 → ℤ) := fun p =>
      if hpM : p ∈ Mmid.primeFactors then
        ![0, ((tM ⟨p, hpM⟩).1.val : ℤ), ((tM ⟨p, hpM⟩).2.val : ℤ)]
      else if hp1 : p ∈ S.primesP1 then
        fun i => if i = (S.tau p).typeP1Pair.2 then ((t1 ⟨p, hp1⟩).val : ℤ) else 0
      else if hp2 : p ∈ S.primesP2 then
        let c0 : ZMod p := (L.cP2 p hp2 0 : ZMod p) * (S.FFPrimeTo p 0 : ZMod p)
        ![((c0⁻¹ * t2 ⟨p, hp2⟩).val : ℤ), 0, 0]
      else if hp2D : p ∈ S.primesP2D then
        fun i => if i = (S.tau p).typeP2DPair.2 then ((t2D ⟨p, hp2D⟩).val : ℤ) else 0
      else 0
    obtain ⟨u0, hu0⟩ := crt_finset_int allPrimes q hq_cop (fun p => locVec p 0)
    obtain ⟨u1, hu1⟩ := crt_finset_int allPrimes q hq_cop (fun p => locVec p 1)
    obtain ⟨u2, hu2⟩ := crt_finset_int allPrimes q hq_cop (fun p => locVec p 2)
    let u : Fin 3 → ℤ := ![u0, u1, u2]
    have hu_mod : ∀ p ∈ allPrimes, ∀ i : Fin 3,
        (u i : ZMod (q p)) = (locVec p i : ZMod (q p)) := by
      intro p hp i
      rcases i with ⟨_ | _ | _ | n, hi⟩
      · exact hu0 p hp
      · exact hu1 p hp
      · exact hu2 p hp
      · omega
    refine ⟨u, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
    · refine funext fun ⟨p, hpM⟩ => ?_
      have _ : NeZero (p ^ (Mmid.factorization p)) :=
        ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors hpM).ne_zero⟩
      have hp_all : p ∈ allPrimes :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpM))
      have hq_eq : q p = p ^ (Mmid.factorization p) := if_pos hpM
      have hloc : locVec p = ![0, ((tM ⟨p, hpM⟩).1.val : ℤ), ((tM ⟨p, hpM⟩).2.val : ℤ)] :=
        dif_pos hpM
      have hm0 := hu_mod p hp_all 0
      have hm1 := hu_mod p hp_all 1
      have hm2 := hu_mod p hp_all 2
      rw [hq_eq, hloc] at hm0 hm1 hm2
      refine Prod.ext ?_ ?_
      · change (u 1 : ZMod (p ^ (Mmid.factorization p))) -
          (L.lam3 p hpM : ZMod (p ^ (Mmid.factorization p))) *
            (u 0 : ZMod (p ^ (Mmid.factorization p))) = (tM ⟨p, hpM⟩).1
        rw [hm0, hm1]
        change (((tM ⟨p, hpM⟩).1.val : ℤ) : ZMod (p ^ (Mmid.factorization p))) -
          (L.lam3 p hpM : ZMod (p ^ (Mmid.factorization p))) *
            ((0 : ℤ) : ZMod (p ^ (Mmid.factorization p))) = (tM ⟨p, hpM⟩).1
        rw [Int.cast_zero, mul_zero, sub_zero, Int.cast_natCast, ZMod.natCast_zmod_val]
      · change (u 2 : ZMod (p ^ (Mmid.factorization p))) -
          (L.lam4 p hpM : ZMod (p ^ (Mmid.factorization p))) *
            (u 0 : ZMod (p ^ (Mmid.factorization p))) = (tM ⟨p, hpM⟩).2
        rw [hm0, hm2]
        change (((tM ⟨p, hpM⟩).2.val : ℤ) : ZMod (p ^ (Mmid.factorization p))) -
          (L.lam4 p hpM : ZMod (p ^ (Mmid.factorization p))) *
            ((0 : ℤ) : ZMod (p ^ (Mmid.factorization p))) = (tM ⟨p, hpM⟩).2
        rw [Int.cast_zero, mul_zero, sub_zero, Int.cast_natCast, ZMod.natCast_zmod_val]
    · refine funext fun ⟨p, hp1⟩ => ?_
      have _ : NeZero p := ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp hp1).1).ne_zero⟩
      have hp_all : p ∈ allPrimes :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp1))
      have hpM : p ∉ Mmid.primeFactors := Finset.disjoint_right.mp hdisj_M_P1 hp1
      have hq_eq : q p = p := if_neg hpM
      have hloc : locVec p =
          fun i => if i = (S.tau p).typeP1Pair.2 then ((t1 ⟨p, hp1⟩).val : ℤ) else 0 := by
        simp only [locVec, dif_neg hpM, dif_pos hp1]
      have hlt : (S.tau p).typeP1Pair.1 < (S.tau p).typeP1Pair.2 :=
        ((Finset.mem_filter.mp hp1).2).spec.2.2.2.2.2.2.1
      have hne12 : (S.tau p).typeP1Pair.1 ≠ (S.tau p).typeP1Pair.2 := ne_of_lt hlt
      have hm_a := hu_mod p hp_all (S.tau p).typeP1Pair.1
      have hm_b := hu_mod p hp_all (S.tau p).typeP1Pair.2
      rw [hq_eq, hloc] at hm_a hm_b
      change (u (S.tau p).typeP1Pair.2 : ZMod p) -
        (L.mu p hp1 : ZMod p) * (u (S.tau p).typeP1Pair.1 : ZMod p) = t1 ⟨p, hp1⟩
      rw [hm_a, hm_b]
      dsimp only
      rw [if_pos rfl, if_neg hne12, Int.cast_zero, mul_zero, sub_zero, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    · refine funext fun ⟨p, hp2⟩ => ?_
      have hpp : p.Prime := S.prime_of_mem_primes (Finset.mem_filter.mp hp2).1
      let _ : Fact p.Prime := ⟨hpp⟩
      have _ : NeZero p := ⟨hpp.ne_zero⟩
      have hp_all : p ∈ allPrimes :=
        Finset.mem_union_left _ (Finset.mem_union_right _ hp2)
      have hpM : p ∉ Mmid.primeFactors := Finset.disjoint_right.mp hdisj_M_P2 hp2
      have hp1 : p ∉ S.primesP1 := Finset.disjoint_right.mp S.disjoint_primesP1_primesP2 hp2
      have hq_eq : q p = p := if_neg hpM
      let c0 : ZMod p := (L.cP2 p hp2 0 : ZMod p) * (S.FFPrimeTo p 0 : ZMod p)
      have hloc : locVec p = ![((c0⁻¹ * t2 ⟨p, hp2⟩).val : ℤ), 0, 0] := by
        simp only [locVec, dif_neg hpM, dif_neg hp1, dif_pos hp2]; rfl
      have hc0_ne : c0 ≠ 0 := by
        simp only [c0, L.cP2_zero, Units.val_one, one_mul]
        intro h0
        exact S.not_dvd_FFPrimeTo hpp 0 ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      have hm0 := hu_mod p hp_all 0
      have hm1 := hu_mod p hp_all 1
      have hm2 := hu_mod p hp_all 2
      rw [hq_eq, hloc] at hm0 hm1 hm2
      change ∑ i : Fin 3,
        ((L.cP2 p hp2 i : ZMod p) * (S.FFPrimeTo p i : ZMod p) * (u i : ZMod p)) = t2 ⟨p, hp2⟩
      rw [Fin.sum_univ_three, hm0, hm1, hm2]
      change c0 * (((c0⁻¹ * t2 ⟨p, hp2⟩).val : ℤ) : ZMod p) +
        (L.cP2 p hp2 1 : ZMod p) * (S.FFPrimeTo p 1 : ZMod p) * ((0 : ℤ) : ZMod p) +
        (L.cP2 p hp2 2 : ZMod p) * (S.FFPrimeTo p 2 : ZMod p) * ((0 : ℤ) : ZMod p) = t2 ⟨p, hp2⟩
      rw [Int.cast_zero, mul_zero, mul_zero, add_zero, add_zero, Int.cast_natCast,
        ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hc0_ne]
    · refine funext fun ⟨p, hp2D⟩ => ?_
      have _ : NeZero p := ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp hp2D).1).ne_zero⟩
      have hp_all : p ∈ allPrimes := Finset.mem_union_right _ hp2D
      have hpM : p ∉ Mmid.primeFactors := Finset.disjoint_right.mp hdisj_M_P2D hp2D
      have hp1 : p ∉ S.primesP1 := Finset.disjoint_right.mp S.disjoint_primesP1_primesP2D hp2D
      have hp2 : p ∉ S.primesP2 := Finset.disjoint_right.mp S.disjoint_primesP2_primesP2D hp2D
      have hq_eq : q p = p := if_neg hpM
      have hloc : locVec p =
          fun i => if i = (S.tau p).typeP2DPair.2 then ((t2D ⟨p, hp2D⟩).val : ℤ) else 0 := by
        simp only [locVec, dif_neg hpM, dif_neg hp1, dif_neg hp2, dif_pos hp2D]
      have hlt : (S.tau p).typeP2DPair.1 < (S.tau p).typeP2DPair.2 :=
        ((Finset.mem_filter.mp hp2D).2).spec.2.2.2.1
      have hne12 : (S.tau p).typeP2DPair.1 ≠ (S.tau p).typeP2DPair.2 := ne_of_lt hlt
      have hm_a := hu_mod p hp_all (S.tau p).typeP2DPair.1
      have hm_b := hu_mod p hp_all (S.tau p).typeP2DPair.2
      rw [hq_eq, hloc] at hm_a hm_b
      change (u (S.tau p).typeP2DPair.2 : ZMod p) -
        (L.nu p hp2D : ZMod p) * (u (S.tau p).typeP2DPair.1 : ZMod p) = t2D ⟨p, hp2D⟩
      rw [hm_a, hm_b]
      dsimp only
      rw [if_pos rfl, if_neg hne12, Int.cast_zero, mul_zero, sub_zero, Int.cast_natCast,
        ZMod.natCast_zmod_val]
  let rep : Cod → (Fin 3 → ℤ) := fun c => (hsurj c).choose
  have hrep : ∀ c : Cod, φ (rep c) = c := fun c => (hsurj c).choose_spec
  let T : (Fin 3 → ℤ) → Set (Fin 3 → ℝ) :=
    fun w => Set.univ.pi fun i : Fin 3 => Set.Ico (w i : ℝ) ((w i : ℝ) + 1)
  let F : Set (Fin 3 → ℝ) := ⋃ c : Cod, T (rep c)
  have htrans_meas : ∀ w : Fin 3 → ℤ, MeasurableSet (T w) :=
    fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have htrans_vol : ∀ w : Fin 3 → ℤ, MeasureTheory.volume (T w) = 1 := by
    intro w
    dsimp only [T]
    rw [MeasureTheory.volume_pi_pi]
    have h1 : ∀ i : Fin 3, MeasureTheory.volume (Set.Ico (w i : ℝ) ((w i : ℝ) + 1)) = 1 := by
      intro i
      rw [Real.volume_Ico]
      simp
    simp [h1]
  have htrans_disj : ∀ w1 w2 : Fin 3 → ℤ, (T w1 ∩ T w2).Nonempty → w1 = w2 := by
    rintro w1 w2 ⟨y, hy1, hy2⟩
    ext i
    have h1 := hy1 i (Set.mem_univ i)
    have h2 := hy2 i (Set.mem_univ i)
    have hlt1 : ((w1 i : ℤ) : ℝ) < ((w2 i : ℤ) : ℝ) + 1 := by linarith [h1.1, h2.2]
    have hlt2 : ((w2 i : ℤ) : ℝ) < ((w1 i : ℤ) : ℝ) + 1 := by linarith [h2.1, h1.2]
    have hle1 : w1 i < w2 i + 1 := by exact_mod_cast hlt1
    have hle2 : w2 i < w1 i + 1 := by exact_mod_cast hlt2
    omega
  have hF_meas : MeasurableSet F := MeasurableSet.iUnion fun c => htrans_meas (rep c)
  have hF_fund : MeasureTheory.IsAddFundamentalDomain L.realLattice F MeasureTheory.volume :=
    { nullMeasurableSet := hF_meas.nullMeasurableSet
      ae_covers := Filter.Eventually.of_forall fun x => by
        let u0 : Fin 3 → ℤ := fun i => -⌊x i⌋
        let c : Cod := φ (-u0)
        have hu_lat : u0 + rep c ∈ L.lattice := by
          rw [← hker, map_add, hrep c, ← map_add, add_neg_cancel, map_zero]
        refine ⟨⟨intVecToReal (u0 + rep c), ⟨u0 + rep c, hu_lat, rfl⟩⟩, ?_⟩
        refine Set.mem_iUnion.mpr ⟨c, fun i _ => ?_⟩
        change (rep c i : ℝ) ≤ ((u0 i + rep c i : ℤ) : ℝ) + x i ∧
          ((u0 i + rep c i : ℤ) : ℝ) + x i < (rep c i : ℝ) + 1
        have hfl1 : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le (x i)
        have hfl2 : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
        have hu0i : ((u0 i + rep c i : ℤ) : ℝ) = -(⌊x i⌋ : ℝ) + (rep c i : ℝ) := by
          simp [u0]
        rw [hu0i]
        exact ⟨by linarith, by linarith⟩
      aedisjoint := fun g1 g2 hg12 => by
        refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun y hy1 hy2 => hg12 ?_)
        rcases g1 with ⟨_, v1, hv1, rfl⟩
        rcases g2 with ⟨_, v2, hv2, rfl⟩
        rcases Set.mem_vadd_set.mp hy1 with ⟨z1, hz1, rfl⟩
        rcases Set.mem_iUnion.mp hz1 with ⟨c1, hc1⟩
        rcases Set.mem_vadd_set.mp hy2 with ⟨z2, hz2, heq⟩
        rcases Set.mem_iUnion.mp hz2 with ⟨c2, hc2⟩
        have hm1 : (⟨intVecToReal v1, ⟨v1, hv1, rfl⟩⟩ : L.realLattice) +ᵥ z1 ∈ T (v1 + rep c1) := by
          intro i _
          have hi := hc1 i (Set.mem_univ i)
          change ((v1 i + rep c1 i : ℤ) : ℝ) ≤ (v1 i : ℝ) + z1 i ∧
            (v1 i : ℝ) + z1 i < ((v1 i + rep c1 i : ℤ) : ℝ) + 1
          push_cast
          exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
        have hm2 : (⟨intVecToReal v1, ⟨v1, hv1, rfl⟩⟩ : L.realLattice) +ᵥ z1 ∈ T (v2 + rep c2) := by
          rw [← heq]
          intro i _
          have hi := hc2 i (Set.mem_univ i)
          change ((v2 i + rep c2 i : ℤ) : ℝ) ≤ (v2 i : ℝ) + z2 i ∧
            (v2 i : ℝ) + z2 i < ((v2 i + rep c2 i : ℤ) : ℝ) + 1
          push_cast
          exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
        have hw_eq : v1 + rep c1 = v2 + rep c2 := htrans_disj _ _ ⟨_, hm1, hm2⟩
        have hc_eq : c1 = c2 := by
          have hφ_eq := congrArg φ hw_eq
          rw [map_add, map_add, (hker v1).mpr hv1, (hker v2).mpr hv2,
            zero_add, zero_add, hrep c1, hrep c2] at hφ_eq
          exact hφ_eq
        subst hc_eq
        have hv_eq : v1 = v2 := add_right_cancel hw_eq
        subst hv_eq
        rfl }
  have hF_vol : MeasureTheory.volume F = (Fintype.card Cod : ENNReal) := by
    have hF_eq : F = ⋃ c ∈ (Finset.univ : Finset Cod), T (rep c) := by
      simp [F]
    rw [hF_eq, MeasureTheory.measure_biUnion_finset]
    · simp [htrans_vol]
    · intro c1 _ c2 _ hc12
      refine Set.disjoint_iff_inter_eq_empty.mpr (Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_)
      have hrep_eq : rep c1 = rep c2 := htrans_disj _ _ ⟨y, hy⟩
      exact hc12 (by rw [← hrep c1, ← hrep c2, hrep_eq])
    · intro c _
      exact htrans_meas (rep c)
  have hcard_M : Fintype.card
      (∀ p : Mmid.primeFactors,
        ZMod (p.1 ^ (Mmid.factorization p.1)) × ZMod (p.1 ^ (Mmid.factorization p.1))) =
      Mmid ^ 2 := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_prod, ZMod.card, ← sq]
    rw [Finset.prod_coe_sort Mmid.primeFactors (fun p => (p ^ (Mmid.factorization p)) ^ 2),
      Finset.prod_pow]
    congr 1
    have hfac := Nat.prod_factorization_pow_eq_self hMmid_pos.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at hfac
  have hcard_P1 : Fintype.card (∀ p : S.primesP1, ZMod p.1) = S.P1 := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    exact Finset.prod_coe_sort S.primesP1 id
  have hcard_P2 : Fintype.card (∀ p : S.primesP2, ZMod p.1) = S.P2 := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    exact Finset.prod_coe_sort S.primesP2 id
  have hcard_P2D : Fintype.card (∀ p : S.primesP2D, ZMod p.1) = S.P2D := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    exact Finset.prod_coe_sort S.primesP2D id
  have hcard_Cod : Fintype.card Cod = Mmid ^ 2 * S.Plin := by
    simp only [Cod, Fintype.card_prod, hcard_M, hcard_P1, hcard_P2, hcard_P2D, BadPrimeSpec.Plin]
    ring
  have hcov : latticeCovolume L.realLattice = (Mmid : ℝ) ^ 2 * (S.Plin : ℝ) := by
    unfold latticeCovolume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ hF_fund,
      MeasureTheory.measureReal_def, hF_vol, ENNReal.toReal_natCast, hcard_Cod]
    push_cast
    rfl
  exact ⟨hMmid_pos, hMgood_pos, hdisc, hzlat, hcov⟩

private lemma rloc_eq_of_lift
    {pair : Rank2Pair} {g0 : ℕ} {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (d : Rank2Datum pair) (hd : d.Realizes g0 S v1 q2 q3 q4)
    (L : RefinedLattice S v1 q2 q3 q4)
    (Geff : ℕ) (hGeff : Geff * S.Plin = d.g * S.Flcm g0)
    (hMmid_pos : 0 < S.Mmid (q2 * q3 * q4 - v1 ^ 3))
    (hCov : latticeCovolume L.realLattice =
      (S.Mmid (q2 * q3 * q4 - v1 ^ 3) : ℝ) ^ 2 * (S.Plin : ℝ)) :
    ((Geff : ℝ) * (S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℝ)) /
      ((S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) * latticeCovolume L.realLattice) =
    ((1 : ℝ) / ((g0 : ℝ) * (S.Mgood (q2 * q3 * q4 - v1 ^ 3) : ℝ)) *
      ∏ p ∈ S.primes,
        (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
          (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ))) := by
  classical
  let M1 : ℤ := q2 * q3 * q4 - v1 ^ 3
  have hd_M1 : d.M1 = M1 := hd.M1_eq
  rcases hd with ⟨hd_nondeg, hg0_eq, hS_eq, hv1_eq, hq2_eq, hq3_eq, hq4_eq⟩
  have h55 := (bad_data_valid_and_local_factor d hd_nondeg).2.2.2.2.2.2.2.2.2.1
  have hPlin_pos : (0 : ℝ) < (S.Plin : ℝ) := Nat.cast_pos.mpr S.Plin_pos
  have hMmid_posR : (0 : ℝ) < (S.Mmid M1 : ℝ) := Nat.cast_pos.mpr hMmid_pos
  have hg0_pos : 1 ≤ g0 := hg0_eq ▸ d.g0_pos
  have hF2_pos : (0 : ℝ) < (S.F2 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0_pos 0)
  have hF3_pos : (0 : ℝ) < (S.F3 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0_pos 1)
  have hF4_pos : (0 : ℝ) < (S.F4 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0_pos 2)
  have hGeff_R : (Geff : ℝ) * (S.Plin : ℝ) = (d.g : ℝ) * (S.Flcm g0 : ℝ) := by
    exact_mod_cast hGeff
  have hMref_R : (S.Mref M1 : ℝ) = (S.Mmid M1 : ℝ) * (S.Plin : ℝ) := by
    simp [BadPrimeSpec.Mref]
  have hlhs :
      ((Geff : ℝ) * (S.Mref M1 : ℝ)) /
        ((S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) * latticeCovolume L.realLattice) =
      (((d.g : ℝ) * (S.Flcm g0 : ℝ)) /
        ((S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ) * (S.Mmid M1 : ℝ))) *
        (S.Plin : ℝ)⁻¹ := by
    rw [hCov, hMref_R]
    have hPlin_ne := hPlin_pos.ne'
    have hMmid_ne := hMmid_posR.ne'
    have hF2_ne := hF2_pos.ne'
    have hF3_ne := hF3_pos.ne'
    have hF4_ne := hF4_pos.ne'
    field_simp
    linear_combination (S.Mmid M1 : ℝ) ^ 2 * hGeff_R
  have hd_F : d.Flcm = S.Flcm g0 ∧ d.F2 = S.F2 g0 ∧ d.F3 = S.F3 g0 ∧ d.F4 = S.F4 g0 ∧
      d.Mmid = S.Mmid M1 ∧ d.Mgood = S.Mgood M1 := by
    simp [Rank2Datum.Flcm, Rank2Datum.F2, Rank2Datum.F3, Rank2Datum.F4,
      Rank2Datum.Mmid, Rank2Datum.Mgood, hg0_eq, hS_eq, hd_M1]
  rw [hd_F.1, hd_F.2.1, hd_F.2.2.1, hd_F.2.2.2.1, hd_F.2.2.2.2.1, hd_F.2.2.2.2.2,
    hg0_eq, hS_eq] at h55
  let U : Finset ℕ := (S.primesP1 ∪ S.primesP2) ∪ S.primesP2D
  have hU_sub : U ⊆ S.primes :=
    Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hU_prod : ∏ p ∈ U, p = S.Plin := by
    have hd12 : Disjoint S.primesP1 S.primesP2 := S.disjoint_primesP1_primesP2
    have hd12_2D : Disjoint (S.primesP1 ∪ S.primesP2) S.primesP2D :=
      Finset.disjoint_union_left.mpr ⟨S.disjoint_primesP1_primesP2D, S.disjoint_primesP2_primesP2D⟩
    rw [Finset.prod_union hd12_2D, Finset.prod_union hd12]
    rfl
  have hdvd_Plin_iff : ∀ p ∈ S.primes, p ∣ S.Plin ↔ p ∈ U := by
    intro p hp
    have hp_prime : p.Prime := S.prime_of_mem_primes hp
    rw [← hU_prod]
    constructor
    · intro hdvd
      have hex : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → p ∣ ∏ q ∈ s, q → p ∈ s := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          intro _ hd
          simp only [Finset.prod_empty] at hd
          exact False.elim (hp_prime.not_dvd_one hd)
        | cons q s hqs ih =>
          intro hpr hd
          rw [Finset.prod_cons, hp_prime.dvd_mul] at hd
          rcases hd with hdq | hds
          · have hqp := hpr q (Finset.mem_cons_self q s)
            have heq := (Nat.prime_dvd_prime_iff_eq hp_prime hqp).mp hdq
            exact heq ▸ Finset.mem_cons_self q s
          · exact Finset.mem_cons_of_mem (ih (fun r hr => hpr r (Finset.mem_cons_of_mem hr)) hds)
      exact hex U (fun q hq => S.prime_of_mem_primes (hU_sub hq)) hdvd
    · intro hpU
      exact Finset.dvd_prod_of_mem _ hpU
  have hPlin_inv :
      (S.Plin : ℝ)⁻¹ =
        ∏ p ∈ S.primes, (p : ℝ) ^ (-((if p ∣ S.Plin then (1 : ℕ) else 0 : ℕ) : ℤ)) := by
    have hcongr :
        (∏ p ∈ S.primes, (p : ℝ) ^ (-((if p ∣ S.Plin then (1 : ℕ) else 0 : ℕ) : ℤ))) =
        ∏ p ∈ S.primes, (if p ∈ U then (p : ℝ)⁻¹ else 1) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      by_cases hpU : p ∈ U
      · rw [if_pos ((hdvd_Plin_iff p hp).mpr hpU), if_pos hpU]
        simp
      · rw [if_neg (fun hd => hpU ((hdvd_Plin_iff p hp).mp hd)), if_neg hpU]
        simp
    rw [hcongr, ← Finset.prod_filter]
    have hfilt : S.primes.filter (· ∈ U) = U := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hU_sub h, h⟩⟩
    rw [hfilt, Finset.prod_inv_distrib, ← Nat.cast_prod, hU_prod]
  rw [hlhs, h55, hPlin_inv, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (S.prime_of_mem_primes hp).ne_zero
  rw [← zpow_add₀ hp_ne]
  congr 1
  push_cast
  ring

private lemma abs_dotProduct_le_dualNorm {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (y x : Fin 3 → ℝ) (hx : x ∈ K) : |dotProduct y x| ≤ dualNorm K y := by
  have hcont : Continuous (fun z : Fin 3 → ℝ => |dotProduct y z|) := by
    have hlin : Continuous (fun z : Fin 3 → ℝ => y 0 * z 0 + y 1 * z 1 + y 2 * z 2) :=
      ((continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1))).add
        (continuous_const.mul (continuous_apply 2))
    refine continuous_abs.comp (hlin.congr fun z => ?_)
    simp [dotProduct, Fin.sum_univ_three]
  exact le_csSup (hK.image hcont).bddAbove ⟨x, hx, rfl⟩

private lemma rescaledBodyKu_props
    (F2 F3 F4 : ℝ) (hF2 : 0 < F2) (hF3 : 0 < F3) (hF4 : 0 < F4)
    (K : Set (Fin 3 → ℝ)) (hK : IsSymmConvexBody K) :
    IsSymmConvexBody (rescaledBodyKu F2 F3 F4 K) ∧
    MeasureTheory.volume (rescaledBodyKu F2 F3 F4 K) =
      ENNReal.ofReal ((F2 * F3 * F4)⁻¹) * MeasureTheory.volume K ∧
    (∀ y : Fin 3 → ℝ,
      dualNorm (rescaledBodyKu F2 F3 F4 K) y = dualNorm K ![y 0 / F2, y 1 / F3, y 2 / F4]) := by
  have hF2_ne := hF2.ne'
  have hF3_ne := hF3.ne'
  have hF4_ne := hF4.ne'
  let eLin : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun z => ![z 0 / F2, z 1 / F3, z 2 / F4]
      map_add' := fun z w => by
        ext ⟨_ | _ | _ | n, hi⟩
        · exact add_div _ _ _
        · exact add_div _ _ _
        · exact add_div _ _ _
        · omega
      map_smul' := fun c z => by
        ext ⟨_ | _ | _ | n, hi⟩
        · exact mul_div_assoc _ _ _
        · exact mul_div_assoc _ _ _
        · exact mul_div_assoc _ _ _
        · omega
      invFun := fun x => ![F2 * x 0, F3 * x 1, F4 * x 2]
      left_inv := fun z => by
        ext ⟨_ | _ | _ | n, hi⟩
        · change F2 * (z 0 / F2) = z 0; field_simp
        · change F3 * (z 1 / F3) = z 1; field_simp
        · change F4 * (z 2 / F4) = z 2; field_simp
        · omega
      right_inv := fun x => by
        ext ⟨_ | _ | _ | n, hi⟩
        · change (F2 * x 0) / F2 = x 0; field_simp
        · change (F3 * x 1) / F3 = x 1; field_simp
        · change (F4 * x 2) / F4 = x 2; field_simp
        · omega }
  have he_cont : Continuous eLin := by
    refine continuous_pi fun i => ?_
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · exact ((continuous_apply 0 : Continuous fun z : Fin 3 → ℝ => z 0)).mul continuous_const
    · exact ((continuous_apply 1 : Continuous fun z : Fin 3 → ℝ => z 1)).mul continuous_const
    · exact ((continuous_apply 2 : Continuous fun z : Fin 3 → ℝ => z 2)).mul continuous_const
    · omega
  have he_symm_cont : Continuous eLin.symm := by
    refine continuous_pi fun i => ?_
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · exact continuous_const.mul (continuous_apply 0 : Continuous fun z : Fin 3 → ℝ => z 0)
    · exact continuous_const.mul (continuous_apply 1 : Continuous fun z : Fin 3 → ℝ => z 1)
    · exact continuous_const.mul (continuous_apply 2 : Continuous fun z : Fin 3 → ℝ => z 2)
    · omega
  let eHomeo : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    { toEquiv := eLin.toEquiv
      continuous_toFun := he_cont
      continuous_invFun := he_symm_cont }
  have hKu_eq : rescaledBodyKu F2 F3 F4 K = eLin '' K := by
    ext x
    simp only [rescaledBodyKu, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      exact ⟨eLin.symm x, hx, eLin.apply_symm_apply x⟩
    · rintro ⟨z, hz, rfl⟩
      have hsymm : eLin.symm (eLin z) = z := eLin.symm_apply_apply z
      change eLin.symm (eLin z) ∈ K
      rwa [hsymm]
  have hbody : IsSymmConvexBody (rescaledBodyKu F2 F3 F4 K) := by
    rw [hKu_eq]
    refine
      { isCompact := hK.isCompact.image he_cont
        convex := hK.convex.linear_image eLin.toLinearMap
        symm := by
          rintro _ ⟨z, hz, rfl⟩
          exact ⟨-z, hK.symm z hz, map_neg eLin z⟩
        interior_nonempty := by
          change (interior (eHomeo '' K)).Nonempty
          rw [← eHomeo.image_interior K]
          exact hK.interior_nonempty.image _ }
  have hlin_mat : eLin.toLinearMap = Matrix.toLin' (Matrix.diagonal ![F2⁻¹, F3⁻¹, F4⁻¹]) := by
    apply LinearMap.ext
    intro z
    ext ⟨_ | _ | _ | n, hi⟩
    · simp [eLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, div_eq_inv_mul]
    · simp [eLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, div_eq_inv_mul]
    · simp [eLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, div_eq_inv_mul]
    · omega
  have hdet : |LinearMap.det eLin.toLinearMap| = (F2 * F3 * F4)⁻¹ := by
    rw [hlin_mat, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three]
    change |F2⁻¹ * F3⁻¹ * F4⁻¹| = (F2 * F3 * F4)⁻¹
    have hpos : 0 < (F2 * F3 * F4)⁻¹ := inv_pos.mpr (by positivity)
    have heq : F2⁻¹ * F3⁻¹ * F4⁻¹ = (F2 * F3 * F4)⁻¹ := by ring
    rw [heq, abs_of_pos hpos]
  have hvol : MeasureTheory.volume (rescaledBodyKu F2 F3 F4 K) =
      ENNReal.ofReal ((F2 * F3 * F4)⁻¹) * MeasureTheory.volume K := by
    rw [hKu_eq]
    change MeasureTheory.volume (eLin.toLinearMap '' K) = _
    rw [MeasureTheory.Measure.addHaar_image_linearMap, hdet]
  have hdual : ∀ y : Fin 3 → ℝ,
      dualNorm (rescaledBodyKu F2 F3 F4 K) y = dualNorm K ![y 0 / F2, y 1 / F3, y 2 / F4] := by
    intro y
    unfold dualNorm
    congr 1
    rw [hKu_eq, ← Set.image_comp]
    refine Set.image_congr fun z _ => ?_
    simp only [Function.comp_apply, dotProduct, Fin.sum_univ_three]
    congr 1
    change y 0 * (z 0 / F2) + y 1 * (z 1 / F3) + y 2 * (z 2 / F4) =
      (y 0 / F2) * z 0 + (y 1 / F3) * z 1 + (y 2 / F4) * z 2
    ring
  exact ⟨hbody, hvol, hdual⟩

private lemma regime1BoxKn_props
    (H2 H3 H4eff : ℝ) (hH2 : 0 < H2) (hH3 : 0 < H3) (hH4eff : 0 < H4eff) :
    IsSymmConvexBody (regime1BoxKn H2 H3 H4eff) ∧
    (MeasureTheory.volume (regime1BoxKn H2 H3 H4eff)).toReal = 64 * H2 * H3 * H4eff ∧
    (∀ (t : ℝ) (y : Fin 3 → ℝ),
      dualNorm (regime1BoxKn H2 H3 H4eff) y ≤ t →
      |y 1| ≤ t / (2 * H3) ∧ |y 2| ≤ t / (2 * H4eff)) := by
  let b : Fin 3 → ℝ := ![H2, H3, H4eff]
  have hb_pos : ∀ i : Fin 3, 0 < b i := by
    intro i
    rcases i with ⟨_ | _ | _ | n, hi⟩
    · exact hH2
    · exact hH3
    · exact hH4eff
    · omega
  have hpi : regime1BoxKn H2 H3 H4eff =
      Set.univ.pi fun i : Fin 3 => Set.Icc (-(2 * b i)) (2 * b i) := by
    ext x
    simp only [regime1BoxKn, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2⟩ ⟨_ | _ | _ | n, hi⟩
      · exact h0
      · exact h1
      · exact h2
      · omega
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  have hcomp : IsCompact (regime1BoxKn H2 H3 H4eff) := by
    rw [hpi]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hbody : IsSymmConvexBody (regime1BoxKn H2 H3 H4eff) :=
    { isCompact := hcomp
      convex := by
        rw [hpi]
        exact convex_pi fun _ _ => convex_Icc _ _
      symm := by
        intro x hx
        rw [hpi] at hx ⊢
        intro i _
        have hxi : -(2 * b i) ≤ x i ∧ x i ≤ 2 * b i := hx i (Set.mem_univ i)
        simp only [Pi.neg_apply, Set.mem_Icc]
        exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
      interior_nonempty := by
        refine ⟨0, mem_interior.mpr ⟨Set.univ.pi fun i : Fin 3 => Set.Ioo (-(2 * b i)) (2 * b i),
          ?_, isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo, ?_⟩⟩
        · rw [hpi]
          exact Set.pi_mono fun _ _ => Set.Ioo_subset_Icc_self
        · intro i _
          have hbi := hb_pos i
          simp only [Pi.zero_apply, Set.mem_Ioo]
          exact ⟨by linarith, by linarith⟩ }
  have hvol : (MeasureTheory.volume (regime1BoxKn H2 H3 H4eff)).toReal =
      64 * H2 * H3 * H4eff := by
    rw [hpi, MeasureTheory.volume_pi_pi, Fin.prod_univ_three]
    simp only [Real.volume_Icc]
    change (ENNReal.ofReal (2 * H2 - -(2 * H2)) * ENNReal.ofReal (2 * H3 - -(2 * H3)) *
      ENNReal.ofReal (2 * H4eff - -(2 * H4eff))).toReal = 64 * H2 * H3 * H4eff
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hdual : ∀ (t : ℝ) (y : Fin 3 → ℝ),
      dualNorm (regime1BoxKn H2 H3 H4eff) y ≤ t →
      |y 1| ≤ t / (2 * H3) ∧ |y 2| ≤ t / (2 * H4eff) := by
    intro t y hy
    have hz1_mem : (![0, 2 * H3, 0] : Fin 3 → ℝ) ∈ regime1BoxKn H2 H3 H4eff := by
      change (-(2 * H2) ≤ 0 ∧ 0 ≤ 2 * H2) ∧
        (-(2 * H3) ≤ 2 * H3 ∧ 2 * H3 ≤ 2 * H3) ∧
        (-(2 * H4eff) ≤ 0 ∧ 0 ≤ 2 * H4eff)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hz2_mem : (![0, 0, 2 * H4eff] : Fin 3 → ℝ) ∈ regime1BoxKn H2 H3 H4eff := by
      change (-(2 * H2) ≤ 0 ∧ 0 ≤ 2 * H2) ∧
        (-(2 * H3) ≤ 0 ∧ 0 ≤ 2 * H3) ∧
        (-(2 * H4eff) ≤ 2 * H4eff ∧ 2 * H4eff ≤ 2 * H4eff)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have h1 := (abs_dotProduct_le_dualNorm hcomp y ![0, 2 * H3, 0] hz1_mem).trans hy
    have h2 := (abs_dotProduct_le_dualNorm hcomp y ![0, 0, 2 * H4eff] hz2_mem).trans hy
    simp only [dotProduct, Fin.sum_univ_three] at h1 h2
    change |y 0 * 0 + y 1 * (2 * H3) + y 2 * 0| ≤ t at h1
    change |y 0 * 0 + y 1 * 0 + y 2 * (2 * H4eff)| ≤ t at h2
    have h1' : |y 1| * (2 * H3) ≤ t := by
      have heq : y 0 * 0 + y 1 * (2 * H3) + y 2 * 0 = y 1 * (2 * H3) := by ring
      have habs : |2 * H3| = 2 * H3 := abs_of_pos (by positivity)
      rwa [heq, abs_mul, habs] at h1
    have h2' : |y 2| * (2 * H4eff) ≤ t := by
      have heq : y 0 * 0 + y 1 * 0 + y 2 * (2 * H4eff) = y 2 * (2 * H4eff) := by ring
      have habs : |2 * H4eff| = 2 * H4eff := abs_of_pos (by positivity)
      rwa [heq, abs_mul, habs] at h2
    exact ⟨(le_div_iff₀ (by positivity)).mpr h1', (le_div_iff₀ (by positivity)).mpr h2'⟩
  exact ⟨hbody, hvol, hdual⟩

private lemma regime2_box_params
    (Y2 Y3 Y4 V M H2 H3 H4 : ℝ)
    (hY2 : 0 < Y2) (hY3 : 0 < Y3) (hY4 : 0 < Y4)
    (hV : 0 < V) (hM : 0 < M)
    (hH2 : 0 < H2) (hH3 : 0 < H3) (hH4 : 0 < H4)
    (hδ23 : boxDelta Y2 V M H2 ≤ boxDelta Y3 V M H3)
    (hδ34 : boxDelta Y3 V M H3 ≤ boxDelta Y4 V M H4)
    (hδ3_lt : boxDelta Y3 V M H3 < (1 : ℝ) / 1000) :
    boxDmid Y2 Y3 Y4 V M H2 H3 H4 = (boxDelta Y3 V M H3)⁻¹ ∧
    0 < boxDmid Y2 Y3 Y4 V M H2 H3 H4 ∧
    boxWMid Y2 Y3 Y4 H2 H3 H4 = boxW Y3 H3 ∧
    boxW Y4 H4 ≤ boxW Y3 H3 := by
  have hδ_mid : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = boxDelta Y3 V M H3 := by
    simp only [boxDeltaMid, median3, min_eq_left hδ23, max_eq_right hδ23, min_eq_left hδ34]
  have hDmid : boxDmid Y2 Y3 Y4 V M H2 H3 H4 = (boxDelta Y3 V M H3)⁻¹ := by
    simp only [boxDmid, hδ_mid, if_neg (not_le.mpr hδ3_lt)]
  have hδ3_pos : 0 < boxDelta Y3 V M H3 := by unfold boxDelta; positivity
  have hDmid_pos : 0 < boxDmid Y2 Y3 Y4 V M H2 H3 H4 := by rw [hDmid]; positivity
  have hw_anti : ∀ {Ya Yb Ha Hb : ℝ}, 0 < Ya → 0 < Yb → 0 < Ha → 0 < Hb →
      boxDelta Ya V M Ha ≤ boxDelta Yb V M Hb → boxW Yb Hb ≤ boxW Ya Ha := by
    intro Ya Yb Ha Hb hYa hYb hHa hHb hle
    unfold boxDelta at hle
    have hcross : Ya * M * (V * Hb ^ 2) ≤ Yb * M * (V * Ha ^ 2) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mp hle
    have hcross' : Hb ^ 2 * Ya ≤ Ha ^ 2 * Yb := by
      refine le_of_mul_le_mul_right ?_ (show 0 < M * V by positivity)
      calc (Hb ^ 2 * Ya) * (M * V) = Ya * M * (V * Hb ^ 2) := by ring
        _ ≤ Yb * M * (V * Ha ^ 2) := hcross
        _ = (Ha ^ 2 * Yb) * (M * V) := by ring
    have hsq : (boxW Yb Hb) ^ 2 ≤ (boxW Ya Ha) ^ 2 := by
      unfold boxW
      rw [div_pow, div_pow, Real.sq_sqrt hYb.le, Real.sq_sqrt hYa.le]
      exact (div_le_div_iff₀ hYb hYa).mpr hcross'
    have hWb : 0 ≤ boxW Yb Hb := by unfold boxW; positivity
    have hWa : 0 ≤ boxW Ya Ha := by unfold boxW; positivity
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hWb, abs_of_nonneg hWa] at habs
  have hW32 : boxW Y3 H3 ≤ boxW Y2 H2 := hw_anti hY2 hY3 hH2 hH3 hδ23
  have hW43 : boxW Y4 H4 ≤ boxW Y3 H3 := hw_anti hY3 hY4 hH3 hH4 hδ34
  have hWMid : boxWMid Y2 Y3 Y4 H2 H3 H4 = boxW Y3 H3 := by
    simp only [boxWMid, median3, min_eq_right hW32, max_eq_left hW32,
      min_eq_right (hW43.trans hW32), max_eq_left hW43]
  exact ⟨hDmid, hDmid_pos, hWMid, hW43⟩

set_option maxHeartbeats 800000 in
theorem refined_dual_min_bounds
    (Y1 Y2 Y3 Y4 V Q2' Q3' Q4' M H2 H3 : ℝ)
    (hY1 : 0 < Y1) (hY2 : 0 < Y2) (hY3 : 0 < Y3) (hY4 : 0 < Y4)
    (hV : 0 < V) (hQ2' : 0 < Q2') (hQ3' : 0 < Q3') (hQ4' : 0 < Q4')
    (hM : 0 < M) (hH2 : 0 < H2) (hH3 : 0 < H3)
    (g0 : ℕ) (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ)
    (hv1 : (v1 : ℝ) ∈ Set.Ico V (2 * V))
    (hq2 : |(q2 : ℝ)| ∈ Set.Ico Q2' (2 * Q2'))
    (hq3 : |(q3 : ℝ)| ∈ Set.Ico Q3' (2 * Q3'))
    (hq4 : |(q4 : ℝ)| ∈ Set.Ico Q4' (2 * Q4'))
    (hM1 : |((q2 * q3 * q4 - v1 ^ 3 : ℤ) : ℝ)| ∈ Set.Ico M (2 * M))
    (L : RefinedLattice S v1 q2 q3 q4)
    {pair : Rank2Pair} (d : Rank2Datum pair)
    (hd : d.Realizes g0 S v1 q2 q3 q4)
    (hy1 : (d.y1 : ℝ) ∈ Set.Ico Y1 (2 * Y1))
    (hy2 : (d.y2 : ℝ) ∈ Set.Ico Y2 (2 * Y2))
    (hy3 : (d.y3 : ℝ) ∈ Set.Ico Y3 (2 * Y3))
    (hy4 : (d.y4 : ℝ) ∈ Set.Ico Y4 (2 * Y4)) :
    (∀ H4 : ℝ, 0 < H4 →
      intVecToReal d.uF ∈
        (L.realLattice : Set (Fin 3 → ℝ)) ∩
          rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ)
            (shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4) →
      |(d.n2 : ℝ)| ∈ Set.Ico H2 (2 * H2) →
      |(d.n3 : ℝ)| ∈ Set.Ico H3 (2 * H3) →
      |(d.n4 : ℝ)| ∈ Set.Ico H4 (2 * H4) →
      boxDelta Y2 V M H2 ≤ boxDelta Y3 V M H3 →
      boxDelta Y3 V M H3 ≤ boxDelta Y4 V M H4 →
      boxDelta Y3 V M H3 < (1 : ℝ) / 1000 →
      (MeasureTheory.volume
        (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ)
          (shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4))).toReal /
        (latticeCovolume L.realLattice *
          dualFirstMin L.realLattice
            (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ)
              (shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4))) ≤
      2 * ((MeasureTheory.volume
          (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ)
            (shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4))).toReal /
          latticeCovolume L.realLattice) +
        460800 *
          ((Real.sqrt (Y2 * Y3 * Y4) * boxWMid Y2 Y3 Y4 H2 H3 H4) /
            (Real.sqrt Y1 * boxDmid Y2 Y3 Y4 V M H2 H3 H4)) *
          ((1 : ℝ) / ((g0 : ℝ) * (S.Mgood (q2 * q3 * q4 - v1 ^ 3) : ℝ)) *
            ∏ p ∈ S.primes,
              (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
                (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ)))) ∧
    (∀ H4eff : ℝ, 0 < H4eff → H4eff ≤ 2 * H3 →
      intVecToReal d.uF ∈
        (L.realLattice : Set (Fin 3 → ℝ)) ∩
          rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ)
            (regime1BoxKn H2 H3 H4eff) →
      |(d.n2 : ℝ)| ∈ Set.Ico H2 (2 * H2) →
      |(d.n3 : ℝ)| ∈ Set.Ico H3 (2 * H3) →
      |(d.n4 : ℝ)| ∈ Set.Ico (1 : ℝ) H4eff →
      Y2 ≤ Y1 → Y3 ≤ Y1 → Y4 ≤ Y1 →
      (MeasureTheory.volume
        (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ)
          (regime1BoxKn H2 H3 H4eff))).toReal /
        (latticeCovolume L.realLattice *
          dualFirstMin L.realLattice
            (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ)
              (regime1BoxKn H2 H3 H4eff))) ≤
      2 * ((MeasureTheory.volume
          (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ)
            (regime1BoxKn H2 H3 H4eff))).toReal /
          latticeCovolume L.realLattice) +
        64 * Real.sqrt 10 * H3 * Real.sqrt Y2 *
          ((1 : ℝ) / ((g0 : ℝ) * (S.Mgood (q2 * q3 * q4 - v1 ^ 3) : ℝ)) *
            ∏ p ∈ S.primes,
              (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
                (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ)))) := by
  obtain ⟨hMmid_pos, hMgood_pos, hdisc, hzlat, hCov⟩ :=
    refinedLattice_discrete_and_covolume g0 S v1 q2 q3 q4 ⟨pair, d, hd⟩ L
  let _ : DiscreteTopology L.realLattice := hdisc
  let _ : IsZLattice ℝ L.realLattice := hzlat
  have hg0_pos : 1 ≤ g0 := hd.2.1 ▸ d.g0_pos
  have hg0_posR : (0 : ℝ) < (g0 : ℝ) := Nat.cast_pos.mpr hg0_pos
  have hMgood_posR : (0 : ℝ) < (S.Mgood (q2 * q3 * q4 - v1 ^ 3) : ℝ) :=
    Nat.cast_pos.mpr hMgood_pos
  have hF2 : (0 : ℝ) < (S.F2 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0_pos 0)
  have hF3 : (0 : ℝ) < (S.F3 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0_pos 1)
  have hF4 : (0 : ℝ) < (S.F4 g0 : ℝ) := Nat.cast_pos.mpr (S.FF_pos hg0_pos 2)
  have hCov_pos : 0 < latticeCovolume L.realLattice := by
    rw [hCov]
    have h1 : (0 : ℝ) < (S.Mmid (q2 * q3 * q4 - v1 ^ 3) : ℝ) := Nat.cast_pos.mpr hMmid_pos
    have h2 : (0 : ℝ) < (S.Plin : ℝ) := Nat.cast_pos.mpr S.Plin_pos
    positivity
  have hprod_nonneg : 0 ≤
      ∏ p ∈ S.primes,
        (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
          (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ)) :=
    Finset.prod_nonneg fun p _ =>
      zpow_nonneg (Nat.cast_nonneg p) _
  have hRloc_nonneg : 0 ≤
      ((1 : ℝ) / ((g0 : ℝ) * (S.Mgood (q2 * q3 * q4 - v1 ^ 3) : ℝ)) *
        ∏ p ∈ S.primes,
          (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
            (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ))) :=
    mul_nonneg (by positivity) hprod_nonneg
  have hL36_ineq : ∀ w ∈ fourthIdealImage d, w ≠ 0 → |(d.n2 : ℝ)| ∈ Set.Ico H2 (2 * H2) →
      H2 ^ 2 * Y1 ≤ 8 * Y2 * (Y3 * (w 1 : ℝ) ^ 2 + Y4 * (w 2 : ℝ) ^ 2) := by
    intro w hw_mem hw_ne hn2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hnorm⟩ := fourth_ideal_embedding d
    have hZ := hnorm w hw_mem hw_ne 0 1 2 (by decide) (by decide) (by decide)
    rw [Rank2Datum.nF_zero, Rank2Datum.yF_zero, Rank2Datum.yF_one, Rank2Datum.yF_two] at hZ
    have hR : (d.n2 : ℝ) ^ 2 * (d.y1 : ℝ) ≤
        2 * (d.y2 : ℝ) * ((d.y3 : ℝ) * (w 1 : ℝ) ^ 2 + (d.y4 : ℝ) * (w 2 : ℝ) ^ 2) := by
      exact_mod_cast hZ
    have hn2_sq : H2 ^ 2 ≤ (d.n2 : ℝ) ^ 2 := by
      have hle : H2 ≤ |(d.n2 : ℝ)| := hn2.1
      have hsq : H2 ^ 2 ≤ |(d.n2 : ℝ)| ^ 2 := sq_le_sq' (by linarith) hle
      rwa [sq_abs] at hsq
    have hlhs : H2 ^ 2 * Y1 ≤ (d.n2 : ℝ) ^ 2 * (d.y1 : ℝ) :=
      mul_le_mul hn2_sq hy1.1 hY1.le (sq_nonneg _)
    have hy2_le : (d.y2 : ℝ) ≤ 2 * Y2 := hy2.2.le
    have hy3_le : (d.y3 : ℝ) ≤ 2 * Y3 := hy3.2.le
    have hy4_le : (d.y4 : ℝ) ≤ 2 * Y4 := hy4.2.le
    have hinner : (d.y3 : ℝ) * (w 1 : ℝ) ^ 2 + (d.y4 : ℝ) * (w 2 : ℝ) ^ 2 ≤
        2 * Y3 * (w 1 : ℝ) ^ 2 + 2 * Y4 * (w 2 : ℝ) ^ 2 := by
      gcongr
    have hrhs : 2 * (d.y2 : ℝ) * ((d.y3 : ℝ) * (w 1 : ℝ) ^ 2 + (d.y4 : ℝ) * (w 2 : ℝ) ^ 2) ≤
        8 * Y2 * (Y3 * (w 1 : ℝ) ^ 2 + Y4 * (w 2 : ℝ) ^ 2) := by
      have h0 : 0 ≤ (d.y3 : ℝ) * (w 1 : ℝ) ^ 2 + (d.y4 : ℝ) * (w 2 : ℝ) ^ 2 := by positivity
      calc 2 * (d.y2 : ℝ) * ((d.y3 : ℝ) * (w 1 : ℝ) ^ 2 + (d.y4 : ℝ) * (w 2 : ℝ) ^ 2)
          ≤ 2 * (2 * Y2) * (2 * Y3 * (w 1 : ℝ) ^ 2 + 2 * Y4 * (w 2 : ℝ) ^ 2) :=
            mul_le_mul (by linarith) hinner h0 (by positivity)
        _ = 8 * Y2 * (Y3 * (w 1 : ℝ) ^ 2 + Y4 * (w 2 : ℝ) ^ 2) := by ring
    exact hlhs.trans (hR.trans hrhs)
  let Rloc : ℝ :=
    ((1 : ℝ) / ((g0 : ℝ) * (S.Mgood (q2 * q3 * q4 - v1 ^ 3) : ℝ)) *
      ∏ p ∈ S.primes,
        (p : ℝ) ^ (-(((S.tau p).fMid + (S.tau p).extra + (S.tau p).eMid +
          (if p ∣ S.Plin then (1 : ℕ) else 0) : ℕ) : ℤ)))
  let Fprod : ℝ := (S.F2 g0 : ℝ) * (S.F3 g0 : ℝ) * (S.F4 g0 : ℝ)
  have hFprod_pos : 0 < Fprod := by positivity
  have h_short : ∀ (Kn : Set (Fin 3 → ℝ)), IsSymmConvexBody Kn →
      intVecToReal d.uF ∈
        (L.realLattice : Set (Fin 3 → ℝ)) ∩
          rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn →
      |(d.n2 : ℝ)| ∈ Set.Ico H2 (2 * H2) →
      dualFirstMin L.realLattice
        (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn) < 1 / 2 →
      ∃ (GM : ℝ) (ytilde : Fin 3 → ℝ),
        0 < GM ∧
        GM / (Fprod * latticeCovolume L.realLattice) = Rloc ∧
        dualNorm Kn ytilde =
          dualFirstMin L.realLattice
            (rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn) ∧
        H2 ^ 2 * Y1 ≤ 8 * Y2 * GM ^ 2 * (Y3 * (ytilde 1) ^ 2 + Y4 * (ytilde 2) ^ 2) := by
    intro Kn hKn hu_mem hn2 ht'_lt
    let Ku := rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn
    obtain ⟨hKu_body, _, hKu_dual⟩ :=
      rescaledBodyKu_props (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) hF2 hF3 hF4 Kn hKn
    rcases hu_mem.1 with ⟨u', hu'_lat, hu'_eq⟩
    have hu_lat : d.uF ∈ L.lattice := intVecToReal_injective hu'_eq ▸ hu'_lat
    obtain ⟨_, _, _, _, _, ystar, hystar_mem, hystar_ne, hystar_norm⟩ :=
      exists_basis_attaining_succMinima L.realLattice Ku (by decide) hKu_body
    obtain ⟨k, hk⟩ := mem_dualLattice.mp hystar_mem (intVecToReal d.uF) hu_mem.1
    have hk_abs : |(k : ℝ)| < 1 / 2 := by
      have hle := abs_dotProduct_le_dualNorm hKu_body.isCompact ystar (intVecToReal d.uF) hu_mem.2
      rw [hk, hystar_norm] at hle
      exact lt_of_le_of_lt hle ht'_lt
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
      have hcast : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := Int.cast_abs
      have h1R : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← hcast]; exact_mod_cast h1
      linarith
    have hy_orth : dotProduct ystar (intVecToReal d.uF) = 0 := by
      rw [hk, hk0, Int.cast_zero]
    obtain ⟨wu, Geff, w, hwu, _, hGeff_pos, hGeff_eq, hw, hw_mem, hw_ne⟩ :=
      dual_vector_lift_mem_fourth_ideal d hd L hu_lat ystar hystar_mem hystar_ne hy_orth
    let GM : ℝ := (Geff : ℝ) * (S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℝ)
    let ytilde : Fin 3 → ℝ :=
      ![ystar 0 / (S.F2 g0 : ℝ), ystar 1 / (S.F3 g0 : ℝ), ystar 2 / (S.F4 g0 : ℝ)]
    have hGM_pos : 0 < GM := by
      have h1 : (0 : ℝ) < (Geff : ℝ) := Nat.cast_pos.mpr hGeff_pos
      have h2 : (0 : ℝ) < (S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hMmid_pos S.Plin_pos)
      positivity
    have hGM_rloc : GM / (Fprod * latticeCovolume L.realLattice) = Rloc :=
      rloc_eq_of_lift d hd L Geff hGeff_eq hMmid_pos hCov
    have hytilde_norm : dualNorm Kn ytilde = dualFirstMin L.realLattice Ku := by
      rw [← hystar_norm, hKu_dual]
    have hw1 : (w 1 : ℝ) = GM * ytilde 1 := by
      rw [hw 1, hwu 1, BadPrimeSpec.FF_one]
      change ((Geff : ℝ) / (S.F3 g0 : ℝ)) *
          ((S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℝ) * ystar 1) =
        ((Geff : ℝ) * (S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℝ)) * (ystar 1 / (S.F3 g0 : ℝ))
      ring
    have hw2 : (w 2 : ℝ) = GM * ytilde 2 := by
      rw [hw 2, hwu 2, BadPrimeSpec.FF_two]
      change ((Geff : ℝ) / (S.F4 g0 : ℝ)) *
          ((S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℝ) * ystar 2) =
        ((Geff : ℝ) * (S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℝ)) * (ystar 2 / (S.F4 g0 : ℝ))
      ring
    have hineq0 := hL36_ineq w hw_mem hw_ne hn2
    rw [hw1, hw2] at hineq0
    refine ⟨GM, ytilde, hGM_pos, hGM_rloc, hytilde_norm, ?_⟩
    calc H2 ^ 2 * Y1
        ≤ 8 * Y2 * (Y3 * (GM * ytilde 1) ^ 2 + Y4 * (GM * ytilde 2) ^ 2) := hineq0
      _ = 8 * Y2 * GM ^ 2 * (Y3 * (ytilde 1) ^ 2 + Y4 * (ytilde 2) ^ 2) := by ring
  refine ⟨?_, ?_⟩
  · intro H4 hH4 hu_mem hn2 hn3 hn4 hδ23 hδ34 hδ3_lt
    let Kn := shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4
    let Ku := rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn
    let t' := dualFirstMin L.realLattice Ku
    let Dmid := boxDmid Y2 Y3 Y4 V M H2 H3 H4
    let WMid := boxWMid Y2 Y3 Y4 H2 H3 H4
    obtain ⟨hKn_body, _, hKn_vol_le, hKn_dual⟩ :=
      shrunk_parallelepiped_spec Y2 Y3 Y4 V Q2' Q3' Q4' M H2 H3 H4
        hY2 hY3 hY4 hV hQ2' hQ3' hQ4' hM hH2 hH3 hH4 hδ23 hδ34
        v1 q2 q3 q4 hv1 hq2 hq3 hq4 hM1
    obtain ⟨_, hDmid_pos, hWMid_eq, _⟩ :=
      regime2_box_params Y2 Y3 Y4 V M H2 H3 H4 hY2 hY3 hY4 hV hM hH2 hH3 hH4 hδ23 hδ34 hδ3_lt
    obtain ⟨hKu_body, hKu_vol_eq, _⟩ :=
      rescaledBodyKu_props (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) hF2 hF3 hF4 Kn hKn_body
    have ht'_pos : 0 < t' :=
      (exists_basis_attaining_succMinima L.realLattice Ku (by decide) hKu_body).2.2.2.2.1
    have hWMid_pos : 0 < WMid := by
      change 0 < boxWMid Y2 Y3 Y4 H2 H3 H4
      rw [hWMid_eq]
      unfold boxW
      positivity
    by_cases ht'_lt : t' < 1 / 2
    · obtain ⟨GM, ytilde, hGM_pos, hGM_rloc, hytilde_norm, hineq⟩ :=
        h_short Kn hKn_body hu_mem hn2 ht'_lt
      obtain ⟨_, hy1_bd, hy2_bd⟩ := hKn_dual t' ht'_pos ytilde hytilde_norm.le
      have hy1_sq : (ytilde 1) ^ 2 ≤ (t' * Dmid / H3) ^ 2 := by
        have habs : |ytilde 1| ≤ |t' * Dmid / H3| := by
          rwa [abs_of_nonneg (show 0 ≤ t' * Dmid / H3 by positivity)]
        exact sq_le_sq.mpr habs
      have hy2_sq : (ytilde 2) ^ 2 ≤ (t' * Dmid / H4) ^ 2 := by
        have habs : |ytilde 2| ≤ |t' * Dmid / H4| := by
          rwa [abs_of_nonneg (show 0 ≤ t' * Dmid / H4 by positivity)]
        exact sq_le_sq.mpr habs
      have hYH34 : Y3 / H3 ^ 2 ≤ Y4 / H4 ^ 2 := by
        have hcross : (Y3 * M) * (V * H4 ^ 2) ≤ (Y4 * M) * (V * H3 ^ 2) :=
          (div_le_div_iff₀ (by positivity) (by positivity)).mp hδ34
        have hcross' : Y3 * H4 ^ 2 ≤ Y4 * H3 ^ 2 := by
          refine le_of_mul_le_mul_right ?_ (show 0 < M * V by positivity)
          calc (Y3 * H4 ^ 2) * (M * V) = (Y3 * M) * (V * H4 ^ 2) := by ring
            _ ≤ (Y4 * M) * (V * H3 ^ 2) := hcross
            _ = (Y4 * H3 ^ 2) * (M * V) := by ring
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hcross'
      have hsum_le : Y3 * (ytilde 1) ^ 2 + Y4 * (ytilde 2) ^ 2 ≤
          2 * (t' * Dmid) ^ 2 * (Y4 / H4 ^ 2) := by
        calc Y3 * (ytilde 1) ^ 2 + Y4 * (ytilde 2) ^ 2
            ≤ Y3 * (t' * Dmid / H3) ^ 2 + Y4 * (t' * Dmid / H4) ^ 2 := by gcongr
          _ = (t' * Dmid) ^ 2 * (Y3 / H3 ^ 2 + Y4 / H4 ^ 2) := by ring
          _ ≤ (t' * Dmid) ^ 2 * (Y4 / H4 ^ 2 + Y4 / H4 ^ 2) := by gcongr
          _ = 2 * (t' * Dmid) ^ 2 * (Y4 / H4 ^ 2) := by ring
      have hsq_ineq : (H2 * H4 * Real.sqrt Y1) ^ 2 ≤
          (4 * GM * t' * Dmid * Real.sqrt Y2 * Real.sqrt Y4) ^ 2 := by
        have h1 : H2 ^ 2 * Y1 ≤ 8 * Y2 * GM ^ 2 * (2 * (t' * Dmid) ^ 2 * (Y4 / H4 ^ 2)) :=
          hineq.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        have h2 : H2 ^ 2 * Y1 * H4 ^ 2 ≤
            8 * Y2 * GM ^ 2 * (2 * (t' * Dmid) ^ 2 * (Y4 / H4 ^ 2)) * H4 ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have hH4_ne : H4 ^ 2 ≠ 0 := by positivity
        have hl : (H2 * H4 * Real.sqrt Y1) ^ 2 = H2 ^ 2 * Y1 * H4 ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt hY1.le]
          ring
        have hr : (4 * GM * t' * Dmid * Real.sqrt Y2 * Real.sqrt Y4) ^ 2 =
            8 * Y2 * GM ^ 2 * (2 * (t' * Dmid) ^ 2 * (Y4 / H4 ^ 2)) * H4 ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt hY2.le, Real.sq_sqrt hY4.le]
          field_simp
          ring
        linarith
      have h_prod : H2 * H4 * Real.sqrt Y1 ≤
          4 * GM * t' * Dmid * Real.sqrt Y2 * Real.sqrt Y4 := by
        have habs := sq_le_sq.mp hsq_ineq
        have ha : |H2 * H4 * Real.sqrt Y1| = H2 * H4 * Real.sqrt Y1 :=
          abs_of_nonneg (by positivity)
        have hb : |4 * GM * t' * Dmid * Real.sqrt Y2 * Real.sqrt Y4| =
            4 * GM * t' * Dmid * Real.sqrt Y2 * Real.sqrt Y4 :=
          abs_of_nonneg (by positivity)
        rwa [ha, hb] at habs
      have hKu_vol_le : (MeasureTheory.volume Ku).toReal ≤
          Fprod⁻¹ * (115200 * (H2 * H3 * H4 / Dmid ^ 2)) := by
        have hle_enn : MeasureTheory.volume Ku ≤
            ENNReal.ofReal (Fprod⁻¹ * (115200 * (H2 * H3 * H4 / Dmid ^ 2))) := by
          rw [hKu_vol_eq, ENNReal.ofReal_mul (by positivity)]
          gcongr
        have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
        rwa [ENNReal.toReal_ofReal (by positivity)] at hmono
      have hdiv_le : (H2 * H4) / (Dmid * t') ≤
          (4 * GM * Real.sqrt Y2 * Real.sqrt Y4) / Real.sqrt Y1 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (H2 * H4) * Real.sqrt Y1 = H2 * H4 * Real.sqrt Y1 := by ring
          _ ≤ 4 * GM * t' * Dmid * Real.sqrt Y2 * Real.sqrt Y4 := h_prod
          _ = (4 * GM * Real.sqrt Y2 * Real.sqrt Y4) * (Dmid * t') := by ring
      have hmain : (MeasureTheory.volume Ku).toReal / (latticeCovolume L.realLattice * t') ≤
          460800 * ((Real.sqrt (Y2 * Y3 * Y4) * WMid) / (Real.sqrt Y1 * Dmid)) * Rloc := by
        have hsqrt123 : Real.sqrt (Y2 * Y3 * Y4) =
            Real.sqrt Y2 * Real.sqrt Y3 * Real.sqrt Y4 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hY2.le]
        have hsqrt3_ne : Real.sqrt Y3 ≠ 0 := (Real.sqrt_pos.mpr hY3).ne'
        have hsqrt1_ne : Real.sqrt Y1 ≠ 0 := (Real.sqrt_pos.mpr hY1).ne'
        have hF_ne : Fprod ≠ 0 := hFprod_pos.ne'
        have hCov_ne : latticeCovolume L.realLattice ≠ 0 := hCov_pos.ne'
        have hDmid_ne : Dmid ≠ 0 := hDmid_pos.ne'
        have ht'_ne : t' ≠ 0 := ht'_pos.ne'
        calc (MeasureTheory.volume Ku).toReal / (latticeCovolume L.realLattice * t')
            ≤ (Fprod⁻¹ * (115200 * (H2 * H3 * H4 / Dmid ^ 2))) /
                (latticeCovolume L.realLattice * t') := by gcongr
          _ = (115200 * H3 / (Fprod * latticeCovolume L.realLattice * Dmid)) *
                ((H2 * H4) / (Dmid * t')) := by field_simp
          _ ≤ (115200 * H3 / (Fprod * latticeCovolume L.realLattice * Dmid)) *
                ((4 * GM * Real.sqrt Y2 * Real.sqrt Y4) / Real.sqrt Y1) := by gcongr
          _ = 460800 * ((Real.sqrt (Y2 * Y3 * Y4) * WMid) / (Real.sqrt Y1 * Dmid)) * Rloc := by
                dsimp only [WMid]
                rw [← hGM_rloc, hWMid_eq, hsqrt123]
                dsimp only [boxW]
                field_simp
                ring
      have h2_nonneg : 0 ≤ 2 * ((MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice) :=
        by positivity
      linarith
    · have ht'_ge : 1 / 2 ≤ t' := not_lt.mp ht'_lt
      have ht'_inv : t'⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ ht'_pos (by norm_num)]
        linarith
      have h1 : (MeasureTheory.volume Ku).toReal / (latticeCovolume L.realLattice * t') ≤
          2 * ((MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice) := by
        calc (MeasureTheory.volume Ku).toReal / (latticeCovolume L.realLattice * t')
            = ((MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice) * t'⁻¹ := by
                rw [div_mul_eq_div_div, div_eq_mul_inv]
          _ ≤ ((MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice) * 2 :=
                mul_le_mul_of_nonneg_left ht'_inv (by positivity)
          _ = 2 * ((MeasureTheory.volume Ku).toReal / latticeCovolume L.realLattice) := by ring
      have h2_nonneg : 0 ≤ 460800 *
          ((Real.sqrt (Y2 * Y3 * Y4) * WMid) / (Real.sqrt Y1 * Dmid)) * Rloc :=
        mul_nonneg (by positivity) hRloc_nonneg
      linarith
  · intro H4eff hH4eff hH4eff_le hu_mem hn2 hn3 hn4 hY21 hY31 hY41
    let Kn1 := regime1BoxKn H2 H3 H4eff
    let Ku1 := rescaledBodyKu (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) Kn1
    let t' := dualFirstMin L.realLattice Ku1
    obtain ⟨hKn1_body, hKn1_vol, hKn1_dual⟩ := regime1BoxKn_props H2 H3 H4eff hH2 hH3 hH4eff
    obtain ⟨hKu1_body, hKu1_vol_eq, _⟩ :=
      rescaledBodyKu_props (S.F2 g0 : ℝ) (S.F3 g0 : ℝ) (S.F4 g0 : ℝ) hF2 hF3 hF4 Kn1 hKn1_body
    have ht'_pos : 0 < t' :=
      (exists_basis_attaining_succMinima L.realLattice Ku1 (by decide) hKu1_body).2.2.2.2.1
    by_cases ht'_lt : t' < 1 / 2
    · obtain ⟨GM, ytilde, hGM_pos, hGM_rloc, hytilde_norm, hineq⟩ :=
        h_short Kn1 hKn1_body hu_mem hn2 ht'_lt
      obtain ⟨hy1_bd, hy2_bd⟩ := hKn1_dual t' ytilde hytilde_norm.le
      have hy1_bd' : |ytilde 1| ≤ t' / H4eff :=
        hy1_bd.trans (div_le_div_of_nonneg_left ht'_pos.le hH4eff hH4eff_le)
      have hy1_sq : (ytilde 1) ^ 2 ≤ (t' / H4eff) ^ 2 := by
        have habs : |ytilde 1| ≤ |t' / H4eff| := by
          rwa [abs_of_nonneg (show 0 ≤ t' / H4eff by positivity)]
        exact sq_le_sq.mpr habs
      have hy2_sq : (ytilde 2) ^ 2 ≤ (t' / (2 * H4eff)) ^ 2 := by
        have habs : |ytilde 2| ≤ |t' / (2 * H4eff)| := by
          rwa [abs_of_nonneg (show 0 ≤ t' / (2 * H4eff) by positivity)]
        exact sq_le_sq.mpr habs
      have hsum_le : Y3 * (ytilde 1) ^ 2 + Y4 * (ytilde 2) ^ 2 ≤
          (5 / 4) * Y1 * t' ^ 2 / H4eff ^ 2 := by
        calc Y3 * (ytilde 1) ^ 2 + Y4 * (ytilde 2) ^ 2
            ≤ Y1 * (t' / H4eff) ^ 2 + Y1 * (t' / (2 * H4eff)) ^ 2 := by gcongr
          _ = (5 / 4) * Y1 * t' ^ 2 / H4eff ^ 2 := by ring
      have hsq_ineq : (H2 * H4eff) ^ 2 ≤ (Real.sqrt 10 * Real.sqrt Y2 * GM * t') ^ 2 := by
        have h1 : H2 ^ 2 * Y1 ≤ 8 * Y2 * GM ^ 2 * ((5 / 4) * Y1 * t' ^ 2 / H4eff ^ 2) :=
          hineq.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        have h2 : H2 ^ 2 * Y1 * H4eff ^ 2 ≤
            8 * Y2 * GM ^ 2 * ((5 / 4) * Y1 * t' ^ 2 / H4eff ^ 2) * H4eff ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        have hH4_ne : H4eff ^ 2 ≠ 0 := by positivity
        have h2' : (H2 ^ 2 * H4eff ^ 2) * Y1 ≤ (10 * Y2 * GM ^ 2 * t' ^ 2) * Y1 := by
          have heq : 8 * Y2 * GM ^ 2 * ((5 / 4) * Y1 * t' ^ 2 / H4eff ^ 2) * H4eff ^ 2 =
              (10 * Y2 * GM ^ 2 * t' ^ 2) * Y1 := by
            field_simp
            norm_num
          linarith
        have h3 : H2 ^ 2 * H4eff ^ 2 ≤ 10 * Y2 * GM ^ 2 * t' ^ 2 :=
          le_of_mul_le_mul_right h2' hY1
        have hl : (H2 * H4eff) ^ 2 = H2 ^ 2 * H4eff ^ 2 := by ring
        have hr : (Real.sqrt 10 * Real.sqrt Y2 * GM * t') ^ 2 = 10 * Y2 * GM ^ 2 * t' ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sq_sqrt hY2.le]
        linarith
      have h_prod1 : H2 * H4eff ≤ Real.sqrt 10 * Real.sqrt Y2 * GM * t' := by
        have habs := sq_le_sq.mp hsq_ineq
        have ha : |H2 * H4eff| = H2 * H4eff := abs_of_nonneg (by positivity)
        have hb : |Real.sqrt 10 * Real.sqrt Y2 * GM * t'| =
            Real.sqrt 10 * Real.sqrt Y2 * GM * t' := abs_of_nonneg (by positivity)
        rwa [ha, hb] at habs
      have hKu1_vol : (MeasureTheory.volume Ku1).toReal =
          Fprod⁻¹ * (64 * H2 * H3 * H4eff) := by
        rw [hKu1_vol_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hKn1_vol]
      have hdiv_le : (H2 * H4eff) / t' ≤ Real.sqrt 10 * Real.sqrt Y2 * GM :=
        (div_le_iff₀ ht'_pos).mpr h_prod1
      have hmain : (MeasureTheory.volume Ku1).toReal / (latticeCovolume L.realLattice * t') ≤
          64 * Real.sqrt 10 * H3 * Real.sqrt Y2 * Rloc := by
        have hF_ne : Fprod ≠ 0 := hFprod_pos.ne'
        have hCov_ne : latticeCovolume L.realLattice ≠ 0 := hCov_pos.ne'
        have ht'_ne : t' ≠ 0 := ht'_pos.ne'
        calc (MeasureTheory.volume Ku1).toReal / (latticeCovolume L.realLattice * t')
            = (Fprod⁻¹ * (64 * H2 * H3 * H4eff)) / (latticeCovolume L.realLattice * t') := by
                rw [hKu1_vol]
          _ = (64 * H3 / (Fprod * latticeCovolume L.realLattice)) * ((H2 * H4eff) / t') := by
                field_simp
          _ ≤ (64 * H3 / (Fprod * latticeCovolume L.realLattice)) *
                (Real.sqrt 10 * Real.sqrt Y2 * GM) := by gcongr
          _ = 64 * Real.sqrt 10 * H3 * Real.sqrt Y2 * Rloc := by
                rw [← hGM_rloc]
                field_simp
      have h2_nonneg : 0 ≤ 2 * ((MeasureTheory.volume Ku1).toReal / latticeCovolume L.realLattice) :=
        by positivity
      linarith
    · have ht'_ge : 1 / 2 ≤ t' := not_lt.mp ht'_lt
      have ht'_inv : t'⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ ht'_pos (by norm_num)]
        linarith
      have h1 : (MeasureTheory.volume Ku1).toReal / (latticeCovolume L.realLattice * t') ≤
          2 * ((MeasureTheory.volume Ku1).toReal / latticeCovolume L.realLattice) := by
        calc (MeasureTheory.volume Ku1).toReal / (latticeCovolume L.realLattice * t')
            = ((MeasureTheory.volume Ku1).toReal / latticeCovolume L.realLattice) * t'⁻¹ := by
                rw [div_mul_eq_div_div, div_eq_mul_inv]
          _ ≤ ((MeasureTheory.volume Ku1).toReal / latticeCovolume L.realLattice) * 2 :=
                mul_le_mul_of_nonneg_left ht'_inv (by positivity)
          _ = 2 * ((MeasureTheory.volume Ku1).toReal / latticeCovolume L.realLattice) := by ring
      have h2_nonneg : 0 ≤ 64 * Real.sqrt 10 * H3 * Real.sqrt Y2 * Rloc :=
        mul_nonneg (by positivity) hRloc_nonneg
      linarith

end Cl3SecondMoment
end
