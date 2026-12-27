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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.L1_unit_cube_roots
import Formal.Cl3SecondMoment.L5_5a
import Formal.Cl3SecondMoment.L5_5b
import Formal.Cl3SecondMoment.L5_7b
import Formal.Cl3SecondMoment.L5_8
import Formal.Cl3SecondMoment.L5_9_P1_P2d
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma p59_squarefree_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    Squarefree (∏ p ∈ A, p) := by
  induction A using Finset.cons_induction with
  | empty => exact squarefree_one
  | cons p s hps ih =>
    rw [Finset.prod_cons]
    have hp : p.Prime := hA p (Finset.mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hA q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun hpq => hps (hpq ▸ hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩

private lemma p59_coprime_prod_primes {A B : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ q ∈ B, q.Prime) (hdisj : Disjoint A B) :
    Nat.Coprime (∏ p ∈ A, p) (∏ q ∈ B, q) :=
  Nat.Coprime.prod_left fun p hp =>
    Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hA p hp) (hB q hq)).mpr fun hpq =>
        Finset.disjoint_left.mp hdisj hp (hpq ▸ hq)

private lemma p59_dvd_prod_primes_iff {A : Finset ℕ} (hA : ∀ q ∈ A, q.Prime)
    {p : ℕ} (hp : p.Prime) : p ∣ (∏ q ∈ A, q) ↔ p ∈ A := by
  refine ⟨fun hdvd => ?_, fun hmem => Finset.dvd_prod_of_mem id hmem⟩
  induction A using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact False.elim (hp.not_dvd_one hdvd)
  | cons q s hqs ih =>
    rw [Finset.prod_cons, hp.dvd_mul] at hdvd
    rcases hdvd with hpq | hps
    · have hq : q.Prime := hA q (Finset.mem_cons_self q s)
      exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq) ▸ Finset.mem_cons_self p s
    · exact Finset.mem_cons_of_mem (ih (fun r hr => hA r (Finset.mem_cons_of_mem hr)) hps)

private lemma p59_prod_primes_dvd_Mbad (S : BadPrimeSpec) {A : Finset ℕ} (hA : A ⊆ S.primes) :
    (∏ p ∈ A, p) ∣ S.Mbad := by
  unfold BadPrimeSpec.Mbad
  calc (∏ p ∈ A, p)
      = ∏ p ∈ A, p ^ 1 := by simp
    _ ∣ ∏ p ∈ A, p ^ (S.tau p).e :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
          Nat.pow_dvd_pow p (S.isCandidate_tau (hA hp)).e_pos
    _ ∣ ∏ p ∈ S.primes, p ^ (S.tau p).e :=
        Finset.prod_dvd_prod_of_subset A S.primes _ hA

private lemma p59_coprime_eMid_prod_primes (S : BadPrimeSpec) {A : Finset ℕ}
    (hA : A ⊆ S.primes) (he0 : ∀ q ∈ A, (S.tau q).eMid = 0) :
    Nat.Coprime (∏ p ∈ S.primes, p ^ (S.tau p).eMid) (∏ q ∈ A, q) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  by_cases hpq : p = q
  · subst hpq
    rw [he0 p hq, pow_zero]
    exact Nat.coprime_one_left p
  · exact Nat.Coprime.pow_left _
      ((Nat.coprime_primes (S.prime_of_mem_primes hp) (S.prime_of_mem_primes (hA hq))).mpr hpq)

private lemma p59_Mbad_primeFactors (S : BadPrimeSpec) :
    S.Mbad.primeFactors = S.primes := by
  ext p
  rw [Nat.mem_primeFactors]
  refine ⟨fun ⟨hp, hdvd, _⟩ => ?_, fun hp => ⟨S.prime_of_mem_primes hp, ?_, S.Mbad_ne_zero⟩⟩
  · unfold BadPrimeSpec.Mbad at hdvd
    obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
    have hqp : p ∣ q := hp.dvd_of_dvd_pow hpq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (S.prime_of_mem_primes hq)).mp hqp
    exact heq ▸ hq
  · have hsub : ({p} : Finset ℕ) ⊆ S.primes := Finset.singleton_subset_iff.mpr hp
    simpa using p59_prod_primes_dvd_Mbad S hsub

private lemma p59_crt_finset_int {I : Finset ℕ} (m : ℕ → ℕ)
    (hcop : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Nat.Coprime (m p) (m q))
    (v : ℕ → ℤ) :
    ∃ x : ℤ, ∀ p ∈ I, (x : ZMod (m p)) = (v p : ZMod (m p)) := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨0, fun _ h => by simp at h⟩
  | cons p s hps ih =>
    obtain ⟨y, hy⟩ := ih (fun a ha b hb hab =>
      hcop a (Finset.mem_cons_of_mem ha) b (Finset.mem_cons_of_mem hb) hab)
    let P : ℕ := ∏ q ∈ s, m q
    have hcopP : Nat.Coprime (m p) P :=
      Nat.Coprime.prod_right fun q hq =>
        hcop p (Finset.mem_cons_self p s) q (Finset.mem_cons_of_mem hq)
          (fun hpq => hps (hpq ▸ hq))
    refine ⟨y + (v p - y) * (P : ℤ) * Nat.gcdB (m p) P, ?_⟩
    intro q hq
    rcases Finset.mem_cons.mp hq with rfl | hqs
    · have hbez : (1 : ℤ) = (m q : ℤ) * Nat.gcdA (m q) P + (P : ℤ) * Nat.gcdB (m q) P := by
        have h := Nat.gcd_eq_gcd_ab (m q) P
        have hgcd : Nat.gcd (m q) P = 1 := hcopP
        rw [hgcd, Nat.cast_one] at h
        exact h
      have hbez_mod : (P : ZMod (m q)) * (Nat.gcdB (m q) P : ZMod (m q)) = 1 := by
        have h := congrArg (Int.cast : ℤ → ZMod (m q)) hbez
        simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_self, zero_mul, zero_add] at h
        exact h.symm
      push_cast
      rw [mul_assoc ((v q : ZMod (m q)) - (y : ZMod (m q))), hbez_mod, mul_one, add_sub_cancel]
    · have hdvd : m q ∣ P := Finset.dvd_prod_of_mem m hqs
      have hP_zero : ((P : ℕ) : ZMod (m q)) = 0 := (ZMod.natCast_eq_zero_iff P (m q)).mpr hdvd
      push_cast
      rw [hP_zero, mul_zero, zero_mul, add_zero, hy q hqs]

set_option maxHeartbeats 800000 in
private lemma p59_refinedLattice_props
    {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (hMmid_pos : 0 < S.Mmid (q2 * q3 * q4 - v1 ^ 3))
    (hcop_Mmid_P1 : Nat.Coprime (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) S.P1)
    (hcop_Mmid_P2 : Nat.Coprime (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) S.P2)
    (hcop_Mmid_P2D : Nat.Coprime (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) S.P2D)
    (hcop_Mmid_Q3 : Nat.Coprime (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) S.Q3Star)
    (hcop_P1_Q3 : Nat.Coprime S.P1 S.Q3Star)
    (hcop_P2_Q3 : Nat.Coprime S.P2 S.Q3Star)
    (hcop_P2D_Q3 : Nat.Coprime S.P2D S.Q3Star)
    (L : RefinedLattice S v1 q2 q3 q4) :
    Module.finrank ℤ L.lattice = 3 ∧
    DiscreteTopology L.realLattice ∧
    (∀ [DiscreteTopology L.realLattice], IsZLattice ℝ L.realLattice) ∧
    L.lattice.toAddSubgroup.index = (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) ^ 2 * S.Plin ∧
    latticeCovolume L.realLattice =
      (S.Mmid (q2 * q3 * q4 - v1 ^ 3) : ℝ) ^ 2 * (S.Plin : ℝ) ∧
    Nat.Coprime S.Q3Star L.lattice.toAddSubgroup.index ∧
    ∀ x : Fin 3 → ℤ, (S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℤ) • x ∈ L.lattice := by
  classical
  set M1 : ℤ := q2 * q3 * q4 - v1 ^ 3
  set Mmid : ℕ := S.Mmid M1
  set Mref : ℕ := S.Mref M1
  have hMref_pos : 0 < Mref := Nat.mul_pos hMmid_pos S.Plin_pos
  have hMref_mem : ∀ x : Fin 3 → ℤ, (Mref : ℤ) • x ∈ L.lattice := by
    intro x
    rw [L.mem_lattice_iff]
    have hsmul_zero : ∀ (m : ℕ) (i : Fin 3), m ∣ Mref → (((Mref : ℤ) • x) i : ZMod m) = 0 := by
      intro m i hm
      have hm0 : ((Mref : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff Mref m).mpr hm
      simp [Pi.smul_apply, hm0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      have hdvd : p ^ (Mmid.factorization p) ∣ Mref :=
        dvd_trans (Nat.ordProj_dvd Mmid p) (dvd_mul_right Mmid S.Plin)
      dsimp only
      rw [hsmul_zero _ 1 hdvd, hsmul_zero _ 0 hdvd, hsmul_zero _ 2 hdvd, mul_zero, mul_zero]
      exact ⟨rfl, rfl⟩
    · intro p hp
      have hdvdP1 : p ∣ S.P1 := Finset.dvd_prod_of_mem id hp
      have hdvdPlin : S.P1 ∣ S.Plin := by
        unfold BadPrimeSpec.Plin; exact dvd_mul_of_dvd_left (dvd_mul_right S.P1 S.P2) S.P2D
      have hdvd : p ∣ Mref := dvd_trans hdvdP1 (dvd_trans hdvdPlin (dvd_mul_left S.Plin Mmid))
      dsimp only
      rw [hsmul_zero _ _ hdvd, hsmul_zero _ _ hdvd, mul_zero]
    · intro p hp
      have hdvdP2 : p ∣ S.P2 := Finset.dvd_prod_of_mem id hp
      have hdvdPlin : S.P2 ∣ S.Plin := by
        unfold BadPrimeSpec.Plin; exact dvd_mul_of_dvd_left (dvd_mul_left S.P2 S.P1) S.P2D
      have hdvd : p ∣ Mref := dvd_trans hdvdP2 (dvd_trans hdvdPlin (dvd_mul_left S.Plin Mmid))
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hsmul_zero _ i hdvd, mul_zero]
    · intro p hp
      have hdvdP2D : p ∣ S.P2D := Finset.dvd_prod_of_mem id hp
      have hdvdPlin : S.P2D ∣ S.Plin := by
        unfold BadPrimeSpec.Plin; exact dvd_mul_left S.P2D (S.P1 * S.P2)
      have hdvd : p ∣ Mref := dvd_trans hdvdP2D (dvd_trans hdvdPlin (dvd_mul_left S.Plin Mmid))
      dsimp only
      rw [hsmul_zero _ _ hdvd, hsmul_zero _ _ hdvd, mul_zero]
  have hfinrank : Module.finrank ℤ L.lattice = 3 := by
    let f : (Fin 3 → ℤ) →ₗ[ℤ] L.lattice :=
      { toFun := fun x => ⟨(Mref : ℤ) • x, hMref_mem x⟩
        map_add' := fun x y => Subtype.ext (smul_add (Mref : ℤ) x y)
        map_smul' := fun c x => Subtype.ext (smul_comm (Mref : ℤ) c x) }
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hval : (Mref : ℤ) • x = (Mref : ℤ) • y := congrArg Subtype.val hxy
      ext i
      have hi : (Mref : ℤ) * x i = (Mref : ℤ) * y i := by
        simpa [Pi.smul_apply] using congrFun hval i
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hMref_pos.ne') hi
    have hr1 : Module.rank ℤ (Fin 3 → ℤ) ≤ Module.rank ℤ L.lattice :=
      f.rank_le_of_injective hf_inj
    have hr2 : Module.rank ℤ L.lattice ≤ Module.rank ℤ (Fin 3 → ℤ) :=
      L.lattice.subtype.rank_le_of_injective Subtype.val_injective
    have hreq : Module.rank ℤ L.lattice = Module.rank ℤ (Fin 3 → ℤ) := le_antisymm hr2 hr1
    have hfreq : Module.finrank ℤ L.lattice = Module.finrank ℤ (Fin 3 → ℤ) :=
      congrArg Cardinal.toNat hreq
    rw [hfreq, Module.finrank_fin_fun]
  have hdisc : DiscreteTopology L.realLattice := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    obtain ⟨u, hu, hua⟩ := L.lattice.mem_map.mp a.2
    let U : Set (Fin 3 → ℝ) := ⋂ i : Fin 3, (fun y : Fin 3 → ℝ => |y i - a.1 i|) ⁻¹' Set.Iio (1 / 2)
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i =>
        isOpen_Iio.preimage (((continuous_apply i).sub continuous_const).abs)
    have hsub_eq : (Subtype.val ⁻¹' U : Set L.realLattice) = {a} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_Iio, Set.mem_singleton_iff, U]
      refine ⟨fun hb => ?_, fun hba i => by subst hba; simp only [sub_self, abs_zero]; norm_num⟩
      obtain ⟨v, hv, hvb⟩ := L.lattice.mem_map.mp b.2
      apply Subtype.ext
      rw [← hvb, ← hua]
      congr 1
      ext i
      have hi := hb i
      rw [← hvb, ← hua] at hi
      change |(v i : ℝ) - (u i : ℝ)| < 1 / 2 at hi
      by_contra hne
      have h1 : (1 : ℤ) ≤ |v i - u i| := Int.one_le_abs (sub_ne_zero.mpr hne)
      have h1r : (1 : ℝ) ≤ |(v i : ℝ) - (u i : ℝ)| := by
        have hcast : (1 : ℝ) ≤ ((|v i - u i| : ℤ) : ℝ) := by exact_mod_cast h1
        simpa [Int.cast_abs, Int.cast_sub] using hcast
      linarith
    rw [← hsub_eq]
    exact hU_open.preimage continuous_subtype_val
  have hzlattice : ∀ [DiscreteTopology L.realLattice], IsZLattice ℝ L.realLattice := by
    intro _
    refine ⟨?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin 3, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) ?_
    let ei : Fin 3 → ℤ := (Mref : ℤ) • Pi.single i 1
    have hei_real : intVecToReal ei ∈ L.realLattice := L.lattice.mem_map_of_mem (hMref_mem _)
    have hMref_ne : (Mref : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMref_pos.ne'
    have hsingle : Pi.single i (1 : ℝ) = (Mref : ℝ)⁻¹ • intVecToReal ei := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, intVecToReal, LinearMap.coe_mk, AddHom.coe_mk,
        ei, Int.cast_mul, Int.cast_natCast, Pi.single_apply]
      split_ifs <;> simp [hMref_ne]
    rw [hsingle]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hei_real)
  -- Index calculation via CRT
  have : ∀ p : Mmid.primeFactors, NeZero (p.1 ^ (Mmid.factorization p.1)) :=
    fun p => ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have : ∀ p : S.primesP1, NeZero p.1 :=
    fun p => ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp p.2).1).ne_zero⟩
  have : ∀ p : S.primesP2, NeZero p.1 :=
    fun p => ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp p.2).1).ne_zero⟩
  have : ∀ p : S.primesP2D, NeZero p.1 :=
    fun p => ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp p.2).1).ne_zero⟩
  let G :=
    (∀ p : Mmid.primeFactors,
      ZMod (p.1 ^ (Mmid.factorization p.1)) × ZMod (p.1 ^ (Mmid.factorization p.1))) ×
    (∀ p : S.primesP1, ZMod p.1) ×
    (∀ p : S.primesP2, ZMod p.1) ×
    (∀ p : S.primesP2D, ZMod p.1)
  let Φ0 : (Fin 3 → ℤ) →+
      (∀ p : Mmid.primeFactors,
        ZMod (p.1 ^ (Mmid.factorization p.1)) × ZMod (p.1 ^ (Mmid.factorization p.1))) :=
    { toFun := fun u p =>
        let m := Mmid.factorization p.1
        ((u 1 : ZMod (p.1 ^ m)) - (L.lam3 p.1 p.2 : ZMod (p.1 ^ m)) * (u 0 : ZMod (p.1 ^ m)),
         (u 2 : ZMod (p.1 ^ m)) - (L.lam4 p.1 p.2 : ZMod (p.1 ^ m)) * (u 0 : ZMod (p.1 ^ m)))
      map_zero' := by funext p; simp
      map_add' := fun u v => by
        funext p
        let m := Mmid.factorization p.1
        refine Prod.ext ?_ ?_
        · change (((u + v) 1 : ZMod (p.1 ^ m)) -
              (L.lam3 p.1 p.2 : ZMod (p.1 ^ m)) * ((u + v) 0 : ZMod (p.1 ^ m))) =
            ((u 1 : ZMod (p.1 ^ m)) -
              (L.lam3 p.1 p.2 : ZMod (p.1 ^ m)) * (u 0 : ZMod (p.1 ^ m))) +
            ((v 1 : ZMod (p.1 ^ m)) -
              (L.lam3 p.1 p.2 : ZMod (p.1 ^ m)) * (v 0 : ZMod (p.1 ^ m)))
          simp only [Pi.add_apply, Int.cast_add]; ring
        · change (((u + v) 2 : ZMod (p.1 ^ m)) -
              (L.lam4 p.1 p.2 : ZMod (p.1 ^ m)) * ((u + v) 0 : ZMod (p.1 ^ m))) =
            ((u 2 : ZMod (p.1 ^ m)) -
              (L.lam4 p.1 p.2 : ZMod (p.1 ^ m)) * (u 0 : ZMod (p.1 ^ m))) +
            ((v 2 : ZMod (p.1 ^ m)) -
              (L.lam4 p.1 p.2 : ZMod (p.1 ^ m)) * (v 0 : ZMod (p.1 ^ m)))
          simp only [Pi.add_apply, Int.cast_add]; ring }
  let Φ1 : (Fin 3 → ℤ) →+ (∀ p : S.primesP1, ZMod p.1) :=
    { toFun := fun u p =>
        let pair := (S.tau p.1).typeP1Pair
        (u pair.2 : ZMod p.1) - (L.mu p.1 p.2 : ZMod p.1) * (u pair.1 : ZMod p.1)
      map_zero' := by funext p; simp
      map_add' := fun u v => by
        funext p
        change (((u + v) _ : ZMod p.1) - _ * ((u + v) _ : ZMod p.1)) =
          ((u _ : ZMod p.1) - _ * (u _ : ZMod p.1)) + ((v _ : ZMod p.1) - _ * (v _ : ZMod p.1))
        simp only [Pi.add_apply, Int.cast_add]; ring }
  let Φ2 : (Fin 3 → ℤ) →+ (∀ p : S.primesP2, ZMod p.1) :=
    { toFun := fun u p =>
        ∑ i : Fin 3,
          ((L.cP2 p.1 p.2 i : ZMod p.1) * (S.FFPrimeTo p.1 i : ZMod p.1) * (u i : ZMod p.1))
      map_zero' := by funext p; simp
      map_add' := fun u v => by
        funext p
        change (∑ i : Fin 3,
            ((L.cP2 p.1 p.2 i : ZMod p.1) * (S.FFPrimeTo p.1 i : ZMod p.1) *
              ((u + v) i : ZMod p.1))) =
          (∑ i : Fin 3,
            ((L.cP2 p.1 p.2 i : ZMod p.1) * (S.FFPrimeTo p.1 i : ZMod p.1) * (u i : ZMod p.1))) +
          (∑ i : Fin 3,
            ((L.cP2 p.1 p.2 i : ZMod p.1) * (S.FFPrimeTo p.1 i : ZMod p.1) * (v i : ZMod p.1)))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Int.cast_add]; ring }
  let Φ3 : (Fin 3 → ℤ) →+ (∀ p : S.primesP2D, ZMod p.1) :=
    { toFun := fun u p =>
        let pair := (S.tau p.1).typeP2DPair
        (u pair.2 : ZMod p.1) - (L.nu p.1 p.2 : ZMod p.1) * (u pair.1 : ZMod p.1)
      map_zero' := by funext p; simp
      map_add' := fun u v => by
        funext p
        change (((u + v) _ : ZMod p.1) - _ * ((u + v) _ : ZMod p.1)) =
          ((u _ : ZMod p.1) - _ * (u _ : ZMod p.1)) + ((v _ : ZMod p.1) - _ * (v _ : ZMod p.1))
        simp only [Pi.add_apply, Int.cast_add]; ring }
  let Φ : (Fin 3 → ℤ) →+ G := Φ0.prod (Φ1.prod (Φ2.prod Φ3))
  have hker : Φ.ker = L.lattice.toAddSubgroup := by
    ext u
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, L.mem_lattice_iff]
    constructor
    · intro hu
      have h0 : Φ0 u = 0 := congrArg Prod.fst hu
      have h1 : Φ1 u = 0 := congrArg (fun x => x.2.1) hu
      have h2 : Φ2 u = 0 := congrArg (fun x => x.2.2.1) hu
      have h3 : Φ3 u = 0 := congrArg (fun x => x.2.2.2) hu
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · have hp0 := congrFun h0 ⟨p, hp⟩
        exact ⟨sub_eq_zero.mp (congrArg Prod.fst hp0), sub_eq_zero.mp (congrArg Prod.snd hp0)⟩
      · exact sub_eq_zero.mp (congrFun h1 ⟨p, hp⟩)
      · exact congrFun h2 ⟨p, hp⟩
      · exact sub_eq_zero.mp (congrFun h3 ⟨p, hp⟩)
    · rintro ⟨h0, h1, h2, h3⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · funext p
        exact Prod.ext (sub_eq_zero.mpr (h0 p.1 p.2).1) (sub_eq_zero.mpr (h0 p.1 p.2).2)
      · funext p
        exact sub_eq_zero.mpr (h1 p.1 p.2)
      · funext p
        exact h2 p.1 p.2
      · funext p
        exact sub_eq_zero.mpr (h3 p.1 p.2)
  have hdisj_M_P1 : Disjoint Mmid.primeFactors S.primesP1 := by
    rw [Finset.disjoint_left]
    intro p hpM hp1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpM
    have hd1 : p ∣ Mmid := Nat.dvd_of_mem_primeFactors hpM
    have hd2 : p ∣ S.P1 := Finset.dvd_prod_of_mem id hp1
    exact hp.not_dvd_one (hcop_Mmid_P1.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hdisj_M_P2 : Disjoint Mmid.primeFactors S.primesP2 := by
    rw [Finset.disjoint_left]
    intro p hpM hp2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpM
    have hd1 : p ∣ Mmid := Nat.dvd_of_mem_primeFactors hpM
    have hd2 : p ∣ S.P2 := Finset.dvd_prod_of_mem id hp2
    exact hp.not_dvd_one (hcop_Mmid_P2.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hdisj_M_P2D : Disjoint Mmid.primeFactors S.primesP2D := by
    rw [Finset.disjoint_left]
    intro p hpM hp2d
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpM
    have hd1 : p ∣ Mmid := Nat.dvd_of_mem_primeFactors hpM
    have hd2 : p ∣ S.P2D := Finset.dvd_prod_of_mem id hp2d
    exact hp.not_dvd_one (hcop_Mmid_P2D.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨g0, g1, g2, g3⟩
    let I : Finset ℕ := Mmid.primeFactors ∪ S.primesP1 ∪ S.primesP2 ∪ S.primesP2D
    let modAt : ℕ → ℕ := fun p =>
      if p ∈ Mmid.primeFactors then p ^ (Mmid.factorization p) else p
    have hI_prime : ∀ p ∈ I, p.Prime := by
      intro p hp
      simp only [I, Finset.mem_union] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · exact Nat.prime_of_mem_primeFactors hp
      · exact S.prime_of_mem_primes (Finset.mem_filter.mp hp).1
      · exact S.prime_of_mem_primes (Finset.mem_filter.mp hp).1
      · exact S.prime_of_mem_primes (Finset.mem_filter.mp hp).1
    have hmod_cop : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Nat.Coprime (modAt p) (modAt q) := by
      intro p hp q hq hpq
      have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes (hI_prime p hp) (hI_prime q hq)).mpr hpq
      dsimp only [modAt]
      split_ifs
      · exact (hcop_pq.pow_left _).pow_right _
      · exact hcop_pq.pow_left _
      · exact hcop_pq.pow_right _
      · exact hcop_pq
    let locVec : ℕ → (Fin 3 → ℤ) := fun p =>
      if hpM : p ∈ Mmid.primeFactors then
        ![0, ((g0 ⟨p, hpM⟩).1.val : ℤ), ((g0 ⟨p, hpM⟩).2.val : ℤ)]
      else if hp1 : p ∈ S.primesP1 then
        Pi.single (S.tau p).typeP1Pair.2 ((g1 ⟨p, hp1⟩).val : ℤ)
      else if hp2 : p ∈ S.primesP2 then
        have : Fact p.Prime := ⟨S.prime_of_mem_primes (Finset.mem_filter.mp hp2).1⟩
        let c0 : ZMod p := (L.cP2 p hp2 0 : ZMod p) * (S.FFPrimeTo p 0 : ZMod p)
        Pi.single 0 (((c0⁻¹ * g2 ⟨p, hp2⟩).val : ℕ) : ℤ)
      else if hp2d : p ∈ S.primesP2D then
        Pi.single (S.tau p).typeP2DPair.2 ((g3 ⟨p, hp2d⟩).val : ℤ)
      else 0
    have hcrt : ∀ i : Fin 3, ∃ ui : ℤ, ∀ p ∈ I,
        (ui : ZMod (modAt p)) = (locVec p i : ZMod (modAt p)) :=
      fun i => p59_crt_finset_int modAt hmod_cop (fun p => locVec p i)
    choose u hu using hcrt
    refine ⟨u, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext ⟨p, hpM⟩
      have : NeZero (p ^ Mmid.factorization p) :=
        ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors hpM).ne_zero⟩
      have hpI : p ∈ I := by simp [I, hpM]
      have hmod : modAt p = p ^ (Mmid.factorization p) := if_pos hpM
      have hu0 := hu 0 p hpI; rw [hmod] at hu0
      have hu1 := hu 1 p hpI; rw [hmod] at hu1
      have hu2 := hu 2 p hpI; rw [hmod] at hu2
      have hloc : locVec p = ![0, ((g0 ⟨p, hpM⟩).1.val : ℤ), ((g0 ⟨p, hpM⟩).2.val : ℤ)] :=
        dif_pos hpM
      rw [hloc] at hu0 hu1 hu2
      change ((u 1 : ZMod (p ^ Mmid.factorization p)) -
          (L.lam3 p hpM : ZMod (p ^ Mmid.factorization p)) *
            (u 0 : ZMod (p ^ Mmid.factorization p)),
        (u 2 : ZMod (p ^ Mmid.factorization p)) -
          (L.lam4 p hpM : ZMod (p ^ Mmid.factorization p)) *
            (u 0 : ZMod (p ^ Mmid.factorization p))) = g0 ⟨p, hpM⟩
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [hu1, hu0]
        simp
      · dsimp only
        rw [hu2, hu0]
        simp
    · funext ⟨p, hp1⟩
      have : NeZero p := ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp hp1).1).ne_zero⟩
      have hpI : p ∈ I := by simp [I, hp1]
      have hnotM : p ∉ Mmid.primeFactors := Finset.disjoint_right.mp hdisj_M_P1 hp1
      have hmod : modAt p = p := if_neg hnotM
      have hloc : locVec p = Pi.single (S.tau p).typeP1Pair.2 ((g1 ⟨p, hp1⟩).val : ℤ) := by
        dsimp only [locVec]; rw [dif_neg hnotM, dif_pos hp1]
      have hspec := IsTypeP1.spec (Finset.mem_filter.mp hp1).2
      have hne : (S.tau p).typeP1Pair.1 ≠ (S.tau p).typeP1Pair.2 := ne_of_lt hspec.2.2.2.2.2.2.1
      have hu_k := hu (S.tau p).typeP1Pair.1 p hpI
      have hu_l := hu (S.tau p).typeP1Pair.2 p hpI
      rw [hmod, hloc] at hu_k hu_l
      change (u (S.tau p).typeP1Pair.2 : ZMod p) -
          (L.mu p hp1 : ZMod p) * (u (S.tau p).typeP1Pair.1 : ZMod p) = g1 ⟨p, hp1⟩
      rw [hu_l, hu_k, Pi.single_eq_same, Pi.single_eq_of_ne hne]
      simp
    · funext ⟨p, hp2⟩
      have hpI : p ∈ I := by simp [I, hp2]
      have hnotM : p ∉ Mmid.primeFactors := Finset.disjoint_right.mp hdisj_M_P2 hp2
      have hnotP1 : p ∉ S.primesP1 := Finset.disjoint_right.mp S.disjoint_primesP1_primesP2 hp2
      have hmod : modAt p = p := if_neg hnotM
      have hp_pr : Fact p.Prime := ⟨S.prime_of_mem_primes (Finset.mem_filter.mp hp2).1⟩
      let c0 : ZMod p := (L.cP2 p hp2 0 : ZMod p) * (S.FFPrimeTo p 0 : ZMod p)
      have hc0_ne : c0 ≠ 0 := by
        dsimp only [c0]
        rw [L.cP2_zero, Units.val_one, one_mul]
        intro h0
        exact S.not_dvd_FFPrimeTo hp_pr.out 0 ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      have hloc : locVec p = Pi.single 0 (((c0⁻¹ * g2 ⟨p, hp2⟩).val : ℕ) : ℤ) := by
        dsimp only [locVec]; rw [dif_neg hnotM, dif_neg hnotP1, dif_pos hp2]
      have hu_i : ∀ i : Fin 3, (u i : ZMod p) = (locVec p i : ZMod p) := by
        intro i; have h := hu i p hpI; rwa [hmod] at h
      change ∑ i : Fin 3,
          ((L.cP2 p hp2 i : ZMod p) * (S.FFPrimeTo p i : ZMod p) * (u i : ZMod p)) = g2 ⟨p, hp2⟩
      rw [Fin.sum_univ_three, hu_i 0, hu_i 1, hu_i 2, hloc]
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), Int.cast_zero, mul_zero, add_zero,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      change c0 * (c0⁻¹ * g2 ⟨p, hp2⟩) = g2 ⟨p, hp2⟩
      rw [← mul_assoc, mul_inv_cancel₀ hc0_ne, one_mul]
    · funext ⟨p, hp2d⟩
      have : NeZero p := ⟨(S.prime_of_mem_primes (Finset.mem_filter.mp hp2d).1).ne_zero⟩
      have hpI : p ∈ I := by simp [I, hp2d]
      have hnotM : p ∉ Mmid.primeFactors := Finset.disjoint_right.mp hdisj_M_P2D hp2d
      have hnotP1 : p ∉ S.primesP1 := Finset.disjoint_right.mp S.disjoint_primesP1_primesP2D hp2d
      have hnotP2 : p ∉ S.primesP2 := Finset.disjoint_right.mp S.disjoint_primesP2_primesP2D hp2d
      have hmod : modAt p = p := if_neg hnotM
      have hloc : locVec p = Pi.single (S.tau p).typeP2DPair.2 ((g3 ⟨p, hp2d⟩).val : ℤ) := by
        dsimp only [locVec]; rw [dif_neg hnotM, dif_neg hnotP1, dif_neg hnotP2, dif_pos hp2d]
      have hspec := IsTypeP2D.spec (Finset.mem_filter.mp hp2d).2
      have hne : (S.tau p).typeP2DPair.1 ≠ (S.tau p).typeP2DPair.2 := ne_of_lt hspec.2.2.2.1
      have hu_k := hu (S.tau p).typeP2DPair.1 p hpI
      have hu_l := hu (S.tau p).typeP2DPair.2 p hpI
      rw [hmod, hloc] at hu_k hu_l
      change (u (S.tau p).typeP2DPair.2 : ZMod p) -
          (L.nu p hp2d : ZMod p) * (u (S.tau p).typeP2DPair.1 : ZMod p) = g3 ⟨p, hp2d⟩
      rw [hu_l, hu_k, Pi.single_eq_same, Pi.single_eq_of_ne hne]
      simp
  have hcard_G : Fintype.card G = Mmid ^ 2 * S.Plin := by
    have hM : Fintype.card (∀ p : Mmid.primeFactors,
        ZMod (p.1 ^ (Mmid.factorization p.1)) × ZMod (p.1 ^ (Mmid.factorization p.1))) =
        Mmid ^ 2 := by
      have hsupp : Mmid.factorization.support = Mmid.primeFactors := by simp
      have hprod : (∏ p ∈ Mmid.primeFactors, p ^ (Mmid.factorization p)) = Mmid := by
        rw [← hsupp]
        exact Nat.prod_factorization_pow_eq_self hMmid_pos.ne'
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, ZMod.card, ← sq]
      rw [Finset.prod_coe_sort Mmid.primeFactors (fun p => (p ^ (Mmid.factorization p)) ^ 2),
        Finset.prod_pow, hprod]
    have h1 : Fintype.card (∀ p : S.primesP1, ZMod p.1) = S.P1 := by
      rw [Fintype.card_pi]; simp only [ZMod.card]
      exact Finset.prod_coe_sort S.primesP1 id
    have h2 : Fintype.card (∀ p : S.primesP2, ZMod p.1) = S.P2 := by
      rw [Fintype.card_pi]; simp only [ZMod.card]
      exact Finset.prod_coe_sort S.primesP2 id
    have h3 : Fintype.card (∀ p : S.primesP2D, ZMod p.1) = S.P2D := by
      rw [Fintype.card_pi]; simp only [ZMod.card]
      exact Finset.prod_coe_sort S.primesP2D id
    dsimp only [G, BadPrimeSpec.Plin]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, hM, h1, h2, h3]
    ring
  have hindex : L.lattice.toAddSubgroup.index = Mmid ^ 2 * S.Plin := by
    rw [AddSubgroup.index, ← hker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv,
      Nat.card_eq_fintype_card, hcard_G]
  have hcop_index : Nat.Coprime S.Q3Star L.lattice.toAddSubgroup.index := by
    rw [hindex]
    unfold BadPrimeSpec.Plin
    exact (hcop_Mmid_Q3.symm.pow_right 2).mul_right
      ((hcop_P1_Q3.symm.mul_right hcop_P2_Q3.symm).mul_right hcop_P2D_Q3.symm)
  -- Covolume via fundamental domain of unit-cube coset translates
  have hcovol : latticeCovolume L.realLattice = (Mmid : ℝ) ^ 2 * (S.Plin : ℝ) := by
    have : DiscreteTopology L.realLattice := hdisc
    have : IsZLattice ℝ L.realLattice := hzlattice
    have : Countable L.realLattice := by
      let f : L.lattice → L.realLattice :=
        fun u => ⟨intVecToReal u.1, L.lattice.mem_map_of_mem u.2⟩
      have hf : Function.Surjective f := by
        rintro ⟨x, hx⟩
        obtain ⟨u, hu, rfl⟩ := L.lattice.mem_map.mp hx
        exact ⟨⟨u, hu⟩, rfl⟩
      exact hf.countable
    have : MeasureTheory.VAddInvariantMeasure L.realLattice (Fin 3 → ℝ) MeasureTheory.volume :=
      ⟨fun c s _ => MeasureTheory.measure_preimage_add MeasureTheory.volume (c : Fin 3 → ℝ) s⟩
    let Q := (Fin 3 → ℤ) ⧸ L.lattice.toAddSubgroup
    have hQ_card_nat : Nat.card Q = Mmid ^ 2 * S.Plin := hindex
    have hQ_ne_zero : Nat.card Q ≠ 0 := by
      rw [hQ_card_nat]
      exact (Nat.mul_pos (pow_pos hMmid_pos 2) S.Plin_pos).ne'
    have : Finite Q := Nat.finite_of_card_ne_zero hQ_ne_zero
    let : Fintype Q := Fintype.ofFinite Q
    have hQ_fintype : Fintype.card Q = Mmid ^ 2 * S.Plin := by
      rw [← Nat.card_eq_fintype_card, hQ_card_nat]
    let rep : Q → (Fin 3 → ℤ) := Quotient.out
    have hrep_mk : ∀ q : Q, QuotientAddGroup.mk (rep q) = q := Quotient.out_eq
    have hrep_inj : Function.Injective rep := fun q1 q2 h => by
      rw [← hrep_mk q1, ← hrep_mk q2, h]
    let boxAt : (Fin 3 → ℤ) → Set (Fin 3 → ℝ) := fun v =>
      Set.univ.pi fun i : Fin 3 => Set.Ico (v i : ℝ) ((v i : ℝ) + 1)
    let flr : (Fin 3 → ℝ) → (Fin 3 → ℤ) := fun x i => ⌊x i⌋
    have hmem_boxAt : ∀ (v : Fin 3 → ℤ) (x : Fin 3 → ℝ),
        x ∈ boxAt v ↔ flr x = v := by
      intro v x
      simp only [boxAt, Set.mem_pi, Set.mem_univ, Set.mem_Ico, true_implies,
        funext_iff, flr, Int.floor_eq_iff]
    have hflr_add : ∀ (u : Fin 3 → ℤ) (x : Fin 3 → ℝ),
        flr (intVecToReal u + x) = u + flr x := by
      intro u x
      ext i
      simp [flr, intVecToReal, Int.floor_intCast_add]
    let FH : Set (Fin 3 → ℝ) := ⋃ q : Q, boxAt (rep q)
    have hbox_meas : ∀ v : Fin 3 → ℤ, MeasurableSet (boxAt v) :=
      fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hFH_meas : MeasurableSet FH := MeasurableSet.iUnion fun q => hbox_meas (rep q)
    have hfund : MeasureTheory.IsAddFundamentalDomain L.realLattice FH MeasureTheory.volume := by
      refine ⟨hFH_meas.nullMeasurableSet, Filter.Eventually.of_forall fun x => ?_, ?_⟩
      · let q : Q := QuotientAddGroup.mk (flr x)
        have hdiff : rep q - flr x ∈ L.lattice := by
          rw [← Submodule.mem_toAddSubgroup, ← QuotientAddGroup.eq_iff_sub_mem, hrep_mk]
        let g : L.realLattice := ⟨intVecToReal (rep q - flr x), L.lattice.mem_map_of_mem hdiff⟩
        refine ⟨g, Set.mem_iUnion.mpr ⟨q, ?_⟩⟩
        rw [hmem_boxAt]
        have hg_vadd : g +ᵥ x = intVecToReal (rep q - flr x) + x := rfl
        rw [hg_vadd, hflr_add, sub_add_cancel]
      · intro g1 g2 hg12
        refine Set.disjoint_iff_inter_eq_empty.mpr (Set.eq_empty_iff_forall_notMem.mpr ?_)
          |>.aedisjoint
        intro y ⟨hy1, hy2⟩
        obtain ⟨u1, hu1, hu1_eq⟩ := L.lattice.mem_map.mp g1.2
        obtain ⟨u2, hu2, hu2_eq⟩ := L.lattice.mem_map.mp g2.2
        obtain ⟨x1, hx1, rfl⟩ := Set.mem_vadd_set.mp hy1
        obtain ⟨x2, hx2, hx2_eq⟩ := Set.mem_vadd_set.mp hy2
        obtain ⟨q1, hq1⟩ := Set.mem_iUnion.mp hx1
        obtain ⟨q2, hq2⟩ := Set.mem_iUnion.mp hx2
        rw [hmem_boxAt] at hq1 hq2
        have h1 : flr (g1 +ᵥ x1) = u1 + rep q1 := by
          change flr (g1.1 + x1) = u1 + rep q1
          rw [← hu1_eq, hflr_add, hq1]
        have h2 : flr (g2 +ᵥ x2) = u2 + rep q2 := by
          change flr (g2.1 + x2) = u2 + rep q2
          rw [← hu2_eq, hflr_add, hq2]
        rw [hx2_eq] at h2
        have heq_flr : u1 + rep q1 = u2 + rep q2 := h1.symm.trans h2
        have hq_eq : q1 = q2 := by
          rw [← hrep_mk q1, ← hrep_mk q2]
          have hsub : rep q1 - rep q2 = u2 - u1 := by
            ext i; have hi := congrFun heq_flr i; simp at hi ⊢; omega
          rw [QuotientAddGroup.eq_iff_sub_mem, Submodule.mem_toAddSubgroup, hsub]
          exact L.lattice.sub_mem hu2 hu1
        subst hq_eq
        have hu_eq : u1 = u2 := add_right_cancel heq_flr
        exact hg12 (Subtype.ext (by rw [← hu1_eq, ← hu2_eq, hu_eq]))
    have hdisj_shifts : Pairwise fun q1 q2 : Q => Disjoint (boxAt (rep q1)) (boxAt (rep q2)) := by
      intro q1 q2 hq12
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [hmem_boxAt] at hx1 hx2
      exact hq12 (hrep_inj (hx1.symm.trans hx2))
    have hbox_vol : ∀ v : Fin 3 → ℤ, MeasureTheory.volume (boxAt v) = 1 := by
      intro v
      change (MeasureTheory.Measure.pi fun _ : Fin 3 => MeasureTheory.volume)
        (Set.univ.pi fun i : Fin 3 => Set.Ico (v i : ℝ) ((v i : ℝ) + 1)) = 1
      rw [MeasureTheory.Measure.pi_pi]
      simp [Real.volume_Ico]
    have hvol_FH : MeasureTheory.volume FH = (Mmid ^ 2 * S.Plin : ℕ) := by
      rw [MeasureTheory.measure_iUnion hdisj_shifts (fun q => hbox_meas (rep q))]
      simp_rw [hbox_vol, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hQ_fintype]
    have hcov_eq :
        MeasureTheory.addCovolume L.realLattice (Fin 3 → ℝ) MeasureTheory.volume =
          MeasureTheory.volume FH := by
      have hhas : MeasureTheory.HasAddFundamentalDomain L.realLattice (Fin 3 → ℝ)
          MeasureTheory.volume := ⟨FH, hfund⟩
      have hmeas_choose :
          ∀ (e : ∃ s, MeasureTheory.IsAddFundamentalDomain L.realLattice s MeasureTheory.volume),
            MeasureTheory.volume e.choose = MeasureTheory.volume FH :=
        fun e => e.choose_spec.measure_eq hfund
      unfold MeasureTheory.addCovolume
      rw [dif_pos hhas]
      exact hmeas_choose _
    unfold latticeCovolume ZLattice.covolume
    rw [hcov_eq, hvol_FH, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_pow]
  exact ⟨hfinrank, hdisc, hzlattice, hindex, hcovol, hcop_index, hMref_mem⟩

set_option maxHeartbeats 800000 in
theorem refined_congruence_lattices
    (g0 : ℕ) (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ)
    (hreal : ∃ (pair : Rank2Pair) (d : Rank2Datum pair), d.Realizes g0 S v1 q2 q3 q4) :
    ((0 < S.Mmid (q2 * q3 * q4 - v1 ^ 3) ∧ 0 < S.P1 ∧ 0 < S.P2 ∧ 0 < S.P2D ∧ 0 < S.Q3Star) ∧
      (Nat.Coprime (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) S.P1 ∧
        Nat.Coprime (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) S.P2 ∧
        Nat.Coprime (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) S.P2D ∧
        Nat.Coprime (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) S.Q3Star ∧
        Nat.Coprime S.P1 S.P2 ∧ Nat.Coprime S.P1 S.P2D ∧
        Nat.Coprime S.P1 S.Q3Star ∧ Nat.Coprime S.P2 S.P2D ∧
        Nat.Coprime S.P2 S.Q3Star ∧ Nat.Coprime S.P2D S.Q3Star) ∧
      (Squarefree S.P1 ∧ Squarefree S.P2 ∧ Squarefree S.P2D ∧
        Squarefree S.Q3Star ∧ Squarefree S.Plin) ∧
      (S.P1 ∣ S.Mbad ∧ S.P2 ∣ S.Mbad ∧ S.P2D ∣ S.Mbad ∧
        S.Q3Star ∣ S.Mbad ∧ S.Plin ∣ S.Mbad)) ∧
    ∃ (H : ℕ → MvPolynomial (Fin 3) ℤ) (fam : Finset (RefinedLattice S v1 q2 q3 q4)),
      (∀ (p : ℕ) [Fact p.Prime], p ∣ S.Q3Star →
        (∃ dp : ℕ, (dp = 2 ∨ dp = 4 ∨ dp = 6) ∧ MvPolynomial.IsHomogeneous (H p) dp) ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) (H p) ≠ 0 ∧
        ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
          MvPolynomial.totalDegree L = 1 →
          ¬ (L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
              (MvPolynomial.map (Int.castRingHom (ZMod p)) (H p)))) ∧
      fam.card ≤
        rho3Count (S.Mgood (q2 * q3 * q4 - v1 ^ 3)) (q3 * q2 ^ 2) *
          3 ^ smallOmega S.Mbad ∧
      (∀ L ∈ fam,
        Module.finrank ℤ L.lattice = 3 ∧
        DiscreteTopology L.realLattice ∧
        (∀ [DiscreteTopology L.realLattice], IsZLattice ℝ L.realLattice) ∧
        L.lattice.toAddSubgroup.index = (S.Mmid (q2 * q3 * q4 - v1 ^ 3)) ^ 2 * S.Plin ∧
        latticeCovolume L.realLattice =
          (S.Mmid (q2 * q3 * q4 - v1 ^ 3) : ℝ) ^ 2 * (S.Plin : ℝ) ∧
        Nat.Coprime S.Q3Star L.lattice.toAddSubgroup.index ∧
        ∀ x : Fin 3 → ℤ, (S.Mref (q2 * q3 * q4 - v1 ^ 3) : ℤ) • x ∈ L.lattice) ∧
      (∀ (pair : Rank2Pair) (d : Rank2Datum pair),
        d.Realizes g0 S v1 q2 q3 q4 →
          IsPrimVec d.uF ∧
          (∃ L ∈ fam, d.uF ∈ L.lattice) ∧
          ∀ p : ℕ, p.Prime → p ∣ S.Q3Star → (p : ℤ) ∣ MvPolynomial.eval d.uF (H p)) := by
  classical
  obtain ⟨pair0, d0, hd0_real⟩ := hreal
  have hd0_M1 : d0.M1 = q2 * q3 * q4 - v1 ^ 3 := hd0_real.M1_eq
  rcases hd0_real with ⟨hd0_nondeg, hd0_g0, hd0_S, hd0_v1, hd0_q2, hd0_q3, hd0_q4⟩
  set M1 : ℤ := q2 * q3 * q4 - v1 ^ 3
  have hv1 : 1 ≤ v1 := hd0_v1 ▸ hd0_nondeg.1
  have hM1 : M1 ≠ 0 := hd0_M1 ▸ hd0_nondeg.2.1
  have hL5_5a := bad_data_valid_and_local_factor d0 hd0_nondeg
  have hg0_cop_M1 : Nat.Coprime g0 M1.natAbs := by
    simpa [hd0_g0, hd0_M1] using hL5_5a.2.2.2.1
  have hMgood_cop_Mbad : Nat.Coprime (S.Mgood M1) S.Mbad := by
    simpa [Rank2Datum.Mgood, Rank2Datum.Mbad, hd0_S, hd0_M1] using hL5_5a.2.2.2.2.1
  have hMbad_dvd_natAbs : S.Mbad ∣ M1.natAbs := by
    rw [← hd0_S, ← hd0_M1]
    unfold BadPrimeSpec.Mbad
    rw [d0.badPrimeSpec_primes]
    have hsub : d0.badPrimes ⊆ d0.M1.natAbs.primeFactors := Finset.filter_subset _ _
    have hprod_eq :
        (∏ p ∈ d0.badPrimes, p ^ (d0.badPrimeSpec.tau p).e) =
        ∏ p ∈ d0.badPrimes, p ^ (d0.M1.natAbs.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [d0.badPrimeSpec_tau hp]
      rfl
    rw [hprod_eq]
    have hsupp : d0.M1.natAbs.factorization.support = d0.M1.natAbs.primeFactors := by simp
    have hfull : (∏ p ∈ d0.M1.natAbs.primeFactors, p ^ (d0.M1.natAbs.factorization p)) =
        d0.M1.natAbs := by
      rw [← hsupp]
      exact Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hd0_nondeg.2.1)
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (dvd_of_eq hfull)
  have hMbad_dvd_M1 : (S.Mbad : ℤ) ∣ M1 := Int.ofNat_dvd_left.mpr hMbad_dvd_natAbs
  have hM1_abs_pos : 0 < M1.natAbs := Int.natAbs_pos.mpr hM1
  have hMgood_pos : 0 < S.Mgood M1 :=
    Nat.div_pos (Nat.le_of_dvd hM1_abs_pos hMbad_dvd_natAbs) S.Mbad_pos
  have heMid_prod_pos : 0 < ∏ p ∈ S.primes, p ^ (S.tau p).eMid :=
    Finset.prod_pos fun p hp => pow_pos (S.prime_of_mem_primes hp).pos _
  have hMmid_pos : 0 < S.Mmid M1 := Nat.mul_pos hMgood_pos heMid_prod_pos
  -- Part (1): Squarefreeness, divisibilities, and coprimalities
  have hP1_primes : ∀ p ∈ S.primesP1, p.Prime :=
    fun p hp => S.prime_of_mem_primes (Finset.mem_filter.mp hp).1
  have hP2_primes : ∀ p ∈ S.primesP2, p.Prime :=
    fun p hp => S.prime_of_mem_primes (Finset.mem_filter.mp hp).1
  have hP2D_primes : ∀ p ∈ S.primesP2D, p.Prime :=
    fun p hp => S.prime_of_mem_primes (Finset.mem_filter.mp hp).1
  have hQ3_primes : ∀ p ∈ S.primesQ3Star, p.Prime :=
    fun p hp => S.prime_of_mem_primes (Finset.mem_filter.mp hp).1
  have hsq_P1 : Squarefree S.P1 := p59_squarefree_prod_primes hP1_primes
  have hsq_P2 : Squarefree S.P2 := p59_squarefree_prod_primes hP2_primes
  have hsq_P2D : Squarefree S.P2D := p59_squarefree_prod_primes hP2D_primes
  have hsq_Q3 : Squarefree S.Q3Star := p59_squarefree_prod_primes hQ3_primes
  have hcop_P1_P2 : Nat.Coprime S.P1 S.P2 :=
    p59_coprime_prod_primes hP1_primes hP2_primes S.disjoint_primesP1_primesP2
  have hcop_P1_P2D : Nat.Coprime S.P1 S.P2D :=
    p59_coprime_prod_primes hP1_primes hP2D_primes S.disjoint_primesP1_primesP2D
  have hcop_P2_P2D : Nat.Coprime S.P2 S.P2D :=
    p59_coprime_prod_primes hP2_primes hP2D_primes S.disjoint_primesP2_primesP2D
  have hcop_P1_Q3 : Nat.Coprime S.P1 S.Q3Star :=
    p59_coprime_prod_primes hP1_primes hQ3_primes S.disjoint_primesP1_primesQ3Star
  have hcop_P2_Q3 : Nat.Coprime S.P2 S.Q3Star :=
    p59_coprime_prod_primes hP2_primes hQ3_primes S.disjoint_primesP2_primesQ3Star
  have hcop_P2D_Q3 : Nat.Coprime S.P2D S.Q3Star :=
    p59_coprime_prod_primes hP2D_primes hQ3_primes S.disjoint_primesP2D_primesQ3Star
  have hsq_Plin : Squarefree S.Plin := by
    unfold BadPrimeSpec.Plin
    exact (Nat.squarefree_mul (hcop_P1_P2D.mul_left hcop_P2_P2D)).mpr
      ⟨(Nat.squarefree_mul hcop_P1_P2).mpr ⟨hsq_P1, hsq_P2⟩, hsq_P2D⟩
  have hdvd_P1 : S.P1 ∣ S.Mbad := p59_prod_primes_dvd_Mbad S (Finset.filter_subset _ _)
  have hdvd_P2 : S.P2 ∣ S.Mbad := p59_prod_primes_dvd_Mbad S (Finset.filter_subset _ _)
  have hdvd_P2D : S.P2D ∣ S.Mbad := p59_prod_primes_dvd_Mbad S (Finset.filter_subset _ _)
  have hdvd_Q3 : S.Q3Star ∣ S.Mbad := p59_prod_primes_dvd_Mbad S (Finset.filter_subset _ _)
  have hdvd_Plin : S.Plin ∣ S.Mbad := by
    unfold BadPrimeSpec.Plin
    exact (hcop_P1_P2D.mul_left hcop_P2_P2D).mul_dvd_of_dvd_of_dvd
      (hcop_P1_P2.mul_dvd_of_dvd_of_dvd hdvd_P1 hdvd_P2) hdvd_P2D
  have hcop_Mmid_P1 : Nat.Coprime (S.Mmid M1) S.P1 :=
    (hMgood_cop_Mbad.coprime_dvd_right hdvd_P1).mul_left
      (p59_coprime_eMid_prod_primes S (Finset.filter_subset _ _)
        fun _ hq => (Finset.mem_filter.mp hq).2.eMid_eq_zero)
  have hcop_Mmid_P2 : Nat.Coprime (S.Mmid M1) S.P2 :=
    (hMgood_cop_Mbad.coprime_dvd_right hdvd_P2).mul_left
      (p59_coprime_eMid_prod_primes S (Finset.filter_subset _ _)
        fun _ hq => (Finset.mem_filter.mp hq).2.eMid_eq_zero)
  have hcop_Mmid_P2D : Nat.Coprime (S.Mmid M1) S.P2D :=
    (hMgood_cop_Mbad.coprime_dvd_right hdvd_P2D).mul_left
      (p59_coprime_eMid_prod_primes S (Finset.filter_subset _ _)
        fun _ hq => (Finset.mem_filter.mp hq).2.eMid_eq_zero)
  have hcop_Mmid_Q3 : Nat.Coprime (S.Mmid M1) S.Q3Star :=
    (hMgood_cop_Mbad.coprime_dvd_right hdvd_Q3).mul_left
      (p59_coprime_eMid_prod_primes S (Finset.filter_subset _ _)
        fun _ hq => (Finset.mem_filter.mp hq).2.eMid_eq_zero)
  refine ⟨⟨⟨hMmid_pos, S.P1_pos, S.P2_pos, S.P2D_pos, S.Q3Star_pos⟩,
    ⟨hcop_Mmid_P1, hcop_Mmid_P2, hcop_Mmid_P2D, hcop_Mmid_Q3,
      hcop_P1_P2, hcop_P1_P2D, hcop_P1_Q3, hcop_P2_P2D, hcop_P2_Q3, hcop_P2D_Q3⟩,
    ⟨hsq_P1, hsq_P2, hsq_P2D, hsq_Q3, hsq_Plin⟩,
    ⟨hdvd_P1, hdvd_P2, hdvd_P2D, hdvd_Q3, hdvd_Plin⟩⟩, ?_⟩
  -- Part (2): Homogeneous polynomials H_p at Q3Star primes
  have hd0_real' : d0.Realizes g0 S v1 q2 q3 q4 :=
    ⟨hd0_nondeg, hd0_g0, hd0_S, hd0_v1, hd0_q2, hd0_q3, hd0_q4⟩
  have hL5_8_at : ∀ p ∈ S.primesQ3Star,
      ∃ (Hp : MvPolynomial (Fin 3) ℤ) (dp : ℕ),
        Hp.IsHomogeneous dp ∧
        (dp = 2 ∨ dp = 4 ∨ dp = 6) ∧
        MvPolynomial.map (Int.castRingHom (ZMod p)) Hp ≠ 0 ∧
        (∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
          ∀ L : MvPolynomial (Fin 3) K, L.totalDegree = 1 →
            ¬ (L ∣ MvPolynomial.map (Int.castRingHom K) Hp)) ∧
        ∀ (pair : Rank2Pair) (d : Rank2Datum pair),
          d.Realizes g0 S v1 q2 q3 q4 → (p : ℤ) ∣ MvPolynomial.eval d.uF Hp := by
    intro p hpQ
    rcases (S.mem_primesQ3Star_iff p).mp hpQ with ⟨hp_mem, hp7, he, ha, hextra,
      hf2, hf3, hf4, hb2, hb3, hb4⟩
    exact (family3_nonlinear_cong ⟨pair0, d0, hd0_real'⟩
      hp_mem hp7 he ha hextra hf2 hf3 hf4 hb2 hb3 hb4).2
  let H : ℕ → MvPolynomial (Fin 3) ℤ := fun p =>
    if hpQ : p ∈ S.primesQ3Star then (hL5_8_at p hpQ).choose else 0
  have hH_props : ∀ (p : ℕ) [Fact p.Prime], p ∣ S.Q3Star →
      (∃ dp : ℕ, (dp = 2 ∨ dp = 4 ∨ dp = 6) ∧ MvPolynomial.IsHomogeneous (H p) dp) ∧
      MvPolynomial.map (Int.castRingHom (ZMod p)) (H p) ≠ 0 ∧
      ∀ L : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)),
        MvPolynomial.totalDegree L = 1 →
        ¬ (L ∣ MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
            (MvPolynomial.map (Int.castRingHom (ZMod p)) (H p))) := by
    intro p hp_fact hdvd
    have hpQ : p ∈ S.primesQ3Star := (p59_dvd_prod_primes_iff hQ3_primes hp_fact.out).mp hdvd
    have hspec := (hL5_8_at p hpQ).choose_spec
    rcases hspec with ⟨dp, hhom, hdp, hmap_ne, hno_lin, _⟩
    have hp_eq : H p = (hL5_8_at p hpQ).choose := dif_pos hpQ
    rw [hp_eq]
    refine ⟨⟨dp, hdp, hhom⟩, hmap_ne, ?_⟩
    have : CharP (AlgebraicClosure (ZMod p)) p :=
      ⟨fun n => by
        rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))),
          ← map_zero (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))),
          (RingHom.injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))).eq_iff,
          ZMod.natCast_eq_zero_iff]⟩
    intro L hdeg
    have hcomp :
        (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).comp (Int.castRingHom (ZMod p)) =
          Int.castRingHom (AlgebraicClosure (ZMod p)) := by
      ext x; simp
    rw [MvPolynomial.map_map, hcomp]
    exact hno_lin (AlgebraicClosure (ZMod p)) L hdeg
  -- Part (3): Base and tight local parameter families
  obtain ⟨famBase, Λ, localGood, localBad,
      hfamBase_unit, _, _, hfamBase_card_eq, _, _, hlocalGood_good1, hlocalBad,
      hfamBase_real, hΛ_spec⟩ :=
    base_congruence_lattices g0 S v1 q2 q3 q4 hv1 hM1 hMbad_dvd_M1
  have hgood_prod_eq :
      (∏ p ∈ (S.Mgood M1).primeFactors, (localGood p).card) =
        rho3Count (S.Mgood M1) (q3 * q2 ^ 2) := by
    rcases hfamBase_real pair0 d0 hd0_real' with ⟨_, _, _, _, hd0_good1⟩
    have hcard_eq : ∀ p ∈ (S.Mgood M1).primeFactors,
        (localGood p).card = rho3PrimeCount p (q3 * q2 ^ 2) := by
      intro p hp
      have hg1 := (d0.isGood1Prime_iff p).mp (hd0_good1 p hp).1
      rw [hd0_M1, hd0_v1, hd0_q2, hd0_q3, hd0_q4] at hg1
      rcases hg1 with ⟨_, hp2, _, hfac, hv1_nd, hq2_nd, hq3_nd, hq4_nd⟩
      rw [(hlocalGood_good1 p hp hp2 hfac hv1_nd hq2_nd hq3_nd hq4_nd).2]
      unfold rho3PrimeCount
      refine Nat.card_congr
        { toFun := fun x => ⟨x.2.1.unit, by rw [IsUnit.unit_spec]; push_cast; exact x.2.2⟩
          invFun := fun u =>
            ⟨(u.1 : ZMod p), u.1.isUnit, by simpa [Int.cast_mul, Int.cast_pow] using u.2⟩
          left_inv := fun x => Subtype.ext x.2.1.unit_spec
          right_inv := fun u => Subtype.ext (Units.ext u.1.isUnit.unit_spec) }
    rw [Finset.prod_congr rfl hcard_eq]
    unfold rho3Count
    refine (Finset.prod_subset (Finset.filter_subset _ _) ?_).symm
    intro p hp hp_not
    have hp_mod : p % 3 ≠ 1 := fun h1 => hp_not (Finset.mem_filter.mpr ⟨hp, h1⟩)
    have hg1 := (d0.isGood1Prime_iff p).mp (hd0_good1 p hp).1
    rw [hd0_M1, hd0_v1, hd0_q2, hd0_q3, hd0_q4] at hg1
    rcases hg1 with ⟨hp_pr, _, _, _, _, hq2_nd, hq3_nd, _⟩
    have h32 : p = 3 ∨ p % 3 = 2 := by
      rcases (by omega : p % 3 = 0 ∨ p % 3 = 2) with h0 | h2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_pr).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      · exact Or.inr h2
    have : Fact p.Prime := ⟨hp_pr⟩
    have hcast_ne : ∀ {z : ℤ}, ¬ (p : ℤ) ∣ z → (z : ZMod p) ≠ 0 := by
      intro z hnd hz0
      apply hnd
      have habs : (z.natAbs : ZMod p) = 0 := by
        rcases Int.natAbs_eq z with hz | hz
        · have := congrArg (Int.cast : ℤ → ZMod p) hz
          simpa [hz0] using this.symm
        · have := congrArg (Int.cast : ℤ → ZMod p) hz
          rw [hz0, Int.cast_neg, Int.cast_natCast, eq_comm, neg_eq_zero] at this
          exact this
      exact Int.natCast_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp habs)
    let Cp : ZMod p := ((q3 * q2 ^ 2 : ℤ) : ZMod p)
    have hCp_ne : Cp ≠ 0 := by
      dsimp only [Cp]; push_cast
      exact mul_ne_zero (hcast_ne hq3_nd) (pow_ne_zero 2 (hcast_ne hq2_nd))
    let U : (ZMod p)ˣ := Units.mk0 Cp hCp_ne
    have hcube := card_unit_cube_roots_prime_pow hp_pr (le_refl 1)
    rw [pow_one] at hcube
    have hU1 : Nat.card {x : (ZMod p)ˣ // x ^ 3 = U} = 1 := (hcube U).2.2.1 ⟨rfl, h32⟩
    unfold rho3PrimeCount
    rw [← hU1]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun r => ?_)
    change (r : ZMod p) ^ 3 = Cp ↔ r ^ 3 = U
    rw [Units.ext_iff]
    rfl
  have instNeZeroP1 : ∀ p : S.primesP1, NeZero p.1 := fun p => ⟨(hP1_primes p.1 p.2).ne_zero⟩
  have instNeZeroP2 : ∀ p : S.primesP2, NeZero p.1 := fun p => ⟨(hP2_primes p.1 p.2).ne_zero⟩
  have instNeZeroP2D : ∀ p : S.primesP2D, NeZero p.1 := fun p => ⟨(hP2D_primes p.1 p.2).ne_zero⟩
  let qVec : Fin 3 → ℤ := ![q2, q3, q4]
  have hqVec_eq : ∀ {pair : Rank2Pair} (d : Rank2Datum pair),
      d.q2 = q2 → d.q3 = q3 → d.q4 = q4 → ∀ i : Fin 3, d.qF i = qVec i := by
    intro pair d h2 h3 h4 i
    fin_cases i <;> simp [qVec, h2, h3, h4]
  let localP1 : ∀ p : S.primesP1, Finset (ZMod p.1)ˣ := fun p =>
    Finset.univ.filter fun μ : (ZMod p.1)ˣ =>
      let pair := (S.tau p.1).typeP1Pair
      ((S.FF g0 pair.2 : ZMod p.1) * (S.FF g0 pair.1 : ZMod p.1)⁻¹ * (μ : ZMod p.1)) ^ 3 =
        (qVec pair.2 : ZMod p.1) * (qVec pair.1 : ZMod p.1)⁻¹
  let localP2 : ∀ p : S.primesP2, Finset (ZMod p.1)ˣ := fun p =>
    Finset.univ.filter fun θ3 : (ZMod p.1)ˣ =>
      (θ3 : ZMod p.1) ^ 3 = (q3 : ZMod p.1) * (q2 : ZMod p.1)⁻¹
  let localP2D : ∀ p : S.primesP2D, Finset (ZMod p.1)ˣ := fun p =>
    Finset.univ.filter fun ν : (ZMod p.1)ˣ =>
      let pair := (S.tau p.1).typeP2DPair
      (-((S.FF g0 pair.2 / p.1 : ℕ) : ZMod p.1) *
        ((S.FF g0 pair.1 / p.1 : ℕ) : ZMod p.1)⁻¹ *
        (ν : ZMod p.1)) ^ 3 = (qVec pair.2 : ZMod p.1) * (qVec pair.1 : ZMod p.1)⁻¹
  have hlocalP1_le3 : ∀ p : S.primesP1, (localP1 p).card ≤ 3 := by
    intro ⟨p, hp1⟩
    rcases (S.mem_primesP1_iff p).mp hp1 with ⟨hp_mem, hp_type⟩
    have hp_pr : p.Prime := S.prime_of_mem_primes hp_mem
    have : NeZero p := ⟨hp_pr.ne_zero⟩
    have hp_odd : Odd p := Nat.odd_iff.mpr hp_type.1
    have hp_dvd : p ∣ S.P1 := Finset.dvd_prod_of_mem id hp1
    have hspec := hp_type.spec
    have h1 := (extra_linear_cong_P1_P2D d0 hd0_nondeg).1 p hp_pr hp_odd
      (hd0_S.symm ▸ hp_mem) (hd0_S.symm ▸ hp_dvd)
      (S.tau p).typeP1Index (S.tau p).typeP1Pair.1 (S.tau p).typeP1Pair.2
      hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2 (ne_of_lt hspec.2.2.2.2.2.2.1)
      (by simpa [hd0_S] using hspec.1) (by simpa [hd0_S] using hspec.2.1)
      (by simpa [hd0_S] using hspec.2.2.1) (by simpa [hd0_S] using hspec.2.2.2.2.1)
      (by simpa [hd0_S] using hspec.2.2.2.1) (by simpa [hd0_S] using hspec.2.2.2.2.2.1)
    have hcard := h1.2.1
    simp only [hd0_S, hd0_g0, hqVec_eq d0 hd0_q2 hd0_q3 hd0_q4] at hcard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    dsimp only [localP1]
    convert hcard
  have hP2_units_d0 : ∀ p ∈ S.primesP2,
      (v1 : ZMod p) ≠ 0 ∧ (q2 : ZMod p) ≠ 0 ∧
      ∃ θ3₀ : (ZMod p)ˣ, (θ3₀ : ZMod p) ^ 3 = (q3 : ZMod p) * (q2 : ZMod p)⁻¹ := by
    intro p hp2
    rcases (S.mem_primesP2_iff p).mp hp2 with ⟨hp_mem, hp_odd_mod, htau_eq⟩
    have : Fact p.Prime := ⟨hP2_primes p hp2⟩
    have hp_bad0 : p ∈ d0.badPrimes := by
      have : p ∈ d0.badPrimeSpec.primes := hd0_S.symm ▸ hp_mem
      rwa [d0.badPrimeSpec_primes] at this
    have htau0 : d0.localTypeAt p = LocalType.mk 2 0 0 0 0 1 1 1 0 := by
      rw [← d0.badPrimeSpec_tau hp_bad0, hd0_S, htau_eq]
    obtain ⟨_, _, _, θ3₀, θ4₀, _, _, _, _, _, hθ3_cube, hθ4_eq, _⟩ :=
      family2_linear_cong d0 hd0_nondeg hp_bad0 (Nat.odd_iff.mpr hp_odd_mod) htau0
    rw [hd0_q2, hd0_q3] at hθ3_cube
    rw [hd0_v1, hd0_q2] at hθ4_eq
    have hq2_ne : (q2 : ZMod p) ≠ 0 := by
      intro h0
      have : (θ3₀ : ZMod p) ^ 3 = 0 := by rw [hθ3_cube, h0, inv_zero, mul_zero]
      exact pow_ne_zero 3 (Units.ne_zero θ3₀) this
    have hv1_ne : (v1 : ZMod p) ≠ 0 := by
      intro h0
      have : (θ4₀ : ZMod p) = 0 := by rw [hθ4_eq, h0, zero_mul]
      exact Units.ne_zero θ4₀ this
    exact ⟨hv1_ne, hq2_ne, θ3₀, hθ3_cube⟩
  have hlocalP2_le3 : ∀ p : S.primesP2, (localP2 p).card ≤ 3 := by
    intro ⟨p, hp2⟩
    have hp_pr : p.Prime := hP2_primes p hp2
    have : NeZero p := ⟨hp_pr.ne_zero⟩
    obtain ⟨_, _, θ3₀, hθ3₀⟩ := hP2_units_d0 p hp2
    have hcube := card_unit_cube_roots_prime_pow hp_pr (le_refl 1)
    rw [pow_one] at hcube
    have hle : Nat.card {x : (ZMod p)ˣ // x ^ 3 = θ3₀ ^ 3} ≤ 3 := (hcube (θ3₀ ^ 3)).1
    have hle' : Nat.card {θ3 : (ZMod p)ˣ //
        (θ3 : ZMod p) ^ 3 = (q3 : ZMod p) * (q2 : ZMod p)⁻¹} ≤ 3 := by
      refine le_trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight fun θ3 => ?_))) hle
      rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hθ3₀]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hle'
    dsimp only [localP2]
    convert hle'
  have hlocalP2D_le3 : ∀ p : S.primesP2D, (localP2D p).card ≤ 3 := by
    intro ⟨p, hp2d⟩
    rcases (S.mem_primesP2D_iff p).mp hp2d with ⟨hp_mem, hp_type⟩
    have hp_pr : p.Prime := S.prime_of_mem_primes hp_mem
    have : NeZero p := ⟨hp_pr.ne_zero⟩
    have hp_odd : Odd p := Nat.odd_iff.mpr hp_type.1
    have hp_dvd : p ∣ S.P2D := Finset.dvd_prod_of_mem id hp2d
    have hspec := hp_type.spec
    have h2 := (extra_linear_cong_P1_P2D d0 hd0_nondeg).2 p hp_pr hp_odd
      (hd0_S.symm ▸ hp_mem) (hd0_S.symm ▸ hp_dvd)
      (S.tau p).typeP2DPair.1 (S.tau p).typeP2DPair.2 (S.tau p).typeP2DIndex
      (ne_of_lt hspec.2.2.2.1) hspec.2.2.2.2.1.symm hspec.2.2.2.2.2.symm
      (by simpa [hd0_S] using hspec.2.1)
      (by simpa [hd0_S] using hspec.2.2.1)
      (by simpa [hd0_S] using hspec.1)
    have hcard := h2.2.2.2.1
    simp only [hd0_S, hd0_g0, hqVec_eq d0 hd0_q2 hd0_q3 hd0_q4] at hcard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    dsimp only [localP2D]
    convert hcard
  -- Assemble the finite family of RefinedLattice structures
  let dom := famBase.attach ×ˢ Fintype.piFinset localP1 ×ˢ
    (Fintype.piFinset localP2).attach ×ˢ Fintype.piFinset localP2D
  let mkLattice :
      ({x // x ∈ famBase} × (∀ p : S.primesP1, (ZMod p.1)ˣ) ×
       {f // f ∈ Fintype.piFinset localP2} × (∀ p : S.primesP2D, (ZMod p.1)ˣ)) →
      RefinedLattice S v1 q2 q3 q4 := fun t =>
    { lam3 := fun p hp =>
        Units.map (ZMod.castHom (Nat.ordProj_dvd (S.Mmid M1) p)
          (ZMod (p ^ ((S.Mmid M1).factorization p)))).toMonoidHom
          (hfamBase_unit t.1.1 t.1.2).1.unit
      lam4 := fun p hp =>
        Units.map (ZMod.castHom (Nat.ordProj_dvd (S.Mmid M1) p)
          (ZMod (p ^ ((S.Mmid M1).factorization p)))).toMonoidHom
          (hfamBase_unit t.1.1 t.1.2).2.unit
      mu := fun p hp => t.2.1 ⟨p, hp⟩
      theta3 := fun p hp => t.2.2.1.1 ⟨p, hp⟩
      theta4 := fun p hp => by
        have : Fact p.Prime := ⟨hP2_primes p hp⟩
        exact Units.mk0
          ((v1 : ZMod p) * ((q2 : ZMod p) * (t.2.2.1.1 ⟨p, hp⟩ : ZMod p))⁻¹)
          (mul_ne_zero (hP2_units_d0 p hp).1
            (inv_ne_zero (mul_ne_zero (hP2_units_d0 p hp).2.1 (Units.ne_zero _))))
      theta3_cube := fun p hp =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp t.2.2.1.2 ⟨p, hp⟩)).2
      theta4_eq := fun p hp => by
        have : Fact p.Prime := ⟨hP2_primes p hp⟩
        exact Units.val_mk0 _
      nu := fun p hp => t.2.2.2 ⟨p, hp⟩ }
  let fam : Finset (RefinedLattice S v1 q2 q3 q4) := dom.image mkLattice
  -- Cardinality bound on fam
  have hfam_card :
      fam.card ≤ rho3Count (S.Mgood M1) (q3 * q2 ^ 2) * 3 ^ smallOmega S.Mbad := by
    let Bmid := S.primes.filter (fun p => 1 ≤ (S.tau p).eMid)
    have hBmid_prod : (∏ p ∈ Bmid, (localBad p).card) ≤ 3 ^ Bmid.card := by
      calc (∏ p ∈ Bmid, (localBad p).card)
          ≤ ∏ _p ∈ Bmid, 3 := Finset.prod_le_prod (fun p hp =>
              (hlocalBad p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).2)
        _ = 3 ^ Bmid.card := by simp
    have hP1_prod : (Fintype.piFinset localP1).card ≤ 3 ^ S.primesP1.card := by
      rw [Fintype.card_piFinset]
      calc (∏ p : S.primesP1, (localP1 p).card)
          ≤ ∏ _p : S.primesP1, 3 := Finset.prod_le_prod (fun p _ => hlocalP1_le3 p)
        _ = 3 ^ S.primesP1.card := by simp
    have hP2_prod : (Fintype.piFinset localP2).card ≤ 3 ^ S.primesP2.card := by
      rw [Fintype.card_piFinset]
      calc (∏ p : S.primesP2, (localP2 p).card)
          ≤ ∏ _p : S.primesP2, 3 := Finset.prod_le_prod (fun p _ => hlocalP2_le3 p)
        _ = 3 ^ S.primesP2.card := by simp
    have hP2D_prod : (Fintype.piFinset localP2D).card ≤ 3 ^ S.primesP2D.card := by
      rw [Fintype.card_piFinset]
      calc (∏ p : S.primesP2D, (localP2D p).card)
          ≤ ∏ _p : S.primesP2D, 3 := Finset.prod_le_prod (fun p _ => hlocalP2D_le3 p)
        _ = 3 ^ S.primesP2D.card := by simp
    have hdisj_B1 : Disjoint Bmid S.primesP1 := by
      rw [Finset.disjoint_left]; intro p hb h1
      have := (Finset.mem_filter.mp hb).2
      have := (Finset.mem_filter.mp h1).2.eMid_eq_zero; omega
    have hdisj_B2 : Disjoint Bmid S.primesP2 := by
      rw [Finset.disjoint_left]; intro p hb h2
      have := (Finset.mem_filter.mp hb).2
      have := (Finset.mem_filter.mp h2).2.eMid_eq_zero; omega
    have hdisj_B2D : Disjoint Bmid S.primesP2D := by
      rw [Finset.disjoint_left]; intro p hb h2d
      have := (Finset.mem_filter.mp hb).2
      have := (Finset.mem_filter.mp h2d).2.eMid_eq_zero; omega
    have hsum_le : Bmid.card + S.primesP1.card + S.primesP2.card + S.primesP2D.card ≤
        smallOmega S.Mbad := by
      have hd12 : Disjoint (Bmid ∪ S.primesP1) S.primesP2 :=
        Finset.disjoint_union_left.mpr ⟨hdisj_B2, S.disjoint_primesP1_primesP2⟩
      have hd123 : Disjoint (Bmid ∪ S.primesP1 ∪ S.primesP2) S.primesP2D :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdisj_B2D, S.disjoint_primesP1_primesP2D⟩,
           S.disjoint_primesP2_primesP2D⟩
      rw [← Finset.card_union_of_disjoint hdisj_B1, ← Finset.card_union_of_disjoint hd12,
        ← Finset.card_union_of_disjoint hd123]
      unfold smallOmega
      rw [p59_Mbad_primeFactors]
      refine Finset.card_le_card ?_
      intro p hp
      simp only [Finset.mem_union] at hp
      rcases hp with ((hp | hp) | hp) | hp <;> exact (Finset.mem_filter.mp hp).1
    calc fam.card
        ≤ dom.card := Finset.card_image_le
      _ = famBase.card * (Fintype.piFinset localP1).card *
            (Fintype.piFinset localP2).card * (Fintype.piFinset localP2D).card := by
          simp only [dom, Finset.card_product, Finset.card_attach]; ring
      _ ≤ (rho3Count (S.Mgood M1) (q3 * q2 ^ 2) * 3 ^ Bmid.card) *
            3 ^ S.primesP1.card * 3 ^ S.primesP2.card * 3 ^ S.primesP2D.card := by
          rw [hfamBase_card_eq, hgood_prod_eq]
          exact Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ hBmid_prod) hP1_prod) hP2_prod)
            hP2D_prod
      _ = rho3Count (S.Mgood M1) (q3 * q2 ^ 2) *
            3 ^ (Bmid.card + S.primesP1.card + S.primesP2.card + S.primesP2D.card) := by
          simp only [pow_add]; ring
      _ ≤ rho3Count (S.Mgood M1) (q3 * q2 ^ 2) * 3 ^ smallOmega S.Mbad :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hsum_le)
  -- Assemble final existential package
  refine ⟨H, fam, hH_props, hfam_card, fun L _ =>
    p59_refinedLattice_props hMmid_pos hcop_Mmid_P1 hcop_Mmid_P2 hcop_Mmid_P2D hcop_Mmid_Q3
      hcop_P1_Q3 hcop_P2_Q3 hcop_P2D_Q3 L, ?_⟩
  intro pair d hd_real
  rcases hd_real with ⟨hd_nondeg, hd_g0, hd_S, hd_v1, hd_q2, hd_q3, hd_q4⟩
  have hd_real' : d.Realizes g0 S v1 q2 q3 q4 :=
    ⟨hd_nondeg, hd_g0, hd_S, hd_v1, hd_q2, hd_q3, hd_q4⟩
  rcases bad_data_valid_and_local_factor d hd_nondeg with
    ⟨_, _, _, _, _, _, _, _, _, _, _, hu_prim⟩
  refine ⟨hu_prim, ?_, fun p hp_pr hdvd => ?_⟩
  · -- Containment of d.uF in some L ∈ fam
    obtain ⟨lam, hlam, hu_in_Λ, _, _⟩ := hfamBase_real pair d hd_real'
    obtain ⟨u', hu'_eq, hu'1, hu'2⟩ := ((hΛ_spec lam).1 (fun i => (d.uF i : ℝ))).mp hu_in_Λ
    have hu'_d : u' = d.uF := funext fun i => Int.cast_injective (hu'_eq i).symm
    subst hu'_d
    have hex_P1 : ∀ p : S.primesP1, ∃ μ ∈ localP1 p,
        (d.uF ((S.tau p.1).typeP1Pair.2) : ZMod p.1) =
          (μ : ZMod p.1) * (d.uF ((S.tau p.1).typeP1Pair.1) : ZMod p.1) := by
      rintro ⟨p, hp1⟩
      rcases (S.mem_primesP1_iff p).mp hp1 with ⟨hp_mem, hp_type⟩
      have hspec := hp_type.spec
      have h1 := (extra_linear_cong_P1_P2D d hd_nondeg).1 p
        (S.prime_of_mem_primes hp_mem) (Nat.odd_iff.mpr hp_type.1)
        (hd_S.symm ▸ hp_mem) (hd_S.symm ▸ Finset.dvd_prod_of_mem id hp1)
        (S.tau p).typeP1Index (S.tau p).typeP1Pair.1 (S.tau p).typeP1Pair.2
        hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2 (ne_of_lt hspec.2.2.2.2.2.2.1)
        (by simpa [hd_S] using hspec.1) (by simpa [hd_S] using hspec.2.1)
        (by simpa [hd_S] using hspec.2.2.1) (by simpa [hd_S] using hspec.2.2.2.2.1)
        (by simpa [hd_S] using hspec.2.2.2.1) (by simpa [hd_S] using hspec.2.2.2.2.2.1)
      rcases h1.2.2 with ⟨μ, hμ_cube, hμ_cong⟩
      simp only [hd_S, hd_g0, hqVec_eq d hd_q2 hd_q3 hd_q4] at hμ_cube
      exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hμ_cube⟩, hμ_cong⟩
    choose f1 hf1_mem hf1_cong using hex_P1
    have hex_P2 : ∀ p : S.primesP2, ∃ θ3 ∈ localP2 p,
        have : Fact p.1.Prime := ⟨hP2_primes p.1 p.2⟩
        let θ4 : ZMod p.1 := (v1 : ZMod p.1) * ((q2 : ZMod p.1) * (θ3 : ZMod p.1))⁻¹
        let c : Fin 3 → ZMod p.1 := ![1, (θ3 : ZMod p.1)⁻¹, θ4⁻¹]
        ∑ i : Fin 3, c i * (S.FFPrimeTo p.1 i : ZMod p.1) * (d.uF i : ZMod p.1) = 0 := by
      rintro ⟨p, hp2⟩
      rcases (S.mem_primesP2_iff p).mp hp2 with ⟨hp_mem, hp_odd_mod, htau_eq⟩
      have : Fact p.Prime := ⟨hP2_primes p hp2⟩
      have hp_bad : p ∈ d.badPrimes := by
        have : p ∈ d.badPrimeSpec.primes := hd_S.symm ▸ hp_mem
        rwa [d.badPrimeSpec_primes] at this
      have htau_d : d.localTypeAt p = LocalType.mk 2 0 0 0 0 1 1 1 0 := by
        rw [← d.badPrimeSpec_tau hp_bad, hd_S, htau_eq]
      obtain ⟨_, _, _, θ3, θ4, _, c, U, _, _, hθ3_cube, hθ4_eq, hc_eq, hU_eq, _, hsum0, _⟩ :=
        family2_linear_cong d hd_nondeg hp_bad (Nat.odd_iff.mpr hp_odd_mod) htau_d
      rw [hd_q2, hd_q3] at hθ3_cube
      rw [hd_v1, hd_q2] at hθ4_eq
      refine ⟨θ3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ3_cube⟩, ?_⟩
      have hFF_div : ∀ i : Fin 3, d.FF i / p = g0 * S.FFPrimeTo p i := by
        intro i
        have hFF : d.FF i = p * (g0 * S.FFPrimeTo p i) := by
          calc d.FF i = S.FF g0 i := by unfold Rank2Datum.FF; rw [hd_S, hd_g0]
            _ = g0 * S.FF 1 i := by rw [S.FF_eq, S.FF_eq, one_mul]
            _ = g0 * (p * S.FFPrimeTo p i) := by
                rw [S.FF_one_eq_p_mul_FFPrimeTo_of_mem_primesP2 hp2 i]
            _ = p * (g0 * S.FFPrimeTo p i) := by ring
        rw [hFF, Nat.mul_div_right _ (hP2_primes p hp2).pos]
      have hg0_ne : (g0 : ZMod p) ≠ 0 := by
        intro hg0_zero
        have hp_dvd_g0 : p ∣ g0 := (ZMod.natCast_eq_zero_iff _ _).mp hg0_zero
        have hp_dvd_M1 : p ∣ M1.natAbs :=
          dvd_trans (Finset.dvd_prod_of_mem id hp2) (dvd_trans hdvd_P2 hMbad_dvd_natAbs)
        exact (hP2_primes p hp2).not_dvd_one
          (hg0_cop_M1.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_g0 hp_dvd_M1)
      have hsum_scaled :
          (g0 : ZMod p) * ∑ i : Fin 3,
            (![1, (θ3 : ZMod p)⁻¹,
              ((v1 : ZMod p) * ((q2 : ZMod p) * (θ3 : ZMod p))⁻¹)⁻¹] i *
              (S.FFPrimeTo p i : ZMod p) * (d.uF i : ZMod p)) = 0 := by
        rw [Finset.mul_sum, ← hsum0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc_eq, hU_eq i, hFF_div i, ← hθ4_eq]
        push_cast; ring
      exact (mul_eq_zero.mp hsum_scaled).resolve_left hg0_ne
    choose f2 hf2_mem hf2_sum using hex_P2
    have hex_P2D : ∀ p : S.primesP2D, ∃ ν ∈ localP2D p,
        (d.uF ((S.tau p.1).typeP2DPair.2) : ZMod p.1) =
          (ν : ZMod p.1) * (d.uF ((S.tau p.1).typeP2DPair.1) : ZMod p.1) := by
      rintro ⟨p, hp2d⟩
      rcases (S.mem_primesP2D_iff p).mp hp2d with ⟨hp_mem, hp_type⟩
      have hspec := hp_type.spec
      have h2 := (extra_linear_cong_P1_P2D d hd_nondeg).2 p
        (S.prime_of_mem_primes hp_mem) (Nat.odd_iff.mpr hp_type.1)
        (hd_S.symm ▸ hp_mem) (hd_S.symm ▸ Finset.dvd_prod_of_mem id hp2d)
        (S.tau p).typeP2DPair.1 (S.tau p).typeP2DPair.2 (S.tau p).typeP2DIndex
        (ne_of_lt hspec.2.2.2.1) hspec.2.2.2.2.1.symm hspec.2.2.2.2.2.symm
        (by simpa [hd_S] using hspec.2.1)
        (by simpa [hd_S] using hspec.2.2.1)
        (by simpa [hd_S] using hspec.1)
      rcases h2.2.2.2.2 with ⟨ν, hν_cube, hν_cong⟩
      simp only [hd_S, hd_g0, hqVec_eq d hd_q2 hd_q3 hd_q4] at hν_cube
      exact ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν_cube⟩, hν_cong⟩
    choose f3 hf3_mem hf3_cong using hex_P2D
    let x0 : {x // x ∈ famBase} := ⟨lam, hlam⟩
    let x2 : {f // f ∈ Fintype.piFinset localP2} := ⟨f2, Fintype.mem_piFinset.mpr hf2_mem⟩
    let tup := (x0, f1, x2, f3)
    have htup_mem : tup ∈ dom :=
      Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr hf1_mem,
          Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
            Fintype.mem_piFinset.mpr hf3_mem⟩⟩⟩
    refine ⟨mkLattice tup, Finset.mem_image_of_mem mkLattice htup_mem, ?_⟩
    rw [(mkLattice tup).mem_lattice_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      let φ := ZMod.castHom (Nat.ordProj_dvd (S.Mmid M1) p)
        (ZMod (p ^ ((S.Mmid M1).factorization p)))
      have h1 := congrArg φ hu'1
      have h2 := congrArg φ hu'2
      simp only [map_intCast, map_mul] at h1 h2
      dsimp only [mkLattice, tup, x0]
      rw [Units.coe_map, IsUnit.unit_spec, Units.coe_map, IsUnit.unit_spec]
      exact ⟨h1, h2⟩
    · intro p hp1
      exact hf1_cong ⟨p, hp1⟩
    · intro p hp2
      have : Fact p.Prime := ⟨hP2_primes p hp2⟩
      have hsum := hf2_sum ⟨p, hp2⟩
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      rcases i with ⟨_ | _ | _ | i, hi⟩
      · rfl
      · change (((mkLattice tup).cP2 p hp2 1 : ZMod p)) = (f2 ⟨p, hp2⟩ : ZMod p)⁻¹
        rw [RefinedLattice.cP2_one, Units.val_inv_eq_inv_val]
      · change (((mkLattice tup).cP2 p hp2 2 : ZMod p)) =
          ((v1 : ZMod p) * ((q2 : ZMod p) * (f2 ⟨p, hp2⟩ : ZMod p))⁻¹)⁻¹
        rw [RefinedLattice.cP2_two, Units.val_inv_eq_inv_val, (mkLattice tup).theta4_eq p hp2]
      · omega
    · intro p hp2d
      exact hf3_cong ⟨p, hp2d⟩
  · -- Nonlinear divisibility at p | Q3Star
    have hpQ : p ∈ S.primesQ3Star := (p59_dvd_prod_primes_iff hQ3_primes hp_pr).mp hdvd
    dsimp only [H]
    rw [dif_pos hpQ]
    exact (hL5_8_at p hpQ).choose_spec.choose_spec.2.2.2.2 pair d hd_real'

end Cl3SecondMoment
end
