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
import Formal.Cl3SecondMoment.L1_harmonic_and_power_sums
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma coprime_prod_primes {p : ℕ} {S : Finset ℕ}
    (hp : Nat.Prime p) (hS : ∀ q ∈ S, Nat.Prime q) (hpS : p ∉ S) :
    Nat.Coprime p (∏ q ∈ S, q) := by
  refine Nat.Coprime.prod_right fun q hq => ?_
  exact (Nat.coprime_primes hp (hS q hq)).mpr (fun h => hpS (h ▸ hq))

private lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp => (hS p hp).pos

private lemma prod_primes_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    exact Nat.squarefree_mul_iff.mpr
      ⟨coprime_prod_primes hp' hs' hp, hp'.squarefree, ih hs'⟩

private lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hp'.ne_zero (prod_primes_pos hs').ne',
      hp'.primeFactors, ih hs', Finset.singleton_union]

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      Nat.totient_mul (coprime_prod_primes hp' hs' hp), Nat.totient_prime hp', ih hs']

private lemma prod_primes_dvd {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hd : ∀ p ∈ S, p ∣ n) :
    (∏ p ∈ S, p) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    exact (coprime_prod_primes hp' hs' hp).mul_dvd_of_dvd_of_dvd
      (hd p (Finset.mem_insert_self p s))
      (ih hs' fun q hq => hd q (Finset.mem_insert_of_mem hq))

private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn0 : n ≠ 0 := hn.ne_zero
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpd
      have hmul : p.Coprime m ∧ Squarefree p ∧ Squarefree m :=
        Nat.squarefree_mul_iff.mp (hpm ▸ hn)
      have hm_lt : m < n := by
        have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hn0 (by rw [← hpm, h, mul_zero]))
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hp_not_mem : p ∉ m.primeFactors := by
        intro hmem
        exact (hp.coprime_iff_not_dvd.mp hmul.1) (Nat.dvd_of_mem_primeFactors hmem)
      rw [← hpm, Nat.primeFactors_mul hp.ne_zero hmul.2.2.ne_zero, hp.primeFactors,
        Finset.singleton_union, Finset.prod_insert hp_not_mem, ih m hm_lt hmul.2.2]

private lemma prod_one_add_eq_sum_powerset {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ S, (1 + f i) = ∑ A ∈ S.powerset, ∏ i ∈ A, f i :=
  Finset.prod_one_add S

private lemma sum_neg_one_pow_primeFactors_divisors {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (-1 : ℝ) ^ d.primeFactors.card = if n = 1 then 1 else 0 := by
  classical
  have hS : ∀ p ∈ n.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have himg : n.primeFactors.powerset.image (fun A => ∏ p ∈ A, p) = n.divisors := by
    ext d
    simp only [Finset.mem_image, Finset.mem_powerset, Nat.mem_divisors]
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨?_, hn.ne_zero⟩
      calc ∏ p ∈ A, p ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hA
        _ = n := prod_primeFactors_eq_of_squarefree hn
    · rintro ⟨hd, _⟩
      refine ⟨d.primeFactors, Nat.primeFactors_mono hd hn.ne_zero,
        prod_primeFactors_eq_of_squarefree (hn.squarefree_of_dvd hd)⟩
  have hinj : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) ↑n.primeFactors.powerset := by
    intro A hA B hB hAB
    have hA' : ∀ p ∈ A, Nat.Prime p := fun p hp => hS p (Finset.mem_powerset.mp hA hp)
    have hB' : ∀ p ∈ B, Nat.Prime p := fun p hp => hS p (Finset.mem_powerset.mp hB hp)
    have := congr_arg Nat.primeFactors hAB
    rwa [primeFactors_prod_primes hA', primeFactors_prod_primes hB'] at this
  rw [← himg, Finset.sum_image hinj]
  have hrew : ∑ A ∈ n.primeFactors.powerset, (-1 : ℝ) ^ (∏ p ∈ A, p).primeFactors.card =
      ∑ A ∈ n.primeFactors.powerset, ∏ _p ∈ A, (-1 : ℝ) := by
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA' : ∀ p ∈ A, Nat.Prime p := fun p hp => hS p (Finset.mem_powerset.mp hA hp)
    rw [primeFactors_prod_primes hA', Finset.prod_const]
  rw [hrew, ← prod_one_add_eq_sum_powerset]
  by_cases hempty : n.primeFactors = ∅
  · have hn1 : n = 1 := by
      rw [← prod_primeFactors_eq_of_squarefree hn, hempty, Finset.prod_empty]
    simp [hn1]
  · have hn1 : n ≠ 1 := by
      intro h; subst h; simp at hempty
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    rw [if_neg hn1]
    exact Finset.prod_eq_zero hp (by norm_num)

private lemma totient_mul_prod_primeFactors (n : ℕ) (hn : 0 < n) :
    n.totient * (∏ p ∈ n.primeFactors, p) = n * (∏ p ∈ n.primeFactors, (p - 1)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpd : p ∣ n := Nat.minFac_dvd n
      set k := n.factorization p
      have hk : 0 < k := hp.factorization_pos_of_dvd hn.ne' hpd
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hnm : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => hn.ne' (by rw [← hnm, h, mul_zero])
      have hpk_ge : 2 ≤ p ^ k := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
      have hm_lt : m < n := by nlinarith
      have hpm_ndvd : ¬ p ∣ m := by
        intro h
        have h1 : p ^ (k + 1) ∣ n := by
          rw [pow_succ, ← hnm]
          exact Nat.mul_dvd_mul_left (p ^ k) h
        have h2 : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hn.ne').mp h1
        omega
      have hcop_pk : Nat.Coprime (p ^ k) m :=
        (hp.coprime_iff_not_dvd.mpr hpm_ndvd).pow_left k
      have hp_not_mem : p ∉ m.primeFactors := by
        intro hmem; exact hpm_ndvd (Nat.dvd_of_mem_primeFactors hmem)
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [← hnm, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hm_pos.ne',
          Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.singleton_union]
      have htot : n.totient = p ^ (k - 1) * (p - 1) * m.totient := by
        rw [← hnm, Nat.totient_mul hcop_pk, Nat.totient_prime_pow hp hk]
      have hpk_eq : p ^ (k - 1) * p = p ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have him := ih m hm_lt hm_pos
      rw [hpf, Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem, htot]
      calc p ^ (k - 1) * (p - 1) * m.totient * (p * ∏ q ∈ m.primeFactors, q)
          = (p ^ (k - 1) * p) * (p - 1) * (m.totient * ∏ q ∈ m.primeFactors, q) := by ring
        _ = p ^ k * (p - 1) * (m * ∏ q ∈ m.primeFactors, (q - 1)) := by rw [hpk_eq, him]
        _ = (p ^ k * m) * ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) := by ring
        _ = n * ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) := by rw [hnm]

private lemma nat_div_totient_eq_prod {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hnat : ((n.totient * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
      ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast totient_mul_prod_primeFactors n hn
  have hcast_sub : (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  push_cast at hnat
  rw [hcast_sub] at hnat
  rw [Finset.prod_div_distrib]
  have htot_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hn
  have hden_pos : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  rw [div_eq_div_iff htot_pos.ne' hden_pos.ne']
  linarith

private lemma nat_div_totient_eq_sum_powerset {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ A ∈ n.primeFactors.powerset, (1 : ℝ) / (Nat.totient (∏ p ∈ A, p) : ℝ) := by
  rw [nat_div_totient_eq_prod hn]
  have hstep : ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hstep, prod_one_add_eq_sum_powerset]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' : ∀ p ∈ A, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
  rw [totient_prod_primes hA', Finset.prod_div_distrib, Finset.prod_const_one]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (hA' p hp).one_le
  rw [Nat.cast_sub hp1, Nat.cast_one]

private lemma sum_inv_le_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∀ K : Finset ℕ, (∀ k ∈ K, 0 < k ∧ k.primeFactors ⊆ S) →
      ∑ k ∈ K, (1 : ℝ) / (k : ℝ) ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro K hK
    have hsub : K ⊆ {1} := by
      intro k hk
      rw [Finset.mem_singleton]
      obtain ⟨hk0, hkpf⟩ := hK k hk
      have hemp : k.primeFactors = ∅ := Finset.subset_empty.mp hkpf
      rcases Nat.primeFactors_eq_empty.mp hemp with rfl | rfl
      · omega
      · rfl
    calc ∑ k ∈ K, (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) := by simp
  | @insert p s hp ih =>
    intro K hK
    have hp' : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set N : ℕ := K.sup (fun k => k.factorization p)
    set f : ℕ → ℕ × ℕ := fun k => (k.factorization p, k / p ^ (k.factorization p))
    set K' : Finset ℕ := K.image (fun k => k / p ^ (k.factorization p))
    have hK' : ∀ k' ∈ K', 0 < k' ∧ k'.primeFactors ⊆ s := by
      intro k' hk'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hk'
      obtain ⟨hk0, hkpf⟩ := hK k hk
      set a := k.factorization p
      have hdvd : p ^ a ∣ k := Nat.ordProj_dvd k p
      have hmul : p ^ a * (k / p ^ a) = k := Nat.mul_div_cancel' hdvd
      have hk'0 : 0 < k / p ^ a :=
        Nat.pos_of_ne_zero fun h => hk0.ne' (by rw [← hmul, h, mul_zero])
      have hndvd : ¬ p ∣ (k / p ^ a) := by
        intro h
        have h1 : p ^ (a + 1) ∣ k := by
          rw [pow_succ, ← hmul]; exact Nat.mul_dvd_mul_left (p ^ a) h
        have h2 : a + 1 ≤ a := (hp'.pow_dvd_iff_le_factorization hk0.ne').mp h1
        omega
      refine ⟨hk'0, ?_⟩
      intro q hq
      have hq_ins : q ∈ insert p s := hkpf (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdvd) hk0.ne' hq)
      rcases Finset.mem_insert.mp hq_ins with rfl | hqs
      · exact False.elim (hndvd (Nat.dvd_of_mem_primeFactors hq))
      · exact hqs
    have hinj : Set.InjOn f ↑K := by
      intro k₁ _ k₂ _ heq
      have h1 : k₁.factorization p = k₂.factorization p := congr_arg Prod.fst heq
      have h2 : k₁ / p ^ (k₁.factorization p) = k₂ / p ^ (k₂.factorization p) :=
        congr_arg Prod.snd heq
      calc k₁ = p ^ (k₁.factorization p) * (k₁ / p ^ (k₁.factorization p)) :=
            (Nat.mul_div_cancel' (Nat.ordProj_dvd k₁ p)).symm
        _ = p ^ (k₂.factorization p) * (k₂ / p ^ (k₂.factorization p)) := by rw [h2, h1]
        _ = k₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd k₂ p)
    have hsub : K.image f ⊆ Finset.range (N + 1) ×ˢ K' := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_image_of_mem _ hk⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun k => k.factorization p) hk))
    have hterm : ∑ k ∈ K, (1 : ℝ) / (k : ℝ) =
        ∑ x ∈ K.image f, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmul : (k : ℝ) = ((p : ℝ) ^ (k.factorization p)) * ((k / p ^ (k.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd k p)).symm
      rw [hmul, one_div_pow, div_mul_div_comm, mul_one]
    have hgeom : ∑ a ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ a ≤
        (p : ℝ) / ((p : ℝ) - 1) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
      set r : ℝ := (1 : ℝ) / (p : ℝ)
      have hr_lt : r < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have hr_nn : 0 ≤ r := by positivity
      rw [geom_sum_eq hr_lt.ne]
      have h1 : (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) := by
        have : r - 1 = -(1 - r) := by ring
        have : r ^ (N + 1) - 1 = -(1 - r ^ (N + 1)) := by ring
        field_simp [sub_ne_zero.mpr hr_lt.ne, sub_ne_zero.mpr hr_lt.ne']
        ring
      have h2 : (1 : ℝ) / (1 - r) = (p : ℝ) / ((p : ℝ) - 1) := by
        dsimp [r]
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [h1, ← h2]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : 0 ≤ r ^ (N + 1) := pow_nonneg hr_nn _
      linarith
    have hprod_le : ∑ k ∈ K, (1 : ℝ) / (k : ℝ) ≤
        (∑ a ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ a) *
          (∑ k' ∈ K', (1 : ℝ) / (k' : ℝ)) := by
      rw [hterm, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    rw [Finset.prod_insert hp]
    refine hprod_le.trans ?_
    refine mul_le_mul hgeom (ih hs' K' hK') ?_ ?_
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
      exact div_nonneg (by linarith) (by linarith)

private lemma sum_inv_le_sum_inv_totient_squarefree (W : ℕ) :
    ∑ n ∈ Finset.Icc 1 W, (1 : ℝ) / (n : ℝ) ≤
      ∑ m ∈ (Finset.Icc 1 W).filter Squarefree, (1 : ℝ) / (Nat.totient m : ℝ) := by
  classical
  have hmaps : ∀ n ∈ Finset.Icc 1 W, rad n ∈ (Finset.Icc 1 W).filter Squarefree := by
    intro n hn
    obtain ⟨hn1, hnW⟩ := Finset.mem_Icc.mp hn
    have hS : ∀ p ∈ n.primeFactors, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hdvd : rad n ∣ n :=
      prod_primes_dvd hS fun p hp => Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < rad n := prod_primes_pos hS
    have hle : rad n ≤ W := (Nat.le_of_dvd (by omega) hdvd).trans hnW
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, prod_primes_squarefree hS⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun m hm => ?_
  obtain ⟨hm_icc, hm_sqf⟩ := Finset.mem_filter.mp hm
  have hm_pos : 0 < m := (Finset.mem_Icc.mp hm_icc).1
  set F := (Finset.Icc 1 W).filter (fun n => rad n = m)
  have hdvd_F : ∀ n ∈ F, m ∣ n := by
    intro n hn
    have hrad : rad n = m := (Finset.mem_filter.mp hn).2
    rw [← hrad]
    exact prod_primes_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp)
      (fun p hp => Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun n => n / m) ↑F := by
    intro n₁ hn₁ n₂ hn₂ h
    dsimp only at h
    calc n₁ = m * (n₁ / m) := (Nat.mul_div_cancel' (hdvd_F n₁ hn₁)).symm
      _ = m * (n₂ / m) := by rw [h]
      _ = n₂ := Nat.mul_div_cancel' (hdvd_F n₂ hn₂)
  have hK : ∀ k ∈ F.image (fun n => n / m), 0 < k ∧ k.primeFactors ⊆ m.primeFactors := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have hn_pos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hrad : rad n = m := (Finset.mem_filter.mp hn).2
    have hmn : m * (n / m) = n := Nat.mul_div_cancel' (hdvd_F n hn)
    have hk_pos : 0 < n / m :=
      Nat.pos_of_ne_zero fun h => hn_pos.ne' (by rw [← hmn, h, mul_zero])
    have hpf_eq : n.primeFactors = m.primeFactors := by
      rw [← hrad]
      exact (primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp).symm
    exact ⟨hk_pos, hpf_eq ▸ Nat.primeFactors_mono (Nat.div_dvd_of_dvd (hdvd_F n hn)) hn_pos.ne'⟩
  have hsum_eq : ∑ n ∈ F, (1 : ℝ) / (n : ℝ) =
      ((1 : ℝ) / (m : ℝ)) * ∑ k ∈ F.image (fun n => n / m), (1 : ℝ) / (k : ℝ) := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmn : (n : ℝ) = (m : ℝ) * ((n / m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hdvd_F n hn)).symm
    rw [hmn, div_mul_div_comm, mul_one]
  rw [hsum_eq]
  have hle_prod := sum_inv_le_prod_primes m.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) (F.image (fun n => n / m)) hK
  calc ((1 : ℝ) / (m : ℝ)) * ∑ k ∈ F.image (fun n => n / m), (1 : ℝ) / (k : ℝ)
      ≤ ((1 : ℝ) / (m : ℝ)) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hle_prod (by positivity)
    _ = ((1 : ℝ) / (m : ℝ)) * ((m : ℝ) / (Nat.totient m : ℝ)) := by
        rw [nat_div_totient_eq_prod hm_pos]
    _ = (1 : ℝ) / (Nat.totient m : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
        field_simp

private lemma crt_modEq_and_dvd {q L : ℕ} (hcop : Nat.Coprime q L) (b₀ : ℤ) :
    ∃ a : ℤ, ∀ b : ℤ,
      (b ≡ b₀ [ZMOD (q : ℤ)] ∧ (L : ℤ) ∣ b) ↔ b ≡ a [ZMOD ((q * L : ℕ) : ℤ)] := by
  have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q L + (L : ℤ) * Nat.gcdB q L := by
    have h := Nat.gcd_eq_gcd_ab q L
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hiscop : IsCoprime (q : ℤ) (L : ℤ) :=
    ⟨Nat.gcdA q L, Nat.gcdB q L, by linarith⟩
  refine ⟨b₀ * (L : ℤ) * Nat.gcdB q L, fun b => ?_⟩
  set a : ℤ := b₀ * (L : ℤ) * Nat.gcdB q L
  have hLa : (L : ℤ) ∣ a := ⟨b₀ * Nat.gcdB q L, by dsimp [a]; ring⟩
  have hqa : a ≡ b₀ [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨b₀ * Nat.gcdA q L, ?_⟩
    dsimp [a]
    linear_combination b₀ * hbez
  constructor
  · rintro ⟨hbq, hLb⟩
    rw [Int.modEq_iff_dvd, Nat.cast_mul]
    have h1 : (q : ℤ) ∣ a - b := Int.modEq_iff_dvd.mp (hbq.trans hqa.symm)
    have h2 : (L : ℤ) ∣ a - b := dvd_sub hLa hLb
    exact hiscop.mul_dvd h1 h2
  · intro hM
    rw [Int.modEq_iff_dvd, Nat.cast_mul] at hM
    refine ⟨?_, ?_⟩
    · have h1 : (q : ℤ) ∣ a - b := dvd_trans (dvd_mul_right _ _) hM
      exact (Int.modEq_iff_dvd.mpr h1).trans hqa
    · have h2 : (L : ℤ) ∣ a - b := dvd_trans (dvd_mul_left _ _) hM
      have : b = a - (a - b) := by ring
      rw [this]
      exact dvd_sub hLa h2

private lemma card_Ioc_modEq_error (U V : ℝ) (hV : 0 ≤ V) {M : ℕ} (hM : 0 < M) (a : ℤ) :
    |(((Finset.Ioc (Int.floor U) (Int.floor (U + V))).filter
        (fun b : ℤ => b ≡ a [ZMOD (M : ℤ)])).card : ℝ) - V / (M : ℝ)| ≤ 1 := by
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set x : ℝ := (U - (a : ℝ)) / (M : ℝ)
  set y : ℝ := (U + V - (a : ℝ)) / (M : ℝ)
  set J : Finset ℤ := Finset.Ioc (Int.floor x) (Int.floor y)
  have himg : J.image (fun k : ℤ => a + k * (M : ℤ)) =
      (Finset.Ioc (Int.floor U) (Int.floor (U + V))).filter
        (fun b : ℤ => b ≡ a [ZMOD (M : ℤ)]) := by
    ext b
    simp only [J, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioc, Int.floor_lt, Int.le_floor,
      Int.modEq_iff_dvd]
    constructor
    · rintro ⟨k, ⟨hxk, hky⟩, rfl⟩
      have h1 : U < ((a + k * (M : ℤ) : ℤ) : ℝ) := by
        have hlt := (div_lt_iff₀ hM_real).mp hxk
        push_cast; linarith
      have h2 : ((a + k * (M : ℤ) : ℤ) : ℝ) ≤ U + V := by
        have hle := (le_div_iff₀ hM_real).mp hky
        push_cast; linarith
      exact ⟨⟨h1, h2⟩, ⟨-k, by ring⟩⟩
    · rintro ⟨⟨hUb, hbUV⟩, ⟨t, ht⟩⟩
      refine ⟨-t, ⟨?_, ?_⟩, by linarith⟩
      · rw [div_lt_iff₀ hM_real]
        have : (b : ℝ) = (a : ℝ) + ((-t : ℤ) : ℝ) * (M : ℝ) := by
          exact_mod_cast (show b = a + (-t) * (M : ℤ) by linarith)
        linarith
      · rw [le_div_iff₀ hM_real]
        have : (b : ℝ) = (a : ℝ) + ((-t : ℤ) : ℝ) * (M : ℝ) := by
          exact_mod_cast (show b = a + (-t) * (M : ℤ) by linarith)
        linarith
  have hinj : Function.Injective (fun k : ℤ => a + k * (M : ℤ)) := by
    intro k₁ k₂ h
    have hM_ne : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    have : k₁ * (M : ℤ) = k₂ * (M : ℤ) := add_left_cancel h
    exact mul_right_cancel₀ hM_ne this
  rw [← himg, Finset.card_image_of_injective _ hinj]
  have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hM_real.le
  have hfl : Int.floor x ≤ Int.floor y := Int.floor_mono hxy
  have hcard : (J.card : ℝ) = (Int.floor y : ℝ) - (Int.floor x : ℝ) := by
    have h1 : J.card = (Int.floor y - Int.floor x).toNat := by
      simp [J, Int.card_Ioc]
    rw [h1]
    have h2 : ((Int.floor y - Int.floor x).toNat : ℤ) = Int.floor y - Int.floor x :=
      Int.toNat_of_nonneg (sub_nonneg.mpr hfl)
    exact_mod_cast h2
  rw [hcard]
  have hsub : y - x = V / (M : ℝ) := by dsimp [x, y]; ring
  rw [← hsub]
  have hx1 := Int.floor_le x
  have hx2 := Int.sub_one_lt_floor x
  have hy1 := Int.floor_le y
  have hy2 := Int.sub_one_lt_floor y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem selberg_sieve_upper
    (U V : ℝ) (hV : 0 ≤ V) (q : ℕ) (hq : 1 ≤ q) (b₀ : ℤ) (w : ℝ) (hw : 2 ≤ w) :
    (((Finset.Ioc (Int.floor U) (Int.floor (U + V))).filter
      (fun b : ℤ =>
        b ≡ b₀ [ZMOD (q : ℤ)] ∧
        Nat.Coprime b.natAbs
          (∏ p ∈ (Finset.Iic (Nat.floor w)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q), p))).card :
      ℝ) ≤
      V / ((Nat.totient q : ℝ) * Real.log w) + w ^ 2 := by
  classical
  set W : ℕ := Nat.floor w
  set S_primes : Finset ℕ := (Finset.Iic W).filter (fun p => Nat.Prime p ∧ ¬ p ∣ q)
  set P : ℕ := ∏ p ∈ S_primes, p
  have hW_ge2 : 2 ≤ W := Nat.le_floor (by exact_mod_cast hw)
  have hW_ge1 : 1 ≤ W := by omega
  have hW_le : (W : ℝ) ≤ w := Nat.floor_le (by linarith)
  have hq_pos : 0 < q := by omega
  have hS_primes : ∀ p ∈ S_primes, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hP_pos : 0 < P := prod_primes_pos hS_primes
  have hP_sqf : Squarefree P := prod_primes_squarefree hS_primes
  have hP_cop : Nat.Coprime P q :=
    Nat.Coprime.prod_left fun p hp => by
      obtain ⟨_, hp_prime, hp_ndvd⟩ := Finset.mem_filter.mp hp
      exact hp_prime.coprime_iff_not_dvd.mpr hp_ndvd
  set D : Finset ℕ := (Finset.Icc 1 W).filter (fun d => d ∣ P)
  have h1D : 1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hW_ge1⟩, one_dvd P⟩
  have hD_pos : ∀ d ∈ D, 0 < d := fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hD_le : ∀ d ∈ D, d ≤ W := fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
  have hD_dvd : ∀ d ∈ D, d ∣ P := fun d hd => (Finset.mem_filter.mp hd).2
  have hD_sqf : ∀ d ∈ D, Squarefree d := fun d hd => hP_sqf.squarefree_of_dvd (hD_dvd d hd)
  have hD_cop : ∀ d ∈ D, Nat.Coprime d q := fun d hd => hP_cop.coprime_dvd_left (hD_dvd d hd)
  have hD_card : (D.card : ℝ) ≤ w := by
    have h1 : D.card ≤ (Finset.Icc 1 W).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Finset.Icc 1 W).card = W := by simp
    exact le_trans (by exact_mod_cast (h2 ▸ h1)) hW_le
  let μ : ℕ → ℝ := fun d => (-1 : ℝ) ^ d.primeFactors.card
  have hμ_one : μ 1 = 1 := by simp [μ]
  have hμ_abs : ∀ d, |μ d| = 1 := fun d => by simp [μ]
  have hμ_sq : ∀ d, (μ d) ^ 2 = 1 := fun d => by
    dsimp [μ]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hμ_mul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → μ (a * b) = μ a * μ b := by
    intro a b ha hb hcop
    dsimp [μ]
    rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint, pow_add]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hpd : p ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
    rw [hcop.gcd_eq_one] at hpd
    exact (Nat.prime_of_mem_primeFactors hpa).not_dvd_one hpd
  let G : ℝ := ∑ r ∈ D, (1 : ℝ) / (Nat.totient r : ℝ)
  have hG_ge1 : 1 ≤ G := by
    have hle := Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
      (fun r _ => by positivity) h1D
    simpa [G] using hle
  have hG_pos : 0 < G := by linarith
  let lam : ℕ → ℝ := fun d =>
    (μ d * (d : ℝ) / G) * ∑ r ∈ D.filter (fun r => d ∣ r), (1 : ℝ) / (Nat.totient r : ℝ)
  have hlam_one : lam 1 = 1 := by
    have hfilt : D.filter (fun r => 1 ∣ r) = D := by
      ext r; simp
    dsimp [lam]
    rw [hμ_one, Nat.cast_one, hfilt]
    change (1 * 1 / G) * G = 1
    field_simp [hG_pos.ne']
  -- Step 1: |lam d| ≤ 1 for all d ∈ D
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := by
    intro d hd
    have hd_pos : 0 < d := hD_pos d hd
    have hd_sqf : Squarefree d := hD_sqf d hd
    have hsum_nn : 0 ≤ ∑ r ∈ D.filter (fun r => d ∣ r), (1 : ℝ) / (Nat.totient r : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have habs_eq : |lam d| = ((d : ℝ) / G) *
        ∑ r ∈ D.filter (fun r => d ∣ r), (1 : ℝ) / (Nat.totient r : ℝ) := by
      dsimp [lam]
      rw [abs_mul, abs_div, abs_mul, hμ_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg d),
        abs_of_pos hG_pos, abs_of_nonneg hsum_nn]
    rw [habs_eq, div_mul_eq_mul_div, div_le_one hG_pos]
    set Sd : Finset ℕ := (Finset.Icc 1 (W / d)).filter (fun s => s ∣ P ∧ Nat.Coprime s d)
    have himg_r : Sd.image (fun s => d * s) = D.filter (fun r => d ∣ r) := by
      ext r
      simp only [Sd, D, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨s, ⟨⟨hs1, hsW⟩, hsP, hsc⟩, rfl⟩
        refine ⟨⟨⟨by nlinarith, ?_⟩, ?_⟩, dvd_mul_right d s⟩
        · exact (Nat.mul_le_mul_left d hsW).trans (Nat.mul_div_le W d)
        · exact hsc.symm.mul_dvd_of_dvd_of_dvd (hD_dvd d hd) hsP
      · rintro ⟨⟨⟨hr1, hrW⟩, hrP⟩, hdr⟩
        refine ⟨r / d, ⟨⟨?_, Nat.div_le_div_right hrW⟩, ?_, ?_⟩, Nat.mul_div_cancel' hdr⟩
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdr) hd_pos
        · exact dvd_trans (Nat.div_dvd_of_dvd hdr) hrP
        · have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
          exact (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hP_sqf.squarefree_of_dvd hrP)).1.symm
    have hinj_r : Function.Injective (fun s => d * s) := fun s₁ s₂ h =>
      mul_left_cancel₀ hd_pos.ne' h
    have hrew_r : (d : ℝ) * ∑ r ∈ D.filter (fun r => d ∣ r), (1 : ℝ) / (Nat.totient r : ℝ) =
        ((d : ℝ) / (Nat.totient d : ℝ)) * ∑ s ∈ Sd, (1 : ℝ) / (Nat.totient s : ℝ) := by
      rw [← himg_r, Finset.sum_image (hinj_r.injOn), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hcop : Nat.Coprime d s := (Finset.mem_filter.mp hs).2.2.symm
      rw [Nat.totient_mul hcop, Nat.cast_mul]
      ring
    rw [hrew_r, nat_div_totient_eq_sum_powerset hd_pos, Finset.sum_mul_sum, ← Finset.sum_product']
    set f : Finset ℕ × ℕ → ℕ := fun x => (∏ p ∈ x.1, p) * x.2
    have hA_dvd : ∀ A ∈ d.primeFactors.powerset, (∏ p ∈ A, p) ∣ d := fun A hA => by
      calc ∏ p ∈ A, p ∣ ∏ p ∈ d.primeFactors, p :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hA)
        _ = d := prod_primeFactors_eq_of_squarefree hd_sqf
    have hA_primes : ∀ A ∈ d.primeFactors.powerset, ∀ p ∈ A, Nat.Prime p := fun A hA p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
    have hf_sub : (d.primeFactors.powerset ×ˢ Sd).image f ⊆ D := by
      intro x hx
      obtain ⟨⟨A, s⟩, hAs, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hA, hs⟩ := Finset.mem_product.mp hAs
      obtain ⟨hs_icc, hsP, hsc⟩ := Finset.mem_filter.mp hs
      obtain ⟨hs1, hsW⟩ := Finset.mem_Icc.mp hs_icc
      dsimp only at hA hs1 hsW hsP hsc
      set t := ∏ p ∈ A, p
      have ht_pos : 0 < t := prod_primes_pos (hA_primes A hA)
      have ht_dvd : t ∣ d := hA_dvd A hA
      have ht_le : t ≤ d := Nat.le_of_dvd hd_pos ht_dvd
      have hts_cop : Nat.Coprime t s := hsc.symm.coprime_dvd_left ht_dvd
      change t * s ∈ D
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, ?_⟩
      · calc t * s ≤ d * s := Nat.mul_le_mul_right s ht_le
          _ ≤ d * (W / d) := Nat.mul_le_mul_left d hsW
          _ ≤ W := Nat.mul_div_le W d
      · exact hts_cop.mul_dvd_of_dvd_of_dvd (dvd_trans ht_dvd (hD_dvd d hd)) hsP
    have hf_inj : Set.InjOn f ↑(d.primeFactors.powerset ×ˢ Sd) := by
      rintro ⟨A₁, s₁⟩ h₁ ⟨A₂, s₂⟩ h₂ heq
      obtain ⟨hA₁, hs₁⟩ := Finset.mem_product.mp h₁
      obtain ⟨hA₂, hs₂⟩ := Finset.mem_product.mp h₂
      have hsc₁ : Nat.Coprime s₁ d := (Finset.mem_filter.mp hs₁).2.2
      have hsc₂ : Nat.Coprime s₂ d := (Finset.mem_filter.mp hs₂).2.2
      set t₁ := ∏ p ∈ A₁, p
      set t₂ := ∏ p ∈ A₂, p
      have hgcd₁ : Nat.gcd (t₁ * s₁) d = t₁ := by
        rw [hsc₁.gcd_mul_right_cancel t₁, Nat.gcd_eq_left (hA_dvd A₁ hA₁)]
      have hgcd₂ : Nat.gcd (t₂ * s₂) d = t₂ := by
        rw [hsc₂.gcd_mul_right_cancel t₂, Nat.gcd_eq_left (hA_dvd A₂ hA₂)]
      have ht_eq : t₁ = t₂ := by
        have := congr_arg (fun z => Nat.gcd z d) heq
        dsimp [f] at this
        rwa [hgcd₁, hgcd₂] at this
      have hs_eq : s₁ = s₂ := by
        have ht1_pos : 0 < t₁ := prod_primes_pos (hA_primes A₁ hA₁)
        change t₁ * s₁ = t₂ * s₂ at heq
        rw [ht_eq] at heq
        exact mul_left_cancel₀ (ht_eq ▸ ht1_pos.ne') heq
      have hA_eq : A₁ = A₂ := by
        have := congr_arg Nat.primeFactors ht_eq
        rwa [primeFactors_prod_primes (hA_primes A₁ hA₁),
          primeFactors_prod_primes (hA_primes A₂ hA₂)] at this
      exact Prod.ext hA_eq hs_eq
    calc ∑ x ∈ d.primeFactors.powerset ×ˢ Sd,
            ((1 : ℝ) / (Nat.totient (∏ p ∈ x.1, p) : ℝ)) * ((1 : ℝ) / (Nat.totient x.2 : ℝ))
        = ∑ r ∈ (d.primeFactors.powerset ×ˢ Sd).image f, (1 : ℝ) / (Nat.totient r : ℝ) := by
          rw [Finset.sum_image hf_inj]
          refine Finset.sum_congr rfl fun ⟨A, s⟩ hAs => ?_
          obtain ⟨hA, hs⟩ := Finset.mem_product.mp hAs
          have hsc : Nat.Coprime s d := (Finset.mem_filter.mp hs).2.2
          have hts_cop : Nat.Coprime (∏ p ∈ A, p) s := hsc.symm.coprime_dvd_left (hA_dvd A hA)
          dsimp [f]
          rw [Nat.totient_mul hts_cop, Nat.cast_mul, div_mul_div_comm, mul_one]
      _ ≤ G := Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun _ _ _ => by positivity
  -- Step 2: Lower bound Real.log w < (q / φ(q)) * G
  have hlog_lt_qG : Real.log w < ((q : ℝ) / (Nat.totient q : ℝ)) * G := by
    have hharm : Real.log w < ∑ n ∈ Finset.Icc 1 W, (1 : ℝ) / (n : ℝ) :=
      (harmonic_and_power_sum_bounds.1 w (by linarith)).1
    have hsqf_le_qG : ∑ m ∈ (Finset.Icc 1 W).filter Squarefree, (1 : ℝ) / (Nat.totient m : ℝ) ≤
        ((q : ℝ) / (Nat.totient q : ℝ)) * G := by
      rw [nat_div_totient_eq_sum_powerset hq_pos]
      change _ ≤ (∑ A ∈ q.primeFactors.powerset, (1 : ℝ) / (Nat.totient (∏ p ∈ A, p) : ℝ)) *
        (∑ r ∈ D, (1 : ℝ) / (Nat.totient r : ℝ))
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      set g : Finset ℕ × ℕ → ℕ := fun x => (∏ p ∈ x.1, p) * x.2
      have hA_primes : ∀ A ∈ q.primeFactors.powerset, ∀ p ∈ A, Nat.Prime p := fun A hA p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
      have hA_dvd : ∀ A ∈ q.primeFactors.powerset, (∏ p ∈ A, p) ∣ q := fun A hA =>
        prod_primes_dvd (hA_primes A hA) fun p hp =>
          Nat.dvd_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
      have hg_inj : Set.InjOn g ↑(q.primeFactors.powerset ×ˢ D) := by
        rintro ⟨A₁, r₁⟩ h₁ ⟨A₂, r₂⟩ h₂ heq
        obtain ⟨hA₁, hr₁⟩ := Finset.mem_product.mp h₁
        obtain ⟨hA₂, hr₂⟩ := Finset.mem_product.mp h₂
        set t₁ := ∏ p ∈ A₁, p
        set t₂ := ∏ p ∈ A₂, p
        have ht₁_pos : 0 < t₁ := prod_primes_pos (hA_primes A₁ hA₁)
        have hfilt : ∀ (A : Finset ℕ) (r : ℕ), A ∈ q.primeFactors.powerset → r ∈ D →
            ((∏ p ∈ A, p) * r).primeFactors.filter (fun p => p ∣ q) = A := by
          intro A r hA hr
          have ht_pos : 0 < ∏ p ∈ A, p := prod_primes_pos (hA_primes A hA)
          rw [Nat.primeFactors_mul ht_pos.ne' (hD_pos r hr).ne',
            primeFactors_prod_primes (hA_primes A hA)]
          ext p
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hpA | hpr, hpq⟩
            · exact hpA
            · exfalso
              have hpd : p ∣ Nat.gcd r q :=
                Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpr) hpq
              rw [(hD_cop r hr).gcd_eq_one] at hpd
              exact (Nat.prime_of_mem_primeFactors hpr).not_dvd_one hpd
          · intro hpA
            exact ⟨Or.inl hpA, Nat.dvd_of_mem_primeFactors (Finset.mem_powerset.mp hA hpA)⟩
        have hA_eq : A₁ = A₂ := by
          have := congr_arg (fun z => z.primeFactors.filter (fun p => p ∣ q)) heq
          dsimp [g] at this
          rwa [hfilt A₁ r₁ hA₁ hr₁, hfilt A₂ r₂ hA₂ hr₂] at this
        have ht_eq : t₁ = t₂ := by dsimp [t₁, t₂]; rw [hA_eq]
        have hr_eq : r₁ = r₂ := by
          change t₁ * r₁ = t₂ * r₂ at heq
          rw [← ht_eq] at heq
          exact mul_left_cancel₀ ht₁_pos.ne' heq
        exact Prod.ext hA_eq hr_eq
      have hsub : (Finset.Icc 1 W).filter Squarefree ⊆ (q.primeFactors.powerset ×ˢ D).image g := by
        intro m hm
        obtain ⟨hm_icc, hm_sqf⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm1, hmW⟩ := Finset.mem_Icc.mp hm_icc
        set A := m.primeFactors.filter (fun p => p ∣ q)
        set B := m.primeFactors.filter (fun p => ¬ p ∣ q)
        have hA_mem : A ∈ q.primeFactors.powerset := by
          rw [Finset.mem_powerset]
          intro p hp
          obtain ⟨hpm, hpq⟩ := Finset.mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpm, hpq, hq_pos.ne'⟩
        have hB_primes : ∀ p ∈ B, Nat.Prime p := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hA_primes' : ∀ p ∈ A, Nat.Prime p := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hmul : (∏ p ∈ A, p) * (∏ p ∈ B, p) = m := by
          rw [Finset.prod_filter_mul_prod_filter_not, prod_primeFactors_eq_of_squarefree hm_sqf]
        have hr_mem : (∏ p ∈ B, p) ∈ D := by
          have hr_pos : 0 < ∏ p ∈ B, p := prod_primes_pos hB_primes
          have ht_pos : 0 < ∏ p ∈ A, p := prod_primes_pos hA_primes'
          have hr_le : ∏ p ∈ B, p ≤ W := by nlinarith
          have hB_sub : B ⊆ S_primes := by
            intro p hp
            obtain ⟨hpm, hpq⟩ := Finset.mem_filter.mp hp
            have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpm
            have hple : p ≤ W :=
              (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpm)).trans hmW
            exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hple, hpp, hpq⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩,
            Finset.prod_dvd_prod_of_subset _ _ _ hB_sub⟩
        exact Finset.mem_image.mpr ⟨(A, ∏ p ∈ B, p), Finset.mem_product.mpr ⟨hA_mem, hr_mem⟩, hmul⟩
      calc ∑ m ∈ (Finset.Icc 1 W).filter Squarefree, (1 : ℝ) / (Nat.totient m : ℝ)
          ≤ ∑ m ∈ (q.primeFactors.powerset ×ˢ D).image g, (1 : ℝ) / (Nat.totient m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ x ∈ q.primeFactors.powerset ×ˢ D,
              ((1 : ℝ) / (Nat.totient (∏ p ∈ x.1, p) : ℝ)) * ((1 : ℝ) / (Nat.totient x.2 : ℝ)) := by
            rw [Finset.sum_image hg_inj]
            refine Finset.sum_congr rfl fun ⟨A, r⟩ hAr => ?_
            obtain ⟨hA, hr⟩ := Finset.mem_product.mp hAr
            have hcop : Nat.Coprime (∏ p ∈ A, p) r :=
              (hD_cop r hr).symm.coprime_dvd_left (hA_dvd A hA)
            dsimp [g]
            rw [Nat.totient_mul hcop, Nat.cast_mul, div_mul_div_comm, mul_one]
    exact lt_of_lt_of_le hharm ((sum_inv_le_sum_inv_totient_squarefree W).trans hsqf_le_qG)
  -- Step 3: Evaluate y_r and the quadratic form ∑_{d1, d2 ∈ D} lam d1 * lam d2 / lcm(d1, d2) = 1 / G
  let y : ℕ → ℝ := fun r => ∑ d ∈ D.filter (fun d => r ∣ d), lam d / (d : ℝ)
  have hy_eq : ∀ r ∈ D, y r = μ r / (G * (Nat.totient r : ℝ)) := by
    intro r hr
    have hr_pos : 0 < r := hD_pos r hr
    have hstep1 : y r = (1 / G) * ∑ d ∈ D, ∑ m ∈ D,
        if r ∣ d ∧ d ∣ m then μ d * ((1 : ℝ) / (Nat.totient m : ℝ)) else 0 := by
      dsimp [y]
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      by_cases hrd : r ∣ d
      · rw [if_pos hrd]
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (hD_pos d hd).ne'
        dsimp [lam]
        have hcancel : μ d * (d : ℝ) / G *
            (∑ m ∈ D.filter (fun m => d ∣ m), (1 : ℝ) / (Nat.totient m : ℝ)) / (d : ℝ) =
            (1 / G) * ∑ m ∈ D.filter (fun m => d ∣ m), μ d * ((1 : ℝ) / (Nat.totient m : ℝ)) := by
          rw [← Finset.mul_sum]
          field_simp [hd_ne, hG_pos.ne']
        rw [hcancel, Finset.sum_filter]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [hrd]
      · simp [hrd]
    rw [hstep1, Finset.sum_comm]
    have hinner : ∀ m ∈ D,
        (∑ d ∈ D, if r ∣ d ∧ d ∣ m then μ d * ((1 : ℝ) / (Nat.totient m : ℝ)) else 0) =
          if m = r then μ r * ((1 : ℝ) / (Nat.totient r : ℝ)) else 0 := by
      intro m hm
      by_cases hrm : r ∣ m
      · rw [← Finset.sum_filter, ← Finset.sum_mul]
        have hbij : (m / r).divisors.image (fun k => r * k) =
            D.filter (fun d => r ∣ d ∧ d ∣ m) := by
          ext d
          simp only [Finset.mem_image, Nat.mem_divisors, Finset.mem_filter]
          constructor
          · rintro ⟨k, ⟨hk, hmr0⟩, rfl⟩
            have hdm : r * k ∣ m := by
              rw [← Nat.mul_div_cancel' hrm]
              exact Nat.mul_dvd_mul_left r hk
            have hm_pos : 0 < m := hD_pos m hm
            have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h => hmr0 (zero_dvd_iff.mp (h ▸ hk))
            have hd_in : r * k ∈ D := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.le_of_dvd hm_pos hdm).trans (hD_le m hm)⟩,
                dvd_trans hdm (hD_dvd m hm)⟩
            exact ⟨hd_in, dvd_mul_right r k, hdm⟩
          · rintro ⟨_, ⟨hrd, hdm⟩⟩
            have hmr_pos : 0 < m / r :=
              Nat.div_pos (Nat.le_of_dvd (hD_pos m hm) hrm) hr_pos
            refine ⟨d / r, ⟨?_, hmr_pos.ne'⟩, Nat.mul_div_cancel' hrd⟩
            exact (Nat.mul_dvd_mul_iff_left hr_pos).mp
              (by rwa [Nat.mul_div_cancel' hrd, Nat.mul_div_cancel' hrm])
        have hinj : Function.Injective (fun k => r * k) := fun k₁ k₂ h =>
          mul_left_cancel₀ hr_pos.ne' h
        have hmr_sqf_cop : r.Coprime (m / r) ∧ Squarefree r ∧ Squarefree (m / r) :=
          Nat.squarefree_mul_iff.mp (by rw [Nat.mul_div_cancel' hrm]; exact hD_sqf m hm)
        have hmu_sum : ∑ d ∈ D.filter (fun d => r ∣ d ∧ d ∣ m), μ d =
            if m = r then μ r else 0 := by
          rw [← hbij, Finset.sum_image hinj.injOn]
          have hfac : ∑ k ∈ (m / r).divisors, μ (r * k) =
              μ r * ∑ k ∈ (m / r).divisors, μ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            obtain ⟨hkd, hmr0⟩ := Nat.mem_divisors.mp hk
            have hk0 : k ≠ 0 := fun h => hmr0 (zero_dvd_iff.mp (h ▸ hkd))
            exact hμ_mul r k hr_pos.ne' hk0 (hmr_sqf_cop.1.coprime_dvd_right hkd)
          rw [hfac, sum_neg_one_pow_primeFactors_divisors hmr_sqf_cop.2.2]
          have hiff : m / r = 1 ↔ m = r := by
            constructor
            · intro h; rw [← Nat.mul_div_cancel' hrm, h, mul_one]
            · rintro rfl; exact Nat.div_self hr_pos
          split_ifs with h1 h2 h2
          · ring
          · exact False.elim (h2 (hiff.mp h1))
          · exact False.elim (h1 (hiff.mpr h2))
          · ring
        rw [hmu_sum]
        split_ifs with hmr_eq
        · subst hmr_eq; rfl
        · ring
      · have hne : m ≠ r := fun h => hrm (h ▸ dvd_rfl)
        rw [if_neg hne]
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [if_neg fun ⟨h1, h2⟩ => hrm (dvd_trans h1 h2)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' D r, if_pos hr]
    ring
  have hquad : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / G := by
    have hterm : ∀ d₁ ∈ D, ∀ d₂ ∈ D, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ r ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then
          (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))
        else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁_pos : 0 < d₁ := hD_pos d₁ hd₁
      have hd₂_pos : 0 < d₂ := hD_pos d₂ hd₂
      have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁_pos hd₂_pos
      have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
      have hdiv_eq : D.filter (fun r => r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨Nat.dvd_gcd h1 h2, hgcd_pos.ne'⟩
        · rintro ⟨hrg, _⟩
          have h1 : r ∣ d₁ := dvd_trans hrg (Nat.gcd_dvd_left d₁ d₂)
          have h2 : r ∣ d₂ := dvd_trans hrg (Nat.gcd_dvd_right d₁ d₂)
          have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h => hgcd_pos.ne' (zero_dvd_iff.mp (h ▸ hrg))
          have hrD : r ∈ D := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hr_pos, (Nat.le_of_dvd hd₁_pos h1).trans (hD_le d₁ hd₁)⟩,
              dvd_trans h1 (hD_dvd d₁ hd₁)⟩
          exact ⟨hrD, h1, h2⟩
      rw [← Finset.sum_filter, hdiv_eq]
      have hpull : ∑ r ∈ (Nat.gcd d₁ d₂).divisors,
            (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) =
          (∑ r ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient r : ℝ)) *
            ((lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hpull]
      have hsum_tot : ∑ r ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient r : ℝ) =
          (Nat.gcd d₁ d₂ : ℝ) := by
        exact_mod_cast Nat.sum_totient (Nat.gcd d₁ d₂)
      rw [hsum_tot]
      have hgl : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have hd₁_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd₁_pos.ne'
      have hd₂_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd₂_pos.ne'
      have hlcm_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast hlcm_pos.ne'
      field_simp [hd₁_ne, hd₂_ne, hlcm_ne]
      linear_combination lam d₁ * lam d₂ * hgl.symm
    have hstep1 : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ d₁ ∈ D, ∑ r ∈ D, ∑ d₂ ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then
          (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))
        else 0 := by
      refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
      rw [Finset.sum_congr rfl fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂, Finset.sum_comm]
    rw [hstep1, Finset.sum_comm]
    have hstep2 : ∑ r ∈ D, ∑ d₁ ∈ D, ∑ d₂ ∈ D, (if r ∣ d₁ ∧ r ∣ d₂ then
          (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))
        else 0) = ∑ r ∈ D, (Nat.totient r : ℝ) * (y r) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      symm
      dsimp [y]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : r ∣ d₁
      · rw [if_pos h1, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : r ∣ d₂
        · rw [if_pos h2, if_pos ⟨h1, h2⟩]
          ring
        · rw [if_neg h2, if_neg (fun h => h2 h.2)]
      · rw [if_neg h1]
        symm
        exact Finset.sum_eq_zero fun d₂ _ => if_neg (fun h => h1 h.1)
    rw [hstep2]
    have hstep3 : ∑ r ∈ D, (Nat.totient r : ℝ) * (y r) ^ 2 =
        (1 / G ^ 2) * G := by
      change _ = (1 / G ^ 2) * ∑ r ∈ D, (1 : ℝ) / (Nat.totient r : ℝ)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hy_eq r hr]
      have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (hD_pos r hr)).ne'
      have hsq : (μ r) ^ 2 = 1 := hμ_sq r
      field_simp [htot_ne, hG_pos.ne']
      rw [hsq]
    rw [hstep3]
    field_simp [hG_pos.ne']
  -- Step 4: Sieve upper bound and CRT counting
  set I : Finset ℤ := Finset.Ioc (Int.floor U) (Int.floor (U + V))
  set Iq : Finset ℤ := I.filter (fun b : ℤ => b ≡ b₀ [ZMOD (q : ℤ)])
  have hlhs_eq : ((I.filter (fun b : ℤ => b ≡ b₀ [ZMOD (q : ℤ)] ∧ Nat.Coprime b.natAbs P)).card : ℝ) =
      ∑ b ∈ Iq, if Nat.Coprime b.natAbs P then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext b
    simp [Iq, Finset.mem_filter, and_assoc]
  have hpoint : ∀ b : ℤ, (if Nat.Coprime b.natAbs P then (1 : ℝ) else 0) ≤
      (∑ d ∈ D.filter (fun d => d ∣ b.natAbs), lam d) ^ 2 := by
    intro b
    split_ifs with hcop
    · have hfilt : D.filter (fun d => d ∣ b.natAbs) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hdb⟩
          have hd1 : d ∣ Nat.gcd b.natAbs P := Nat.dvd_gcd hdb (hD_dvd d hd)
          rw [hcop.gcd_eq_one] at hd1
          exact Nat.dvd_one.mp hd1
        · rintro rfl
          exact ⟨h1D, one_dvd _⟩
      rw [hfilt, Finset.sum_singleton, hlam_one]
      norm_num
    · exact sq_nonneg _
  have hsieve : ((I.filter (fun b : ℤ => b ≡ b₀ [ZMOD (q : ℤ)] ∧ Nat.Coprime b.natAbs P)).card : ℝ) ≤
      ∑ d₁ ∈ D, ∑ d₂ ∈ D,
        ((Iq.filter (fun b : ℤ => d₁ ∣ b.natAbs ∧ d₂ ∣ b.natAbs)).card : ℝ) *
          (lam d₁ * lam d₂) := by
    rw [hlhs_eq]
    refine (Finset.sum_le_sum fun b _ => hpoint b).trans_eq ?_
    have hexp : ∀ b : ℤ, (∑ d ∈ D.filter (fun d => d ∣ b.natAbs), lam d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D,
          if d₁ ∣ b.natAbs ∧ d₂ ∣ b.natAbs then lam d₁ * lam d₂ else 0 := by
      intro b
      rw [sq, Finset.sum_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun b _ => hexp b, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let c : ℕ → ℕ → ℝ := fun d₁ d₂ =>
    ((Iq.filter (fun b : ℤ => d₁ ∣ b.natAbs ∧ d₂ ∣ b.natAbs)).card : ℝ)
  let θ : ℕ → ℕ → ℝ := fun d₁ d₂ => c d₁ d₂ - V / ((q : ℝ) * (Nat.lcm d₁ d₂ : ℝ))
  have hθ_bound : ∀ d₁ ∈ D, ∀ d₂ ∈ D, |θ d₁ d₂| ≤ 1 := by
    intro d₁ hd₁ d₂ hd₂
    set L := Nat.lcm d₁ d₂
    have hL_pos : 0 < L := Nat.lcm_pos (hD_pos d₁ hd₁) (hD_pos d₂ hd₂)
    have hL_cop : Nat.Coprime q L := by
      have hmul_cop : Nat.Coprime (d₁ * d₂) q := (hD_cop d₁ hd₁).mul_left (hD_cop d₂ hd₂)
      exact (hmul_cop.coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)).symm
    obtain ⟨a, ha⟩ := crt_modEq_and_dvd hL_cop b₀
    have hfilt_eq : Iq.filter (fun b : ℤ => d₁ ∣ b.natAbs ∧ d₂ ∣ b.natAbs) =
        I.filter (fun b : ℤ => b ≡ a [ZMOD ((q * L : ℕ) : ℤ)]) := by
      ext b
      simp only [Iq, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hbI, hbq⟩, h1, h2⟩
        refine ⟨hbI, (ha b).mp ⟨hbq, ?_⟩⟩
        exact Int.natCast_dvd.mpr (Nat.lcm_dvd h1 h2)
      · rintro ⟨hbI, hba⟩
        obtain ⟨hbq, hLb⟩ := (ha b).mpr hba
        have hLb' : L ∣ b.natAbs := Int.natCast_dvd.mp hLb
        exact ⟨⟨hbI, hbq⟩, dvd_trans (Nat.dvd_lcm_left d₁ d₂) hLb',
          dvd_trans (Nat.dvd_lcm_right d₁ d₂) hLb'⟩
    dsimp [θ, c]
    rw [hfilt_eq]
    have hM_pos : 0 < q * L := Nat.mul_pos hq_pos hL_pos
    simpa [Nat.cast_mul] using card_Ioc_modEq_error U V hV hM_pos a
  have hsplit : ∑ d₁ ∈ D, ∑ d₂ ∈ D, c d₁ d₂ * (lam d₁ * lam d₂) =
      (V / (q : ℝ)) * (∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, θ d₁ d₂ * (lam d₁ * lam d₂) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    dsimp [θ]
    ring
  have herr : ∑ d₁ ∈ D, ∑ d₂ ∈ D, θ d₁ d₂ * (lam d₁ * lam d₂) ≤ w ^ 2 := by
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, θ d₁ d₂ * (lam d₁ * lam d₂)
        ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          calc θ d₁ d₂ * (lam d₁ * lam d₂)
              ≤ |θ d₁ d₂ * (lam d₁ * lam d₂)| := le_abs_self _
            _ = |θ d₁ d₂| * (|lam d₁| * |lam d₂|) := by rw [abs_mul, abs_mul]
            _ ≤ 1 * (1 * 1) := by
                refine mul_le_mul (hθ_bound d₁ hd₁ d₂ hd₂) ?_ (by positivity) zero_le_one
                exact mul_le_mul (hlam_abs d₁ hd₁) (hlam_abs d₂ hd₂) (abs_nonneg _) zero_le_one
            _ = 1 := by ring
      _ = (D.card : ℝ) * (D.card : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ w * w := mul_le_mul hD_card hD_card (Nat.cast_nonneg _) (by linarith)
      _ = w ^ 2 := (sq w).symm
  have hmain : (V / (q : ℝ)) * (1 / G) ≤ V / ((Nat.totient q : ℝ) * Real.log w) := by
    rw [div_mul_div_comm, mul_one]
    have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq_pos
    have hlog_pos : 0 < Real.log w := Real.log_pos (by linarith)
    have hden_le : (Nat.totient q : ℝ) * Real.log w ≤ (q : ℝ) * G := by
      have := mul_lt_mul_of_pos_left hlog_lt_qG htot_pos
      have hsimp : (Nat.totient q : ℝ) * ((q : ℝ) / (Nat.totient q : ℝ) * G) = (q : ℝ) * G := by
        field_simp [htot_pos.ne']
      linarith
    exact div_le_div_of_nonneg_left hV (mul_pos htot_pos hlog_pos) hden_le
  calc ((I.filter (fun b : ℤ => b ≡ b₀ [ZMOD (q : ℤ)] ∧ Nat.Coprime b.natAbs P)).card : ℝ)
      ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, c d₁ d₂ * (lam d₁ * lam d₂) := hsieve
    _ = (V / (q : ℝ)) * (1 / G) + ∑ d₁ ∈ D, ∑ d₂ ∈ D, θ d₁ d₂ * (lam d₁ * lam d₂) := by
        rw [hsplit, hquad]
    _ ≤ V / ((Nat.totient q : ℝ) * Real.log w) + w ^ 2 := add_le_add hmain herr

end Cl3SecondMoment
end
