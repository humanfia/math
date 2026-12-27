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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma tau_one : tau 1 = 1 := by
  simp [tau]

private lemma tau_prime {p : ℕ} (hp : p.Prime) : tau p = 2 := by
  simp [tau, hp.divisors, Finset.card_pair hp.ne_one.symm]

private lemma tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2) := by
    intro d hd
    have ⟨hd_dvd, hab0⟩ := Nat.mem_divisors.mp hd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hab0 hd_dvd
    let d₁ := Nat.gcd d a
    let d₂ := d / d₁
    have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hd0)
    have hd₁_dvd_d : d₁ ∣ d := Nat.gcd_dvd_left d a
    have hd₁_dvd_a : d₁ ∣ a := Nat.gcd_dvd_right d a
    have hmul : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_dvd_d
    have ha_eq : d₁ * (a / d₁) = a := Nat.mul_div_cancel' hd₁_dvd_a
    have hd₂_dvd_mul : d₂ ∣ (a / d₁) * b := by
      rw [← hmul, ← ha_eq, mul_assoc] at hd_dvd
      exact (Nat.mul_dvd_mul_iff_left hd₁_pos).mp hd_dvd
    have hcop : Nat.Coprime d₂ (a / d₁) := Nat.coprime_div_gcd_div_gcd hd₁_pos
    have hd₂_dvd_b : d₂ ∣ b := hcop.dvd_of_dvd_mul_left hd₂_dvd_mul
    exact Finset.mem_image.mpr
      ⟨(d₁, d₂),
       Finset.mem_product.mpr
         ⟨Nat.mem_divisors.mpr ⟨hd₁_dvd_a, ha0⟩, Nat.mem_divisors.mpr ⟨hd₂_dvd_b, hb0⟩⟩,
       hmul⟩
  calc tau (a * b)
      = (a * b).divisors.card := rfl
    _ ≤ ((a.divisors ×ˢ b.divisors).image (fun x => x.1 * x.2)).card := Finset.card_le_card hsub
    _ ≤ (a.divisors ×ˢ b.divisors).card := Finset.card_image_le
    _ = tau a * tau b := Finset.card_product _ _

private lemma tau_list_prod_le_pow (L : List ℕ) (M : ℕ) (hL : ∀ d ∈ L, tau d ≤ M) :
    tau L.prod ≤ M ^ L.length := by
  induction L with
  | nil => simp [tau_one]
  | cons d ds ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    calc tau (d * ds.prod)
        ≤ tau d * tau ds.prod := tau_mul_le d ds.prod
      _ ≤ M * M ^ ds.length :=
          Nat.mul_le_mul (hL d (by simp)) (ih (fun x hx => hL x (by simp [hx])))

private lemma prod_filter_mul_prod_filter_not (L : List ℕ) (P : ℕ → Bool) :
    (L.filter P).prod * (L.filter (fun x => !P x)).prod = L.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hP : P a
    · simp [hP, mul_left_comm, ih]
    · simp [hP, mul_assoc, ih]

private lemma pow_length_lt_prod_pow {r m : ℕ} :
    ∀ (L : List ℕ), L ≠ [] → (∀ p ∈ L, m < p ^ r) → m ^ L.length < L.prod ^ r
  | [], hne, _ => absurd rfl hne
  | [p], _, hL => by
      simpa using hL p (by simp)
  | p :: q :: qs, _, hL => by
      have h1 : m < p ^ r := hL p (by simp)
      have h2 : m ^ (q :: qs).length < (q :: qs).prod ^ r :=
        pow_length_lt_prod_pow (q :: qs) (by simp) (fun x hx => hL x (by simp [hx]))
      rw [List.length_cons, pow_succ', List.prod_cons, mul_pow]
      calc m * m ^ (q :: qs).length
          ≤ m * (q :: qs).prod ^ r := Nat.mul_le_mul_left m h2.le
        _ < p ^ r * (q :: qs).prod ^ r := Nat.mul_lt_mul_of_pos_right h1 (Nat.zero_lt_of_lt h2)

private def packAux (r m : ℕ) : ℕ → List ℕ → List ℕ
  | cur, [] => [cur]
  | cur, p :: ps =>
    if (cur * p) ^ r ≤ m then
      packAux r m (cur * p) ps
    else
      cur :: packAux r m p ps

private def pack (r m : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => packAux r m p ps

private def ConsecGt (r m : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => m < (a * b) ^ r ∧ ConsecGt r m (b :: rest)

private lemma packAux_prod (r m : ℕ) :
    ∀ (ps : List ℕ) (cur : ℕ), (packAux r m cur ps).prod = cur * ps.prod
  | [], cur => by simp [packAux]
  | p :: ps, cur => by
      simp only [packAux]
      split_ifs
      · rw [packAux_prod r m ps (cur * p), List.prod_cons, mul_assoc]
      · rw [List.prod_cons, packAux_prod r m ps p, List.prod_cons]

private lemma packAux_head (r m : ℕ) :
    ∀ (ps : List ℕ) (cur : ℕ), (∀ p ∈ ps, 1 ≤ p) →
      ∃ b bs, packAux r m cur ps = b :: bs ∧ cur ≤ b
  | [], cur, _ => ⟨cur, [], rfl, le_rfl⟩
  | p :: ps, cur, hps => by
      simp only [packAux]
      split_ifs
      · obtain ⟨b, bs, hEq, hle⟩ :=
          packAux_head r m ps (cur * p) (fun q hq => hps q (by simp [hq]))
        exact ⟨b, bs, hEq, le_trans (Nat.le_mul_of_pos_right cur (hps p (by simp))) hle⟩
      · exact ⟨cur, packAux r m p ps, rfl, le_rfl⟩

private lemma packAux_mem (r m : ℕ) :
    ∀ (ps : List ℕ) (cur : ℕ), 1 ≤ cur → cur ^ r ≤ m → (∀ p ∈ ps, 1 ≤ p ∧ p ^ r ≤ m) →
      ∀ d ∈ packAux r m cur ps, 1 ≤ d ∧ d ^ r ≤ m
  | [], cur, hcur1, hcur, _, d, hd => by
      simp only [packAux, List.mem_singleton] at hd
      subst hd
      exact ⟨hcur1, hcur⟩
  | p :: ps, cur, hcur1, hcur, hps, d, hd => by
      have ⟨hp1, hp⟩ := hps p (by simp)
      have hps' : ∀ q ∈ ps, 1 ≤ q ∧ q ^ r ≤ m := fun q hq => hps q (by simp [hq])
      simp only [packAux] at hd
      split_ifs at hd with h
      · exact packAux_mem r m ps (cur * p) (Nat.mul_pos hcur1 hp1) h hps' d hd
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨hcur1, hcur⟩
        · exact packAux_mem r m ps p hp1 hp hps' d hd'

private lemma packAux_consecGt (r m : ℕ) :
    ∀ (ps : List ℕ) (cur : ℕ), (∀ p ∈ ps, 1 ≤ p) → ConsecGt r m (packAux r m cur ps)
  | [], cur, _ => trivial
  | p :: ps, cur, hps => by
      have hps' : ∀ q ∈ ps, 1 ≤ q := fun q hq => hps q (by simp [hq])
      simp only [packAux]
      split_ifs with h
      · exact packAux_consecGt r m ps (cur * p) hps'
      · obtain ⟨b, bs, hEq, hpb⟩ := packAux_head r m ps p hps'
        have hrest := packAux_consecGt r m ps p hps'
        rw [hEq] at hrest ⊢
        refine ⟨?_, hrest⟩
        exact lt_of_lt_of_le (Nat.lt_of_not_le h)
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left cur hpb) r)

private lemma pack_prod (r m : ℕ) : ∀ L : List ℕ, (pack r m L).prod = L.prod
  | [] => rfl
  | p :: ps => by simp [pack, packAux_prod]

private lemma pack_mem (r m : ℕ) :
    ∀ (L : List ℕ), (∀ p ∈ L, 1 ≤ p ∧ p ^ r ≤ m) → ∀ d ∈ pack r m L, 1 ≤ d ∧ d ^ r ≤ m
  | [], _, _, hd => by simp [pack] at hd
  | p :: ps, hL, d, hd =>
      packAux_mem r m ps p (hL p (by simp)).1 (hL p (by simp)).2
        (fun q hq => hL q (by simp [hq])) d hd

private lemma pack_consecGt (r m : ℕ) :
    ∀ (L : List ℕ), (∀ p ∈ L, 1 ≤ p) → ConsecGt r m (pack r m L)
  | [], _ => trivial
  | p :: ps, hL => packAux_consecGt r m ps p (fun q hq => hL q (by simp [hq]))

private lemma consecGt_tail {r m b : ℕ} {rest : List ℕ} (h : ConsecGt r m (b :: rest)) :
    ConsecGt r m rest := by
  cases rest with
  | nil => trivial
  | cons c cs => exact h.2

private lemma consecGt_pow_le {r m : ℕ} (hm : 1 ≤ m) :
    ∀ L : List ℕ, ConsecGt r m L → (∀ d ∈ L, 1 ≤ d) →
      m ^ (L.length / 2) ≤ L.prod ^ r ∧ (2 ≤ L.length → m ^ (L.length / 2) < L.prod ^ r)
  | [], _, _ => by simp
  | [a], _, h1 => by
      simp only [List.length_singleton, List.prod_singleton]
      exact ⟨Nat.pow_pos (h1 a (by simp)), by omega⟩
  | a :: b :: rest, hC, h1 => by
      have h_ih := consecGt_pow_le hm rest (consecGt_tail hC.2) (fun d hd => h1 d (by simp [hd]))
      have hlen : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
      have hlt : m ^ (rest.length / 2 + 1) < ((a * b) * rest.prod) ^ r := by
        rw [pow_succ', mul_pow]
        calc m * m ^ (rest.length / 2)
            < (a * b) ^ r * m ^ (rest.length / 2) :=
              Nat.mul_lt_mul_of_pos_right hC.1 (Nat.pow_pos hm)
          _ ≤ (a * b) ^ r * rest.prod ^ r := Nat.mul_le_mul_left _ h_ih.1
      rw [hlen, List.prod_cons, List.prod_cons, ← mul_assoc]
      exact ⟨hlt.le, fun _ => hlt⟩

theorem landreau_divisor_ineq (r K m : ℕ) (hr : 1 ≤ r) (hK : 1 ≤ K) (hm : 1 ≤ m) :
    tau m ^ K ≤
      r ^ ((r - 1) * K) *
        (∑ d ∈ m.divisors.filter (fun d => d ^ r ≤ m), tau d ^ ((2 * r - 1) * K)) := by
  let S := m.divisors.filter (fun d => d ^ r ≤ m)
  have hm0 : m ≠ 0 := by omega
  have h1S : 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩, by simpa using hm⟩
  obtain ⟨d_star, hd_star_mem, hd_star_max⟩ := Finset.exists_max_image S tau ⟨1, h1S⟩
  have h1_le_tau : 1 ≤ tau d_star := by
    have := hd_star_max 1 h1S
    rwa [tau_one] at this
  let L_gt := m.primeFactorsList.filter (fun p => decide (m < p ^ r))
  let L_le := m.primeFactorsList.filter (fun p => !decide (m < p ^ r))
  have hprod : L_gt.prod * L_le.prod = m := by
    rw [prod_filter_mul_prod_filter_not, Nat.prod_primeFactorsList hm0]
  have hL_gt_pos : 1 ≤ L_gt.prod := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hprod.symm ▸ hm0))
  have hL_le_pos : 1 ≤ L_le.prod := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hprod.symm ▸ hm0))
  have hL_gt_le_m : L_gt.prod ≤ m := by
    calc L_gt.prod ≤ L_gt.prod * L_le.prod := Nat.le_mul_of_pos_right _ hL_le_pos
      _ = m := hprod
  have hL_le_le_m : L_le.prod ≤ m := by
    calc L_le.prod ≤ L_gt.prod * L_le.prod := Nat.le_mul_of_pos_left _ hL_gt_pos
      _ = m := hprod
  have hgt_len : L_gt.length ≤ r - 1 := by
    by_cases hgt : L_gt = []
    · simp [hgt]
    · have hlt : m ^ L_gt.length < L_gt.prod ^ r :=
        pow_length_lt_prod_pow L_gt hgt (fun p hp => by
          have ⟨_, hp_gt⟩ := List.mem_filter.mp hp
          exact of_decide_eq_true hp_gt)
      have hlt_m : m ^ L_gt.length < m ^ r :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_left hL_gt_le_m r)
      have hlen_lt : L_gt.length < r := by
        by_contra h
        exact absurd hlt_m (not_lt.mpr (Nat.pow_le_pow_right hm (Nat.le_of_not_lt h)))
      omega
  have htau_gt : tau L_gt.prod ≤ r ^ (r - 1) := by
    have htau2 : tau L_gt.prod ≤ 2 ^ L_gt.length :=
      tau_list_prod_le_pow L_gt 2 (fun p hp => by
        have ⟨hp_mem, _⟩ := List.mem_filter.mp hp
        rw [tau_prime (Nat.prime_of_mem_primeFactorsList hp_mem)])
    by_cases hr1 : r = 1
    · subst hr1
      have h0 : L_gt.length = 0 := by omega
      simpa [h0] using htau2
    · have hr2 : 2 ≤ r := by omega
      calc tau L_gt.prod
          ≤ 2 ^ L_gt.length := htau2
        _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) hgt_len
        _ ≤ r ^ (r - 1) := Nat.pow_le_pow_left hr2 (r - 1)
  have hL_le_spec : ∀ p ∈ L_le, 1 ≤ p ∧ p ^ r ≤ m := by
    intro p hp
    have ⟨hp_mem, hp_le⟩ := List.mem_filter.mp hp
    refine ⟨(Nat.prime_of_mem_primeFactorsList hp_mem).one_le, ?_⟩
    simpa using hp_le
  let bins := pack r m L_le
  have hbins_prod : bins.prod = L_le.prod := pack_prod r m L_le
  have hbins_mem : ∀ d ∈ bins, 1 ≤ d ∧ d ^ r ≤ m := pack_mem r m L_le hL_le_spec
  have hbins_C : ConsecGt r m bins :=
    pack_consecGt r m L_le (fun p hp => (hL_le_spec p hp).1)
  have hbins_len : bins.length ≤ 2 * r - 1 := by
    by_cases h2 : 2 ≤ bins.length
    · have hlt : m ^ (bins.length / 2) < bins.prod ^ r :=
        (consecGt_pow_le hm bins hbins_C (fun d hd => (hbins_mem d hd).1)).2 h2
      have hlt_m : m ^ (bins.length / 2) < m ^ r := by
        rw [hbins_prod] at hlt
        exact lt_of_lt_of_le hlt (Nat.pow_le_pow_left hL_le_le_m r)
      have hdiv_lt : bins.length / 2 < r := by
        by_contra h
        exact absurd hlt_m (not_lt.mpr (Nat.pow_le_pow_right hm (Nat.le_of_not_lt h)))
      omega
    · omega
  have hbins_S : ∀ d ∈ bins, d ∈ S := by
    intro d hd
    have hd_dvd : d ∣ m := by
      have h1 : d ∣ L_le.prod := hbins_prod ▸ List.dvd_prod hd
      have h2 : L_le.prod ∣ m := hprod ▸ dvd_mul_left L_le.prod L_gt.prod
      exact dvd_trans h1 h2
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hm0⟩, (hbins_mem d hd).2⟩
  have htau_le : tau L_le.prod ≤ tau d_star ^ (2 * r - 1) := by
    calc tau L_le.prod
        = tau bins.prod := by rw [hbins_prod]
      _ ≤ tau d_star ^ bins.length :=
          tau_list_prod_le_pow bins (tau d_star) (fun d hd => hd_star_max d (hbins_S d hd))
      _ ≤ tau d_star ^ (2 * r - 1) := Nat.pow_le_pow_right h1_le_tau hbins_len
  have htau_m : tau m ≤ r ^ (r - 1) * tau d_star ^ (2 * r - 1) := by
    calc tau m
        = tau (L_gt.prod * L_le.prod) := by rw [hprod]
      _ ≤ tau L_gt.prod * tau L_le.prod := tau_mul_le _ _
      _ ≤ r ^ (r - 1) * tau d_star ^ (2 * r - 1) := Nat.mul_le_mul htau_gt htau_le
  calc tau m ^ K
      ≤ (r ^ (r - 1) * tau d_star ^ (2 * r - 1)) ^ K := Nat.pow_le_pow_left htau_m K
    _ = r ^ ((r - 1) * K) * tau d_star ^ ((2 * r - 1) * K) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ r ^ ((r - 1) * K) * ∑ d ∈ S, tau d ^ ((2 * r - 1) * K) :=
        Nat.mul_le_mul_left _
          (Finset.single_le_sum (f := fun d => tau d ^ ((2 * r - 1) * K))
            (fun _ _ => Nat.zero_le _) hd_star_mem)

end Cl3SecondMoment
end
