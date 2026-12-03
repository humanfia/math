import Mathlib

open scoped ArithmeticFunction.Moebius
open Finset Nat ArithmeticFunction

private def putnam_2015_a5_F (n : ℕ) : ZMod 2 :=
  (((n - 1) / 4 : ℕ) : ZMod 2)

private def putnam_2015_a5_support (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a => 0 < a ∧ 4 * a < q)

private def putnam_2015_a5_coprimeSet (q : ℕ) : Finset ℕ :=
  (putnam_2015_a5_support q).filter (fun a => Nat.gcd a q = 1)

private lemma putnam_2015_a5_real_lt_quarter_iff (a q : ℕ) :
    (a : ℝ) < (q : ℝ) / 4 ↔ 4 * a < q := by
  constructor
  · intro h
    have h4 : (4 : ℝ) * a < q := by nlinarith
    exact_mod_cast h4
  · intro h
    have h4 : (4 : ℝ) * a < q := by exact_mod_cast h
    nlinarith

private lemma putnam_2015_a5_set_eq (q : ℕ) :
    {a : ℕ | 0 < a ∧ a < (q : ℝ) / 4 ∧ Nat.gcd a q = 1} =
      (putnam_2015_a5_coprimeSet q : Set ℕ) := by
  ext a
  simp [putnam_2015_a5_coprimeSet, putnam_2015_a5_support,
    putnam_2015_a5_real_lt_quarter_iff]
  constructor <;> intro h <;> omega

private lemma putnam_2015_a5_odd_iff_zmod2 (n : ℕ) : Odd n ↔ ((n : ZMod 2) = 1) := by
  rw [Nat.odd_iff]
  constructor
  · intro h
    change ((n : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2)
    rw [ZMod.natCast_eq_natCast_iff']
    exact h
  · intro h
    change ((n : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2) at h
    exact (ZMod.natCast_eq_natCast_iff' n 1 2).mp h

private lemma putnam_2015_a5_support_mem_iff {q a : ℕ} :
    a ∈ putnam_2015_a5_support q ↔ a < q ∧ 0 < a ∧ 4 * a < q := by
  simp [putnam_2015_a5_support]

private lemma putnam_2015_a5_support_eq_Icc (q : ℕ) :
    putnam_2015_a5_support q = Finset.Icc 1 ((q - 1) / 4) := by
  ext a
  simp [putnam_2015_a5_support]
  constructor <;> intro h <;> omega

private lemma putnam_2015_a5_support_card (q : ℕ) :
    (putnam_2015_a5_support q).card = (q - 1) / 4 := by
  rw [putnam_2015_a5_support_eq_Icc]
  simp

private lemma putnam_2015_a5_support_filter_dvd_card (q d : ℕ) (hdvd : d ∣ q)
    (hdpos : 0 < d) :
    ((putnam_2015_a5_support q).filter (fun a => d ∣ a)).card =
      (putnam_2015_a5_support (q / d)).card := by
  symm
  refine Finset.card_bij'
    (fun m _ => d * m)
    (fun a _ => a / d)
    ?hi ?hj ?left ?right
  · intro m hm
    rw [Finset.mem_filter]
    rw [putnam_2015_a5_support_mem_iff] at hm ⊢
    rcases hm with ⟨_hm_lt, hm_pos, hm4⟩
    have hmul : d * (4 * m) < d * (q / d) := (Nat.mul_lt_mul_left hdpos).2 hm4
    have hq : d * (q / d) = q := by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
    refine ⟨?_, dvd_mul_right d m⟩
    refine ⟨?_, Nat.mul_pos hdpos hm_pos, ?_⟩
    · have : d * m < q := by nlinarith [hmul, hq, hdpos]
      exact this
    · have : 4 * (d * m) < q := by nlinarith [hmul, hq]
      exact this
  · intro a ha
    rw [Finset.mem_filter] at ha
    rw [putnam_2015_a5_support_mem_iff] at ha ⊢
    rcases ha with ⟨⟨_ha_lt, ha_pos, ha4⟩, hda⟩
    rcases hda with ⟨m, rfl⟩
    have hq : d * (q / d) = q := by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
    have hlt : d * (4 * m) < d * (q / d) := by nlinarith [ha4, hq]
    have hm4 : 4 * m < q / d := (Nat.mul_lt_mul_left hdpos).1 hlt
    have hmpos : 0 < m := by
      by_contra hm0
      have : m = 0 := Nat.eq_zero_of_not_pos hm0
      subst m
      simp at ha_pos
    change d * m / d < q / d ∧ 0 < d * m / d ∧ 4 * (d * m / d) < q / d
    have hdiv : d * m / d = m := Nat.mul_div_right m hdpos
    rw [hdiv]
    exact ⟨by omega, hmpos, hm4⟩
  · intro m hm
    exact Nat.mul_div_right m hdpos
  · intro a ha
    rw [Finset.mem_filter] at ha
    change d * (a / d) = a
    rw [Nat.mul_comm, Nat.div_mul_cancel ha.2]

private lemma putnam_2015_a5_support_filter_dvd_card_floor (q d : ℕ) (hdvd : d ∣ q)
    (hdpos : 0 < d) :
    ((putnam_2015_a5_support q).filter (fun a => d ∣ a)).card = (q / d - 1) / 4 := by
  rw [putnam_2015_a5_support_filter_dvd_card q d hdvd hdpos,
    putnam_2015_a5_support_card]

private lemma putnam_2015_a5_moebius_divisor_sum_zmod2 (n : ℕ) :
    (∑ d ∈ n.divisors, ((μ d : ℤ) : ZMod 2)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction (ZMod 2) => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ZMod 2))
  dsimp at h
  rw [Nat.sum_divisorsAntidiagonal (fun d e =>
    (((μ d : ℤ) : ZMod 2) * (((if e = 0 then 0 else 1 : ℕ) : ZMod 2))))] at h
  trans ∑ x ∈ n.divisors,
      ((μ x : ℤ) : ZMod 2) * (((if n / x = 0 then 0 else 1 : ℕ) : ZMod 2))
  · apply Finset.sum_congr rfl
    intro x hx
    have hx' := Nat.mem_divisors.mp hx
    have hquot_pos : 0 < n / x := Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hx'.2) hx'.1)
      (Nat.pos_of_dvd_of_pos hx'.1 (Nat.pos_of_ne_zero hx'.2))
    simp [hquot_pos.ne']
  · simpa [ArithmeticFunction.one_apply] using h

private lemma putnam_2015_a5_gcd_divisors_sum_eq (q a : ℕ) (hq : q ≠ 0) :
    (∑ d ∈ (Nat.gcd a q).divisors, ((μ d : ℤ) : ZMod 2)) =
      ∑ d ∈ q.divisors, if d ∣ a then ((μ d : ℤ) : ZMod 2) else 0 := by
  rw [← Nat.divisors_filter_dvd_of_dvd hq (Nat.gcd_dvd_right a q)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hdq
  have hdq' := (Nat.mem_divisors.mp hdq).1
  by_cases hda : d ∣ a
  · have hdg : d ∣ Nat.gcd a q := Nat.dvd_gcd hda hdq'
    simp [hda, hdg]
  · have hnot : ¬ d ∣ Nat.gcd a q := by
      intro hdg
      exact hda (hdg.trans (Nat.gcd_dvd_left a q))
    simp [hda, hnot]

private lemma putnam_2015_a5_moebius_zmod2_eq_squarefree (d : ℕ) :
    ((μ d : ℤ) : ZMod 2) = if Squarefree d then 1 else 0 := by
  by_cases hd : Squarefree d
  · rw [if_pos hd, ArithmeticFunction.moebius_apply_of_squarefree hd]
    push_cast
    simp
  · rw [if_neg hd, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
    norm_num

private lemma putnam_2015_a5_coprimeSet_card_zmod2 (q : ℕ) (hq : q ≠ 0) :
    ((putnam_2015_a5_coprimeSet q).card : ZMod 2) =
      ∑ d ∈ q.divisors, if Squarefree d then putnam_2015_a5_F (q / d) else 0 := by
  calc
    ((putnam_2015_a5_coprimeSet q).card : ZMod 2)
        = ∑ a ∈ putnam_2015_a5_support q,
            (if Nat.gcd a q = 1 then 1 else 0 : ZMod 2) := by
            rw [putnam_2015_a5_coprimeSet, Finset.card_filter]
            simp
    _ = ∑ a ∈ putnam_2015_a5_support q,
          ∑ d ∈ (Nat.gcd a q).divisors, ((μ d : ℤ) : ZMod 2) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [putnam_2015_a5_moebius_divisor_sum_zmod2]
    _ = ∑ a ∈ putnam_2015_a5_support q, ∑ d ∈ q.divisors,
          if d ∣ a then ((μ d : ℤ) : ZMod 2) else 0 := by
            apply Finset.sum_congr rfl
            intro a ha
            exact putnam_2015_a5_gcd_divisors_sum_eq q a hq
    _ = ∑ d ∈ q.divisors, ∑ a ∈ putnam_2015_a5_support q,
          if d ∣ a then ((μ d : ℤ) : ZMod 2) else 0 := by
            rw [Finset.sum_comm]
    _ = ∑ d ∈ q.divisors,
          ((μ d : ℤ) : ZMod 2) *
            ((((putnam_2015_a5_support q).filter (fun a => d ∣ a)).card : ℕ) : ZMod 2) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [← Finset.sum_filter]
            simp [mul_comm]
    _ = ∑ d ∈ q.divisors, if Squarefree d then putnam_2015_a5_F (q / d) else 0 := by
            apply Finset.sum_congr rfl
            intro d hd
            have hddvd : d ∣ q := (Nat.mem_divisors.mp hd).1
            have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddvd (Nat.pos_of_ne_zero hq)
            by_cases hsq : Squarefree d
            · rw [putnam_2015_a5_moebius_zmod2_eq_squarefree, if_pos hsq,
                putnam_2015_a5_support_filter_dvd_card_floor q d hddvd hdpos]
              simp [putnam_2015_a5_F, hsq]
            · rw [putnam_2015_a5_moebius_zmod2_eq_squarefree, if_neg hsq]
              simp [hsq]

private lemma putnam_2015_a5_F_eq (n : ℕ) (hn : Odd n) :
    putnam_2015_a5_F n = if n % 8 = 5 ∨ n % 8 = 7 then 1 else 0 := by
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hn
  by_cases hmod : n % 8 = 5 ∨ n % 8 = 7
  · simp [putnam_2015_a5_F, hmod]
    change (((n - 1) / 4 : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2)
    rw [ZMod.natCast_eq_natCast_iff']
    omega
  · simp [putnam_2015_a5_F, hmod]
    change (((n - 1) / 4 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2)
    rw [ZMod.natCast_eq_natCast_iff']
    omega

private lemma putnam_2015_a5_F_pair (p m : ℕ) (hp : Odd p) (hm : Odd m) :
    putnam_2015_a5_F (p * m) + putnam_2015_a5_F m =
      if p % 8 = 5 ∨ p % 8 = 7 then 1 else 0 := by
  rw [putnam_2015_a5_F_eq (p * m) (Odd.mul hp hm), putnam_2015_a5_F_eq m hm]
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  have hpcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hmcases : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
  rcases hpcases with hp8 | hp8 | hp8 | hp8 <;>
  rcases hmcases with hm8 | hm8 | hm8 | hm8 <;>
  norm_num [hp8, hm8, Nat.mul_mod] <;> decide

private lemma putnam_2015_a5_prod_subset_erase_coprime (q p : ℕ) (hpq : p ∈ q.primeFactors)
    (t : Finset ℕ) (ht : t ⊆ q.primeFactors.erase p) :
    (∏ x ∈ t, x).Coprime p := by
  refine Nat.Coprime.prod_left ?_
  intro x hx
  have hxerase : x ∈ q.primeFactors.erase p := ht hx
  have hxprime : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hxerase)
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpq
  have hxne : x ≠ p := (Finset.mem_erase.mp hxerase).1
  exact (Nat.coprime_primes hxprime hpprime).2 hxne

private lemma putnam_2015_a5_prod_subset_erase_dvd_div_prime (q p : ℕ)
    (hpq : p ∈ q.primeFactors) (t : Finset ℕ) (ht : t ⊆ q.primeFactors.erase p) :
    (∏ x ∈ t, x) ∣ q / p := by
  have hsubset : t ⊆ q.primeFactors := fun x hx => Finset.mem_of_mem_erase (ht hx)
  have hprod_dvd_q : (∏ x ∈ t, x) ∣ q :=
    (Finset.prod_dvd_prod_of_subset t q.primeFactors (fun x => x) hsubset).trans
      (Nat.prod_primeFactors_dvd q)
  have hp_dvd_q : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
  have hqeq : q = p * (q / p) := by rw [Nat.mul_comm, Nat.div_mul_cancel hp_dvd_q]
  rw [hqeq] at hprod_dvd_q
  exact (putnam_2015_a5_prod_subset_erase_coprime q p hpq t ht).dvd_of_dvd_mul_left
    hprod_dvd_q

private lemma putnam_2015_a5_odd_div_of_dvd {q d : ℕ} (hqodd : Odd q) (hdvd : d ∣ q) :
    Odd (q / d) := by
  have hqeq : d * (q / d) = q := by rw [Nat.mul_comm, Nat.div_mul_cancel hdvd]
  have hoddprod : Odd (d * (q / d)) := by simpa [hqeq] using hqodd
  exact (Nat.odd_mul.mp hoddprod).2

private lemma putnam_2015_a5_F_pair_div (q p : ℕ) (t : Finset ℕ)
    (hqodd : Odd q) (hpq : p ∈ q.primeFactors) (ht : t ⊆ q.primeFactors.erase p) :
    putnam_2015_a5_F (q / (∏ x ∈ t, x)) +
      putnam_2015_a5_F (q / (p * ∏ x ∈ t, x)) =
      if p % 8 = 5 ∨ p % 8 = 7 then 1 else 0 := by
  let d := ∏ x ∈ t, x
  have htdvd_div : d ∣ q / p := putnam_2015_a5_prod_subset_erase_dvd_div_prime q p hpq t ht
  have hp_dvd_q : p ∣ q := Nat.dvd_of_mem_primeFactors hpq
  have hpodd : Odd p := Odd.of_dvd_nat hqodd hp_dvd_q
  have hqdivp_odd : Odd (q / p) := putnam_2015_a5_odd_div_of_dvd hqodd hp_dvd_q
  have hm_odd : Odd ((q / p) / d) := putnam_2015_a5_odd_div_of_dvd hqdivp_odd htdvd_div
  have hqeq : q = p * (q / p) := by rw [Nat.mul_comm, Nat.div_mul_cancel hp_dvd_q]
  have hdiv1 : q / d = p * ((q / p) / d) := by
    calc
      q / d = (p * (q / p)) / d := congrArg (fun n => n / d) hqeq
      _ = p * ((q / p) / d) := Nat.mul_div_assoc p htdvd_div
  have hdiv2 : q / (p * d) = (q / p) / d := by
    rw [← Nat.div_div_eq_div_mul]
  rw [hdiv1, hdiv2]
  exact putnam_2015_a5_F_pair p ((q / p) / d) hpodd hm_odd

private lemma putnam_2015_a5_powerset_sum_insert_pair (q p : ℕ) (r : Finset ℕ)
    (hpnot : p ∉ r) :
    (∑ t ∈ (insert p r).powerset, putnam_2015_a5_F (q / (∏ x ∈ t, x))) =
      ∑ t ∈ r.powerset,
        (putnam_2015_a5_F (q / (∏ x ∈ t, x)) +
          putnam_2015_a5_F (q / (p * ∏ x ∈ t, x))) := by
  rw [Finset.powerset_insert r p]
  rw [Finset.sum_union]
  · rw [Finset.sum_image]
    · simp_rw [Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have hpt : p ∉ t := Finset.notMem_of_mem_powerset_of_notMem ht hpnot
      rw [Finset.prod_insert hpt]
    · intro a ha b hb hab
      have hpa : p ∉ a := Finset.notMem_of_mem_powerset_of_notMem ha hpnot
      have hpb : p ∉ b := Finset.notMem_of_mem_powerset_of_notMem hb hpnot
      calc
        a = (insert p a).erase p := (Finset.erase_insert hpa).symm
        _ = (insert p b).erase p := by rw [hab]
        _ = b := Finset.erase_insert hpb
  · rw [Finset.disjoint_left]
    intro t ht hti
    have hpt : p ∉ t := Finset.notMem_of_mem_powerset_of_notMem ht hpnot
    rcases Finset.mem_image.mp hti with ⟨_u, _hu, rfl⟩
    exact hpt (by simp)

private lemma putnam_2015_a5_powerset_sum_primeFactors_erase (q p : ℕ) (hqodd : Odd q)
    (hpq : p ∈ q.primeFactors) (hrem : (q.primeFactors.erase p).Nonempty) :
    (∑ t ∈ q.primeFactors.powerset, putnam_2015_a5_F (q / (∏ x ∈ t, x))) = 0 := by
  let r := q.primeFactors.erase p
  have hpnot : p ∉ r := by simp [r]
  have hinsert : insert p r = q.primeFactors := by
    simp [r, Finset.insert_erase hpq]
  calc
    (∑ t ∈ q.primeFactors.powerset, putnam_2015_a5_F (q / (∏ x ∈ t, x)))
        = ∑ t ∈ (insert p r).powerset, putnam_2015_a5_F (q / (∏ x ∈ t, x)) := by
            rw [hinsert]
    _ = ∑ t ∈ r.powerset,
          (putnam_2015_a5_F (q / (∏ x ∈ t, x)) +
            putnam_2015_a5_F (q / (p * ∏ x ∈ t, x))) :=
        putnam_2015_a5_powerset_sum_insert_pair q p r hpnot
    _ = ∑ _t ∈ r.powerset,
          (if p % 8 = 5 ∨ p % 8 = 7 then 1 else 0 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact putnam_2015_a5_F_pair_div q p t hqodd hpq (Finset.mem_powerset.mp ht)
    _ = 0 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((r.powerset.card : ℕ) : ZMod 2) = 0 := by
          rw [Finset.card_powerset]
          rw [CharP.cast_eq_zero_iff (ZMod 2) 2]
          exact dvd_pow_self 2 (Finset.card_pos.mpr hrem).ne'
        rw [hcard]
        simp

private lemma putnam_2015_a5_powerset_sum_primeFactors_singleton (q p : ℕ) (hqodd : Odd q)
    (hpq : p ∈ q.primeFactors) (hpf : q.primeFactors = {p}) :
    (∑ t ∈ q.primeFactors.powerset, putnam_2015_a5_F (q / (∏ x ∈ t, x))) =
      if p % 8 = 5 ∨ p % 8 = 7 then 1 else 0 := by
  rw [hpf]
  have hpowerset : ({p} : Finset ℕ).powerset = ({∅, {p}} : Finset (Finset ℕ)) := by
    ext t
    simp [Finset.mem_powerset]
  rw [hpowerset]
  simpa using putnam_2015_a5_F_pair_div q p (∅ : Finset ℕ) hqodd hpq (by simp)

private lemma putnam_2015_a5_powerset_sum_primeFactors_empty (q : ℕ) (hqpos : 0 < q)
    (hpf : q.primeFactors = ∅) :
    (∑ t ∈ q.primeFactors.powerset, putnam_2015_a5_F (q / (∏ x ∈ t, x))) = 0 := by
  have hq1 : q = 1 := by
    rcases Nat.primeFactors_eq_empty.mp hpf with hq0 | hq1
    · omega
    · exact hq1
  simp [hq1, putnam_2015_a5_F]

private lemma putnam_2015_a5_normFactors_toFinset_eq_primeFactors (q : ℕ) :
    (UniqueFactorizationMonoid.normalizedFactors q).toFinset = q.primeFactors := by
  rw [Nat.factors_eq]
  rfl

private lemma putnam_2015_a5_squarefree_sum_to_powerset (q : ℕ) (hq : q ≠ 0) :
    (∑ d ∈ q.divisors, if Squarefree d then putnam_2015_a5_F (q / d) else 0) =
      ∑ t ∈ q.primeFactors.powerset, putnam_2015_a5_F (q / (∏ p ∈ t, p)) := by
  rw [← Finset.sum_filter]
  rw [Nat.sum_divisors_filter_squarefree (n := q) (h0 := hq)
    (f := fun d => putnam_2015_a5_F (q / d))]
  rw [putnam_2015_a5_normFactors_toFinset_eq_primeFactors]
  apply Finset.sum_congr rfl
  intro t _ht
  rw [t.prod_val]
  rfl

private lemma putnam_2015_a5_rhs_iff_singleton_residue (q p : ℕ)
    (hpf : q.primeFactors = {p}) :
    (∃ p k : ℕ, q = p ^ k ∧ k > 0 ∧ p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7)) ↔
      p % 8 = 5 ∨ p % 8 = 7 := by
  constructor
  · rintro ⟨p', k, hqpk, hk, hp', hpmod⟩
    have hpf' : q.primeFactors = {p'} := by
      rw [hqpk, Nat.primeFactors_prime_pow hk.ne' hp']
    have hp'eq : p' = p := by
      rw [hpf] at hpf'
      simpa using hpf'.symm
    simpa [hp'eq] using hpmod
  · intro hpmod
    have hcard : q.primeFactors.card = 1 := by rw [hpf]; simp
    have hppow : IsPrimePow q := (isPrimePow_iff_card_primeFactors_eq_one).2 hcard
    rw [isPrimePow_nat_iff] at hppow
    rcases hppow with ⟨p', k, hp', hk, hqpow⟩
    have hpf' : q.primeFactors = {p'} := by
      rw [← hqpow, Nat.primeFactors_prime_pow hk.ne' hp']
    have hp'eq : p' = p := by
      rw [hpf] at hpf'
      simpa using hpf'.symm
    subst p'
    exact ⟨p, k, hqpow.symm, hk, hp', hpmod⟩

private lemma putnam_2015_a5_rhs_false_of_not_singleton (q : ℕ)
    (hnot : ¬ ∃ p, q.primeFactors = {p}) :
    ¬ (∃ p k : ℕ, q = p ^ k ∧ k > 0 ∧ p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7)) := by
  rintro ⟨p, k, hqpk, hk, hp, _hpmod⟩
  apply hnot
  refine ⟨p, ?_⟩
  rw [hqpk, Nat.primeFactors_prime_pow hk.ne' hp]

private lemma putnam_2015_a5_divisor_sum_eq_one_iff (q : ℕ) (hqodd : Odd q) (hqpos : 0 < q) :
    ((∑ d ∈ q.divisors, if Squarefree d then putnam_2015_a5_F (q / d) else 0 : ZMod 2) = 1) ↔
      ∃ p k : ℕ, q = p ^ k ∧ k > 0 ∧ p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
  have hqne : q ≠ 0 := Nat.ne_of_gt hqpos
  rw [putnam_2015_a5_squarefree_sum_to_powerset q hqne]
  by_cases hzero : q.primeFactors = ∅
  · have hsum0 := putnam_2015_a5_powerset_sum_primeFactors_empty q hqpos hzero
    have hnotR : ¬ (∃ p k : ℕ, q = p ^ k ∧ k > 0 ∧ p.Prime ∧
        (p % 8 = 5 ∨ p % 8 = 7)) := by
      apply putnam_2015_a5_rhs_false_of_not_singleton q
      rintro ⟨p, hp⟩
      rw [hzero] at hp
      simp at hp
    rw [hsum0]
    simp [hnotR]
  · by_cases hsingle : ∃ p, q.primeFactors = {p}
    · rcases hsingle with ⟨p, hpf⟩
      have hpq : p ∈ q.primeFactors := by rw [hpf]; simp
      have hsum := putnam_2015_a5_powerset_sum_primeFactors_singleton q p hqodd hpq hpf
      rw [hsum, putnam_2015_a5_rhs_iff_singleton_residue q p hpf]
      by_cases hpmod : p % 8 = 5 ∨ p % 8 = 7 <;> simp [hpmod]
    · have hnonempty : q.primeFactors.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        exact hzero
      rcases hnonempty with ⟨p, hpq⟩
      have herase_nonempty : (q.primeFactors.erase p).Nonempty := by
        by_contra hempty_not
        rw [Finset.not_nonempty_iff_eq_empty] at hempty_not
        have hpf : q.primeFactors = {p} := by
          rw [← Finset.insert_erase hpq, hempty_not]
          simp
        exact hsingle ⟨p, hpf⟩
      have hsum0 := putnam_2015_a5_powerset_sum_primeFactors_erase q p hqodd hpq herase_nonempty
      have hnotR := putnam_2015_a5_rhs_false_of_not_singleton q hsingle
      rw [hsum0]
      simp [hnotR]

/--
Let $q$ be an odd positive integer, and let $N_q$ denote the number of integers $a$ such that $0< a< q/4$ and $\gcd(a,q)=1$. Show that $N_q$ is odd if and only if $q$ is of the form $p^k$ with $k$ a positive integer and $p$ a prime congruent to $5$ or $7$ modulo $8$.
-/
theorem putnam_2015_a5
(q : ℕ)
(Nq : ℕ)
(qodd : Odd q)
(qpos : q > 0)
(hNq : Nq = {a : ℕ | 0 < a ∧ a < (q : ℝ) / 4 ∧ Nat.gcd a q = 1}.encard)
: Odd Nq ↔ ∃ p k : ℕ, q = p ^ k ∧ k > 0 ∧ p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) := by
  have hNq_card : Nq = (putnam_2015_a5_coprimeSet q).card := by
    apply ENat.coe_inj.mp
    rw [hNq, putnam_2015_a5_set_eq q]
    simp
  rw [hNq_card, putnam_2015_a5_odd_iff_zmod2]
  rw [putnam_2015_a5_coprimeSet_card_zmod2 q (Nat.ne_of_gt qpos)]
  exact putnam_2015_a5_divisor_sum_eq_one_iff q qodd qpos
