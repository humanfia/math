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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma sum_Ico_telescope (a n : ℕ) :
    Finset.sum (Finset.Ico a (a + n)) (fun d : ℕ => 1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
      1 / ((a : ℝ) - 1) - 1 / (((a + n : ℕ) : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a n), ih]
    push_cast
    ring

private lemma sum_Ico_one_div_sq_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    Finset.sum (Finset.Ico a b) (fun d : ℕ => 1 / (d : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have hle :
      Finset.sum (Finset.Ico a b) (fun d : ℕ => 1 / (d : ℝ) ^ 2) ≤
        Finset.sum (Finset.Ico a b) (fun d : ℕ => 1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
    apply Finset.sum_le_sum
    intro d hd
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_trans ha (Finset.mem_Ico.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hdiff : 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
      field_simp
      ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htel :
      Finset.sum (Finset.Ico a b) (fun d : ℕ => 1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
        1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
    have := sum_Ico_telescope a (b - a)
    rwa [Nat.add_sub_cancel' hab] at this
  have hb_nonneg : (0 : ℝ) ≤ 1 / ((b : ℝ) - 1) := by
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_trans ha hab
    have : (0 : ℝ) < (b : ℝ) - 1 := by linarith
    positivity
  linarith

private lemma sum_Ico_one_one_div_sq_le_two (b : ℕ) :
    Finset.sum (Finset.Ico 1 b) (fun d : ℕ => 1 / (d : ℝ) ^ 2) ≤ 2 := by
  by_cases hb : 2 ≤ b
  · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < b)]
    have h := sum_Ico_one_div_sq_le 2 b le_rfl hb
    norm_num at h ⊢
    linarith
  · have h_empty : b ≤ 1 := by omega
    rw [Finset.Ico_eq_empty_of_le h_empty]
    norm_num

private lemma abs_moebius_le_one (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma sum_divisors_moebius_real (n : ℕ) :
    Finset.sum n.divisors (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h : Finset.sum n.divisors (fun d : ℕ => ArithmeticFunction.moebius d) =
      if n = 1 then 1 else 0 := by
    have hmul := congr_arg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.one_apply, ArithmeticFunction.mul_apply] at hmul
    rw [← hmul]
    have hanti := Nat.sum_divisorsAntidiagonal (n := n)
      (fun d m =>
        ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) m)
    rw [hanti]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
    have hq : n / d ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at this
      exact hn this.symm
    simp [ArithmeticFunction.zeta_apply, hq]
  have hcast := congr_arg (fun z : ℤ => (z : ℝ)) h
  push_cast at hcast
  simpa using hcast

private lemma moebius_two_mul (k : ℕ) :
    ArithmeticFunction.moebius (2 * k) =
      if ¬ 2 ∣ k then -ArithmeticFunction.moebius k else 0 := by
  by_cases hk : 2 ∣ k
  · rw [if_neg (not_not.mpr hk)]
    apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
    intro hsq
    obtain ⟨m, rfl⟩ := hk
    have hdvd : 2 * 2 ∣ 2 * (2 * m) := ⟨m, by ring⟩
    have hu : IsUnit (2 : ℕ) := hsq 2 hdvd
    rw [Nat.isUnit_iff] at hu
    omega
  · rw [if_pos hk]
    have hcop : Nat.Coprime 2 k := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    ring

private lemma moebiusTerm_hasSum :
    HasSum (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) (6 / Real.pi ^ 2) ∧
      Summable (fun d : ℕ => |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2|) := by
  let f : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
  let g : ℕ → ℝ := fun m => 1 / (m : ℝ) ^ 2
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m => by dsimp [g]; positivity
  have hg_hasSum : HasSum g (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hf_le : ∀ d : ℕ, |f d| ≤ g d := by
    intro d
    simp only [f, g, abs_div, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_moebius_le_one d) (sq_nonneg _)
  have hf_abs : Summable (fun d => |f d|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hf_le hg_hasSum.summable
  have hf_summ : Summable f := hf_abs.of_abs
  have hbound : ∀ M : ℕ, 2 ≤ M →
      |Finset.sum (Finset.range (M * M)) f * Finset.sum (Finset.range (M * M)) g - 1| ≤
        4 / ((M : ℝ) - 1) := by
    intro M hM
    set N := M * M with hN_def
    have hN2 : 2 ≤ N := by nlinarith
    have hMN : M ≤ N := by nlinarith
    have hf_range : Finset.sum (Finset.range N) f = Finset.sum (Finset.Ico 1 N) f := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
      simp [f]
    have hg_range : Finset.sum (Finset.range N) g = Finset.sum (Finset.Ico 1 N) g := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
      simp [g]
    set A : Finset (ℕ × ℕ) := Finset.Ico 1 N ×ˢ Finset.Ico 1 N
    set B := A.filter (fun p : ℕ × ℕ => p.1 * p.2 < N)
    set C := A.filter (fun p : ℕ × ℕ => ¬ p.1 * p.2 < N)
    have hprod_eq : Finset.sum (Finset.Ico 1 N) f * Finset.sum (Finset.Ico 1 N) g =
        Finset.sum A (fun p => f p.1 * g p.2) := by
      rw [Finset.sum_mul_sum, Finset.sum_product]
    have hsplit : Finset.sum A (fun p => f p.1 * g p.2) =
        Finset.sum B (fun p => f p.1 * g p.2) + Finset.sum C (fun p => f p.1 * g p.2) :=
      (Finset.sum_filter_add_sum_filter_not A (fun p : ℕ × ℕ => p.1 * p.2 < N)
        (fun p => f p.1 * g p.2)).symm
    have hB : Finset.sum B (fun p => f p.1 * g p.2) = 1 := by
      have hmaps : ∀ p ∈ B, p.1 * p.2 ∈ Finset.Ico 1 N := by
        intro p hp
        simp only [B, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
        exact ⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfiber : ∀ n ∈ Finset.Ico 1 N,
          Finset.sum (B.filter (fun p => p.1 * p.2 = n)) (fun p => f p.1 * g p.2) =
            if n = 1 then 1 else 0 := by
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hnN : n < N := (Finset.mem_Ico.mp hn).2
        have hbij :
            Finset.sum (B.filter (fun p => p.1 * p.2 = n)) (fun p => f p.1 * g p.2) =
              Finset.sum n.divisors (fun d => (ArithmeticFunction.moebius d : ℝ) / (n : ℝ) ^ 2) := by
          apply Finset.sum_bij (fun p _ => p.1)
          · intro p hp
            simp only [Finset.mem_filter] at hp
            exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter, B, A, Finset.mem_product, Finset.mem_Ico] at hp₁ hp₂
            ext
            · exact heq
            · have hpos : 0 < p₁.1 := hp₁.1.1.1.1
              have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
                rw [hp₁.2, ← hp₂.2, heq]
              exact Nat.eq_of_mul_eq_mul_left hpos hmul
          · intro d hd
            obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
            refine ⟨(d, n / d), ?_, rfl⟩
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
            have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdvd
            have hq_mul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
            have hq_pos : 1 ≤ n / d := Nat.pos_of_ne_zero (by
              intro h0
              rw [h0, mul_zero] at hq_mul
              omega)
            have hq_le : n / d ≤ n := Nat.div_le_self n d
            simp only [Finset.mem_filter, B, A, Finset.mem_product, Finset.mem_Ico]
            exact ⟨⟨⟨⟨hd_pos, by omega⟩, ⟨hq_pos, by omega⟩⟩, by omega⟩, hq_mul⟩
          · intro p hp
            simp only [Finset.mem_filter] at hp
            have hprod : ((p.1 : ℝ) * (p.2 : ℝ)) = (n : ℝ) := by
              exact_mod_cast hp.2
            simp only [f, g]
            rw [← hprod, mul_pow]
            ring
        rw [hbij, ← Finset.sum_div, sum_divisors_moebius_real]
        split_ifs with h1
        · subst h1; norm_num
        · norm_num
      rw [Finset.sum_congr rfl hfiber]
      have hmem1 : (1 : ℕ) ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      simp [hmem1]
    rw [hf_range, hg_range, hprod_eq, hsplit, hB, add_sub_cancel_left]
    calc
      |Finset.sum C (fun p => f p.1 * g p.2)|
          ≤ Finset.sum C (fun p => |f p.1 * g p.2|) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ Finset.sum C (fun p => g p.1 * g p.2) := by
            apply Finset.sum_le_sum
            intro p _
            rw [abs_mul, abs_of_nonneg (hg_nonneg p.2)]
            exact mul_le_mul_of_nonneg_right (hf_le p.1) (hg_nonneg p.2)
      _ ≤ Finset.sum ((Finset.Ico M N ×ˢ Finset.Ico 1 N) ∪ (Finset.Ico 1 N ×ˢ Finset.Ico M N))
            (fun p => g p.1 * g p.2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [C, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
                Finset.mem_union] at hp ⊢
              by_cases h1 : M ≤ p.1
              · exact Or.inl ⟨⟨h1, hp.1.1.2⟩, hp.1.2⟩
              · right
                refine ⟨hp.1.1, ⟨?_, hp.1.2.2⟩⟩
                by_contra h2
                have : p.1 * p.2 < M * M := by nlinarith
                omega
            · intro p _ _
              exact mul_nonneg (hg_nonneg p.1) (hg_nonneg p.2)
      _ ≤ Finset.sum (Finset.Ico M N ×ˢ Finset.Ico 1 N) (fun p => g p.1 * g p.2) +
          Finset.sum (Finset.Ico 1 N ×ˢ Finset.Ico M N) (fun p => g p.1 * g p.2) := by
            have h1 := Finset.sum_union_inter (s₁ := Finset.Ico M N ×ˢ Finset.Ico 1 N)
              (s₂ := Finset.Ico 1 N ×ˢ Finset.Ico M N) (f := fun p : ℕ × ℕ => g p.1 * g p.2)
            have h2 : 0 ≤ Finset.sum ((Finset.Ico M N ×ˢ Finset.Ico 1 N) ∩
                (Finset.Ico 1 N ×ˢ Finset.Ico M N)) (fun p : ℕ × ℕ => g p.1 * g p.2) :=
              Finset.sum_nonneg (fun p _ => mul_nonneg (hg_nonneg p.1) (hg_nonneg p.2))
            linarith
      _ = Finset.sum (Finset.Ico M N) g * Finset.sum (Finset.Ico 1 N) g +
          Finset.sum (Finset.Ico 1 N) g * Finset.sum (Finset.Ico M N) g := by
            rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul_sum]
      _ ≤ (1 / ((M : ℝ) - 1)) * 2 + 2 * (1 / ((M : ℝ) - 1)) := by
            have ht : Finset.sum (Finset.Ico M N) g ≤ 1 / ((M : ℝ) - 1) :=
              sum_Ico_one_div_sq_le M N hM hMN
            have ha : Finset.sum (Finset.Ico 1 N) g ≤ 2 := sum_Ico_one_one_div_sq_le_two N
            have ht0 : 0 ≤ Finset.sum (Finset.Ico M N) g :=
              Finset.sum_nonneg (fun m _ => hg_nonneg m)
            have ha0 : 0 ≤ Finset.sum (Finset.Ico 1 N) g :=
              Finset.sum_nonneg (fun m _ => hg_nonneg m)
            have hm0 : (0 : ℝ) ≤ 1 / ((M : ℝ) - 1) := by
              have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
              have : (0 : ℝ) < (M : ℝ) - 1 := by linarith
              positivity
            nlinarith
      _ = 4 / ((M : ℝ) - 1) := by ring
  have hsq_top : Filter.Tendsto (fun M : ℕ => M * M) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn => le_trans hn (Nat.le_mul_self n)⟩
  have h_lim1 : Filter.Tendsto
      (fun M : ℕ => Finset.sum (Finset.range (M * M)) f * Finset.sum (Finset.range (M * M)) g)
      Filter.atTop (nhds (tsum f * (Real.pi ^ 2 / 6))) :=
    (hf_summ.hasSum.tendsto_sum_nat.comp hsq_top).mul (hg_hasSum.tendsto_sum_nat.comp hsq_top)
  have h_four_zero : Filter.Tendsto (fun M : ℕ => (4 : ℝ) / ((M : ℝ) - 1)) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun M : ℕ => (M : ℝ) - 1) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hsub
  have h_lim2 : Filter.Tendsto
      (fun M : ℕ => Finset.sum (Finset.range (M * M)) f * Finset.sum (Finset.range (M * M)) g)
      Filter.atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ h_four_zero
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    simpa [Real.norm_eq_abs] using hbound M hM
  have heq : tsum f * (Real.pi ^ 2 / 6) = 1 := tendsto_nhds_unique h_lim1 h_lim2
  have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have htsum : tsum f = 6 / Real.pi ^ 2 := by
    field_simp at heq ⊢
    linarith
  exact ⟨htsum ▸ hf_summ.hasSum, hf_abs⟩

private lemma prod_primes_primeFactors (T : Finset Nat.Primes) :
    (Finset.prod T (fun p : Nat.Primes => (p : ℕ))).primeFactors =
      T.image (fun p : Nat.Primes => (p : ℕ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.image_insert]
    have hp0 : (p : ℕ) ≠ 0 := p.prop.ne_zero
    have hT0 : Finset.prod T (fun q : Nat.Primes => (q : ℕ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q _ => q.prop.ne_zero)
    rw [Nat.primeFactors_mul hp0 hT0, p.prop.primeFactors, ih]
    ext x
    simp

private lemma moebius_prod_primes (T : Finset Nat.Primes) :
    ArithmeticFunction.moebius (Finset.prod T (fun p : Nat.Primes => (p : ℕ))) =
      (-1 : ℤ) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
    have hcop : Nat.Coprime (p : ℕ) (Finset.prod T (fun q : Nat.Primes => (q : ℕ))) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : (p : ℕ) ≠ (q : ℕ) := by
        intro h
        exact hp (Subtype.ext h ▸ hq)
      exact (Nat.coprime_primes p.prop q.prop).mpr hne
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime p.prop, ih, pow_succ']

private lemma prod_euler_eq_sum_powerset (S : Finset Nat.Primes) :
    Finset.prod S (fun p : Nat.Primes => 1 - 1 / ((p : ℕ) : ℝ) ^ 2) =
      Finset.sum (S.powerset.image (fun T : Finset Nat.Primes =>
        Finset.prod T (fun p : Nat.Primes => (p : ℕ))))
        (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) := by
  have h1 : Finset.prod S (fun p : Nat.Primes => 1 - 1 / ((p : ℕ) : ℝ) ^ 2) =
      Finset.prod S (fun p : Nat.Primes => 1 + (-(1 / ((p : ℕ) : ℝ) ^ 2))) := by
    apply Finset.prod_congr rfl
    intro p _
    ring
  rw [h1, Finset.prod_one_add, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_neg, moebius_prod_primes T]
    have hprod_div : Finset.prod T (fun p : Nat.Primes => 1 / ((p : ℕ) : ℝ) ^ 2) =
        1 / ((Finset.prod T (fun p : Nat.Primes => (p : ℕ)) : ℕ) : ℝ) ^ 2 := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow, Nat.cast_prod]
    rw [hprod_div]
    push_cast
    ring
  · intro T₁ _ T₂ _ heq
    have hpf := congr_arg Nat.primeFactors heq
    rw [prod_primes_primeFactors, prod_primes_primeFactors] at hpf
    exact Finset.image_injective (fun _ _ h => Subtype.ext h) hpf

private lemma sum_Icc_one_div_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    Finset.sum (Finset.Icc 1 n) (fun d : ℕ => 1 / (d : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hstep : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
      field_simp
      ring
    rw [hstep] at hlog
    push_cast
    linarith

theorem hasSum_moebius_div_sq :
    (HasSum (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) (6 / Real.pi ^ 2) ∧
      Summable (fun d : ℕ => |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2|)) ∧
    HasSum (fun d : {d : ℕ // ¬ 2 ∣ d} =>
      (ArithmeticFunction.moebius d.val : ℝ) / (d.val : ℝ) ^ 2) (8 / Real.pi ^ 2) ∧
    HasProd (fun p : Nat.Primes => 1 - 1 / ((p : ℕ) : ℝ) ^ 2) (6 / Real.pi ^ 2) ∧
    (∀ u : ℝ, 1 ≤ u →
      (Summable (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) ∧
        tsum (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) ≤ 2 / u) ∧
      (Summable (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 3) ∧
        tsum (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 3) ≤ 2 / u ^ 2)) ∧
    (∀ u : ℝ, 1 ≤ u →
      Finset.sum (Finset.Icc 1 (Nat.floor u)) (fun d : ℕ => 1 / (d : ℝ)) ≤
        1 + Real.log u) := by
  obtain ⟨h1_sum, h1_abs⟩ := moebiusTerm_hasSum
  refine ⟨⟨h1_sum, h1_abs⟩, ?_, ?_, ?_, ?_⟩
  · -- Part (2): odd Mobius sum = 8 / pi^2
    let f : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
    have hf_summ : Summable f := h1_abs.of_abs
    let sOdd : Set ℕ := {d : ℕ | ¬ 2 ∣ d}
    have h_odd_summ : Summable (fun d : {d : ℕ // ¬ 2 ∣ d} => f d.val) :=
      hf_summ.subtype (fun d => ¬ 2 ∣ d)
    set S := tsum (fun d : {d : ℕ // ¬ 2 ∣ d} => f d.val)
    have h_odd_ind : HasSum (sOdd.indicator f) S :=
      (hasSum_subtype_iff_indicator (s := sOdd) (f := f)).mp h_odd_summ.hasSum
    let hEven : ℕ → ℝ := fun d => if 2 ∣ d then f d else 0
    have hEven_comp : ∀ k : ℕ, hEven (2 * k) = -(1 / 4 : ℝ) * sOdd.indicator f k := by
      intro k
      have h2k : 2 ∣ 2 * k := dvd_mul_right 2 k
      simp only [hEven, if_pos h2k, f, moebius_two_mul k, Set.indicator, sOdd, Set.mem_ofPred_eq]
      by_cases hk : ¬ 2 ∣ k
      · rw [if_pos hk, if_pos hk]
        push_cast
        ring
      · rw [if_neg hk, if_neg hk]
        simp
    have h_even_comp_hasSum : HasSum (fun k : ℕ => hEven (2 * k)) (-(1 / 4 : ℝ) * S) :=
      (h_odd_ind.mul_left (-(1 / 4 : ℝ))).congr_fun hEven_comp
    have h_even_hasSum : HasSum hEven (-(1 / 4 : ℝ) * S) := by
      refine (Function.Injective.hasSum_iff (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
        ?_).mp h_even_comp_hasSum
      intro d hd
      simp only [hEven]
      rw [if_neg]
      intro ⟨k, hk⟩
      exact hd ⟨k, hk.symm⟩
    have h_total : HasSum f (S + -(1 / 4 : ℝ) * S) := by
      refine (h_odd_ind.add h_even_hasSum).congr_fun ?_
      intro d
      simp only [Set.indicator, sOdd, Set.mem_ofPred_eq, hEven]
      by_cases hd : 2 ∣ d
      · simp [hd]
      · simp [hd]
    have hSeq : S + -(1 / 4 : ℝ) * S = 6 / Real.pi ^ 2 := h_total.unique h1_sum
    have hSval : S = 8 / Real.pi ^ 2 := by
      have h1 : S = (4 / 3 : ℝ) * (S + -(1 / 4 : ℝ) * S) := by ring
      rw [h1, hSeq]
      ring
    exact hSval ▸ h_odd_summ.hasSum
  · -- Part (3): Euler product = 6 / pi^2
    classical
    let f : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
    rw [HasProd, Filter.tendsto_def]
    intro U hU
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h1_sum hU)
    let S₀ : Finset Nat.Primes := (Finset.range (K.sup id + 1)).subtype Nat.Prime
    refine Filter.eventually_atTop.mpr ⟨S₀, fun S hS => ?_⟩
    show Finset.prod S (fun p : Nat.Primes => 1 - 1 / ((p : ℕ) : ℝ) ^ 2) ∈ U
    rw [prod_euler_eq_sum_powerset S]
    set D : Finset ℕ := S.powerset.image (fun T : Finset Nat.Primes =>
      Finset.prod T (fun p : Nat.Primes => (p : ℕ)))
    have hD_eq : Finset.sum D f = Finset.sum (D ∪ K) f := by
      apply Finset.sum_subset Finset.subset_union_left
      intro d hd_mem hd_not
      have hdK : d ∈ K := (Finset.mem_union.mp hd_mem).resolve_left hd_not
      have hnot_sq : ¬ Squarefree d := by
        intro hsq
        apply hd_not
        rw [Finset.mem_image]
        let T : Finset Nat.Primes := d.primeFactors.subtype Nat.Prime
        refine ⟨T, ?_, ?_⟩
        · rw [Finset.mem_powerset]
          intro p hp
          apply hS
          have hp' : (p : ℕ) ∈ d.primeFactors := Finset.mem_subtype.mp hp
          apply Finset.mem_subtype.mpr
          rw [Finset.mem_range]
          have hdvd : (p : ℕ) ∣ d := Nat.dvd_of_mem_primeFactors hp'
          have hle_d : (p : ℕ) ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdvd
          have hd_le : d ≤ K.sup id := Finset.le_sup (f := id) hdK
          omega
        · have hprod_eq : Finset.prod T (fun p : Nat.Primes => (p : ℕ)) =
              Finset.prod d.primeFactors (fun q : ℕ => q) := by
            apply Finset.prod_bij (fun (p : Nat.Primes) _ => (p : ℕ))
            · intro p hp
              exact Finset.mem_subtype.mp hp
            · intro _ _ _ _ h
              exact Subtype.ext h
            · intro q hq
              exact ⟨⟨q, Nat.prime_of_mem_primeFactors hq⟩, Finset.mem_subtype.mpr hq, rfl⟩
            · intro _ _
              rfl
          rw [hprod_eq]
          exact Nat.prod_primeFactors_of_squarefree hsq
      simp [f, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq]
    rw [hD_eq]
    exact hK (D ∪ K) Finset.subset_union_right
  · -- Part (4): tail bounds for 1/d^2 and 1/d^3
    intro u hu
    have hs2_nat : Summable (fun d : ℕ => 1 / (d : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hs2 : Summable (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) :=
      hs2_nat.subtype _
    have htsum2 : tsum (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) ≤ 2 / u := by
      apply le_of_tendsto hs2.hasSum
      apply Filter.Eventually.of_forall
      intro s
      let a : ℕ := Nat.floor u + 1
      have hfloor_ge : 1 ≤ Nat.floor u := Nat.le_floor (by exact_mod_cast hu)
      have ha : 2 ≤ a := by omega
      let b : ℕ := max a ((s.image Subtype.val).sup id + 1)
      have hab : a ≤ b := le_max_left _ _
      have hsub : s.image Subtype.val ⊆ Finset.Ico a b := by
        intro d hd
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
        rw [Finset.mem_Ico]
        refine ⟨?_, ?_⟩
        · have hlt : Nat.floor u < x.val := (Nat.floor_lt (by linarith)).mpr x.prop
          omega
        · have hle : x.val ≤ (s.image Subtype.val).sup id :=
            Finset.le_sup (f := id) (Finset.mem_image_of_mem Subtype.val hx)
          exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)
      have hsum_img : Finset.sum s (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) =
          Finset.sum (s.image Subtype.val) (fun d : ℕ => 1 / (d : ℝ) ^ 2) :=
        (Finset.sum_image (f := fun d : ℕ => 1 / (d : ℝ) ^ 2)
          (fun _ _ _ _ h => Subtype.ext h)).symm
      rw [hsum_img]
      calc
        Finset.sum (s.image Subtype.val) (fun d : ℕ => 1 / (d : ℝ) ^ 2)
            ≤ Finset.sum (Finset.Ico a b) (fun d : ℕ => 1 / (d : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ 1 / ((a : ℝ) - 1) := sum_Ico_one_div_sq_le a b ha hab
        _ = 1 / (Nat.floor u : ℝ) := by simp [a]
        _ ≤ 2 / u := by
              have hfl_pos : (0 : ℝ) < (Nat.floor u : ℝ) := by exact_mod_cast hfloor_ge
              have hfl_one : (1 : ℝ) ≤ (Nat.floor u : ℝ) := by exact_mod_cast hfloor_ge
              have hu_pos : (0 : ℝ) < u := by linarith
              rw [div_le_div_iff₀ hfl_pos hu_pos]
              have hlt := Nat.lt_floor_add_one u
              linarith
    have hle3 : ∀ d : {d : ℕ // u < (d : ℝ)},
        1 / (d.val : ℝ) ^ 3 ≤ (1 / u) * (1 / (d.val : ℝ) ^ 2) := by
      intro d
      have hu_pos : (0 : ℝ) < u := by linarith
      have hd_pos : (0 : ℝ) < (d.val : ℝ) := by linarith [d.prop]
      have h1 : 1 / (d.val : ℝ) ≤ 1 / u := one_div_le_one_div_of_le hu_pos d.prop.le
      have heq : 1 / (d.val : ℝ) ^ 3 = (1 / (d.val : ℝ)) * (1 / (d.val : ℝ) ^ 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hs3 : Summable (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 3) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hle3 (hs2.mul_left (1 / u))
    have htsum3 : tsum (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 3) ≤ 2 / u ^ 2 := by
      have h1 : tsum (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 3) ≤
          (1 / u) * tsum (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) :=
        hasSum_le hle3 hs3.hasSum (hs2.hasSum.mul_left (1 / u))
      have h2 : (1 / u) * tsum (fun d : {d : ℕ // u < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) ≤
          (1 / u) * (2 / u) :=
        mul_le_mul_of_nonneg_left htsum2 (by positivity)
      have h3 : (1 / u) * (2 / u) = 2 / u ^ 2 := by ring
      linarith
    exact ⟨⟨hs2, htsum2⟩, ⟨hs3, htsum3⟩⟩
  · -- Part (5): harmonic sum bound
    intro u hu
    have hfl_ge : 1 ≤ Nat.floor u := Nat.le_floor (by exact_mod_cast hu)
    have hfl_pos : (0 : ℝ) < (Nat.floor u : ℝ) := by exact_mod_cast hfl_ge
    have hfl_le : (Nat.floor u : ℝ) ≤ u := Nat.floor_le (by linarith)
    have hsum := sum_Icc_one_div_le_one_add_log (Nat.floor u) hfl_ge
    have hlog := Real.log_le_log hfl_pos hfl_le
    linarith

end Cl3DhN2Lattice
end
