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
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_divisor_3
import Formal.Cl3DhN2Lattice.P_densities
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma prod_primes_pos {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    1 ≤ ∏ p ∈ T, p :=
  Finset.one_le_prod' fun p hp => (hT p hp).pos

private lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ T, q ≠ 0 := Nat.one_le_iff_ne_zero.mp (prod_primes_pos hT')
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hp_prime.ne_zero hprod_ne,
      hp_prime.primeFactors, ih hT', Finset.singleton_union]

private lemma prod_primes_dvd {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {d : ℕ} (hd : ∀ p ∈ T, p ∣ d) :
    (∏ p ∈ T, p) ∣ d := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hT' q hq)).mpr fun h => hp (h ▸ hq)
    rw [Finset.prod_insert hp]
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self p T))
      (ih hT' fun q hq => hd q (Finset.mem_insert_of_mem hq))

private lemma moebius_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (ArithmeticFunction.moebius (∏ p ∈ T, p) : ℝ) = (-1 : ℝ) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hT' q hq)).mpr fun h => hp (h ▸ hq)
    rw [Finset.prod_insert hp,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      Int.cast_mul, ArithmeticFunction.moebius_apply_prime hp_prime, ih hT',
      Finset.card_insert_of_notMem hp, pow_succ']
    push_cast
    ring

private lemma prod_primeFactors_eq_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, p = d := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hfac : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
    have h := Nat.prod_factorization_pow_eq_self hd0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  refine (Finset.prod_congr rfl fun p hp => ?_).trans hfac
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hge : 1 ≤ d.factorization p := by
    rw [← hprime.dvd_iff_one_le_factorization hd0]
    exact Nat.dvd_of_mem_primeFactors hp
  have hle : d.factorization p ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ d.factorization p := by omega
    have hdvd : p ^ 2 ∣ d := (hprime.pow_dvd_iff_le_factorization hd0).mpr h2
    rw [sq] at hdvd
    exact hprime.ne_one (Nat.isUnit_iff.mp (hd p hdvd))
  have heq : d.factorization p = 1 := by omega
  rw [heq, pow_one]

private lemma two_pow_primeFactors_le_card_divisors {d : ℕ} (hd : d ≠ 0) :
    2 ^ d.primeFactors.card ≤ (Nat.divisors d).card := by
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
      (d.primeFactors.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 : ∀ p ∈ T₁, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₁ hp)
    have h2 : ∀ p ∈ T₂, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT₂ hp)
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_primes h1, primeFactors_prod_primes h2] at this
  have hsub : d.primeFactors.powerset.image (fun T => ∏ p ∈ T, p) ⊆ d.divisors := by
    intro m hm
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hm
    have hTsub := Finset.mem_powerset.mp hT
    exact Nat.mem_divisors.mpr ⟨prod_primes_dvd
      (fun p hp => Nat.prime_of_mem_primeFactors (hTsub hp))
      (fun p hp => Nat.dvd_of_mem_primeFactors (hTsub hp)), hd⟩
  calc 2 ^ d.primeFactors.card
      = d.primeFactors.powerset.card := (Finset.card_powerset _).symm
    _ = (d.primeFactors.powerset.image (fun T => ∏ p ∈ T, p)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ d.divisors.card := Finset.card_le_card hsub

private lemma totient_prod_prime_pow {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (e : ℕ → ℕ) :
    Nat.totient (∏ p ∈ T, p ^ e p) = ∏ p ∈ T, Nat.totient (p ^ e p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have hp_prime : p.Prime := hT p (Finset.mem_insert_self p T)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ T, q ^ e q) :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes hp_prime (hT' q hq)).mpr fun h => hp (h ▸ hq)).pow _ _
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop, ih hT']

private lemma prod_one_sub_eq_sum_powerset (S : Finset ℕ) (u : ℕ → ℝ) :
    ∏ p ∈ S, (1 - u p) = ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, u p := by
  have h : ∏ p ∈ S, (1 - u p) = ∏ p ∈ S, (1 + (-u p)) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [h, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h2 : ∏ p ∈ T, (-u p) = ∏ p ∈ T, ((-1 : ℝ) * u p) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [h2, Finset.prod_mul_distrib, Finset.prod_const]

private lemma tsum_sub_finset_sum {φ : ℕ → ℝ} (hφ : Summable φ) (F : Finset ℕ) :
    tsum φ - ∑ d ∈ F, φ d = tsum (fun d => if d ∉ F then φ d else 0) := by
  let φ₁ : ℕ → ℝ := fun d => if d ∈ F then φ d else 0
  have hφ₁ : Summable φ₁ :=
    summable_of_ne_finset_zero (s := F) fun d hd => by simp [φ₁, hd]
  have hsum₁ : tsum φ₁ = ∑ d ∈ F, φ d := by
    rw [tsum_eq_sum (s := F) (fun d hd => by simp [hd])]
    exact Finset.sum_congr rfl fun d hd => by simp [hd]
  have hdiff : (fun d => if d ∉ F then φ d else 0) = fun d => φ d - φ₁ d := by
    ext d
    by_cases hd : d ∈ F <;> simp [φ₁, hd]
  rw [hdiff, hφ.tsum_sub hφ₁, hsum₁]

private lemma abs_tsum_le_tsum_abs {φ : ℕ → ℝ} (hφ : Summable (fun d => |φ d|)) :
    |tsum φ| ≤ tsum (fun d => |φ d|) := by
  have hnorm : Summable (fun d => ‖φ d‖) := by
    simpa only [Real.norm_eq_abs] using hφ
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm

private lemma prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga0 : 0 ≤ g a := hfa0.trans hfga
    have hf0' : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have ih' : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := ih hf0' hfg'
    have hfs_nonneg : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf0'
    exact mul_le_mul hfga ih' hfs_nonneg hga0

theorem sieve_euler_product_tail (s : ℕ) (hs : 1 ≤ s) (D₁ : ℝ) (hD₁ : 1 ≤ D₁) :
    (Summable (fun d : ℕ =>
        |if 1 ≤ d ∧ Nat.Coprime d (2 * s) then
          (ArithmeticFunction.moebius d : ℝ) *
            (∏ p ∈ d.primeFactors,
              if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1)
        else 0|) ∧
      sigmaBase s *
        tsum (fun d : ℕ =>
          if 1 ≤ d ∧ Nat.Coprime d (2 * s) then
            (ArithmeticFunction.moebius d : ℝ) *
              (∏ p ∈ d.primeFactors,
                if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1)
          else 0) = sigmaGlobal s) ∧
    |sigmaBase s *
        (∑ d ∈ (Finset.Icc 1 ⌊D₁⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s)),
          (ArithmeticFunction.moebius d : ℝ) *
            (∏ p ∈ d.primeFactors,
              if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1)) -
      sigmaGlobal s| ≤
      (Real.pi ^ 4 / 36) * sigmaGlobal s * ((6 + 2 * Real.log D₁) / D₁) := by
  obtain ⟨hloc, hloc0, _, hprod, hglob⟩ := sigmaLocal_eq
  let g : ℕ → ℝ := fun d =>
    ∏ p ∈ d.primeFactors,
      if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 1
  let f : ℕ → ℝ := fun d =>
    if 1 ≤ d ∧ Nat.Coprime d (2 * s) then
      (ArithmeticFunction.moebius d : ℝ) * g d
    else 0
  -- Pointwise bounds on 1 - σ_p(0) for primes p
  have hlocal_bounds : ∀ p : ℕ, (hp : p.Prime) →
      0 ≤ 1 - @sigmaLocal p 0 ⟨hp⟩ ∧ 1 - @sigmaLocal p 0 ⟨hp⟩ ≤ 2 / (p : ℝ) ^ 2 := by
    intro p hp
    rw [@hloc0 p ⟨hp⟩]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hinv_le : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hinv_nonneg : 0 ≤ (1 : ℝ) / (p : ℝ) ^ 2 := by positivity
    constructor
    · nlinarith
    · have hid : 1 - (1 - 1 / (p : ℝ) ^ 2) ^ 2 =
          2 / (p : ℝ) ^ 2 - (1 / (p : ℝ) ^ 2) ^ 2 := by ring
      have hsq : 0 ≤ (1 / (p : ℝ) ^ 2) ^ 2 := by positivity
      linarith
  -- Pointwise majoration |f d| ≤ τ(d) / d^2
  have hf_le : ∀ d : ℕ, |f d| ≤ ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2 := by
    intro d
    by_cases hcond : 1 ≤ d ∧ Nat.Coprime d (2 * s)
    · simp only [f, if_pos hcond]
      by_cases hsq : Squarefree d
      · have hg_nonneg : 0 ≤ g d :=
          Finset.prod_nonneg fun p hp => by
            have hprime := Nat.prime_of_mem_primeFactors hp
            rw [dif_pos hprime]
            exact (hlocal_bounds p hprime).1
        have hg_le : g d ≤ ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2 := by
          have h1 : g d ≤ ∏ p ∈ d.primeFactors, (2 / (p : ℝ) ^ 2) :=
            prod_le_prod_real
              (fun p hp => by
                have hprime := Nat.prime_of_mem_primeFactors hp
                rw [dif_pos hprime]
                exact (hlocal_bounds p hprime).1)
              (fun p hp => by
                have hprime := Nat.prime_of_mem_primeFactors hp
                rw [dif_pos hprime]
                exact (hlocal_bounds p hprime).2)
          have h2 : ∏ p ∈ d.primeFactors, (2 / (p : ℝ) ^ 2) =
              (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2 := by
            rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow]
            have hprod_d : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
              rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree hsq]
            rw [hprod_d]
          have h3 : (2 : ℝ) ^ d.primeFactors.card ≤ ((Nat.divisors d).card : ℝ) := by
            exact_mod_cast two_pow_primeFactors_le_card_divisors hsq.ne_zero
          rw [h2] at h1
          exact h1.trans (div_le_div_of_nonneg_right h3 (by positivity))
        have hmu : (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ d.primeFactors.card := by
          have := moebius_prod_primes (T := d.primeFactors)
            (fun p hp => Nat.prime_of_mem_primeFactors hp)
          rwa [prod_primeFactors_eq_of_squarefree hsq] at this
        rw [abs_mul, hmu, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hg_nonneg]
        exact hg_le
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, zero_mul,
          abs_zero]
        positivity
    · simp only [f, if_neg hcond, abs_zero]
      positivity
  -- Part (1a): Absolute summability
  have habs : Summable (fun d : ℕ => |f d|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hf_le sum_tau_div_sq_tail.1.1
  have hsumm : Summable f := habs.of_abs
  -- Part (1b): Euler product identity via truncated prime sets S_N
  let S : ℕ → Finset ℕ := fun N =>
    (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ p ∣ 2 * s)
  let A : ℕ → Finset ℕ := fun N =>
    (S N).powerset.image (fun T => ∏ p ∈ T, p)
  have hprod_eq_sum : ∀ N : ℕ,
      (∏ p ∈ S N, if hp : p.Prime then @sigmaLocal p 0 ⟨hp⟩ else 1) = ∑ d ∈ A N, f d := by
    intro N
    let u : ℕ → ℝ := fun p => if hp : p.Prime then 1 - @sigmaLocal p 0 ⟨hp⟩ else 0
    have hlhs : (∏ p ∈ S N, if hp : p.Prime then @sigmaLocal p 0 ⟨hp⟩ else 1) =
        ∏ p ∈ S N, (1 - u p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
      simp only [u, dif_pos hprime]
      ring
    rw [hlhs, prod_one_sub_eq_sum_powerset]
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
        ((S N).powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : ∀ p ∈ T₁, p.Prime := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₁ hp)).2.1
      have h2 : ∀ p ∈ T₂, p.Prime := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hT₂ hp)).2.1
      have := congrArg Nat.primeFactors heq
      rwa [primeFactors_prod_primes h1, primeFactors_prod_primes h2] at this
    rw [show A N = (S N).powerset.image (fun T => ∏ p ∈ T, p) from rfl,
      Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTsub := Finset.mem_powerset.mp hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTsub hp)).2.1
    have hTnd : ∀ p ∈ T, ¬ p ∣ 2 * s := fun p hp => (Finset.mem_filter.mp (hTsub hp)).2.2
    have h1 : 1 ≤ ∏ p ∈ T, p := prod_primes_pos hTp
    have hcop : Nat.Coprime (∏ p ∈ T, p) (2 * s) :=
      Nat.Coprime.prod_left fun p hp => (hTp p hp).coprime_iff_not_dvd.mpr (hTnd p hp)
    simp only [f, if_pos (And.intro h1 hcop)]
    rw [moebius_prod_primes hTp]
    congr 1
    simp only [g, primeFactors_prod_primes hTp]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime := hTp p hp
    simp only [u, dif_pos hprime]
  have htendsto_sum :
      Filter.Tendsto (fun N : ℕ => ∑ d ∈ A N, f d) Filter.atTop (nhds (tsum f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htail_lim : Filter.Tendsto
        (fun N : ℕ => tsum (fun d => |f d|) - ∑ d ∈ Finset.range (N + 1), |f d|)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ∑ d ∈ Finset.range n, |f d|)
          Filter.atTop (nhds (tsum (fun d => |f d|))) := habs.hasSum.tendsto_sum_nat
      have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
      simpa using (tendsto_const_nhds (x := tsum (fun d => |f d|))).sub h2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail_lim
    rw [Real.norm_eq_abs, abs_sub_comm, tsum_sub_finset_sum hsumm (A N),
      tsum_sub_finset_sum habs (Finset.range (N + 1))]
    have hs1 : Summable (fun d : ℕ => |if d ∉ A N then f d else 0|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
        (fun d => by split_ifs <;> simp) habs
    have hs2 : Summable (fun d : ℕ => if d ∉ Finset.range (N + 1) then |f d| else 0) :=
      Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
        (fun d => by split_ifs <;> simp) habs
    refine (abs_tsum_le_tsum_abs hs1).trans (hs1.tsum_le_tsum (fun d => ?_) hs2)
    by_cases hmem : d ∈ A N
    · simp only [hmem, not_true_eq_false, ite_false, abs_zero]
      split_ifs <;> positivity
    · simp only [hmem, not_false_eq_true, ite_true]
      by_cases hrange : d ∈ Finset.range (N + 1)
      · have hdN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrange)
        have hf0 : f d = 0 := by
          by_cases hcond : 1 ≤ d ∧ Nat.Coprime d (2 * s)
          · simp only [f, if_pos hcond]
            by_cases hsq : Squarefree d
            · exfalso
              apply hmem
              refine Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr ?_,
                prod_primeFactors_eq_of_squarefree hsq⟩
              intro p hp
              have hprime := Nat.prime_of_mem_primeFactors hp
              have hdvd := Nat.dvd_of_mem_primeFactors hp
              have hndvd : ¬ p ∣ 2 * s := fun h2s => by
                have h1 : p ∣ Nat.gcd d (2 * s) := Nat.dvd_gcd hdvd h2s
                rw [hcond.2.gcd_eq_one] at h1
                exact hprime.not_dvd_one h1
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨hprime.pos, (Nat.le_of_dvd (by omega) hdvd).trans hdN⟩,
                  hprime, hndvd⟩
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero,
                zero_mul]
          · simp [f, hcond]
        simp only [hf0, abs_zero]
        split_ifs <;> positivity
      · simp [hrange]
  have htendsto_lhs :
      Filter.Tendsto
        (fun N : ℕ => sigmaBase s *
          ∏ p ∈ S N, if hp : p.Prime then @sigmaLocal p 0 ⟨hp⟩ else 1)
        Filter.atTop (nhds (sigmaBase s * tsum f)) := by
    have h := htendsto_sum.const_mul (sigmaBase s)
    refine h.congr fun N => ?_
    rw [hprod_eq_sum N]
  let Q : ℕ → Finset ℕ := fun N => (Finset.Icc 1 N).filter Nat.Prime
  let P : ℕ → Finset Nat.Primes := fun N =>
    (Q N).attach.image fun p => (⟨p.1, (Finset.mem_filter.mp p.2).2⟩ : Nat.Primes)
  have hmem_P : ∀ {N : ℕ} {p : Nat.Primes}, p ∈ P N ↔ p.1 ∈ Q N := by
    intro N p
    constructor
    · intro hp
      obtain ⟨⟨a, ha⟩, _, heq⟩ := Finset.mem_image.mp hp
      cases p
      cases heq
      exact ha
    · intro hp
      refine Finset.mem_image.mpr ⟨⟨p.1, hp⟩, Finset.mem_attach _ _, ?_⟩
      cases p
      rfl
  have hP_tendsto : Filter.Tendsto P Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup (fun p : Nat.Primes => p.1), fun M hM p hp => ?_⟩
    have hpM : p.1 ≤ M :=
      (Finset.le_sup (f := fun q : Nat.Primes => q.1) hp).trans hM
    exact hmem_P.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨p.2.pos, hpM⟩, p.2⟩)
  have htendsto_P :
      Filter.Tendsto
        (fun N : ℕ => ∏ p ∈ P N, @sigmaLocal p.1 (padicValNat p.1 s) ⟨p.2⟩)
        Filter.atTop (nhds (sigmaGlobal s)) := by
    have hp' : HasProd (fun p : Nat.Primes => @sigmaLocal p.1 (padicValNat p.1 s) ⟨p.2⟩)
        (sigmaGlobal s) := by
      rw [hglob s hs]
      exact hprod s hs
    exact hp'.comp hP_tendsto
  have htendsto_rhs :
      Filter.Tendsto
        (fun N : ℕ => sigmaBase s *
          ∏ p ∈ S N, if hp : p.Prime then @sigmaLocal p 0 ⟨hp⟩ else 1)
        Filter.atTop (nhds (sigmaGlobal s)) := by
    refine htendsto_P.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨max 2 s, fun N hN => ?_⟩
    have hP_eq_Q : (∏ p ∈ P N, @sigmaLocal p.1 (padicValNat p.1 s) ⟨p.2⟩) =
        ∏ p ∈ Q N, if hp : p.Prime then @sigmaLocal p (padicValNat p s) ⟨hp⟩ else 1 := by
      refine Finset.prod_bij (fun (p : Nat.Primes) _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        exact hmem_P.mp hp
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨x₁, hx₁⟩
        rcases p₂ with ⟨x₂, hx₂⟩
        dsimp only at h
        subst h
        rfl
      · intro q hq
        exact ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, hmem_P.mpr hq, rfl⟩
      · intro p _
        simp only [dif_pos p.2]
    have hdisj : Disjoint (basePrimes s) (S N) := by
      refine Finset.disjoint_left.mpr fun p hpb hpS => ?_
      have hndvd : ¬ p ∣ 2 * s := (Finset.mem_filter.mp hpS).2.2
      rcases Finset.mem_insert.mp hpb with rfl | hps
      · exact hndvd (dvd_mul_right 2 s)
      · exact hndvd (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hps) 2)
    have hQ_eq : Q N = basePrimes s ∪ S N := by
      ext p
      simp only [Q, S, basePrimes, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_insert, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨h1, hle⟩, hp⟩
        by_cases hdvd : p ∣ 2 * s
        · rcases hp.dvd_mul.mp hdvd with h2 | hs_dvd
          · left; left
            exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
          · left; right
            exact ⟨hp, hs_dvd, by omega⟩
        · right
          exact ⟨⟨h1, hle⟩, hp, hdvd⟩
      · rintro ((rfl | ⟨hp, hs_dvd, _⟩) | ⟨hIcc, hp, _⟩)
        · exact ⟨⟨by omega, (le_max_left 2 s).trans hN⟩, Nat.prime_two⟩
        · exact ⟨⟨hp.pos, (Nat.le_of_dvd (by omega) hs_dvd).trans ((le_max_right 2 s).trans hN)⟩,
            hp⟩
        · exact ⟨hIcc, hp⟩
    dsimp only
    refine hP_eq_Q.trans ?_
    rw [hQ_eq, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hmf := (Finset.mem_filter.mp hp).2
    have hval : padicValNat p s = 0 := by
      have hndvd : ¬ p ∣ s := fun hd => hmf.2 (dvd_mul_of_dvd_right hd 2)
      have hm : multiplicity p s = 0 := multiplicity_eq_zero_of_not_dvd hndvd
      simpa [padicValNat, hmf.1, hmf.1.ne_one] using hm
    simp only [dif_pos hmf.1, hval]
  have heuler : sigmaBase s * tsum f = sigmaGlobal s :=
    tendsto_nhds_unique htendsto_lhs htendsto_rhs
  refine ⟨⟨habs, heuler⟩, ?_⟩
  -- Part (2): Upper bound sigmaBase s ≤ (π^4 / 36) * sigmaGlobal s and tail estimate
  have hbase_prime : ∀ p ∈ basePrimes s, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hps
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hps
  have hbase_nonneg : 0 ≤ sigmaBase s := by
    unfold sigmaBase
    refine Finset.prod_nonneg fun p hp => ?_
    have hprime := hbase_prime p hp
    rw [dif_pos hprime, @hloc p (padicValNat p s) ⟨hprime⟩]
    positivity
  have hbase_le : sigmaBase s ≤ (Real.pi ^ 4 / 36) * sigmaGlobal s := by
    have h1 : sigmaBase s ≤ ∏ p ∈ basePrimes s,
        (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s) := by
      unfold sigmaBase
      refine prod_le_prod_real
        (fun p hp => by
          have hprime := hbase_prime p hp
          rw [dif_pos hprime, @hloc p (padicValNat p s) ⟨hprime⟩]
          positivity)
        (fun p hp => by
          have hprime := hbase_prime p hp
          rw [dif_pos hprime, @hloc p (padicValNat p s) ⟨hprime⟩]
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
          have hsq_le : (1 - 1 / (p : ℝ) ^ 2) ^ 2 ≤ 1 := by
            have hinv_le : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
              rw [div_le_one (by positivity)]
              nlinarith
            have hinv_nonneg : 0 ≤ (1 : ℝ) / (p : ℝ) ^ 2 := by positivity
            nlinarith
          have hfac_nonneg :
              0 ≤ (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s) := by
            positivity
          calc (1 - 1 / (p : ℝ) ^ 2) ^ 2 *
                ((Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s))
              ≤ 1 * ((Nat.totient (p ^ padicValNat p s) : ℝ) /
                  (p : ℝ) ^ (6 * padicValNat p s)) :=
                mul_le_mul_of_nonneg_right hsq_le hfac_nonneg
            _ = _ := one_mul _)
    have h2 : (∏ p ∈ basePrimes s,
        (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s)) =
        ∏ p ∈ s.primeFactors,
          (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s) := by
      unfold basePrimes
      by_cases h2mem : 2 ∈ s.primeFactors
      · rw [Finset.insert_eq_of_mem h2mem]
      · rw [Finset.prod_insert h2mem]
        have hndvd : ¬ 2 ∣ s := fun hd =>
          h2mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩)
        have hval : padicValNat 2 s = 0 := by
          have hm : multiplicity 2 s = 0 := multiplicity_eq_zero_of_not_dvd hndvd
          have h2prime : Nat.Prime 2 := Nat.prime_two
          have h21 : (2 : ℕ) ≠ 1 := by norm_num
          simpa [padicValNat, h2prime, h21] using hm
        rw [hval]
        simp
    have hprod_s : ∏ p ∈ s.primeFactors, p ^ padicValNat p s = s := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : s ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at h
      refine (Finset.prod_congr rfl fun p hp => ?_).trans h
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpadic : padicValNat p s = multiplicity p s := by
        simp [padicValNat, hprime, hprime.ne_one]
      rw [hpadic, Nat.factorization_def s hprime]
    have h3 : (∏ p ∈ s.primeFactors,
        (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s)) =
        (Nat.totient s : ℝ) / (s : ℝ) ^ 6 := by
      rw [Finset.prod_div_distrib]
      have hnum : (∏ p ∈ s.primeFactors, (Nat.totient (p ^ padicValNat p s) : ℝ)) =
          (Nat.totient s : ℝ) := by
        rw [← Nat.cast_prod,
          ← totient_prod_prime_pow (fun p hp => Nat.prime_of_mem_primeFactors hp), hprod_s]
      have hden : (∏ p ∈ s.primeFactors, (p : ℝ) ^ (6 * padicValNat p s)) = (s : ℝ) ^ 6 := by
        have hrew : (∏ p ∈ s.primeFactors, (p : ℝ) ^ (6 * padicValNat p s)) =
            ∏ p ∈ s.primeFactors, ((p : ℝ) ^ padicValNat p s) ^ 6 :=
          Finset.prod_congr rfl fun p _ => by rw [mul_comm, pow_mul]
        rw [hrew, Finset.prod_pow]
        have hcast : (∏ p ∈ s.primeFactors, (p : ℝ) ^ padicValNat p s) = (s : ℝ) := by
          have hpow : (∏ p ∈ s.primeFactors, (p : ℝ) ^ padicValNat p s) =
              ∏ p ∈ s.primeFactors, ((p ^ padicValNat p s : ℕ) : ℝ) :=
            Finset.prod_congr rfl fun p _ => (Nat.cast_pow p (padicValNat p s)).symm
          rw [hpow, ← Nat.cast_prod, hprod_s]
        rw [hcast]
      rw [hnum, hden]
    have h4 : (Real.pi ^ 4 / 36) * sigmaGlobal s = (Nat.totient s : ℝ) / (s : ℝ) ^ 6 := by
      rw [hglob s hs]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    linarith
  let B : Finset ℕ := (Finset.Icc 1 ⌊D₁⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s))
  have hsumB : ∑ d ∈ B, (ArithmeticFunction.moebius d : ℝ) * g d = ∑ d ∈ B, f d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd'.1).1
    simp only [f, if_pos (And.intro hd1 hd'.2)]
  have hsub_eq :
      sigmaBase s * (∑ d ∈ B, (ArithmeticFunction.moebius d : ℝ) * g d) - sigmaGlobal s =
        -(sigmaBase s * (tsum f - ∑ d ∈ B, f d)) := by
    rw [hsumB, ← heuler]
    ring
  change |sigmaBase s * (∑ d ∈ B, (ArithmeticFunction.moebius d : ℝ) * g d) - sigmaGlobal s| ≤ _
  rw [hsub_eq, abs_neg, abs_mul, abs_of_nonneg hbase_nonneg, tsum_sub_finset_sum hsumm B]
  have htail_abs_summ : Summable (fun d : ℕ => |if d ∉ B then f d else 0|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun d => by split_ifs <;> simp) habs
  obtain ⟨htau_tail_summ, htau_tail_le⟩ := sum_tau_div_sq_tail.2 D₁ hD₁
  have hterm_le : ∀ d : ℕ,
      |if d ∉ B then f d else 0| ≤
        if D₁ < (d : ℝ) then ((Nat.divisors d).card : ℝ) / (d : ℝ) ^ 2 else 0 := by
    intro d
    by_cases hmem : d ∈ B
    · simp only [hmem, not_true_eq_false, ite_false, abs_zero]
      split_ifs <;> positivity
    · simp only [hmem, not_false_eq_true, ite_true]
      by_cases hcond : 1 ≤ d ∧ Nat.Coprime d (2 * s)
      · have hgt : D₁ < (d : ℝ) :=
          lt_of_not_ge fun hle => hmem (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hcond.1, Nat.le_floor hle⟩, hcond.2⟩)
        rw [if_pos hgt]
        exact hf_le d
      · simp only [f, if_neg hcond, abs_zero]
        split_ifs <;> positivity
  have htail_le :
      |tsum (fun d : ℕ => if d ∉ B then f d else 0)| ≤ (6 + 2 * Real.log D₁) / D₁ :=
    (abs_tsum_le_tsum_abs htail_abs_summ).trans
      ((htail_abs_summ.tsum_le_tsum hterm_le htau_tail_summ).trans htau_tail_le)
  exact mul_le_mul hbase_le htail_le (abs_nonneg _) (hbase_nonneg.trans hbase_le)

end Cl3DhN2Lattice
end
