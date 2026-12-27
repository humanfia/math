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

private lemma sum_mult_le_prod_tsum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (f : ℕ → ℝ)
    (hf_nonneg : ∀ m : ℕ, 0 < m → 0 ≤ f m)
    (hf_one : f 1 = 1)
    (hf_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b)
    (hf_sum : ∀ p ∈ P, Summable (fun e : ℕ => f (p ^ e)))
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P) :
    ∑ m ∈ S, f m ≤ ∏ p ∈ P, (∑' e : ℕ, f (p ^ e)) := by
  induction P using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.prod_empty]
    have hS_sub : S ⊆ {1} := by
      intro m hm
      rw [Finset.mem_singleton]
      obtain ⟨hm_pos, hm_pf⟩ := hS m hm
      by_contra hm_ne1
      have hp_mem : m.minFac ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm_ne1, Nat.minFac_dvd m, Nat.ne_of_gt hm_pos⟩
      exact Finset.notMem_empty _ (hm_pf m.minFac hp_mem)
    calc
      ∑ m ∈ S, f m ≤ ∑ m ∈ ({1} : Finset ℕ), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun m hm _ => by
          rw [Finset.mem_singleton] at hm
          subst hm
          exact hf_nonneg 1 Nat.one_pos)
      _ = 1 := by simp [hf_one]
  | insert p₀ P' hp₀_not_mem ih =>
    have hp₀ : Nat.Prime p₀ := hP p₀ (Finset.mem_insert_self p₀ P')
    have hP' : ∀ p ∈ P', Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hf_sum_p₀ : Summable (fun e : ℕ => f (p₀ ^ e)) :=
      hf_sum p₀ (Finset.mem_insert_self p₀ P')
    have hf_sum' : ∀ p ∈ P', Summable (fun e : ℕ => f (p ^ e)) :=
      fun p hp => hf_sum p (Finset.mem_insert_of_mem hp)
    let val : ℕ → ℕ := fun m => m.factorization p₀
    let rem : ℕ → ℕ := fun m => m / p₀ ^ (val m)
    let E : Finset ℕ := S.image val
    have hmul_eq : ∀ m ∈ S, p₀ ^ (val m) * rem m = m := fun m _ =>
      Nat.mul_div_cancel' (Nat.ordProj_dvd m p₀)
    have hrem_pos : ∀ m ∈ S, 0 < rem m := by
      intro m hm
      have hm_pos : 0 < m := (hS m hm).1
      rcases Nat.eq_zero_or_pos (rem m) with h0 | hpos
      · have := hmul_eq m hm
        rw [h0, mul_zero] at this
        omega
      · exact hpos
    have hnot_dvd : ∀ m ∈ S, ¬ p₀ ∣ rem m := by
      intro m hm hdvd
      have hm_ne : m ≠ 0 := Nat.ne_of_gt (hS m hm).1
      rcases hdvd with ⟨t, ht⟩
      have hdvd_succ : p₀ ^ (val m + 1) ∣ m := by
        refine ⟨t, ?_⟩
        calc
          m = p₀ ^ (val m) * rem m := (hmul_eq m hm).symm
          _ = p₀ ^ (val m) * (p₀ * t) := by rw [ht]
          _ = p₀ ^ (val m + 1) * t := by rw [pow_succ, mul_assoc]
      have hle : val m + 1 ≤ m.factorization p₀ :=
        (hp₀.pow_dvd_iff_le_factorization hm_ne).mp hdvd_succ
      dsimp [val] at hle
      omega
    have hcop : ∀ m ∈ S, Nat.Coprime (p₀ ^ (val m)) (rem m) := by
      intro m hm
      exact ((hp₀.coprime_iff_not_dvd).mpr (hnot_dvd m hm)).pow_left (val m)
    have hrem_pf : ∀ m ∈ S, ∀ p ∈ (rem m).primeFactors, p ∈ P' := by
      intro m hm p hp
      obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hp_dvd_m : p ∣ m := dvd_trans hp_dvd ⟨p₀ ^ (val m), by rw [mul_comm, hmul_eq m hm]⟩
      have hp_mem_m : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_m, Nat.ne_of_gt (hS m hm).1⟩
      have hp_ins : p ∈ insert p₀ P' := (hS m hm).2 p hp_mem_m
      rcases Finset.mem_insert.mp hp_ins with rfl | hp'
      · exact absurd hp_dvd (hnot_dvd m hm)
      · exact hp'
    have hfiber : ∑ m ∈ S, f m = ∑ e ∈ E, ∑ m ∈ S.filter (fun m => val m = e), f m := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem val hm) _
    have hstep : ∀ e ∈ E,
        ∑ m ∈ S.filter (fun m => val m = e), f m ≤
          f (p₀ ^ e) * ∏ p ∈ P', (∑' k : ℕ, f (p ^ k)) := by
      intro e _
      set Se := S.filter (fun m => val m = e)
      have hsum_Se : ∑ m ∈ Se, f m = f (p₀ ^ e) * ∑ n ∈ Se.image rem, f n := by
        have h1 : ∑ m ∈ Se, f m = ∑ m ∈ Se, f (p₀ ^ e) * f (rem m) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
          have hval : val m = e := (Finset.mem_filter.mp hm).2
          calc
            f m = f (p₀ ^ (val m) * rem m) := by rw [hmul_eq m hmS]
            _ = f (p₀ ^ (val m)) * f (rem m) :=
              hf_mul _ _ (pow_pos hp₀.pos _) (hrem_pos m hmS) (hcop m hmS)
            _ = f (p₀ ^ e) * f (rem m) := by rw [hval]
        have h2 : ∑ n ∈ Se.image rem, f n = ∑ m ∈ Se, f (rem m) := by
          refine Finset.sum_image fun m₁ hm₁ m₂ hm₂ hrem_eq => ?_
          have hm₁S : m₁ ∈ S := (Finset.mem_filter.mp hm₁).1
          have hm₂S : m₂ ∈ S := (Finset.mem_filter.mp hm₂).1
          have hv₁ : val m₁ = e := (Finset.mem_filter.mp hm₁).2
          have hv₂ : val m₂ = e := (Finset.mem_filter.mp hm₂).2
          calc
            m₁ = p₀ ^ (val m₁) * rem m₁ := (hmul_eq m₁ hm₁S).symm
            _ = p₀ ^ e * rem m₂ := by rw [hv₁, hrem_eq]
            _ = p₀ ^ (val m₂) * rem m₂ := by rw [hv₂]
            _ = m₂ := hmul_eq m₂ hm₂S
        rw [h1, ← Finset.mul_sum, h2]
      have hSe_rem : ∀ n ∈ Se.image rem, 0 < n ∧ ∀ p ∈ n.primeFactors, p ∈ P' := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
        have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
        exact ⟨hrem_pos m hmS, hrem_pf m hmS⟩
      rw [hsum_Se]
      exact mul_le_mul_of_nonneg_left (ih hP' hf_sum' (Se.image rem) hSe_rem)
        (hf_nonneg (p₀ ^ e) (pow_pos hp₀.pos e))
    have hprod_nonneg : 0 ≤ ∏ p ∈ P', (∑' k : ℕ, f (p ^ k)) :=
      Finset.prod_nonneg fun p hp =>
        tsum_nonneg fun k => hf_nonneg (p ^ k) (pow_pos (hP' p hp).pos k)
    have hE_le : ∑ e ∈ E, f (p₀ ^ e) ≤ ∑' e : ℕ, f (p₀ ^ e) :=
      hf_sum_p₀.sum_le_tsum E (fun e _ => hf_nonneg (p₀ ^ e) (pow_pos hp₀.pos e))
    calc
      ∑ m ∈ S, f m = ∑ e ∈ E, ∑ m ∈ S.filter (fun m => val m = e), f m := hfiber
      _ ≤ ∑ e ∈ E, f (p₀ ^ e) * ∏ p ∈ P', (∑' k : ℕ, f (p ^ k)) := Finset.sum_le_sum hstep
      _ = (∑ e ∈ E, f (p₀ ^ e)) * ∏ p ∈ P', (∑' k : ℕ, f (p ^ k)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' e : ℕ, f (p₀ ^ e)) * ∏ p ∈ P', (∑' k : ℕ, f (p ^ k)) :=
        mul_le_mul_of_nonneg_right hE_le hprod_nonneg
      _ = ∏ p ∈ insert p₀ P', (∑' e : ℕ, f (p ^ e)) := by rw [Finset.prod_insert hp₀_not_mem]

theorem rankin_smooth_count (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∀ α : ℝ, 0 < α → ∀ S : Finset ℕ,
      (∀ m ∈ S, 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P) →
      ∑ m ∈ S, (m : ℝ) ^ (-α) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-α))⁻¹) ∧
    (∀ α : ℝ, 0 < α → ∀ X : ℝ, 1 ≤ X →
      (((Finset.Icc 1 (Nat.floor X)).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ P)).card : ℝ) ≤
        X ^ α * (∏ p ∈ P, (1 - (p : ℝ) ^ (-α))⁻¹)) ∧
    (∀ f : ℕ → ℝ,
      (∀ m : ℕ, 0 < m → 0 ≤ f m) →
      f 1 = 1 →
      (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
      (∀ p ∈ P, Summable (fun e : ℕ => f (p ^ e))) →
      ∀ S : Finset ℕ, (∀ m ∈ S, 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P) →
      ∑ m ∈ S, f m ≤ ∏ p ∈ P, (∑' e : ℕ, f (p ^ e))) := by
  have hpart3 : ∀ f : ℕ → ℝ,
      (∀ m : ℕ, 0 < m → 0 ≤ f m) →
      f 1 = 1 →
      (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
      (∀ p ∈ P, Summable (fun e : ℕ => f (p ^ e))) →
      ∀ S : Finset ℕ, (∀ m ∈ S, 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P) →
      ∑ m ∈ S, f m ≤ ∏ p ∈ P, (∑' e : ℕ, f (p ^ e)) :=
    fun f h1 h2 h3 h4 S hS => sum_mult_le_prod_tsum P hP f h1 h2 h3 h4 S hS
  have hpart1 : ∀ α : ℝ, 0 < α → ∀ S : Finset ℕ,
      (∀ m ∈ S, 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P) →
      ∑ m ∈ S, (m : ℝ) ^ (-α) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-α))⁻¹ := by
    intro α hα S hS
    have hrpow_pow : ∀ (p e : ℕ), ((p ^ e : ℕ) : ℝ) ^ (-α) = ((p : ℝ) ^ (-α)) ^ e := by
      intro p e
      calc
        ((p ^ e : ℕ) : ℝ) ^ (-α) = ((p : ℝ) ^ e) ^ (-α) := by rw [Nat.cast_pow]
        _ = ((p : ℝ) ^ (e : ℝ)) ^ (-α) := by rw [Real.rpow_natCast]
        _ = (p : ℝ) ^ ((e : ℝ) * (-α)) := (Real.rpow_mul (Nat.cast_nonneg p) (e : ℝ) (-α)).symm
        _ = (p : ℝ) ^ ((-α) * (e : ℝ)) := by rw [mul_comm]
        _ = ((p : ℝ) ^ (-α)) ^ (e : ℝ) := Real.rpow_mul (Nat.cast_nonneg p) (-α) (e : ℝ)
        _ = ((p : ℝ) ^ (-α)) ^ e := Real.rpow_natCast _ e
    have hr_lt_one : ∀ p ∈ P, (p : ℝ) ^ (-α) < 1 := by
      intro p hp
      have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (hP p hp).one_lt
      rw [Real.rpow_neg (Nat.cast_nonneg p)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hα)
    have hsumm : ∀ p ∈ P, Summable (fun e : ℕ => ((p ^ e : ℕ) : ℝ) ^ (-α)) := by
      intro p hp
      simp_rw [hrpow_pow]
      exact summable_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) (-α))
        (hr_lt_one p hp)
    have hmain := hpart3 (fun m => (m : ℝ) ^ (-α))
      (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) (-α))
      (by simp)
      (fun a b _ _ _ => by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)])
      hsumm S hS
    refine hmain.trans_eq ?_
    refine Finset.prod_congr rfl fun p hp => ?_
    simp_rw [hrpow_pow]
    exact tsum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) (-α)) (hr_lt_one p hp)
  have hpart2 : ∀ α : ℝ, 0 < α → ∀ X : ℝ, 1 ≤ X →
      (((Finset.Icc 1 (Nat.floor X)).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ P)).card : ℝ) ≤
        X ^ α * (∏ p ∈ P, (1 - (p : ℝ) ^ (-α))⁻¹) := by
    intro α hα X hX
    set S := (Finset.Icc 1 (Nat.floor X)).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ P)
    have hS : ∀ m ∈ S, 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P := by
      intro m hm
      obtain ⟨hm_icc, hm_pf⟩ := Finset.mem_filter.mp hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_icc).1
      exact ⟨by omega, hm_pf⟩
    have hcard_le : (S.card : ℝ) ≤ X ^ α * ∑ m ∈ S, (m : ℝ) ^ (-α) := by
      calc
        (S.card : ℝ) = ∑ _m ∈ S, (1 : ℝ) := by simp
        _ ≤ ∑ m ∈ S, X ^ α * (m : ℝ) ^ (-α) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_icc := (Finset.mem_filter.mp hm).1
          have hm_pos : 0 < m := by
            have := (Finset.mem_Icc.mp hm_icc).1
            omega
          have hm_le_X : (m : ℝ) ≤ X :=
            (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp (Finset.mem_Icc.mp hm_icc).2
          have hm_rpow_le : (m : ℝ) ^ α ≤ X ^ α :=
            Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_X hα.le
          have hmul_one : (m : ℝ) ^ α * (m : ℝ) ^ (-α) = 1 := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hm_pos), add_neg_cancel, Real.rpow_zero]
          calc
            (1 : ℝ) = (m : ℝ) ^ α * (m : ℝ) ^ (-α) := hmul_one.symm
            _ ≤ X ^ α * (m : ℝ) ^ (-α) :=
              mul_le_mul_of_nonneg_right hm_rpow_le (Real.rpow_nonneg (Nat.cast_nonneg m) (-α))
        _ = X ^ α * ∑ m ∈ S, (m : ℝ) ^ (-α) := (Finset.mul_sum _ _ _).symm
    exact hcard_le.trans (mul_le_mul_of_nonneg_left (hpart1 α hα S hS)
      (Real.rpow_nonneg (by linarith : 0 ≤ X) α))
  exact ⟨hpart1, hpart2, hpart3⟩

end Cl3SecondMoment
end
