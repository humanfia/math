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
import Formal.Cl3DhN2Lattice.L_zeta_moebius

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma abs_moebius_le_one (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    push_cast
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    simp

private lemma totient_div_eq_sum_moebius (s : ℕ) (hs : 1 ≤ s) :
    (Nat.totient s : ℝ) / (s : ℝ) =
      Finset.sum s.divisorsAntidiagonal
        (fun x => (ArithmeticFunction.moebius x.1 : ℝ) / (x.1 : ℝ)) := by
  let f : ArithmeticFunction ℤ := ⟨fun n => (Nat.totient n : ℤ), by simp⟩
  let g : ArithmeticFunction ℤ := ⟨fun n => (n : ℤ), by simp⟩
  have hfg : f * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = g := by
    ext n
    rw [ArithmeticFunction.mul_apply]
    have hsum :
        Finset.sum n.divisorsAntidiagonal
          (fun x => f x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
        Finset.sum n.divisorsAntidiagonal (fun x => (Nat.totient x.1 : ℤ)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have hx2 : x.2 ≠ 0 := by
        intro h0
        apply hx.2
        rw [← hx.1, h0, mul_zero]
      simp [f, ArithmeticFunction.zeta_apply, hx2]
    rw [hsum, Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.totient d : ℤ))]
    change Finset.sum n.divisors (fun d => ((Nat.totient d : ℕ) : ℤ)) = (n : ℤ)
    rw [← Nat.cast_sum, Nat.sum_totient]
  have hmg : ArithmeticFunction.moebius * g = f := by
    calc ArithmeticFunction.moebius * g
        = ArithmeticFunction.moebius * (f * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) := by
          rw [hfg]
      _ = f * (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) := by
          ring
      _ = f * 1 := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
      _ = f := mul_one f
  have hs_int :
      Finset.sum s.divisorsAntidiagonal
        (fun x => ArithmeticFunction.moebius x.1 * (x.2 : ℤ)) = (Nat.totient s : ℤ) := by
    have h := congr_arg (fun h : ArithmeticFunction ℤ => h s) hmg
    rw [ArithmeticFunction.mul_apply] at h
    exact h
  have hs_real :
      (Nat.totient s : ℝ) =
        Finset.sum s.divisorsAntidiagonal
          (fun x => (ArithmeticFunction.moebius x.1 : ℝ) * (x.2 : ℝ)) := by
    have h := congr_arg (Int.cast : ℤ → ℝ) hs_int.symm
    push_cast at h
    exact h
  rw [hs_real, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  have hx_mul : (x.1 : ℝ) * (x.2 : ℝ) = (s : ℝ) := by exact_mod_cast hx.1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hx2_ne : (x.2 : ℝ) ≠ 0 := by
    intro h0
    have : (s : ℝ) = 0 := by rw [← hx_mul, h0, mul_zero]
    linarith
  rw [← hx_mul, mul_div_mul_right _ _ hx2_ne]

private lemma sum_totient_div_eq_sum_moebius_floor (N : ℕ) :
    Finset.sum (Finset.Icc 1 N) (fun s => (Nat.totient s : ℝ) / (s : ℝ)) =
      Finset.sum (Finset.Icc 1 N) (fun d =>
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * ((N / d : ℕ) : ℝ)) := by
  have hlhs :
      Finset.sum (Finset.Icc 1 N) (fun s => (Nat.totient s : ℝ) / (s : ℝ)) =
        Finset.sum ((Finset.Icc 1 N).sigma Nat.divisorsAntidiagonal)
          (fun p => (ArithmeticFunction.moebius p.2.1 : ℝ) / (p.2.1 : ℝ)) := by
    rw [Finset.sum_sigma]
    dsimp only
    exact Finset.sum_congr rfl fun s hs =>
      totient_div_eq_sum_moebius s (Finset.mem_Icc.mp hs).1
  have hrhs :
      Finset.sum (Finset.Icc 1 N) (fun d =>
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * ((N / d : ℕ) : ℝ)) =
        Finset.sum ((Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)))
          (fun p => (ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ)) := by
    rw [Finset.sum_sigma]
    dsimp only
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ => (⟨p.2.1, p.2.2⟩ : Σ _ : ℕ, ℕ)) ?hi ?i_inj ?i_surj ?h
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp ⊢
    obtain ⟨⟨hs1, hsN⟩, hmul, hs0⟩ := hp
    have hd_pos : 1 ≤ p.2.1 := Nat.pos_of_ne_zero fun h0 => hs0 (by rw [← hmul, h0, zero_mul])
    have hk_pos : 1 ≤ p.2.2 := Nat.pos_of_ne_zero fun h0 => hs0 (by rw [← hmul, h0, mul_zero])
    refine ⟨⟨hd_pos, ?_⟩, ⟨hk_pos, ?_⟩⟩
    · calc p.2.1 = p.2.1 * 1 := (mul_one _).symm
        _ ≤ p.2.1 * p.2.2 := Nat.mul_le_mul_left _ hk_pos
        _ = p.1 := hmul
        _ ≤ N := hsN
    · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; exact hsN)
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
    rcases p₁ with ⟨s₁, d₁, k₁⟩
    rcases p₂ with ⟨s₂, d₂, k₂⟩
    dsimp only at heq hp₁ hp₂
    obtain ⟨hd, hk⟩ := Sigma.mk.inj heq
    have hk' : k₁ = k₂ := eq_of_heq hk
    subst hd
    subst hk'
    have hs : s₁ = s₂ := hp₁.2.1.symm.trans hp₂.2.1
    subst hs
    rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    obtain ⟨⟨hd1, _⟩, ⟨hk1, hkN⟩⟩ := hq
    refine ⟨⟨q.1 * q.2, (q.1, q.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    have hmul_le : q.1 * q.2 ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd1).mp hkN
    have hmul_pos : 1 ≤ q.1 * q.2 := Nat.mul_pos hd1 hk1
    exact ⟨⟨hmul_pos, hmul_le⟩, trivial, Nat.ne_of_gt hmul_pos⟩
  · intro p _
    rfl

private lemma floor_div_nat (t : ℝ) (ht : 0 ≤ t) (d : ℕ) (hd : 1 ≤ d) :
    Nat.floor t / d = Nat.floor (t / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  symm
  rw [Nat.floor_eq_iff (div_nonneg ht hd_pos.le)]
  constructor
  · rw [le_div_iff₀ hd_pos]
    have h1 : (Nat.floor t / d) * d ≤ Nat.floor t := Nat.div_mul_le_self (Nat.floor t) d
    have h2 : ((Nat.floor t / d : ℕ) : ℝ) * (d : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le ht)
  · rw [div_lt_iff₀ hd_pos]
    have hdm := Nat.div_add_mod (Nat.floor t) d
    have hml := Nat.mod_lt (Nat.floor t) (by omega : 0 < d)
    have h1 : Nat.floor t + 1 ≤ (Nat.floor t / d + 1) * d := by nlinarith
    have h2 : (Nat.floor t : ℝ) + 1 ≤ ((Nat.floor t / d : ℕ) + 1 : ℝ) * (d : ℝ) := by
      exact_mod_cast h1
    exact (Nat.lt_floor_add_one t).trans_le h2

theorem sum_totient_div_asymp :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 0 ≤ t →
      |Finset.sum (Finset.Icc 1 (Nat.floor t)) (fun s => (Nat.totient s : ℝ) / (s : ℝ)) -
        (6 / Real.pi ^ 2) * t| ≤ C₁ * Real.log (2 + t)) ∧
    Finset.sum (Finset.Icc 1 (Nat.floor (0 : ℝ))) (fun s => (Nat.totient s : ℝ) / (s : ℝ)) -
      (6 / Real.pi ^ 2) * 0 = 0 := by
  constructor
  · refine ⟨7, by norm_num, fun t ht => ?_⟩
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
      rw [Real.log_inv] at h
      linarith
    have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (2 + t) :=
      hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
    by_cases ht1 : t < 1
    · have hfl : Nat.floor t = 0 := Nat.floor_eq_zero.mpr ht1
      rw [hfl]
      simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      have hpi : 6 / Real.pi ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [Real.pi_gt_three]
      nlinarith
    · have ht1 : 1 ≤ t := not_lt.mp ht1
      set N := Nat.floor t
      let f : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
      let r : ℕ → ℝ := fun d => t / (d : ℝ) - (Nat.floor (t / (d : ℝ)) : ℝ)
      have hdecomp :
          Finset.sum (Finset.Icc 1 N) (fun s => (Nat.totient s : ℝ) / (s : ℝ)) -
            (6 / Real.pi ^ 2) * t =
          t * (Finset.sum (Finset.Icc 1 N) f - 6 / Real.pi ^ 2) -
            Finset.sum (Finset.Icc 1 N)
              (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * r d) := by
        rw [sum_totient_div_eq_sum_moebius_floor N]
        have hterm :
            Finset.sum (Finset.Icc 1 N) (fun d =>
                (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * ((N / d : ℕ) : ℝ)) =
              t * Finset.sum (Finset.Icc 1 N) f -
                Finset.sum (Finset.Icc 1 N)
                  (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * r d) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [floor_div_nat t ht d (Finset.mem_Icc.mp hd).1]
          dsimp only [f, r]
          ring
        rw [hterm]
        ring
      have hmoeb : HasSum f (6 / Real.pi ^ 2) := hasSum_moebius_div_sq.1.1
      have htail_sum : Summable (fun d : {d : ℕ // t < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) :=
        (hasSum_moebius_div_sq.2.2.2.1 t ht1).1.1
      have htail_le : tsum (fun d : {d : ℕ // t < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) ≤ 2 / t :=
        (hasSum_moebius_div_sq.2.2.2.1 t ht1).1.2
      have hharm : Finset.sum (Finset.Icc 1 N) (fun d : ℕ => 1 / (d : ℝ)) ≤ 1 + Real.log t :=
        hasSum_moebius_div_sq.2.2.2.2 t ht1
      have hsum_range :
          Finset.sum (Finset.range (N + 1)) f = Finset.sum (Finset.Icc 1 N) f := by
        have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hset, Finset.sum_insert (by simp)]
        simp [f]
      have hsplit := hmoeb.summable.sum_add_tsum_compl (s := Finset.range (N + 1))
      rw [hmoeb.tsum_eq, hsum_range] at hsplit
      let e : {d : ℕ // t < (d : ℝ)} ≃ {d : ℕ // d ∉ (Finset.range (N + 1) : Set ℕ)} :=
        Equiv.subtypeEquivRight fun d => by
          simp only [Finset.mem_coe, Finset.mem_range, not_lt, N]
          constructor
          · intro hlt
            have := (Nat.floor_lt ht).mpr hlt
            omega
          · intro hle
            exact (Nat.floor_lt ht).mp (by omega)
      have htsum_eq :
          tsum (fun d : {d : ℕ // t < (d : ℝ)} => f d.val) =
            tsum (fun x : {d : ℕ // d ∉ (Finset.range (N + 1) : Set ℕ)} => f x.val) :=
        e.tsum_eq (fun x => f x.val)
      have hdiff :
          Finset.sum (Finset.Icc 1 N) f - 6 / Real.pi ^ 2 =
            -tsum (fun d : {d : ℕ // t < (d : ℝ)} => f d.val) := by
        change Finset.sum (Finset.Icc 1 N) f +
          tsum (fun x : {d : ℕ // d ∉ (Finset.range (N + 1) : Set ℕ)} => f x.val) =
          6 / Real.pi ^ 2 at hsplit
        linarith [htsum_eq]
      have hf_norm_le :
          ∀ d : {d : ℕ // t < (d : ℝ)}, ‖f d.val‖ ≤ 1 / (d.val : ℝ) ^ 2 := by
        intro d
        rw [Real.norm_eq_abs]
        dsimp only [f]
        have hsq_abs : |(d.val : ℝ) ^ 2| = (d.val : ℝ) ^ 2 := abs_of_nonneg (sq_nonneg _)
        rw [abs_div, hsq_abs]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one d.val) (sq_nonneg _)
      have hf_norm_sum :
          Summable (fun d : {d : ℕ // t < (d : ℝ)} => ‖f d.val‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf_norm_le htail_sum
      have hterm1 :
          |t * (Finset.sum (Finset.Icc 1 N) f - 6 / Real.pi ^ 2)| ≤ 2 := by
        rw [hdiff, abs_mul, abs_of_nonneg ht, abs_neg]
        have htail_abs :
            |tsum (fun d : {d : ℕ // t < (d : ℝ)} => f d.val)| ≤ 2 / t := by
          calc |tsum (fun d : {d : ℕ // t < (d : ℝ)} => f d.val)|
              = ‖tsum (fun d : {d : ℕ // t < (d : ℝ)} => f d.val)‖ := (Real.norm_eq_abs _).symm
            _ ≤ tsum (fun d : {d : ℕ // t < (d : ℝ)} => ‖f d.val‖) :=
                norm_tsum_le_tsum_norm hf_norm_sum
            _ ≤ tsum (fun d : {d : ℕ // t < (d : ℝ)} => 1 / (d.val : ℝ) ^ 2) :=
                hasSum_le hf_norm_le hf_norm_sum.hasSum htail_sum.hasSum
            _ ≤ 2 / t := htail_le
        calc t * |tsum (fun d : {d : ℕ // t < (d : ℝ)} => f d.val)|
            ≤ t * (2 / t) := mul_le_mul_of_nonneg_left htail_abs ht
          _ = 2 := mul_div_cancel₀ 2 (by linarith)
      have hterm2 :
          |Finset.sum (Finset.Icc 1 N)
            (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * r d)| ≤
            1 + Real.log t := by
        calc |Finset.sum (Finset.Icc 1 N)
                (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * r d)|
            ≤ Finset.sum (Finset.Icc 1 N)
                (fun d => |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * r d|) :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ Finset.sum (Finset.Icc 1 N) (fun d : ℕ => 1 / (d : ℝ)) := by
              refine Finset.sum_le_sum fun d _ => ?_
              have hd_abs : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg d)
              have hr_nonneg : 0 ≤ r d := sub_nonneg.mpr (Nat.floor_le (by positivity))
              have hr_le : r d ≤ 1 := by
                dsimp only [r]
                linarith [Nat.lt_floor_add_one (t / (d : ℝ))]
              rw [abs_mul, abs_div, hd_abs, abs_of_nonneg hr_nonneg]
              have hdiv_le :
                  |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ) ≤ 1 / (d : ℝ) :=
                div_le_div_of_nonneg_right (abs_moebius_le_one d) (Nat.cast_nonneg d)
              calc |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ) * r d
                  ≤ (1 / (d : ℝ)) * 1 :=
                    mul_le_mul hdiv_le hr_le hr_nonneg (by positivity)
                _ = 1 / (d : ℝ) := mul_one _
          _ ≤ 1 + Real.log t := hharm
      have hlog_mono : Real.log t ≤ Real.log (2 + t) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [hdecomp]
      calc |t * (Finset.sum (Finset.Icc 1 N) f - 6 / Real.pi ^ 2) -
              Finset.sum (Finset.Icc 1 N)
                (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * r d)|
          ≤ |t * (Finset.sum (Finset.Icc 1 N) f - 6 / Real.pi ^ 2)| +
              |Finset.sum (Finset.Icc 1 N)
                (fun d => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * r d)| :=
            abs_sub _ _
        _ ≤ 2 + (1 + Real.log t) := add_le_add hterm1 hterm2
        _ ≤ 7 * Real.log (2 + t) := by linarith
  · simp

end Cl3DhN2Lattice
end
