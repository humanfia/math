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

private lemma log_succ_le_harmonic (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hlog : Real.log (((N : ℝ) + 2) / ((N : ℝ) + 1)) ≤
        ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hN2 hN1)
    rw [Real.log_div hN2.ne' hN1.ne'] at hlog
    have hdiff : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 = (1 : ℝ) / ((N : ℝ) + 1) := by
      field_simp
      ring
    rw [hdiff] at hlog
    have hcast : ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    push_cast
    linarith

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have ih' := ih hNpos
      have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hlog : Real.log ((N : ℝ) / ((N : ℝ) + 1)) ≤
          (N : ℝ) / ((N : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hN0 hN1)
      rw [Real.log_div hN0.ne' hN1.ne'] at hlog
      have hdiff : (N : ℝ) / ((N : ℝ) + 1) - 1 = -((1 : ℝ) / ((N : ℝ) + 1)) := by
        field_simp
        ring
      rw [hdiff] at hlog
      push_cast
      linarith

private lemma rpow_neg_half_sum_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
    have hstep : ((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 * Real.sqrt (N : ℝ) := by
      have ha : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hN1
      rw [Real.rpow_neg hN1.le, ← Real.sqrt_eq_rpow, inv_eq_one_div, div_le_iff₀ ha]
      have ha2 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) + 1 := by
        rw [Real.sq_sqrt hN1.le]
        push_cast
        ring
      have hb2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
      nlinarith [sq_nonneg (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ))]
    linarith

private lemma rpow_neg_le_diff {α x : ℝ} (hα : 1 < α) (hx : 0 < x) :
    (x + 1) ^ (-α) ≤ (x ^ (1 - α) - (x + 1) ^ (1 - α)) / (α - 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hp : 0 < α - 1 := by linarith
  set u := x / (x + 1) with hu_def
  have hu : 0 < u := div_pos hx hx1
  have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
  have hexp : 1 + (α - 1) * (1 - u) ≤ u ^ (1 - α) := by
    rw [Real.rpow_def_of_pos hu]
    have h1 : (α - 1) * (1 - u) ≤ Real.log u * (1 - α) := by nlinarith
    have h2 : Real.log u * (1 - α) + 1 ≤ Real.exp (Real.log u * (1 - α)) :=
      Real.add_one_le_exp _
    linarith
  have h1u : 1 - u = (x + 1)⁻¹ := by
    rw [hu_def]
    field_simp
    ring
  have hupow : u ^ (1 - α) = x ^ (1 - α) / (x + 1) ^ (1 - α) :=
    Real.div_rpow hx.le hx1.le (1 - α)
  have hx1pow : 0 < (x + 1) ^ (1 - α) := Real.rpow_pos_of_pos hx1 (1 - α)
  rw [h1u, hupow, le_div_iff₀ hx1pow] at hexp
  have hcomb : (x + 1)⁻¹ * (x + 1) ^ (1 - α) = (x + 1) ^ (-α) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx1]
    congr 1
    ring
  have hexp' : (x + 1) ^ (1 - α) + (α - 1) * (x + 1) ^ (-α) ≤ x ^ (1 - α) := by
    calc (x + 1) ^ (1 - α) + (α - 1) * (x + 1) ^ (-α)
        = (x + 1) ^ (1 - α) + (α - 1) * ((x + 1)⁻¹ * (x + 1) ^ (1 - α)) := by rw [hcomb]
      _ = (1 + (α - 1) * (x + 1)⁻¹) * (x + 1) ^ (1 - α) := by ring
      _ ≤ x ^ (1 - α) := hexp
  rw [le_div_iff₀ hp]
  linarith

private lemma rpow_tail_sum_range_succ {α : ℝ} (hα : 1 < α) {M : ℕ} (hM : 1 ≤ M) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), ((M + k : ℕ) : ℝ) ^ (-α) ≤
      (M : ℝ) ^ (-α) + ((M : ℝ) ^ (1 - α) - ((M + K : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hx : (0 : ℝ) < ((M + K : ℕ) : ℝ) := by positivity
    have hstep := rpow_neg_le_diff hα hx
    have hcast : ((M + (K + 1) : ℕ) : ℝ) = ((M + K : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast]
    have hadd :
        ((M : ℝ) ^ (1 - α) - ((M + K : ℕ) : ℝ) ^ (1 - α)) / (α - 1) +
        (((M + K : ℕ) : ℝ) ^ (1 - α) - (((M + K : ℕ) : ℝ) + 1) ^ (1 - α)) / (α - 1) =
        ((M : ℝ) ^ (1 - α) - (((M + K : ℕ) : ℝ) + 1) ^ (1 - α)) / (α - 1) := by
      ring
    linarith

private lemma sum_Icc_divisors_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ m.divisors, f m =
      ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / d), f (d * q) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p => ⟨p.2, p.1 / p.2⟩)
    (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hm1, hmN⟩, ⟨hdvd, _⟩⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hd_le_m : d ≤ m := Nat.le_of_dvd (by omega) hdvd
    have hq_pos : 1 ≤ m / d := Nat.div_pos hd_le_m hd_pos
    have hq_le : m / d ≤ N / d := Nat.div_le_div_right hmN
    exact ⟨⟨hd_pos, le_trans hd_le_m hmN⟩, ⟨hq_pos, hq_le⟩⟩
  · intro ⟨d, q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hd1, hdN⟩, ⟨hq1, hqN⟩⟩
    have hmul_pos : 1 ≤ d * q := Nat.mul_pos (by omega) (by omega)
    have hmul_le : d * q ≤ N :=
      le_trans (Nat.mul_le_mul_left d hqN) (Nat.mul_div_le N d)
    exact ⟨⟨hmul_pos, hmul_le⟩, ⟨dvd_mul_right d q, by omega⟩⟩
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]
  · intro ⟨d, q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    dsimp only
    rw [Nat.mul_div_cancel_left q (by omega)]
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]

theorem harmonic_and_power_sum_bounds :
    (∀ X : ℝ, 1 ≤ X →
      Real.log X < (∑ n ∈ Finset.Icc 1 (Nat.floor X), (1 : ℝ) / (n : ℝ)) ∧
      (∑ n ∈ Finset.Icc 1 (Nat.floor X), (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log X) ∧
    (∀ X : ℝ, 1 ≤ X →
      (∑ m ∈ Finset.Icc 1 (Nat.floor X), (m : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 2 * Real.sqrt X) ∧
    (∀ α : ℝ, 1 < α →
      Summable (fun m : ℕ => (m : ℝ) ^ (-α)) ∧
      (∀ Y : ℝ, 1 ≤ Y →
        (∑' (m : {n : ℕ // Y < (n : ℝ)}), (m.1 : ℝ) ^ (-α)) ≤
          (α / (α - 1)) * Y ^ (1 - α))) ∧
    (∀ X : ℝ, 1 ≤ X →
      (∑ m ∈ Finset.Icc 1 (Nat.floor X), (tau m : ℝ)) ≤ X * (1 + Real.log X) ∧
      (∑ m ∈ Finset.Icc 1 (Nat.floor X), (tau m : ℝ) / (m : ℝ)) ≤ (1 + Real.log X) ^ 2) := by
  have h_part1 : ∀ X : ℝ, 1 ≤ X →
      Real.log X < (∑ n ∈ Finset.Icc 1 (Nat.floor X), (1 : ℝ) / (n : ℝ)) ∧
      (∑ n ∈ Finset.Icc 1 (Nat.floor X), (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log X := by
    intro X hX
    have hX0 : 0 < X := by linarith
    have hN1 : 1 ≤ Nat.floor X := Nat.le_floor (by simpa using hX)
    have hN_le : (Nat.floor X : ℝ) ≤ X := Nat.floor_le hX0.le
    have hX_lt : X < (Nat.floor X : ℝ) + 1 := Nat.lt_floor_add_one X
    constructor
    · exact lt_of_lt_of_le (Real.log_lt_log hX0 hX_lt) (log_succ_le_harmonic (Nat.floor X))
    · have hNpos : (0 : ℝ) < (Nat.floor X : ℝ) := Nat.cast_pos.mpr hN1
      calc ∑ n ∈ Finset.Icc 1 (Nat.floor X), (1 : ℝ) / (n : ℝ)
          ≤ 1 + Real.log (Nat.floor X : ℝ) := harmonic_le_one_add_log (Nat.floor X) hN1
        _ ≤ 1 + Real.log X := by linarith [Real.log_le_log hNpos hN_le]
  refine ⟨h_part1, ?_, ?_, ?_⟩
  · intro X hX
    have hN_le : (Nat.floor X : ℝ) ≤ X := Nat.floor_le (by linarith)
    calc ∑ m ∈ Finset.Icc 1 (Nat.floor X), (m : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ 2 * Real.sqrt (Nat.floor X : ℝ) := rpow_neg_half_sum_le (Nat.floor X)
      _ ≤ 2 * Real.sqrt X := by linarith [Real.sqrt_le_sqrt hN_le]
  · intro α hα
    have h_summ : Summable (fun m : ℕ => (m : ℝ) ^ (-α)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine ⟨h_summ, fun Y hY => ?_⟩
    set M := Nat.floor Y + 1 with hM_def
    have hM1 : 1 ≤ M := by omega
    have hYM : Y < (M : ℝ) := by
      rw [hM_def]
      push_cast
      exact Nat.lt_floor_add_one Y
    have hlt_iff : ∀ n : ℕ, Y < (n : ℝ) ↔ M ≤ n := by
      intro n
      rw [← Nat.floor_lt (by linarith : (0 : ℝ) ≤ Y)]
      omega
    let e : ℕ ≃ {n : ℕ // Y < (n : ℝ)} :=
      { toFun := fun k => ⟨M + k, (hlt_iff (M + k)).mpr (Nat.le_add_right M k)⟩
        invFun := fun m => m.1 - M
        left_inv := fun k => by dsimp only; omega
        right_inv := fun m => by
          ext
          dsimp only
          have hm : M ≤ m.1 := (hlt_iff m.1).mp m.2
          omega }
    have htsum_eq :
        (∑' (m : {n : ℕ // Y < (n : ℝ)}), (m.1 : ℝ) ^ (-α)) =
          ∑' k : ℕ, ((M + k : ℕ) : ℝ) ^ (-α) := by
      rw [← e.tsum_eq]
      rfl
    have h_summ_shift : Summable (fun k : ℕ => ((M + k : ℕ) : ℝ) ^ (-α)) :=
      ((summable_nat_add_iff M).mpr h_summ).congr (fun k => by rw [add_comm])
    have hbound : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, ((M + k : ℕ) : ℝ) ^ (-α) ≤
          (α / (α - 1)) * Y ^ (1 - α) := by
      intro n
      have hYpos : 0 < Y := by linarith
      have hα1 : 0 < α - 1 := by linarith
      cases n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        positivity
      | succ K =>
        have h1 := rpow_tail_sum_range_succ hα hM1 K
        have hMK_nonneg : 0 ≤ ((M + K : ℕ) : ℝ) ^ (1 - α) :=
          Real.rpow_nonneg (Nat.cast_nonneg _) _
        have h2 : (M : ℝ) ^ (-α) ≤ Y ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hYpos hYM.le (by linarith)
        have h3 : (M : ℝ) ^ (1 - α) ≤ Y ^ (1 - α) :=
          Real.rpow_le_rpow_of_nonpos hYpos hYM.le (by linarith)
        have h4 : Y ^ (-α) ≤ Y ^ (1 - α) :=
          Real.rpow_le_rpow_of_exponent_le hY (by linarith)
        have h5 : (M : ℝ) ^ (1 - α) - ((M + K : ℕ) : ℝ) ^ (1 - α) ≤ Y ^ (1 - α) := by
          linarith
        have h6 : ((M : ℝ) ^ (1 - α) - ((M + K : ℕ) : ℝ) ^ (1 - α)) / (α - 1) ≤
            Y ^ (1 - α) / (α - 1) :=
          div_le_div_of_nonneg_right h5 hα1.le
        have h7 : Y ^ (1 - α) + Y ^ (1 - α) / (α - 1) =
            (α / (α - 1)) * Y ^ (1 - α) := by
          field_simp
          ring
        linarith
    rw [htsum_eq]
    exact le_of_tendsto h_summ_shift.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hbound)
  · intro X hX
    set N := Nat.floor X
    have hN_le : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
    have h_harm : ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log X :=
      (h_part1 X hX).2
    constructor
    · have heq : ∑ m ∈ Finset.Icc 1 N, (tau m : ℝ) =
          ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
        have h := sum_Icc_divisors_eq N (fun _ => (1 : ℝ))
        simpa [tau, Nat.card_Icc] using h
      rw [heq]
      calc ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)
          ≤ ∑ d ∈ Finset.Icc 1 N, (X * ((1 : ℝ) / (d : ℝ))) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : (0 : ℝ) < (d : ℝ) :=
              Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
            calc ((N / d : ℕ) : ℝ)
                ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
              _ ≤ X / (d : ℝ) := div_le_div_of_nonneg_right hN_le hd_pos.le
              _ = X * ((1 : ℝ) / (d : ℝ)) := by ring
        _ = X * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ X * (1 + Real.log X) := mul_le_mul_of_nonneg_left h_harm (by linarith)
    · have heq : ∑ m ∈ Finset.Icc 1 N, (tau m : ℝ) / (m : ℝ) =
          ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / d),
            ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
        have h := sum_Icc_divisors_eq N (fun m => (1 : ℝ) / (m : ℝ))
        have hlhs : ∑ m ∈ Finset.Icc 1 N, ∑ _d ∈ m.divisors, (1 : ℝ) / (m : ℝ) =
            ∑ m ∈ Finset.Icc 1 N, (tau m : ℝ) / (m : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [tau, div_eq_mul_inv]
        rw [← hlhs, h]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun q _ => ?_
        push_cast
        ring
      rw [heq]
      calc ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 (N / d),
              ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (q : ℝ))
          ≤ ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ Finset.Icc 1 N,
              ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / (q : ℝ)) := by
            refine Finset.sum_le_sum fun d _ => ?_
            refine Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self N d))
              (fun q _ _ => by positivity)
        _ = (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
        _ ≤ (1 + Real.log X) ^ 2 := by
            have hnonneg : 0 ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) :=
              Finset.sum_nonneg fun d _ => by positivity
            nlinarith

end Cl3SecondMoment
end
