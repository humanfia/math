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
import Formal.Cl3SecondMoment.L1_divisor_bound
import Formal.Cl3SecondMoment.L1_mult_ineq

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def signedIco (Q : ℕ) : Finset ℤ :=
  Finset.Ico (Q : ℤ) (2 * (Q : ℤ)) ∪ Finset.Ioc (-(2 * (Q : ℤ))) (-(Q : ℤ))

private lemma mem_signedIco (Q : ℕ) (q : ℤ) :
    q ∈ signedIco Q ↔ (Q : ℤ) ≤ |q| ∧ |q| < 2 * (Q : ℤ) := by
  simp only [signedIco, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
  rcases le_or_gt 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    omega
  · rw [abs_of_neg hq]
    omega

private lemma card_signedIco (Q : ℕ) : (signedIco Q).card = 2 * Q := by
  have hdisj : Disjoint (Finset.Ico (Q : ℤ) (2 * (Q : ℤ)))
      (Finset.Ioc (-(2 * (Q : ℤ))) (-(Q : ℤ))) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2
    omega
  rw [signedIco, Finset.card_union_of_disjoint hdisj, Int.card_Ico, Int.card_Ioc]
  omega

private lemma card_Ico_dvd_le (V A : ℕ) (hV : 1 ≤ V) (hA : 1 ≤ A) :
    (((Finset.Ico (V : ℤ) (2 * (V : ℤ))).filter (fun v => (A : ℤ) ∣ v)).card : ℝ) ≤
      3 * (V : ℝ) / (A : ℝ) := by
  set Iv := (Finset.Ico (V : ℤ) (2 * (V : ℤ))).filter (fun v => (A : ℤ) ∣ v)
  by_cases hne : Iv.Nonempty
  · set Sk := Iv.image (fun v : ℤ => v.natAbs / A)
    have hmul_div : ∀ v ∈ Iv, A * (v.natAbs / A) = v.natAbs ∧ V ≤ v.natAbs ∧ v.natAbs < 2 * V := by
      intro v hv
      simp only [Iv, Finset.mem_filter, Finset.mem_Ico] at hv
      rcases hv.2 with ⟨k, hk⟩
      have hvn : v.natAbs = A * k.natAbs := by
        rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
      have hdiv : v.natAbs / A = k.natAbs := by
        rw [hvn, Nat.mul_div_cancel_left _ (by omega)]
      refine ⟨by rw [hdiv, hvn], ?_, ?_⟩ <;> omega
    have hinj : Set.InjOn (fun v : ℤ => v.natAbs / A) (Iv : Set ℤ) := by
      intro v1 hv1 v2 hv2 heq
      dsimp only at heq
      have h1 := hmul_div v1 hv1
      have h2 := hmul_div v2 hv2
      have hna : v1.natAbs = v2.natAbs := by
        rw [← h1.1, ← h2.1, heq]
      simp only [Iv, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hv1 hv2
      omega
    have hcard : Iv.card = Sk.card := (Finset.card_image_of_injOn hinj).symm
    have hSk_ne : Sk.Nonempty := hne.image _
    have hSk_prop : ∀ k ∈ Sk, V ≤ A * k ∧ A * k < 2 * V := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
      have h := hmul_div v hv
      omega
    set a := Sk.min' hSk_ne
    set b := Sk.max' hSk_ne
    have ha_mem : a ∈ Sk := Finset.min'_mem Sk hSk_ne
    have hb_mem : b ∈ Sk := Finset.max'_mem Sk hSk_ne
    have hab : a ≤ b := Finset.min'_le Sk b hb_mem
    have ha_prop := hSk_prop a ha_mem
    have hb_prop := hSk_prop b hb_mem
    have hsub : Sk ⊆ Finset.Icc a b := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le Sk k hk, Finset.le_max' Sk k hk⟩
    have hSk_le : Sk.card ≤ (b - a) + 1 := by
      calc Sk.card ≤ (Finset.Icc a b).card := Finset.card_le_card hsub
        _ = b + 1 - a := Nat.card_Icc a b
        _ = (b - a) + 1 := by omega
    have hdiff : A * (b - a) < V := by
      have h1 : A * (b - a) + A * a = A * b := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hab]
      omega
    have hA_lt : A < 2 * V := by
      have ha_pos : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0, mul_zero] at ha_prop
        omega
      have : A * 1 ≤ A * a := Nat.mul_le_mul_left A ha_pos
      omega
    have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
    rw [le_div_iff₀ hA_pos, hcard]
    have h1 : (Sk.card : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 := by exact_mod_cast hSk_le
    have h2 : (A : ℝ) * ((b - a : ℕ) : ℝ) < (V : ℝ) := by exact_mod_cast hdiff
    have h3 : (A : ℝ) < 2 * (V : ℝ) := by exact_mod_cast hA_lt
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    simp only [Nat.cast_zero]
    positivity

private lemma card_signedIco_dvd_le (M A : ℕ) (hM : 1 ≤ M) (hA : 1 ≤ A) :
    (((signedIco M).filter (fun m => (A : ℤ) ∣ m)).card : ℝ) ≤
      6 * (M : ℝ) / (A : ℝ) := by
  set pos := (Finset.Ico (M : ℤ) (2 * (M : ℤ))).filter (fun m => (A : ℤ) ∣ m)
  set neg := (Finset.Ioc (-(2 * (M : ℤ))) (-(M : ℤ))).filter (fun m => (A : ℤ) ∣ m)
  have hneg_le : neg.card ≤ pos.card := by
    apply Finset.card_le_card_of_injOn (fun m : ℤ => -m)
    · intro m hm
      simp only [neg, pos, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hm ⊢
      exact ⟨by omega, dvd_neg.mpr hm.2⟩
    · intro x _ y _ hxy
      exact neg_injective hxy
  have hunion : ((signedIco M).filter (fun m => (A : ℤ) ∣ m)).card ≤ 2 * pos.card := by
    rw [signedIco, Finset.filter_union]
    calc (pos ∪ neg).card ≤ pos.card + neg.card := Finset.card_union_le pos neg
      _ ≤ pos.card + pos.card := Nat.add_le_add_left hneg_le _
      _ = 2 * pos.card := by ring
  have hpos : (pos.card : ℝ) ≤ 3 * (M : ℝ) / (A : ℝ) := card_Ico_dvd_le M A hM hA
  have hcast : (((signedIco M).filter (fun m => (A : ℤ) ∣ m)).card : ℝ) ≤ 2 * (pos.card : ℝ) := by
    exact_mod_cast hunion
  calc (((signedIco M).filter (fun m => (A : ℤ) ∣ m)).card : ℝ)
      ≤ 2 * (pos.card : ℝ) := hcast
    _ ≤ 2 * (3 * (M : ℝ) / (A : ℝ)) := by linarith
    _ = 6 * (M : ℝ) / (A : ℝ) := by ring

private lemma card_signed_triple_factorizations_le (m : ℤ) (hm : m ≠ 0)
    (F : Finset (ℤ × ℤ × ℤ × ℤ)) (v1 : ℤ)
    (hF : ∀ t ∈ F, t.1 = v1 ∧ t.2.1 * t.2.2.1 * t.2.2.2 = m) :
    F.card ≤ 4 * (tau m.natAbs) ^ 2 := by
  set target : Finset (ℕ × Bool × ℕ × Bool) :=
    m.natAbs.divisors ×ˢ ((Finset.univ : Finset Bool) ×ˢ
      (m.natAbs.divisors ×ˢ (Finset.univ : Finset Bool)))
  let f : ℤ × ℤ × ℤ × ℤ → ℕ × Bool × ℕ × Bool :=
    fun t => (t.2.1.natAbs, decide (0 < t.2.1), t.2.2.1.natAbs, decide (0 < t.2.2.1))
  have hm_ne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hcard_le : F.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn f
    · intro t ht
      have hprod := (hF t ht).2
      have hna : m.natAbs = t.2.1.natAbs * t.2.2.1.natAbs * t.2.2.2.natAbs := by
        rw [← hprod, Int.natAbs_mul, Int.natAbs_mul]
      have hd1 : t.2.1.natAbs ∣ m.natAbs :=
        ⟨t.2.2.1.natAbs * t.2.2.2.natAbs, by rw [hna, mul_assoc]⟩
      have hd2 : t.2.2.1.natAbs ∣ m.natAbs :=
        ⟨t.2.1.natAbs * t.2.2.2.natAbs, by rw [hna]; ring⟩
      simp only [target, f, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Nat.mem_divisors,
        true_and, and_true]
      exact ⟨⟨hd1, hm_ne⟩, ⟨hd2, hm_ne⟩⟩
    · intro a ha b hb hfab
      have ha' := hF a ha
      have hb' := hF b hb
      have ha1_ne : a.2.1 ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_mul] at ha'; exact hm ha'.2.symm
      have hb1_ne : b.2.1 ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_mul] at hb'; exact hm hb'.2.symm
      have ha2_ne : a.2.2.1 ≠ 0 := by
        intro h0; rw [h0, mul_zero, zero_mul] at ha'; exact hm ha'.2.symm
      have hb2_ne : b.2.2.1 ≠ 0 := by
        intro h0; rw [h0, mul_zero, zero_mul] at hb'; exact hm hb'.2.symm
      simp only [f, Prod.mk.injEq, decide_eq_decide] at hfab
      have hq2 : a.2.1 = b.2.1 := by omega
      have hq3 : a.2.2.1 = b.2.2.1 := by omega
      have hq4 : a.2.2.2 = b.2.2.2 := by
        have hmul : a.2.1 * a.2.2.1 * a.2.2.2 = a.2.1 * a.2.2.1 * b.2.2.2 := by
          rw [ha'.2, ← hb'.2, hq2, hq3]
        exact mul_left_cancel₀ (mul_ne_zero ha1_ne ha2_ne) hmul
      exact Prod.ext (ha'.1.trans hb'.1.symm) (Prod.ext hq2 (Prod.ext hq3 hq4))
  calc F.card ≤ target.card := hcard_le
    _ = 4 * (tau m.natAbs) ^ 2 := by
      simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_bool, tau]
      ring

theorem box_four_tuple_counts (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ), 2 ≤ B →
      ∀ (V Q2' Q3' Q4' M : ℕ),
        1 ≤ V → 1 ≤ Q2' → 1 ≤ Q3' → 1 ≤ Q4' → 1 ≤ M →
        (V : ℝ) < 2 * B →
        (Q2' : ℝ) < 2 * B →
        (Q3' : ℝ) < 2 * B →
        (Q4' : ℝ) < 2 * B →
        (M : ℝ) < 16 * B ^ 3 →
        ∃ S : Finset (ℤ × ℤ × ℤ × ℤ),
          (∀ v1 q2 q3 q4 : ℤ,
            (v1, q2, q3, q4) ∈ S ↔
              (V : ℤ) ≤ v1 ∧ v1 < 2 * (V : ℤ) ∧
              (Q2' : ℤ) ≤ |q2| ∧ |q2| < 2 * (Q2' : ℤ) ∧
              (Q3' : ℤ) ≤ |q3| ∧ |q3| < 2 * (Q3' : ℤ) ∧
              (Q4' : ℤ) ≤ |q4| ∧ |q4| < 2 * (Q4' : ℤ) ∧
              (M : ℤ) ≤ |q2 * q3 * q4 - v1 ^ 3| ∧
              |q2 * q3 * q4 - v1 ^ 3| < 2 * (M : ℤ)) ∧
          S.card ≤ 8 * V * Q2' * Q3' * Q4' ∧
          (S.card : ℝ) ≤
            C * ((min (V * Q2' * Q3' * Q4') (V * M) : ℕ) : ℝ) * B ^ η ∧
          ∀ (A0 Mbad : ℕ), 1 ≤ A0 → 1 ≤ Mbad →
            ((S.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
                (A0 : ℤ) ∣ t.1 ∧
                (Mbad : ℤ) ∣ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))).card : ℝ) ≤
              C * B ^ η * (((V : ℝ) * (M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))) := by
  obtain ⟨C0, hC0_pos, htau⟩ := tau_le_const_mul_rpow (η / 6) (by positivity)
  set D0 : ℝ := 4 * C0 ^ 2 * (64 : ℝ) ^ (η / 3)
  have hD0_pos : 0 < D0 := by positivity
  refine ⟨max 8 (18 * D0), by positivity, ?_⟩
  intro B hB V Q2' Q3' Q4' M hV hQ2 hQ3 hQ4 hM hVB hQ2B hQ3B hQ4B _hMB
  set C : ℝ := max 8 (18 * D0)
  have hB_pos : (0 : ℝ) < B := by linarith
  let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
    Finset.Ico (V : ℤ) (2 * (V : ℤ)) ×ˢ
      (signedIco Q2' ×ˢ (signedIco Q3' ×ˢ signedIco Q4'))
  let S : Finset (ℤ × ℤ × ℤ × ℤ) :=
    box.filter (fun t =>
      (M : ℤ) ≤ |t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3| ∧
      |t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3| < 2 * (M : ℤ))
  have hS_mem : ∀ v1 q2 q3 q4 : ℤ,
      (v1, q2, q3, q4) ∈ S ↔
        (V : ℤ) ≤ v1 ∧ v1 < 2 * (V : ℤ) ∧
        (Q2' : ℤ) ≤ |q2| ∧ |q2| < 2 * (Q2' : ℤ) ∧
        (Q3' : ℤ) ≤ |q3| ∧ |q3| < 2 * (Q3' : ℤ) ∧
        (Q4' : ℤ) ≤ |q4| ∧ |q4| < 2 * (Q4' : ℤ) ∧
        (M : ℤ) ≤ |q2 * q3 * q4 - v1 ^ 3| ∧
        |q2 * q3 * q4 - v1 ^ 3| < 2 * (M : ℤ) := by
    intro v1 q2 q3 q4
    simp only [S, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, mem_signedIco]
    tauto
  have hS_card_box : S.card ≤ 8 * V * Q2' * Q3' * Q4' := by
    calc S.card ≤ box.card := Finset.card_filter_le _ _
      _ = V * (2 * Q2' * (2 * Q3' * (2 * Q4'))) := by
        simp only [box, Finset.card_product, Int.card_Ico, card_signedIco]
        have hIv : (2 * (V : ℤ) - (V : ℤ)).toNat = V := by omega
        rw [hIv]
      _ = 8 * V * Q2' * Q3' * Q4' := by ring
  have hdiv_bound : ∀ (A0 Mbad : ℕ), 1 ≤ A0 → 1 ≤ Mbad →
      ((S.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
          (A0 : ℤ) ∣ t.1 ∧
          (Mbad : ℤ) ∣ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))).card : ℝ) ≤
        C * B ^ η * (((V : ℝ) * (M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))) := by
    intro A0 Mbad hA0 hMbad
    set T := S.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
      (A0 : ℤ) ∣ t.1 ∧ (Mbad : ℤ) ∣ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3))
    set Iv := (Finset.Ico (V : ℤ) (2 * (V : ℤ))).filter (fun v => (A0 : ℤ) ∣ v)
    set Im := (signedIco M).filter (fun m => (Mbad : ℤ) ∣ m)
    let proj : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ := fun t => (t.1, t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3)
    have hproj_maps : ∀ t ∈ T, proj t ∈ Iv ×ˢ Im := by
      intro t ht
      simp only [T, Finset.mem_filter] at ht
      rcases (hS_mem t.1 t.2.1 t.2.2.1 t.2.2.2).mp ht.1 with
        ⟨hv1_lo, hv1_hi, _, _, _, _, _, _, hm_lo, hm_hi⟩
      simp only [proj, Iv, Im, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico, mem_signedIco]
      exact ⟨⟨⟨hv1_lo, hv1_hi⟩, ht.2.1⟩, ⟨⟨hm_lo, hm_hi⟩, ht.2.2⟩⟩
    have hfib_sum : T.card = ∑ p ∈ Iv ×ˢ Im, (T.filter (fun t => proj t = p)).card :=
      Finset.card_eq_sum_card_fiberwise hproj_maps
    have hfib_le : ∀ p ∈ Iv ×ˢ Im,
        ((T.filter (fun t => proj t = p)).card : ℝ) ≤ D0 * B ^ η := by
      intro p _hp
      set F := T.filter (fun t => proj t = p)
      by_cases hFne : F.Nonempty
      · rcases hFne with ⟨t0, ht0⟩
        simp only [F, T, Finset.mem_filter] at ht0
        rcases (hS_mem t0.1 t0.2.1 t0.2.2.1 t0.2.2.2).mp ht0.1.1 with
          ⟨_, _, hq2_lo, hq2_hi, hq3_lo, hq3_hi, hq4_lo, hq4_hi, _, _⟩
        set m : ℤ := p.2 + p.1 ^ 3
        have ht0_prod : t0.2.1 * t0.2.2.1 * t0.2.2.2 = m := by
          have hp1 : t0.1 = p.1 := congrArg Prod.fst ht0.2
          have hp2 : t0.2.1 * t0.2.2.1 * t0.2.2.2 - t0.1 ^ 3 = p.2 := congrArg Prod.snd ht0.2
          rw [hp1] at hp2
          simp only [m]
          linarith
        have hq2_abs : 1 ≤ t0.2.1.natAbs ∧ (t0.2.1.natAbs : ℝ) < 4 * B := by
          have h1 : (Q2' : ℤ) ≤ (t0.2.1.natAbs : ℤ) ∧ (t0.2.1.natAbs : ℤ) < 2 * (Q2' : ℤ) := by
            simpa [Int.natCast_natAbs] using ⟨hq2_lo, hq2_hi⟩
          refine ⟨by omega, ?_⟩
          have h2 : (t0.2.1.natAbs : ℝ) < 2 * (Q2' : ℝ) := by exact_mod_cast h1.2
          linarith
        have hq3_abs : 1 ≤ t0.2.2.1.natAbs ∧ (t0.2.2.1.natAbs : ℝ) < 4 * B := by
          have h1 : (Q3' : ℤ) ≤ (t0.2.2.1.natAbs : ℤ) ∧ (t0.2.2.1.natAbs : ℤ) < 2 * (Q3' : ℤ) := by
            simpa [Int.natCast_natAbs] using ⟨hq3_lo, hq3_hi⟩
          refine ⟨by omega, ?_⟩
          have h2 : (t0.2.2.1.natAbs : ℝ) < 2 * (Q3' : ℝ) := by exact_mod_cast h1.2
          linarith
        have hq4_abs : 1 ≤ t0.2.2.2.natAbs ∧ (t0.2.2.2.natAbs : ℝ) < 4 * B := by
          have h1 : (Q4' : ℤ) ≤ (t0.2.2.2.natAbs : ℤ) ∧ (t0.2.2.2.natAbs : ℤ) < 2 * (Q4' : ℤ) := by
            simpa [Int.natCast_natAbs] using ⟨hq4_lo, hq4_hi⟩
          refine ⟨by omega, ?_⟩
          have h2 : (t0.2.2.2.natAbs : ℝ) < 2 * (Q4' : ℝ) := by exact_mod_cast h1.2
          linarith
        have hm_na_eq : m.natAbs = t0.2.1.natAbs * t0.2.2.1.natAbs * t0.2.2.2.natAbs := by
          rw [← ht0_prod, Int.natAbs_mul, Int.natAbs_mul]
        have hm_ge1 : 1 ≤ m.natAbs := by
          rw [hm_na_eq]
          exact Nat.mul_pos (Nat.mul_pos hq2_abs.1 hq3_abs.1) hq4_abs.1
        have hm_ne : m ≠ 0 := by
          intro hm0
          rw [hm0, Int.natAbs_zero] at hm_ge1
          omega
        have hm_le : (m.natAbs : ℝ) ≤ 64 * B ^ 3 := by
          have hmul_lt : (m.natAbs : ℝ) < (4 * B) * (4 * B) * (4 * B) := by
            rw [hm_na_eq]
            push_cast
            have h12 : (t0.2.1.natAbs : ℝ) * (t0.2.2.1.natAbs : ℝ) < (4 * B) * (4 * B) :=
              mul_lt_mul'' hq2_abs.2 hq3_abs.2 (by positivity) (by positivity)
            exact mul_lt_mul'' h12 hq4_abs.2 (by positivity) (by positivity)
          linarith [show (4 * B) * (4 * B) * (4 * B) = 64 * B ^ 3 by ring]
        have hF_prop : ∀ t ∈ F, t.1 = p.1 ∧ t.2.1 * t.2.2.1 * t.2.2.2 = m := by
          intro t ht
          simp only [F, Finset.mem_filter] at ht
          have hp1 : t.1 = p.1 := congrArg Prod.fst ht.2
          have hp2 : t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3 = p.2 := congrArg Prod.snd ht.2
          rw [hp1] at hp2
          exact ⟨hp1, by simp only [m]; linarith⟩
        have hF_card : F.card ≤ 4 * (tau m.natAbs) ^ 2 :=
          card_signed_triple_factorizations_le m hm_ne F p.1 hF_prop
        have htau_m := htau m.natAbs hm_ge1
        have hm_pos : (0 : ℝ) < (m.natAbs : ℝ) := by positivity
        have hrpow_sq : ((m.natAbs : ℝ) ^ (η / 6)) ^ 2 = (m.natAbs : ℝ) ^ (η / 3) := by
          rw [sq, ← Real.rpow_add hm_pos]
          congr 1
          ring
        have hrpow_le : (m.natAbs : ℝ) ^ (η / 3) ≤ (64 : ℝ) ^ (η / 3) * B ^ η := by
          calc (m.natAbs : ℝ) ^ (η / 3)
              ≤ (64 * B ^ 3) ^ (η / 3) :=
                Real.rpow_le_rpow hm_pos.le hm_le (by positivity)
            _ = (64 : ℝ) ^ (η / 3) * (B ^ (3 : ℕ)) ^ (η / 3) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (64 : ℝ) ^ (η / 3) * B ^ η := by
                congr 1
                rw [← Real.rpow_natCast B 3, ← Real.rpow_mul hB_pos.le]
                congr 1
                push_cast
                ring
        have hF_cast : (F.card : ℝ) ≤ 4 * (tau m.natAbs : ℝ) ^ 2 := by exact_mod_cast hF_card
        have htau_sq : (tau m.natAbs : ℝ) ^ 2 ≤ (C0 * (m.natAbs : ℝ) ^ (η / 6)) ^ 2 := by
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) htau_m 2
        calc (F.card : ℝ)
            ≤ 4 * (tau m.natAbs : ℝ) ^ 2 := hF_cast
          _ ≤ 4 * (C0 * (m.natAbs : ℝ) ^ (η / 6)) ^ 2 := by linarith
          _ = 4 * C0 ^ 2 * ((m.natAbs : ℝ) ^ (η / 6)) ^ 2 := by ring
          _ = 4 * C0 ^ 2 * (m.natAbs : ℝ) ^ (η / 3) := by rw [hrpow_sq]
          _ ≤ 4 * C0 ^ 2 * ((64 : ℝ) ^ (η / 3) * B ^ η) := by gcongr
          _ = D0 * B ^ η := by simp only [D0]; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hT_le : (T.card : ℝ) ≤ ((Iv ×ˢ Im).card : ℝ) * (D0 * B ^ η) := by
      calc (T.card : ℝ)
          = ∑ p ∈ Iv ×ˢ Im, ((T.filter (fun t => proj t = p)).card : ℝ) := by
            rw [hfib_sum]; push_cast; rfl
        _ ≤ ∑ _p ∈ Iv ×ˢ Im, (D0 * B ^ η) := Finset.sum_le_sum hfib_le
        _ = ((Iv ×ˢ Im).card : ℝ) * (D0 * B ^ η) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hIv_le : (Iv.card : ℝ) ≤ 3 * (V : ℝ) / (A0 : ℝ) := card_Ico_dvd_le V A0 hV hA0
    have hIm_le : (Im.card : ℝ) ≤ 6 * (M : ℝ) / (Mbad : ℝ) := card_signedIco_dvd_le M Mbad hM hMbad
    have hprod_le : ((Iv ×ˢ Im).card : ℝ) ≤
        (3 * (V : ℝ) / (A0 : ℝ)) * (6 * (M : ℝ) / (Mbad : ℝ)) := by
      rw [Finset.card_product, Nat.cast_mul]
      exact mul_le_mul hIv_le hIm_le (Nat.cast_nonneg _) (by positivity)
    have h18_le : 18 * D0 ≤ C := le_max_right 8 (18 * D0)
    calc (T.card : ℝ)
        ≤ ((Iv ×ˢ Im).card : ℝ) * (D0 * B ^ η) := hT_le
      _ ≤ (3 * (V : ℝ) / (A0 : ℝ)) * (6 * (M : ℝ) / (Mbad : ℝ)) * (D0 * B ^ η) := by
          gcongr
      _ = (18 * D0) * B ^ η * (((V : ℝ) * (M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))) := by
          rw [div_mul_div_comm]; ring
      _ ≤ C * B ^ η * (((V : ℝ) * (M : ℝ)) / ((A0 : ℝ) * (Mbad : ℝ))) := by
          gcongr
  refine ⟨S, hS_mem, hS_card_box, ?_, hdiv_bound⟩
  rcases le_total (V * Q2' * Q3' * Q4') (V * M) with hle | hle
  · rw [min_eq_left hle]
    have h1 : (S.card : ℝ) ≤ 8 * ((V * Q2' * Q3' * Q4' : ℕ) : ℝ) := by
      have : (S.card : ℝ) ≤ ((8 * V * Q2' * Q3' * Q4' : ℕ) : ℝ) := by exact_mod_cast hS_card_box
      push_cast at this ⊢
      linarith
    have h8_le : (8 : ℝ) ≤ C := le_max_left 8 (18 * D0)
    have hB_rpow : (1 : ℝ) ≤ B ^ η := Real.one_le_rpow (by linarith) hη.le
    calc (S.card : ℝ)
        ≤ 8 * ((V * Q2' * Q3' * Q4' : ℕ) : ℝ) * 1 := by linarith
      _ ≤ C * ((V * Q2' * Q3' * Q4' : ℕ) : ℝ) * B ^ η := by gcongr
  · rw [min_eq_right hle]
    have h11 := hdiv_bound 1 1 le_rfl le_rfl
    have hfilt : S.filter (fun t : ℤ × ℤ × ℤ × ℤ =>
        ((1 : ℕ) : ℤ) ∣ t.1 ∧
        ((1 : ℕ) : ℤ) ∣ (t.2.1 * t.2.2.1 * t.2.2.2 - t.1 ^ 3)) = S := by
      apply Finset.filter_true_of_mem
      intro t _
      simp only [Nat.cast_one, one_dvd, and_self]
    rw [hfilt] at h11
    push_cast at h11 ⊢
    rw [mul_one, div_one] at h11
    linarith [show C * B ^ η * ((V : ℝ) * (M : ℝ)) = C * ((V : ℝ) * (M : ℝ)) * B ^ η by ring]

end Cl3SecondMoment
end
