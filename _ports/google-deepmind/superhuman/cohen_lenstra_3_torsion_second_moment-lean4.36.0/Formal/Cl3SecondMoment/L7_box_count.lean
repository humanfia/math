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
import Formal.Cl3SecondMoment.D_regimes
import Formal.Cl3SecondMoment.L6_norm_ineq
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private def dyadBound (c P : ℝ) : ℕ :=
  Nat.log 2 ⌊c * P⌋₊

private def dyadPiBox {n : ℕ} (c P : Fin n → ℝ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (dyadBound (c i) (P i) + 1))

private lemma mem_dyadPiBox_of_lt {n : ℕ} {c P : Fin n → ℝ} {f : Fin n → ℕ}
    (h : ∀ i, (2 : ℝ) ^ (f i) < c i * P i) :
    f ∈ dyadPiBox c P := by
  rw [dyadPiBox, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range, Nat.lt_succ_iff]
  apply Nat.le_log_of_pow_le (by norm_num)
  apply Nat.le_floor
  push_cast
  exact (h i).le

private lemma two_pow_dyadBound_le {c P : ℝ} (hcp : 1 ≤ c * P) :
    (2 : ℝ) ^ dyadBound c P ≤ c * P := by
  have hfl : 1 ≤ ⌊c * P⌋₊ := Nat.le_floor (by norm_num; exact hcp)
  have hpow : 2 ^ dyadBound c P ≤ ⌊c * P⌋₊ := Nat.pow_log_le_self 2 (by omega)
  calc (2 : ℝ) ^ dyadBound c P
      = ((2 ^ dyadBound c P : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (⌊c * P⌋₊ : ℝ) := Nat.cast_le.mpr hpow
    _ ≤ c * P := Nat.floor_le (by linarith)

private lemma dyadPiBox_card_le {n : ℕ} {B : ℝ} {c P : Fin n → ℝ}
    (hB : 2 ≤ B) (hcp_lo : ∀ i, 1 ≤ c i * P i) (hcp_hi : ∀ i, c i * P i ≤ B ^ 7) :
    ((dyadPiBox c P).card : ℝ) ≤ ((8 / Real.log 2) * Real.log B) ^ n := (by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [dyadPiBox, Fintype.card_piFinset, Nat.cast_prod]
  calc ∏ i : Fin n, (((Finset.range (dyadBound (c i) (P i) + 1)).card : ℕ) : ℝ)
      = ∏ i : Fin n, ((dyadBound (c i) (P i) + 1 : ℕ) : ℝ) := by simp
    _ ≤ ∏ _i : Fin n, ((8 / Real.log 2) * Real.log B) := by
        refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => ?_)
        have h2M : (2 : ℝ) ^ dyadBound (c i) (P i) ≤ c i * P i :=
          two_pow_dyadBound_le (hcp_lo i)
        have h2M1 : (2 : ℝ) ^ (dyadBound (c i) (P i) + 1) ≤ B ^ 8 := by
          calc (2 : ℝ) ^ (dyadBound (c i) (P i) + 1)
              = 2 * (2 : ℝ) ^ dyadBound (c i) (P i) := by ring
            _ ≤ B * (c i * P i) := by nlinarith [hcp_lo i]
            _ ≤ B * B ^ 7 := by nlinarith [hcp_hi i]
            _ = B ^ 8 := by ring
        have hlog := Real.log_le_log (by positivity) h2M1
        rw [Real.log_pow, Real.log_pow] at hlog
        have hdiv : ((dyadBound (c i) (P i) + 1 : ℕ) : ℝ) ≤
            (8 * Real.log B) / Real.log 2 := by
          rw [le_div_iff₀ hlog2]
          simpa only [Nat.cast_ofNat] using hlog
        linarith [show (8 * Real.log B) / Real.log 2 = (8 / Real.log 2) * Real.log B by ring]
    _ = ((8 / Real.log 2) * Real.log B) ^ n := by simp
  )

private lemma sum_reflect_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (∑ m ∈ Finset.range (M + 1), r ^ (M - m)) ≤ (1 - r)⁻¹ := by
  have href : (∑ m ∈ Finset.range (M + 1), r ^ (M - m)) =
      ∑ k ∈ Finset.range (M + 1), r ^ k := by
    have h := Finset.sum_range_reflect (fun k => r ^ k) (M + 1)
    simpa [Nat.add_sub_cancel] using h
  rw [href, geom_sum_eq hr1.ne]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hrpow : 0 ≤ r ^ (M + 1) := pow_nonneg hr0 _
  rw [inv_eq_one_div]
  calc (r ^ (M + 1) - 1) / (r - 1)
      = (1 - r ^ (M + 1)) / (1 - r) := by rw [← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ 1 / (1 - r) := by gcongr; linarith

private lemma sum_piFinset_prod {n : ℕ} (t : Fin n → Finset ℕ) (g : Fin n → ℕ → ℝ) :
    (∑ f ∈ Fintype.piFinset t, ∏ i : Fin n, g i (f i)) =
      ∏ i : Fin n, ∑ m ∈ t i, g i m := by
  have h1 : (∏ i : Fin n, ∑ m ∈ t i, g i m) =
      ∏ i : Fin n, ∑ m : {x // x ∈ t i}, g i m.1 :=
    Finset.prod_congr rfl (fun i _ => (Finset.sum_coe_sort (t i) (g i)).symm)
  rw [h1, Fintype.prod_sum]
  symm
  refine Finset.sum_nbij (fun p i => (p i).1) ?_ ?_ ?_ ?_
  · intro p _
    exact Fintype.mem_piFinset.mpr (fun i => (p i).2)
  · intro p₁ _ p₂ _ hp
    funext i
    exact Subtype.ext (congrFun hp i)
  · intro f hf
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hf
    exact ⟨fun i => ⟨f i, hf i⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro p _
    rfl

private lemma dyadPiBox_geom_sum_le {n : ℕ} {c P : Fin n → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hc : ∀ i, 0 < c i) (hcp : ∀ i, 1 ≤ c i * P i) :
    (∑ f ∈ dyadPiBox c P, (∏ i : Fin n, P i / (2 : ℝ) ^ (f i)) ^ (-ε)) ≤
      (∏ i : Fin n, c i) ^ ε * (1 - (2 : ℝ) ^ (-ε)) ^ (-(n : ℤ)) := (by
  set r : ℝ := (2 : ℝ) ^ (-ε)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) (-ε)
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hε)
  have hprod_c_pos : 0 < ∏ i : Fin n, c i := Finset.prod_pos (fun i _ => hc i)
  have hprod2 : ∀ (s : Finset (Fin n)) (g : Fin n → ℕ),
      (∏ i ∈ s, (2 : ℝ) ^ (g i)) ^ (-ε) = ∏ i ∈ s, r ^ (g i) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        Real.mul_rpow (by positivity) (Finset.prod_nonneg (fun i _ => by positivity)), ih]
      congr 1
      dsimp only [r]
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hterm : ∀ f ∈ dyadPiBox c P,
      (∏ i : Fin n, P i / (2 : ℝ) ^ (f i)) ^ (-ε) ≤
        (∏ i : Fin n, c i) ^ ε * ∏ i : Fin n, r ^ (dyadBound (c i) (P i) - f i) := by
    intro f hf
    rw [dyadPiBox, Fintype.mem_piFinset] at hf
    have hcoord : ∀ i : Fin n,
        (c i)⁻¹ * (2 : ℝ) ^ (dyadBound (c i) (P i) - f i) ≤ P i / (2 : ℝ) ^ (f i) := by
      intro i
      have hfi : f i ≤ dyadBound (c i) (P i) :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (hf i))
      have h2M : (2 : ℝ) ^ dyadBound (c i) (P i) ≤ c i * P i :=
        two_pow_dyadBound_le (hcp i)
      have hpow_eq : (2 : ℝ) ^ (dyadBound (c i) (P i) - f i) * (2 : ℝ) ^ (f i) =
          (2 : ℝ) ^ dyadBound (c i) (P i) := by
        rw [← pow_add, Nat.sub_add_cancel hfi]
      rw [inv_mul_eq_div, div_le_div_iff₀ (hc i) (by positivity)]
      linarith
    have hprod_le :
        (∏ i : Fin n, (c i)⁻¹ * (2 : ℝ) ^ (dyadBound (c i) (P i) - f i)) ≤
          ∏ i : Fin n, P i / (2 : ℝ) ^ (f i) :=
      Finset.prod_le_prod₀ (fun i _ => by have := hc i; positivity) (fun i _ => hcoord i)
    have hprod_pos :
        0 < ∏ i : Fin n, (c i)⁻¹ * (2 : ℝ) ^ (dyadBound (c i) (P i) - f i) :=
      Finset.prod_pos (fun i _ => by have := hc i; positivity)
    calc (∏ i : Fin n, P i / (2 : ℝ) ^ (f i)) ^ (-ε)
        ≤ (∏ i : Fin n, (c i)⁻¹ * (2 : ℝ) ^ (dyadBound (c i) (P i) - f i)) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (neg_nonpos.mpr hε.le)
      _ = ((∏ i : Fin n, c i)⁻¹ *
            ∏ i : Fin n, (2 : ℝ) ^ (dyadBound (c i) (P i) - f i)) ^ (-ε) := by
          rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      _ = ((∏ i : Fin n, c i)⁻¹) ^ (-ε) *
            (∏ i : Fin n, (2 : ℝ) ^ (dyadBound (c i) (P i) - f i)) ^ (-ε) :=
          Real.mul_rpow (inv_nonneg.mpr hprod_c_pos.le)
            (Finset.prod_nonneg (fun i _ => by positivity))
      _ = (∏ i : Fin n, c i) ^ ε *
            ∏ i : Fin n, r ^ (dyadBound (c i) (P i) - f i) := by
          congr 1
          · rw [Real.inv_rpow hprod_c_pos.le, Real.rpow_neg hprod_c_pos.le, inv_inv]
          · exact hprod2 Finset.univ (fun i => dyadBound (c i) (P i) - f i)
  calc (∑ f ∈ dyadPiBox c P, (∏ i : Fin n, P i / (2 : ℝ) ^ (f i)) ^ (-ε))
      ≤ ∑ f ∈ dyadPiBox c P,
          (∏ i : Fin n, c i) ^ ε * ∏ i : Fin n, r ^ (dyadBound (c i) (P i) - f i) :=
        Finset.sum_le_sum hterm
    _ = (∏ i : Fin n, c i) ^ ε *
          ∑ f ∈ dyadPiBox c P, ∏ i : Fin n, r ^ (dyadBound (c i) (P i) - f i) := by
        rw [← Finset.mul_sum]
    _ = (∏ i : Fin n, c i) ^ ε *
          ∏ i : Fin n, ∑ m ∈ Finset.range (dyadBound (c i) (P i) + 1),
            r ^ (dyadBound (c i) (P i) - m) := by
        congr 1
        rw [dyadPiBox]
        exact sum_piFinset_prod
          (fun i => Finset.range (dyadBound (c i) (P i) + 1))
          (fun i m => r ^ (dyadBound (c i) (P i) - m))
    _ ≤ (∏ i : Fin n, c i) ^ ε * ∏ _i : Fin n, (1 - r)⁻¹ := by
        gcongr
        exact sum_reflect_geom_le hr0.le hr1 _
    _ = (∏ i : Fin n, c i) ^ ε * (1 - r) ^ (-(n : ℤ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          zpow_neg, zpow_natCast, inv_pow]
  )

private def boxR1ToFin (b : BoxR1) : Fin 11 → ℕ
  | ⟨0, _⟩ => b.mY1
  | ⟨1, _⟩ => b.mY2
  | ⟨2, _⟩ => b.mY3
  | ⟨3, _⟩ => b.mY4
  | ⟨4, _⟩ => b.mV
  | ⟨5, _⟩ => b.mQ2'
  | ⟨6, _⟩ => b.mQ3'
  | ⟨7, _⟩ => b.mQ4'
  | ⟨8, _⟩ => b.mM
  | ⟨9, _⟩ => b.mH2
  | ⟨10, _⟩ => b.mH3

private def finToBoxR1 (f : Fin 11 → ℕ) : BoxR1 where
  mY1 := f 0
  mY2 := f 1
  mY3 := f 2
  mY4 := f 3
  mV := f 4
  mQ2' := f 5
  mQ3' := f 6
  mQ4' := f 7
  mM := f 8
  mH2 := f 9
  mH3 := f 10

private def boxR1Equiv : BoxR1 ≃ (Fin 11 → ℕ) where
  toFun := boxR1ToFin
  invFun := finToBoxR1
  left_inv b := by cases b; rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl

private def boxR2ToFin (b : BoxR2) : Fin 12 → ℕ
  | ⟨0, _⟩ => b.mY1
  | ⟨1, _⟩ => b.mY2
  | ⟨2, _⟩ => b.mY3
  | ⟨3, _⟩ => b.mY4
  | ⟨4, _⟩ => b.mV
  | ⟨5, _⟩ => b.mQ2'
  | ⟨6, _⟩ => b.mQ3'
  | ⟨7, _⟩ => b.mQ4'
  | ⟨8, _⟩ => b.mM
  | ⟨9, _⟩ => b.mH2
  | ⟨10, _⟩ => b.mH3
  | ⟨11, _⟩ => b.mH4

private def finToBoxR2 (f : Fin 12 → ℕ) : BoxR2 where
  toBoxR1 :=
    { mY1 := f 0
      mY2 := f 1
      mY3 := f 2
      mY4 := f 3
      mV := f 4
      mQ2' := f 5
      mQ3' := f 6
      mQ4' := f 7
      mM := f 8
      mH2 := f 9
      mH3 := f 10 }
  mH4 := f 11

private def boxR2Equiv : BoxR2 ≃ (Fin 12 → ℕ) where
  toFun := boxR2ToFin
  invFun := finToBoxR2
  left_inv b := by rcases b with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl

private def cVec2 : Fin 12 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 16
  | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 2
  | ⟨11, _⟩ => 2

private def pVec2 (B : ℝ) (i : Fin 12) : ℝ :=
  match i.val with
  | 0 => B ^ 2
  | 1 => B ^ 2
  | 2 => B ^ 2
  | 3 => B ^ 2
  | 4 => B
  | 5 => B
  | 6 => B
  | 7 => B
  | 8 => B ^ 3
  | _ => B ^ 2

private def cVec1 : Fin 11 → ℝ := fun i => cVec2 i.castSucc

private def pVec1 (B : ℝ) : Fin 11 → ℝ := fun i => pVec2 B i.castSucc

private lemma prod_cVec2 : (∏ i : Fin 12, cVec2 i) = (2 : ℝ) ^ (11 : ℕ) := by
  simp [Fin.prod_univ_succ, cVec2]
  norm_num

private lemma prod_cVec1 : (∏ i : Fin 11, cVec1 i) = (2 : ℝ) ^ (10 : ℕ) := by
  simp [Fin.prod_univ_succ, cVec1, cVec2]
  norm_num

private lemma boxR1_Pi1_eq_prod (b1 : BoxR1) (B : ℝ) :
    b1.Pi1 B = ∏ i : Fin 11, pVec1 B i / (2 : ℝ) ^ (boxR1Equiv b1 i) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
    pVec1, pVec2, boxR1Equiv, Equiv.coe_fn_mk, boxR1ToFin,
    Fin.val_castSucc, Fin.val_succ, Fin.val_zero, zero_add, Nat.reduceAdd,
    BoxR1.Pi1, BoxR1.Y1, BoxR1.Y2, BoxR1.Y3, BoxR1.Y4, BoxR1.V,
    BoxR1.Q2', BoxR1.Q3', BoxR1.Q4', BoxR1.M, BoxR1.H2, BoxR1.H3]
  norm_num [Fin.succ]
  ring

private lemma boxR2_Pi2_eq_prod (b2 : BoxR2) (B : ℝ) :
    b2.Pi2 B = ∏ i : Fin 12, pVec2 B i / (2 : ℝ) ^ (boxR2Equiv b2 i) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
    pVec2, boxR2Equiv, Equiv.coe_fn_mk, boxR2ToFin,
    Fin.val_succ, Fin.val_zero, zero_add, Nat.reduceAdd,
    BoxR2.Pi2, BoxR1.Pi1, BoxR1.Y1, BoxR1.Y2, BoxR1.Y3, BoxR1.Y4, BoxR1.V,
    BoxR1.Q2', BoxR1.Q3', BoxR1.Q4', BoxR1.M, BoxR1.H2, BoxR1.H3, BoxR2.H4]
  norm_num [Fin.succ]
  ring

private lemma boxR2_coord_lt {B : ℝ} {p : Rank2Pair} (d : Rank2Datum p) {b2 : BoxR2}
    (hB : 2 ≤ B) (hnd : d.IsNondeg) (hD_lo : B ^ 4 ≤ (p.D : ℝ))
    (hD_hi : (p.D : ℝ) < 2 * B ^ 4) (hb2 : d.toBoxR2 = b2) :
    ∀ i : Fin 12, (2 : ℝ) ^ (boxR2Equiv b2 i) < cVec2 i * pVec2 B i := by
  have hnorm := (datum_dyadic_norm_ineq d hB hnd hD_lo hD_hi hb2).2.1
  rcases hnorm with ⟨hYF, hY1, hV, hQF, hHF, hM, _⟩
  have hB1 : 0 < B := by linarith
  have hB2 : 0 < B ^ 2 := by positivity
  have hB3 : 0 < B ^ 3 := by positivity
  intro i
  fin_cases i
  · change (2 : ℝ) ^ b2.mY1 < 1 * B ^ 2
    have h := (div_lt_iff₀ hB2).mp hY1
    simpa [BoxR1.Y1] using h
  · change (2 : ℝ) ^ b2.mY2 < 1 * B ^ 2
    have h := (div_lt_iff₀ hB2).mp ((hYF 0).trans_lt hY1)
    simpa [BoxR1.Y2] using h
  · change (2 : ℝ) ^ b2.mY3 < 1 * B ^ 2
    have h := (div_lt_iff₀ hB2).mp ((hYF 1).trans_lt hY1)
    simpa [BoxR1.Y3] using h
  · change (2 : ℝ) ^ b2.mY4 < 1 * B ^ 2
    have h := (div_lt_iff₀ hB2).mp ((hYF 2).trans_lt hY1)
    simpa [BoxR1.Y4] using h
  · change (2 : ℝ) ^ b2.mV < 2 * B
    have h := (div_lt_iff₀ hB1).mp hV
    simpa [BoxR1.V] using h
  · change (2 : ℝ) ^ b2.mQ2' < 2 * B
    have h := (div_lt_iff₀ hB1).mp (hQF 0)
    simpa [BoxR1.Q2'] using h
  · change (2 : ℝ) ^ b2.mQ3' < 2 * B
    have h := (div_lt_iff₀ hB1).mp (hQF 1)
    simpa [BoxR1.Q3'] using h
  · change (2 : ℝ) ^ b2.mQ4' < 2 * B
    have h := (div_lt_iff₀ hB1).mp (hQF 2)
    simpa [BoxR1.Q4'] using h
  · change (2 : ℝ) ^ b2.mM < 16 * B ^ 3
    have h := (div_lt_iff₀ hB3).mp hM
    simpa [BoxR1.M] using h
  · change (2 : ℝ) ^ b2.mH2 < 2 * B ^ 2
    have h := (div_lt_iff₀ hB2).mp (hHF 0)
    simpa [BoxR1.H2] using h
  · change (2 : ℝ) ^ b2.mH3 < 2 * B ^ 2
    have h := (div_lt_iff₀ hB2).mp (hHF 1)
    simpa [BoxR1.H3] using h
  · change (2 : ℝ) ^ b2.mH4 < 2 * B ^ 2
    have h := (div_lt_iff₀ hB2).mp (hHF 2)
    simpa [BoxR2.H4] using h

private lemma cVec2_pos (i : Fin 12) : 0 < cVec2 i := by
  fin_cases i <;> norm_num [cVec2]

private lemma pVec2_pos {B : ℝ} (hB : 2 ≤ B) (i : Fin 12) : 0 < pVec2 B i := by
  fin_cases i <;> simp [pVec2] <;> positivity

private lemma cVec2_mul_pVec2_ge_one {B : ℝ} (hB : 2 ≤ B) (i : Fin 12) :
    1 ≤ cVec2 i * pVec2 B i := by
  have hB2 : 4 ≤ B ^ 2 := by nlinarith
  have hBabs : |B| = B := abs_of_nonneg (by linarith)
  fin_cases i <;> simp [cVec2, pVec2, hBabs] <;> nlinarith

private lemma cVec2_mul_pVec2_le {B : ℝ} (hB : 2 ≤ B) (i : Fin 12) :
    cVec2 i * pVec2 B i ≤ B ^ 7 := by
  have hB2 : 4 ≤ B ^ 2 := by nlinarith
  have hB4 : 16 ≤ B ^ 4 := by nlinarith
  have hB3 : 8 ≤ B ^ 3 := by nlinarith
  have hB5 : 32 ≤ B ^ 5 := by nlinarith
  have hB6 : 64 ≤ B ^ 6 := by nlinarith
  fin_cases i <;> simp [cVec2, pVec2] <;> nlinarith

theorem dyadic_box_count_and_geom_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B →
      ∃ (S1 : Finset BoxR1) (S2 : Finset BoxR2),
        (∀ b1 : BoxR1, b1 ∈ S1 ↔ NonemptyR1 B b1) ∧
        (∀ b2 : BoxR2, b2 ∈ S2 ↔ NonemptyR2 B b2) ∧
        (S1.card : ℝ) + (S2.card : ℝ) ≤ C * (Real.log B) ^ 12 ∧
        (∑ b2 ∈ S2, (b2.Pi2 B) ^ (-((1 : ℝ) / 200))) ≤
          (2 : ℝ) ^ ((11 : ℝ) / 200) *
            (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-12 : ℤ) ∧
        (∑ b1 ∈ S1, (b1.Pi1 B) ^ (-((1 : ℝ) / 200))) ≤
          (2 : ℝ) ^ ((10 : ℝ) / 200) *
            (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-11 : ℤ) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (8 / Real.log 2) ^ 12, by positivity, fun B hB => ?_⟩
  let pi1 := dyadPiBox cVec1 (pVec1 B)
  let pi2 := dyadPiBox cVec2 (pVec2 B)
  let U1 : Finset BoxR1 := pi1.map boxR1Equiv.symm.toEmbedding
  let U2 : Finset BoxR2 := pi2.map boxR2Equiv.symm.toEmbedding
  let S1 : Finset BoxR1 := U1.filter (NonemptyR1 B)
  let S2 : Finset BoxR2 := U2.filter (NonemptyR2 B)
  have hmem1 : ∀ b1 : BoxR1, b1 ∈ S1 ↔ NonemptyR1 B b1 := by
    intro b1
    simp only [S1, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨p, d, hD_lo, hD_hi, hnd, hb1, _, _, _⟩
    let b2 : BoxR2 := ⟨b1, dyadExp d.n4.natAbs⟩
    have hb2 : d.toBoxR2 = b2 := by
      simp [b2, Rank2Datum.toBoxR2, hb1]
    have hlt2 := boxR2_coord_lt d hB hnd hD_lo hD_hi hb2
    have hf : boxR1Equiv b1 ∈ pi1 := by
      apply mem_dyadPiBox_of_lt
      intro i
      have hsame : boxR1Equiv b1 i = boxR2Equiv b2 i.castSucc := by
        fin_cases i <;> rfl
      rw [hsame]
      exact hlt2 i.castSucc
    exact Finset.mem_map.mpr ⟨boxR1Equiv b1, hf, boxR1Equiv.symm_apply_apply b1⟩
  have hmem2 : ∀ b2 : BoxR2, b2 ∈ S2 ↔ NonemptyR2 B b2 := by
    intro b2
    simp only [S2, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨p, d, hD_lo, hD_hi, hnd, hb2, _, _, _⟩
    have hf : boxR2Equiv b2 ∈ pi2 :=
      mem_dyadPiBox_of_lt (boxR2_coord_lt d hB hnd hD_lo hD_hi hb2)
    exact Finset.mem_map.mpr ⟨boxR2Equiv b2, hf, boxR2Equiv.symm_apply_apply b2⟩
  have hcard1 : (S1.card : ℝ) ≤ ((8 / Real.log 2) * Real.log B) ^ 11 := by
    calc (S1.card : ℝ)
        ≤ (U1.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      _ = (pi1.card : ℝ) := by simp [U1]
      _ ≤ ((8 / Real.log 2) * Real.log B) ^ 11 :=
          dyadPiBox_card_le hB (fun i => cVec2_mul_pVec2_ge_one hB i.castSucc)
            (fun i => cVec2_mul_pVec2_le hB i.castSucc)
  have hcard2 : (S2.card : ℝ) ≤ ((8 / Real.log 2) * Real.log B) ^ 12 := by
    calc (S2.card : ℝ)
        ≤ (U2.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      _ = (pi2.card : ℝ) := by simp [U2]
      _ ≤ ((8 / Real.log 2) * Real.log B) ^ 12 :=
          dyadPiBox_card_le hB (cVec2_mul_pVec2_ge_one hB) (cVec2_mul_pVec2_le hB)
  have hcard_sum : (S1.card : ℝ) + (S2.card : ℝ) ≤
      2 * (8 / Real.log 2) ^ 12 * (Real.log B) ^ 12 := by
    have hlogB : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB
    have hx : 1 ≤ (8 / Real.log 2) * Real.log B := by
      have h1 : 1 ≤ Real.log B / Real.log 2 := (one_le_div hlog2).mpr hlogB
      linarith [show (8 / Real.log 2) * Real.log B = 8 * (Real.log B / Real.log 2) by ring]
    have hpow11 : ((8 / Real.log 2) * Real.log B) ^ 11 ≤
        ((8 / Real.log 2) * Real.log B) ^ 12 :=
      pow_le_pow_right₀ hx (by norm_num)
    calc (S1.card : ℝ) + (S2.card : ℝ)
        ≤ ((8 / Real.log 2) * Real.log B) ^ 11 + ((8 / Real.log 2) * Real.log B) ^ 12 :=
          add_le_add hcard1 hcard2
      _ ≤ 2 * ((8 / Real.log 2) * Real.log B) ^ 12 := by linarith
      _ = 2 * (8 / Real.log 2) ^ 12 * (Real.log B) ^ 12 := by ring
  have hsum2 : (∑ b2 ∈ S2, (b2.Pi2 B) ^ (-((1 : ℝ) / 200))) ≤
      (2 : ℝ) ^ ((11 : ℝ) / 200) * (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-12 : ℤ) := by
    have hPi2_nn : ∀ b2 : BoxR2, 0 ≤ b2.Pi2 B := by
      intro b2
      rw [boxR2_Pi2_eq_prod]
      exact Finset.prod_nonneg (fun i _ => div_nonneg (pVec2_pos hB i).le (by positivity))
    calc (∑ b2 ∈ S2, (b2.Pi2 B) ^ (-((1 : ℝ) / 200)))
        ≤ ∑ b2 ∈ U2, (b2.Pi2 B) ^ (-((1 : ℝ) / 200)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun b2 _ _ => Real.rpow_nonneg (hPi2_nn b2) _)
      _ = ∑ f ∈ pi2, ((boxR2Equiv.symm f).Pi2 B) ^ (-((1 : ℝ) / 200)) :=
          Finset.sum_map _ _ _
      _ = ∑ f ∈ pi2, (∏ i : Fin 12, pVec2 B i / (2 : ℝ) ^ (f i)) ^ (-((1 : ℝ) / 200)) := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [boxR2_Pi2_eq_prod, boxR2Equiv.apply_symm_apply]
      _ ≤ (∏ i : Fin 12, cVec2 i) ^ ((1 : ℝ) / 200) *
            (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-(12 : ℤ)) :=
          dyadPiBox_geom_sum_le (by norm_num) cVec2_pos (cVec2_mul_pVec2_ge_one hB)
      _ = (2 : ℝ) ^ ((11 : ℝ) / 200) *
            (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-12 : ℤ) := by
          rw [prod_cVec2, ← Real.rpow_natCast (2 : ℝ) 11, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hsum1 : (∑ b1 ∈ S1, (b1.Pi1 B) ^ (-((1 : ℝ) / 200))) ≤
      (2 : ℝ) ^ ((10 : ℝ) / 200) * (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-11 : ℤ) := by
    have hPi1_nn : ∀ b1 : BoxR1, 0 ≤ b1.Pi1 B := by
      intro b1
      rw [boxR1_Pi1_eq_prod]
      exact Finset.prod_nonneg (fun i _ => div_nonneg (pVec2_pos hB i.castSucc).le (by positivity))
    calc (∑ b1 ∈ S1, (b1.Pi1 B) ^ (-((1 : ℝ) / 200)))
        ≤ ∑ b1 ∈ U1, (b1.Pi1 B) ^ (-((1 : ℝ) / 200)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun b1 _ _ => Real.rpow_nonneg (hPi1_nn b1) _)
      _ = ∑ f ∈ pi1, ((boxR1Equiv.symm f).Pi1 B) ^ (-((1 : ℝ) / 200)) :=
          Finset.sum_map _ _ _
      _ = ∑ f ∈ pi1, (∏ i : Fin 11, pVec1 B i / (2 : ℝ) ^ (f i)) ^ (-((1 : ℝ) / 200)) := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [boxR1_Pi1_eq_prod, boxR1Equiv.apply_symm_apply]
      _ ≤ (∏ i : Fin 11, cVec1 i) ^ ((1 : ℝ) / 200) *
            (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-(11 : ℤ)) :=
          dyadPiBox_geom_sum_le (by norm_num) (fun i => cVec2_pos i.castSucc)
            (fun i => cVec2_mul_pVec2_ge_one hB i.castSucc)
      _ = (2 : ℝ) ^ ((10 : ℝ) / 200) *
            (1 - (2 : ℝ) ^ (-((1 : ℝ) / 200))) ^ (-11 : ℤ) := by
          rw [prod_cVec1, ← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num)]
          norm_num
  exact ⟨S1, S2, hmem1, hmem2, hcard_sum, hsum2, hsum1⟩

end Cl3SecondMoment
end
