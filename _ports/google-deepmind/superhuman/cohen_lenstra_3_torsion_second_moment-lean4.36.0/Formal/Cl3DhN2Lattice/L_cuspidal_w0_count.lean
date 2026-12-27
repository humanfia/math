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
import Formal.Cl3DhN2Lattice.L_quad_cong_count

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma cuspidal_ncard_eq_toFinset_card {α : Type*} (s : Set α) (hs : s.Finite) :
    s.ncard = hs.toFinset.card := by
  rw [Set.ncard_def]
  change Nat.card s = hs.toFinset.card
  have e : s ≃ hs.toFinset := Equiv.subtypeEquivRight (fun _ => hs.mem_toFinset.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma int_mem_Icc_of_sq_lt {w B : ℤ} (hB : 0 ≤ B) (hw : w ^ 2 < B) :
    w ∈ Set.Icc (-B) B := by
  constructor
  · by_contra! hlt
    have h1 : -w ≤ (-w) * (-w) := le_mul_of_one_le_left (by omega) (by omega)
    have h2 : (-w) * (-w) = w ^ 2 := by ring
    omega
  · by_contra! hgt
    have h1 : w ≤ w * w := le_mul_of_one_le_left (by omega) (by omega)
    have h2 : w * w = w ^ 2 := by ring
    omega

private lemma sq_lt_sq_imp_bounds {x b : ℝ} (hb : 0 ≤ b) (h : x ^ 2 < b ^ 2) :
    -b < x ∧ x < b := by
  constructor
  · by_contra! hx
    have h1 : 0 ≤ (-x - b) * (-x + b) := mul_nonneg (by linarith) (by linarith)
    linarith [show (-x - b) * (-x + b) = x ^ 2 - b ^ 2 by ring]
  · by_contra! hx
    have h1 : 0 ≤ (x - b) * (x + b) := mul_nonneg (by linarith) (by linarith)
    linarith [show (x - b) * (x + b) = x ^ 2 - b ^ 2 by ring]

private lemma sq_le_sq_imp_bounds {a x : ℝ} (h : a ^ 2 ≤ x ^ 2) :
    x ≤ -a ∨ a ≤ x := by
  rcases lt_or_ge x 0 with hx | hx
  · left
    by_contra! hlt
    have h1 : 0 < (a + x) * (a - x) := mul_pos (by linarith) (by linarith)
    linarith [show (a + x) * (a - x) = a ^ 2 - x ^ 2 by ring]
  · right
    by_contra! hlt
    have h1 : 0 < (a - x) * (a + x) := mul_pos (by linarith) (by linarith)
    linarith [show (a - x) * (a + x) = a ^ 2 - x ^ 2 by ring]

private lemma sub_mul_le_sq_sub_sq {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) :
    (u - v) * u ≤ u ^ 2 - v ^ 2 := by
  have h : 0 ≤ v * (u - v) := mul_nonneg hv (by linarith)
  linarith [show u ^ 2 - v ^ 2 - (u - v) * u = v * (u - v) by ring]

private lemma cuspidal_real_bounds
    (Y : ℝ) (a₀ g t₀' : ℕ)
    (hY : 0 < Y) (ha₀ : 1 ≤ a₀) (hg : 1 ≤ g) (ht₀' : 1 ≤ t₀') :
    ∃ M₁ M₂ : ℝ,
      0 ≤ M₂ ∧ M₂ < M₁ ∧
      (∀ w : ℤ,
        0 < 4 * (a₀ : ℤ) ^ 3 - ((g : ℤ) * w) ^ 2 →
        4 * (a₀ : ℝ) ^ 3 - ((g : ℝ) * (w : ℝ)) ^ 2 ≤ Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2 →
        (w : ℝ) ∈ Set.Ioc (-M₁) (-M₂) ∨ (w : ℝ) ∈ Set.Ico M₂ M₁) ∧
      (M₁ - M₂) / (t₀' : ℝ) ^ 2 ≤
        min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
          ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by positivity
  have ht₀'_pos : (0 : ℝ) < (t₀' : ℝ) := by positivity
  have ha₀_rpow_pos : (0 : ℝ) < (a₀ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ha₀_pos _
  have ha₀_rpow_sq : ((a₀ : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (a₀ : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg a₀)]
    have h3 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_natCast]
  let M₁ : ℝ := 2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / (g : ℝ)
  let M₂ : ℝ :=
    Real.sqrt (max 0 (4 * (a₀ : ℝ) ^ 3 - Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2)) / (g : ℝ)
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_nonneg : 0 ≤ M₂ := by positivity
  have hgM₁ : (g : ℝ) * M₁ = 2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) :=
    mul_div_cancel₀ _ (ne_of_gt hg_pos)
  have hgM₂ : (g : ℝ) * M₂ =
      Real.sqrt (max 0 (4 * (a₀ : ℝ) ^ 3 - Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2)) :=
    mul_div_cancel₀ _ (ne_of_gt hg_pos)
  have hgM₁_sq : ((g : ℝ) * M₁) ^ 2 = 4 * (a₀ : ℝ) ^ 3 := by
    rw [hgM₁]
    linear_combination 4 * ha₀_rpow_sq
  have hgM₂_sq : ((g : ℝ) * M₂) ^ 2 =
      max 0 (4 * (a₀ : ℝ) ^ 3 - Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2) := by
    rw [hgM₂, Real.sq_sqrt (le_max_left 0 _)]
  have hM₂_lt_M₁ : M₂ < M₁ := by
    have hYgt_pos : 0 < Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2 := by positivity
    have hmax_lt :
        max 0 (4 * (a₀ : ℝ) ^ 3 - Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2) < 4 * (a₀ : ℝ) ^ 3 :=
      max_lt (by positivity) (sub_lt_self _ hYgt_pos)
    have hsq_lt : ((g : ℝ) * M₂) ^ 2 < ((g : ℝ) * M₁) ^ 2 := by
      rw [hgM₂_sq, hgM₁_sq]
      exact hmax_lt
    have hmul_lt : (g : ℝ) * M₂ < (g : ℝ) * M₁ :=
      (sq_lt_sq_imp_bounds (by positivity) hsq_lt).2
    exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hg_pos)
  have hw_mem_I : ∀ w : ℤ,
      0 < 4 * (a₀ : ℤ) ^ 3 - ((g : ℤ) * w) ^ 2 →
      4 * (a₀ : ℝ) ^ 3 - ((g : ℝ) * (w : ℝ)) ^ 2 ≤ Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2 →
      (w : ℝ) ∈ Set.Ioc (-M₁) (-M₂) ∨ (w : ℝ) ∈ Set.Ico M₂ M₁ := by
    intro w hw_pos hw_le
    have hw_pos_real : (0 : ℝ) < 4 * (a₀ : ℝ) ^ 3 - ((g : ℝ) * (w : ℝ)) ^ 2 := by
      exact_mod_cast hw_pos
    have hw_real_lt : ((g : ℝ) * (w : ℝ)) ^ 2 < ((g : ℝ) * M₁) ^ 2 := by
      rw [hgM₁_sq]
      exact sub_pos.mp hw_pos_real
    have hw_sq_lt_M₁ : (w : ℝ) ^ 2 < M₁ ^ 2 := by
      have h1 : (g : ℝ) ^ 2 * (w : ℝ) ^ 2 < (g : ℝ) ^ 2 * M₁ ^ 2 := by
        calc (g : ℝ) ^ 2 * (w : ℝ) ^ 2
          _ = ((g : ℝ) * (w : ℝ)) ^ 2 := by ring
          _ < ((g : ℝ) * M₁) ^ 2 := hw_real_lt
          _ = (g : ℝ) ^ 2 * M₁ ^ 2 := by ring
      exact lt_of_mul_lt_mul_left h1 (sq_nonneg (g : ℝ))
    have hw_lt_bounds := sq_lt_sq_imp_bounds (le_of_lt hM₁_pos) hw_sq_lt_M₁
    have hw_real_ge : ((g : ℝ) * M₂) ^ 2 ≤ ((g : ℝ) * (w : ℝ)) ^ 2 := by
      rw [hgM₂_sq]
      exact max_le (sq_nonneg _) (by linarith)
    have hw_sq_ge_M₂ : M₂ ^ 2 ≤ (w : ℝ) ^ 2 := by
      have h1 : (g : ℝ) ^ 2 * M₂ ^ 2 ≤ (g : ℝ) ^ 2 * (w : ℝ) ^ 2 := by
        calc (g : ℝ) ^ 2 * M₂ ^ 2
          _ = ((g : ℝ) * M₂) ^ 2 := by ring
          _ ≤ ((g : ℝ) * (w : ℝ)) ^ 2 := hw_real_ge
          _ = (g : ℝ) ^ 2 * (w : ℝ) ^ 2 := by ring
      exact le_of_mul_le_mul_left h1 (by positivity)
    rcases sq_le_sq_imp_bounds hw_sq_ge_M₂ with hw_le_neg | hw_ge_pos
    · exact Or.inl ⟨hw_lt_bounds.1, hw_le_neg⟩
    · exact Or.inr ⟨hw_ge_pos, hw_lt_bounds.2⟩
  have hbound1 :
      (M₁ - M₂) / (t₀' : ℝ) ^ 2 ≤
        2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2) := by
    calc (M₁ - M₂) / (t₀' : ℝ) ^ 2
      _ ≤ M₁ / (t₀' : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (sub_le_self M₁ hM₂_nonneg) (sq_nonneg _)
      _ = 2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2) := by
          dsimp [M₁]
          rw [div_div]
  have hbound2 :
      (M₁ - M₂) / (t₀' : ℝ) ^ 2 ≤
        (g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul_g :
        (g : ℝ) * ((M₁ - M₂) * (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) ≤
          (g : ℝ) * ((g : ℝ) * Y * (t₀' : ℝ) ^ 2) := by
      calc (g : ℝ) * ((M₁ - M₂) * (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ)))
        _ = ((g : ℝ) * M₁ - (g : ℝ) * M₂) * ((g : ℝ) * M₁) := by
            rw [← hgM₁]
            ring
        _ ≤ ((g : ℝ) * M₁) ^ 2 - ((g : ℝ) * M₂) ^ 2 :=
            sub_mul_le_sq_sub_sq (by positivity)
              (mul_le_mul_of_nonneg_left (le_of_lt hM₂_lt_M₁) (le_of_lt hg_pos))
        _ ≤ 4 * (a₀ : ℝ) ^ 3 - (4 * (a₀ : ℝ) ^ 3 - Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2) := by
            rw [hgM₁_sq, hgM₂_sq]
            exact sub_le_sub_left (le_max_right 0 _) _
        _ = (g : ℝ) * ((g : ℝ) * Y * (t₀' : ℝ) ^ 2) := by ring
    exact le_of_mul_le_mul_left hmul_g hg_pos
  exact ⟨M₁, M₂, hM₂_nonneg, hM₂_lt_M₁, hw_mem_I, le_min hbound1 hbound2⟩

private lemma cuspidal_exists_unit_sq_root
    (a₀ g t₀' : ℕ) (hg : 1 ≤ g) (ht₀' : 1 ≤ t₀') (A w : ℤ)
    (hA : 4 * (a₀ : ℤ) ^ 3 = (g : ℤ) ^ 2 * A)
    (hw_cop : Nat.Coprime w.natAbs t₀')
    (hw_dvd : ((g : ℤ) * (t₀' : ℤ)) ^ 2 ∣ (4 * (a₀ : ℤ) ^ 3 - ((g : ℤ) * w) ^ 2)) :
    ∃ x : {u : (ZMod (t₀' ^ 2))ˣ // (u : ZMod (t₀' ^ 2)) ^ 2 = (A : ZMod (t₀' ^ 2))},
      Int.ModEq ((t₀' ^ 2 : ℕ) : ℤ) w ((x.1 : ZMod (t₀' ^ 2)).val : ℤ) := by
  have : NeZero (t₀' ^ 2) := ⟨by positivity⟩
  have h_sub_eq : 4 * (a₀ : ℤ) ^ 3 - ((g : ℤ) * w) ^ 2 = (g : ℤ) ^ 2 * (A - w ^ 2) := by
    rw [hA]
    ring
  have h_mul_eq : ((g : ℤ) * (t₀' : ℤ)) ^ 2 = (g : ℤ) ^ 2 * (t₀' : ℤ) ^ 2 := by ring
  rw [h_sub_eq, h_mul_eq] at hw_dvd
  have hg_sq_ne : (g : ℤ) ^ 2 ≠ 0 := by positivity
  have ht_dvd : (t₀' : ℤ) ^ 2 ∣ A - w ^ 2 := (mul_dvd_mul_iff_left hg_sq_ne).mp hw_dvd
  have ht_dvd' : ((t₀' ^ 2 : ℕ) : ℤ) ∣ A - w ^ 2 := by
    simpa [Nat.cast_pow] using ht_dvd
  have hzmod_sub : ((A - w ^ 2 : ℤ) : ZMod (t₀' ^ 2)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (A - w ^ 2) (t₀' ^ 2)).mpr ht_dvd'
  have hzmod_sq : (w : ZMod (t₀' ^ 2)) ^ 2 = (A : ZMod (t₀' ^ 2)) := by
    push_cast at hzmod_sub
    exact (sub_eq_zero.mp hzmod_sub).symm
  have hw_cop_sq : Nat.Coprime w.natAbs (t₀' ^ 2) := hw_cop.pow_right 2
  have h_igcd : Int.gcd w ((t₀' ^ 2 : ℕ) : ℤ) = 1 := by
    change Nat.gcd w.natAbs ((t₀' ^ 2 : ℕ) : ℤ).natAbs = 1
    simpa using hw_cop_sq
  have h_bezout := Int.gcd_eq_gcd_ab w ((t₀' ^ 2 : ℕ) : ℤ)
  rw [h_igcd, Nat.cast_one] at h_bezout
  have h_mul_one :
      (w : ZMod (t₀' ^ 2)) * (Int.gcdA w ((t₀' ^ 2 : ℕ) : ℤ) : ZMod (t₀' ^ 2)) = 1 := by
    have hcast := congr_arg (Int.cast : ℤ → ZMod (t₀' ^ 2)) h_bezout
    rw [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast.symm
  let u : (ZMod (t₀' ^ 2))ˣ :=
    ⟨(w : ZMod (t₀' ^ 2)), (Int.gcdA w ((t₀' ^ 2 : ℕ) : ℤ) : ZMod (t₀' ^ 2)),
      h_mul_one, by rw [mul_comm]; exact h_mul_one⟩
  have hw_zmod : (w : ZMod (t₀' ^ 2)) = (((u : ZMod (t₀' ^ 2)).val : ℤ) : ZMod (t₀' ^ 2)) :=
    (Eq.trans (Int.cast_natCast _) (ZMod.natCast_zmod_val (u : ZMod (t₀' ^ 2)))).symm
  exact ⟨⟨u, hzmod_sq⟩, (ZMod.intCast_eq_intCast_iff w _ (t₀' ^ 2)).mp hw_zmod⟩

private lemma cuspidal_set_card_bound
    (t₀' : ℕ) (ht₀' : 1 ≤ t₀') (A : ℤ) (M₁ M₂ : ℝ)
    (hM₂_nonneg : 0 ≤ M₂) (hM₂_lt_M₁ : M₂ < M₁)
    (S : Set ℤ) (hS_fin : S.Finite)
    (hS_mem : ∀ w ∈ S,
      ∃ x : {u : (ZMod (t₀' ^ 2))ˣ // (u : ZMod (t₀' ^ 2)) ^ 2 = (A : ZMod (t₀' ^ 2))},
        ((w : ℝ) ∈ Set.Ioc (-M₁) (-M₂) ∨ (w : ℝ) ∈ Set.Ico M₂ M₁) ∧
          Int.ModEq ((t₀' ^ 2 : ℕ) : ℤ) w ((x.1 : ZMod (t₀' ^ 2)).val : ℤ)) :
    (S.ncard : ℝ) ≤
      4 * (2 : ℝ) ^ t₀'.primeFactors.card * ((M₁ - M₂) / (t₀' : ℝ) ^ 2 + 1) := by
  have ht₀'_sq_ge : 1 ≤ t₀' ^ 2 := by
    have : 0 < t₀' ^ 2 := by positivity
    omega
  have hM₁_pos : 0 < M₁ := lt_of_le_of_lt hM₂_nonneg hM₂_lt_M₁
  let R_type := {u : (ZMod (t₀' ^ 2))ˣ // (u : ZMod (t₀' ^ 2)) ^ 2 = (A : ZMod (t₀' ^ 2))}
  let : Fintype R_type := Fintype.ofFinite R_type
  let r : R_type → ℤ := fun x => ((x.1 : ZMod (t₀' ^ 2)).val : ℤ)
  let T₁ : R_type → Set ℤ := fun x =>
    {n : ℤ | (n : ℝ) ∈ Set.Ioc (-M₁) (-M₂) ∧ Int.ModEq ((t₀' ^ 2 : ℕ) : ℤ) n (r x)}
  let T₂ : R_type → Set ℤ := fun x =>
    {n : ℤ | (n : ℝ) ∈ Set.Ico M₂ M₁ ∧ Int.ModEq ((t₀' ^ 2 : ℕ) : ℤ) n (r x)}
  have hI_fin : {n : ℤ | -M₁ < (n : ℝ) ∧ (n : ℝ) < M₁}.Finite := by
    refine (Set.finite_Icc (Int.floor (-M₁)) (Int.ceil M₁)).subset (fun n hn => ?_)
    refine ⟨?_, ?_⟩
    · have hlt : (Int.floor (-M₁) : ℝ) < (n : ℝ) :=
        lt_of_le_of_lt (Int.floor_le (-M₁)) hn.1
      exact le_of_lt (Int.cast_lt.mp hlt)
    · have hlt : (n : ℝ) < (Int.ceil M₁ : ℝ) :=
        lt_of_lt_of_le hn.2 (Int.le_ceil M₁)
      exact le_of_lt (Int.cast_lt.mp hlt)
  have hT₁_fin : ∀ x : R_type, (T₁ x).Finite := fun x =>
    hI_fin.subset (fun n hn =>
      ⟨hn.1.1, lt_of_le_of_lt hn.1.2 (lt_of_le_of_lt (neg_nonpos.mpr hM₂_nonneg) hM₁_pos)⟩)
  have hT₂_fin : ∀ x : R_type, (T₂ x).Finite := fun x =>
    hI_fin.subset (fun n hn =>
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr hM₁_pos) (le_trans hM₂_nonneg hn.1.1), hn.1.2⟩)
  have hS_sub_biUnion :
      hS_fin.toFinset ⊆
        Finset.univ.biUnion (fun x : R_type => (hT₁_fin x).toFinset ∪ (hT₂_fin x).toFinset) := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    rcases hS_mem w hw with ⟨x, hwx_I, hwx_mod⟩
    rw [Finset.mem_biUnion]
    refine ⟨x, Finset.mem_univ x, ?_⟩
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    rcases hwx_I with h1 | h2
    · exact Or.inl ⟨h1, hwx_mod⟩
    · exact Or.inr ⟨h2, hwx_mod⟩
  have hcard_nat : S.ncard ≤ Finset.univ.sum (fun x : R_type => (T₁ x).ncard + (T₂ x).ncard) := by
    rw [cuspidal_ncard_eq_toFinset_card S hS_fin]
    calc hS_fin.toFinset.card
      _ ≤ (Finset.univ.biUnion
            (fun x : R_type => (hT₁_fin x).toFinset ∪ (hT₂_fin x).toFinset)).card :=
          Finset.card_le_card hS_sub_biUnion
      _ ≤ Finset.univ.sum
            (fun x : R_type => ((hT₁_fin x).toFinset ∪ (hT₂_fin x).toFinset).card) :=
          Finset.card_biUnion_le
      _ ≤ Finset.univ.sum
            (fun x : R_type => (hT₁_fin x).toFinset.card + (hT₂_fin x).toFinset.card) :=
          Finset.sum_le_sum (fun x _ => Finset.card_union_le _ _)
      _ = Finset.univ.sum (fun x : R_type => (T₁ x).ncard + (T₂ x).ncard) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [cuspidal_ncard_eq_toFinset_card (T₁ x) (hT₁_fin x),
              cuspidal_ncard_eq_toFinset_card (T₂ x) (hT₂_fin x)]
  let B : ℝ := (M₁ - M₂) / (t₀' : ℝ) ^ 2 + 1
  have hB_nonneg : 0 ≤ B :=
    add_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt hM₂_lt_M₁)) (sq_nonneg _)) zero_le_one
  have hT₁_card : ∀ x : R_type, ((T₁ x).ncard : ℝ) ≤ B := by
    intro x
    rw [Set.ncard_def]
    have hbound :=
      (card_sq_mod_sq_coprime_le.2 (t₀' ^ 2) ht₀'_sq_ge (r x) (-M₁) (-M₂)
        (neg_lt_neg hM₂_lt_M₁)).2
    have heq : (-M₂ - -M₁) / ((t₀' ^ 2 : ℕ) : ℝ) + 1 = B := by
      dsimp [B]
      push_cast
      ring
    exact hbound.trans_eq heq
  have hT₂_card : ∀ x : R_type, ((T₂ x).ncard : ℝ) ≤ B := by
    intro x
    rw [Set.ncard_def]
    have hbound :=
      (card_sq_mod_sq_coprime_le.2 (t₀' ^ 2) ht₀'_sq_ge (r x) M₂ M₁ hM₂_lt_M₁).1
    have heq : (M₁ - M₂) / ((t₀' ^ 2 : ℕ) : ℝ) + 1 = B := by
      dsimp [B]
      push_cast
      ring
    exact hbound.trans_eq heq
  have hR_card : (Fintype.card R_type : ℝ) ≤ 2 * (2 : ℝ) ^ t₀'.primeFactors.card := by
    have hc : Fintype.card R_type ≤ 2 * 2 ^ t₀'.primeFactors.card := by
      rw [← Nat.card_eq_fintype_card]
      exact card_sq_mod_sq_coprime_le.1 t₀' ht₀' A
    exact_mod_cast hc
  calc (S.ncard : ℝ)
    _ ≤ Finset.univ.sum (fun x : R_type => (((T₁ x).ncard : ℝ) + ((T₂ x).ncard : ℝ))) := by
        exact_mod_cast hcard_nat
    _ ≤ Finset.univ.sum (fun _x : R_type => B + B) :=
        Finset.sum_le_sum (fun x _ => add_le_add (hT₁_card x) (hT₂_card x))
    _ = (Fintype.card R_type : ℝ) * (2 * B) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ (2 * (2 : ℝ) ^ t₀'.primeFactors.card) * (2 * B) :=
        mul_le_mul_of_nonneg_right hR_card (mul_nonneg (by norm_num) hB_nonneg)
    _ = 4 * (2 : ℝ) ^ t₀'.primeFactors.card * B := by ring

theorem cuspidal_w0_prime_card_le
    (Y : ℝ) (a₀ g t₀' : ℕ)
    (hY : 0 < Y) (ha₀ : 1 ≤ a₀) (hg : 1 ≤ g) (ht₀' : 1 ≤ t₀')
    (S : Set ℤ)
    (hS : S = {w₀' : ℤ |
      Nat.Coprime w₀'.natAbs t₀' ∧
      ((g : ℤ) * (t₀' : ℤ)) ^ 2 ∣ (4 * (a₀ : ℤ) ^ 3 - ((g : ℤ) * w₀') ^ 2) ∧
      0 < 4 * (a₀ : ℤ) ^ 3 - ((g : ℤ) * w₀') ^ 2 ∧
      4 * (a₀ : ℝ) ^ 3 - ((g : ℝ) * (w₀' : ℝ)) ^ 2 ≤ Y * ((g : ℝ) * (t₀' : ℝ)) ^ 2}) :
    S.Finite ∧
      (S.ncard : ℝ) ≤
        4 * (2 : ℝ) ^ t₀'.primeFactors.card *
          (min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
            ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) + 1) := by
  have hS_fin : S.Finite := by
    rw [hS]
    refine (Set.finite_Icc (-(4 * (a₀ : ℤ) ^ 3)) (4 * (a₀ : ℤ) ^ 3)).subset ?_
    intro w hw
    have hw_lt : ((g : ℤ) * w) ^ 2 < 4 * (a₀ : ℤ) ^ 3 := sub_pos.mp hw.2.2.1
    have hg1 : (1 : ℤ) ≤ (g : ℤ) ^ 2 := by
      have hg_int : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg
      have hsq : (g : ℤ) * (g : ℤ) = (g : ℤ) ^ 2 := by ring
      have hle : (g : ℤ) ≤ (g : ℤ) * (g : ℤ) := le_mul_of_one_le_left (by omega) hg_int
      omega
    have hw_sq_le : w ^ 2 ≤ ((g : ℤ) * w) ^ 2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg w) hg1
    exact int_mem_Icc_of_sq_lt (by positivity) (lt_of_le_of_lt hw_sq_le hw_lt)
  refine ⟨hS_fin, ?_⟩
  by_cases hgdvd : (g : ℤ) ^ 2 ∣ 4 * (a₀ : ℤ) ^ 3
  · rcases hgdvd with ⟨A, hA⟩
    rcases cuspidal_real_bounds Y a₀ g t₀' hY ha₀ hg ht₀' with
      ⟨M₁, M₂, hM₂_nonneg, hM₂_lt_M₁, hw_mem_I, hM_diff_le⟩
    have hS_mem : ∀ w ∈ S,
        ∃ x : {u : (ZMod (t₀' ^ 2))ˣ // (u : ZMod (t₀' ^ 2)) ^ 2 = (A : ZMod (t₀' ^ 2))},
          ((w : ℝ) ∈ Set.Ioc (-M₁) (-M₂) ∨ (w : ℝ) ∈ Set.Ico M₂ M₁) ∧
            Int.ModEq ((t₀' ^ 2 : ℕ) : ℤ) w ((x.1 : ZMod (t₀' ^ 2)).val : ℤ) := by
      intro w hw
      rw [hS] at hw
      rcases hw with ⟨hw_cop, hw_dvd, hw_pos, hw_le⟩
      rcases cuspidal_exists_unit_sq_root a₀ g t₀' hg ht₀' A w hA hw_cop hw_dvd with ⟨x, hx_mod⟩
      exact ⟨x, hw_mem_I w hw_pos hw_le, hx_mod⟩
    have hcard := cuspidal_set_card_bound t₀' ht₀' A M₁ M₂ hM₂_nonneg hM₂_lt_M₁ S hS_fin hS_mem
    have hB_le :
        (M₁ - M₂) / (t₀' : ℝ) ^ 2 + 1 ≤
          min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
            ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) + 1 :=
      add_le_add hM_diff_le le_rfl
    exact hcard.trans (mul_le_mul_of_nonneg_left hB_le (by positivity))
  · have hS_empty : S = ∅ := by
      suffices ∀ w, w ∉ S by
        ext w
        simp [this w]
      intro w hw
      rw [hS] at hw
      have hdvd := hw.2.1
      have hg_dvd_mul : (g : ℤ) ^ 2 ∣ ((g : ℤ) * (t₀' : ℤ)) ^ 2 := ⟨(t₀' : ℤ) ^ 2, by ring⟩
      have hg_dvd_sub : (g : ℤ) ^ 2 ∣ 4 * (a₀ : ℤ) ^ 3 - ((g : ℤ) * w) ^ 2 :=
        dvd_trans hg_dvd_mul hdvd
      have hg_dvd_gw : (g : ℤ) ^ 2 ∣ ((g : ℤ) * w) ^ 2 := ⟨w ^ 2, by ring⟩
      have hg_dvd_4a : (g : ℤ) ^ 2 ∣ 4 * (a₀ : ℤ) ^ 3 := by
        have hsum := dvd_add hg_dvd_sub hg_dvd_gw
        simpa using hsum
      exact hgdvd hg_dvd_4a
    rw [hS_empty, Set.ncard_empty, Nat.cast_zero]
    have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := by positivity
    have ha₀_rpow_pos : (0 : ℝ) < (a₀ : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ha₀_pos _
    have hmin_nonneg :
        0 ≤ min (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ) / ((g : ℝ) * (t₀' : ℝ) ^ 2))
              ((g : ℝ) * Y / (2 * (a₀ : ℝ) ^ (3 / 2 : ℝ))) :=
      le_min (by positivity) (by positivity)
    have hfactor_nonneg : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ t₀'.primeFactors.card := by positivity
    exact mul_nonneg hfactor_nonneg (add_nonneg hmin_nonneg zero_le_one)

end Cl3DhN2Lattice
end
