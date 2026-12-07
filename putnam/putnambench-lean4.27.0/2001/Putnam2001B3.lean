import Mathlib

open Topology Filter Polynomial Set
open scoped BigOperators

noncomputable abbrev putnam_2001_b3_solution : ℝ := 3
-- 3

private noncomputable def putnam_2001_b3_term (n : ℕ) : ℝ :=
  (((2 : ℝ) ^ (round (Real.sqrt (n : ℝ))) +
    (2 : ℝ) ^ (-(round (Real.sqrt (n : ℝ))))) / (2 : ℝ) ^ (n : ℝ))

private noncomputable def putnam_2001_b3_posTerm (n : Set.Ici (1 : ℕ)) : ℝ :=
  putnam_2001_b3_term n

private noncomputable def putnam_2001_b3_A (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (1 - (((n * n : ℕ) : ℤ)))

private lemma putnam_2001_b3_term_nonneg (n : ℕ) : 0 ≤ putnam_2001_b3_term n := by
  unfold putnam_2001_b3_term
  positivity

private lemma putnam_2001_b3_posTerm_nonneg (n : Set.Ici (1 : ℕ)) :
    0 ≤ putnam_2001_b3_posTerm n := by
  unfold putnam_2001_b3_posTerm
  exact putnam_2001_b3_term_nonneg n

private lemma putnam_2001_b3_A_nonneg (n : ℕ) : 0 ≤ putnam_2001_b3_A n := by
  unfold putnam_2001_b3_A
  positivity

private lemma putnam_2001_b3_round_sqrt_eq_of_bounds_int {n : ℕ} {k : ℤ}
    (hkpos : 0 < k) (hlow : k ^ 2 - k < (n : ℤ))
    (hup : (n : ℤ) ≤ k ^ 2 + k) :
    round (Real.sqrt (n : ℝ)) = k := by
  rw [round_eq_iff]
  constructor
  · have hlow_int : k ^ 2 - k + 1 ≤ (n : ℤ) := by omega
    have hlow_real : ((k ^ 2 - k + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hlow_int
    apply Real.le_sqrt_of_sq_le
    have : ((k : ℝ) - 1 / 2) ^ 2 ≤ (n : ℝ) := by
      norm_num [Int.cast_add, Int.cast_sub, Int.cast_pow] at hlow_real ⊢
      nlinarith
    exact this
  · have hup_real : (n : ℝ) ≤ ((k ^ 2 + k : ℤ) : ℝ) := by
      exact_mod_cast hup
    have hkp : 0 < (k : ℝ) + 1 / 2 := by
      have : (0 : ℝ) < k := by exact_mod_cast hkpos
      nlinarith
    rw [Real.sqrt_lt (show 0 ≤ (n : ℝ) by positivity) hkp.le]
    norm_num [Int.cast_add, Int.cast_pow] at hup_real ⊢
    nlinarith

private lemma putnam_2001_b3_round_sqrt_eq_of_block {n k : ℕ} (hk : 1 ≤ k)
    (hlo : k * k - k + 1 ≤ n) (hhi : n ≤ k * k + k) :
    round (Real.sqrt (n : ℝ)) = (k : ℤ) := by
  apply putnam_2001_b3_round_sqrt_eq_of_bounds_int (k := (k : ℤ))
  · exact_mod_cast hk
  · have hkk : k ≤ k * k := Nat.le_mul_of_pos_left k hk
    have hlo' : ((k * k - k + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hlo
    have hcast : ((k * k - k + 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 - (k : ℤ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hkk, Nat.cast_mul]
      ring
    rw [hcast] at hlo'
    omega
  · have hhi' : (n : ℤ) ≤ ((k * k + k : ℕ) : ℤ) := by exact_mod_cast hhi
    norm_num [Nat.cast_add, Nat.cast_mul] at hhi' ⊢
    nlinarith

private lemma putnam_2001_b3_geom_half_Icc (a b : ℕ) (hab : a ≤ b) :
    (∑ n ∈ Finset.Icc a b, ((1 / 2 : ℝ) ^ n)) =
      2 * ((1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ (b + 1)) := by
  rw [← Finset.Ico_add_one_right_eq_Icc a b]
  have h := geom_sum_Ico' (x := (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≠ 1)
      (m := a) (n := b + 1) (Nat.le_succ_of_le hab)
  calc
    (∑ n ∈ Finset.Ico a (b + 1), ((1 / 2 : ℝ) ^ n)) =
        (((1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ (b + 1)) / (1 - (1 / 2 : ℝ))) := by
      simpa [Nat.succ_eq_add_one] using h
    _ = 2 * ((1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ (b + 1)) := by ring

private lemma putnam_2001_b3_half_pow_eq_zpow (m : ℕ) :
    ((1 / 2 : ℝ) ^ m) = (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [one_div, inv_pow]
  rw [← zpow_natCast]
  rw [← zpow_neg]

private lemma putnam_2001_b3_zpow_mul_mul_two (a b : ℤ) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b * 2 = (2 : ℝ) ^ (a + b + 1) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  calc
    (2 : ℝ) ^ a * (2 : ℝ) ^ b * 2 =
        (2 : ℝ) ^ (a + b) * (2 : ℝ) ^ (1 : ℤ) := by
      rw [← zpow_add₀ h2]
      norm_num
    _ = (2 : ℝ) ^ (a + b + 1) := by
      rw [← zpow_add₀ h2]

private lemma putnam_2001_b3_A_eq (n : ℕ) :
    putnam_2001_b3_A n = 2 * ((1 / 2 : ℝ) ^ (n * n)) := by
  unfold putnam_2001_b3_A
  rw [putnam_2001_b3_half_pow_eq_zpow]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [show (1 - (((n * n : ℕ) : ℤ)) : ℤ) = 1 + -(((n * n : ℕ) : ℤ)) by omega]
  rw [zpow_add₀ h2]
  norm_num

private lemma putnam_2001_b3_tendsto_A :
    Tendsto putnam_2001_b3_A atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => n * n) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max b 1, ?_⟩
    intro a ha
    have hb : b ≤ a := le_trans (le_max_left b 1) ha
    have ha1 : 1 ≤ a := le_trans (le_max_right b 1) ha
    exact hb.trans (Nat.le_mul_of_pos_right a ha1)
  have hpow : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul := (hpow.comp hsq).const_mul (2 : ℝ)
  have hmul0 : Tendsto (fun k => 2 * ((fun m : ℕ => (1 / 2 : ℝ) ^ m) ((fun n : ℕ => n * n) k)))
      atTop (𝓝 0) := by
    simpa using hmul
  convert hmul0 using 1
  ext n
  exact putnam_2001_b3_A_eq n

private lemma putnam_2001_b3_term_of_round (k n : ℕ)
    (hround : round (Real.sqrt (n : ℝ)) = (k : ℤ)) :
    putnam_2001_b3_term n =
      (((2 : ℝ) ^ (k : ℤ) + (2 : ℝ) ^ (-(k : ℤ))) * ((1 / 2 : ℝ) ^ n)) := by
  unfold putnam_2001_b3_term
  rw [hround]
  rw [Real.rpow_natCast]
  field_simp [one_div]
  rw [← mul_pow]
  norm_num

private lemma putnam_2001_b3_block_alg_zpow (k : ℕ) (hk : 1 ≤ k) :
    (((2 : ℝ) ^ (k : ℤ) + (2 : ℝ) ^ (-(k : ℤ))) *
      (2 * ((2 : ℝ) ^ (-((k * k - k + 1 : ℕ) : ℤ)) -
        (2 : ℝ) ^ (-((k * k + k + 1 : ℕ) : ℤ))))) =
      putnam_2001_b3_A (k - 1) - putnam_2001_b3_A (k + 1) := by
  have hkk : k ≤ k * k := Nat.le_mul_of_pos_left k hk
  have hA :
      (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((k * k - k + 1 : ℕ) : ℤ)) * 2 =
        (2 : ℝ) ^ (1 - (((k - 1) * (k - 1) : ℕ) : ℤ)) := by
    calc
      (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((k * k - k + 1 : ℕ) : ℤ)) * 2
          = (2 : ℝ) ^ ((k : ℤ) + -((k * k - k + 1 : ℕ) : ℤ) + 1) := by
            exact putnam_2001_b3_zpow_mul_mul_two (k : ℤ)
              (-((k * k - k + 1 : ℕ) : ℤ))
      _ = (2 : ℝ) ^ (1 - (((k - 1) * (k - 1) : ℕ) : ℤ)) := by
            congr 1
            norm_num [Nat.cast_add, Nat.cast_sub hkk, Nat.cast_sub hk, Nat.cast_mul]
            ring
  have hB :
      (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((k * k + k + 1 : ℕ) : ℤ)) * 2 =
        (2 : ℝ) ^ (-(((k * k : ℕ) : ℤ))) := by
    calc
      (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((k * k + k + 1 : ℕ) : ℤ)) * 2
          = (2 : ℝ) ^ ((k : ℤ) + -((k * k + k + 1 : ℕ) : ℤ) + 1) := by
            exact putnam_2001_b3_zpow_mul_mul_two (k : ℤ)
              (-((k * k + k + 1 : ℕ) : ℤ))
      _ = (2 : ℝ) ^ (-(((k * k : ℕ) : ℤ))) := by
            congr 1
            norm_num [Nat.cast_add, Nat.cast_mul]
            ring
  have hC :
      (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k * k - k + 1 : ℕ) : ℤ)) * 2 =
        (2 : ℝ) ^ (-(((k * k : ℕ) : ℤ))) := by
    calc
      (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k * k - k + 1 : ℕ) : ℤ)) * 2
          = (2 : ℝ) ^ (-(k : ℤ) + -((k * k - k + 1 : ℕ) : ℤ) + 1) := by
            exact putnam_2001_b3_zpow_mul_mul_two (-(k : ℤ))
              (-((k * k - k + 1 : ℕ) : ℤ))
      _ = (2 : ℝ) ^ (-(((k * k : ℕ) : ℤ))) := by
            congr 1
            norm_num [Nat.cast_add, Nat.cast_sub hkk, Nat.cast_mul]
            ring
  have hD :
      (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k * k + k + 1 : ℕ) : ℤ)) * 2 =
        (2 : ℝ) ^ (1 - (((k + 1) * (k + 1) : ℕ) : ℤ)) := by
    calc
      (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k * k + k + 1 : ℕ) : ℤ)) * 2
          = (2 : ℝ) ^ (-(k : ℤ) + -((k * k + k + 1 : ℕ) : ℤ) + 1) := by
            exact putnam_2001_b3_zpow_mul_mul_two (-(k : ℤ))
              (-((k * k + k + 1 : ℕ) : ℤ))
      _ = (2 : ℝ) ^ (1 - (((k + 1) * (k + 1) : ℕ) : ℤ)) := by
            congr 1
            norm_num [Nat.cast_add, Nat.cast_mul]
            ring
  have hA' :
      (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((1 + (k ^ 2 - k) : ℕ) : ℤ)) * 2 =
        (2 : ℝ) ^ (1 - (((k - 1) ^ 2 : ℕ) : ℤ)) := by
    simpa [putnam_2001_b3_A, pow_two, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hA
  have hB' :
      (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((1 + k + k ^ 2 : ℕ) : ℤ)) * 2 =
        (2 : ℝ) ^ (-(((k ^ 2 : ℕ) : ℤ))) := by
    simpa [pow_two, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hB
  have hC' :
      (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((1 + (k ^ 2 - k) : ℕ) : ℤ)) * 2 =
        (2 : ℝ) ^ (-(((k ^ 2 : ℕ) : ℤ))) := by
    simpa [pow_two, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hC
  have hD' :
      (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((1 + k + k ^ 2 : ℕ) : ℤ)) * 2 =
        (2 : ℝ) ^ (1 - (((k + 1) ^ 2 : ℕ) : ℤ)) := by
    simpa [pow_two, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hD
  unfold putnam_2001_b3_A
  ring_nf
  rw [hA', hB', hC', hD']
  ring_nf

private lemma putnam_2001_b3_block_sum (k : ℕ) (hk : 1 ≤ k) :
    (∑ n ∈ Finset.Icc (k * k - k + 1) (k * k + k), putnam_2001_b3_term n) =
      putnam_2001_b3_A (k - 1) - putnam_2001_b3_A (k + 1) := by
  have hab : k * k - k + 1 ≤ k * k + k := by omega
  calc
    (∑ n ∈ Finset.Icc (k * k - k + 1) (k * k + k), putnam_2001_b3_term n)
        = ∑ n ∈ Finset.Icc (k * k - k + 1) (k * k + k),
            (((2 : ℝ) ^ (k : ℤ) + (2 : ℝ) ^ (-(k : ℤ))) * ((1 / 2 : ℝ) ^ n)) := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          rcases Finset.mem_Icc.mp hn with ⟨hlo, hhi⟩
          exact putnam_2001_b3_term_of_round k n
            (putnam_2001_b3_round_sqrt_eq_of_block hk hlo hhi)
    _ = (((2 : ℝ) ^ (k : ℤ) + (2 : ℝ) ^ (-(k : ℤ))) *
          (∑ n ∈ Finset.Icc (k * k - k + 1) (k * k + k), ((1 / 2 : ℝ) ^ n))) := by
          rw [Finset.mul_sum]
    _ = (((2 : ℝ) ^ (k : ℤ) + (2 : ℝ) ^ (-(k : ℤ))) *
          (2 * ((1 / 2 : ℝ) ^ (k * k - k + 1) - (1 / 2 : ℝ) ^ (k * k + k + 1)))) := by
          rw [putnam_2001_b3_geom_half_Icc _ _ hab]
    _ = (((2 : ℝ) ^ (k : ℤ) + (2 : ℝ) ^ (-(k : ℤ))) *
          (2 * ((2 : ℝ) ^ (-((k * k - k + 1 : ℕ) : ℤ)) -
            (2 : ℝ) ^ (-((k * k + k + 1 : ℕ) : ℤ))))) := by
          rw [putnam_2001_b3_half_pow_eq_zpow, putnam_2001_b3_half_pow_eq_zpow]
    _ = putnam_2001_b3_A (k - 1) - putnam_2001_b3_A (k + 1) :=
          putnam_2001_b3_block_alg_zpow k hk

private lemma putnam_2001_b3_partial_sum_blocks (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 (N * N + N), putnam_2001_b3_term n) =
      3 - putnam_2001_b3_A N - putnam_2001_b3_A (N + 1) := by
  induction N with
  | zero =>
      unfold putnam_2001_b3_A
      norm_num
  | succ N ih =>
      let oldB := N * N + N
      let newB := (N + 1) * (N + 1) + (N + 1)
      have hle1 : 1 ≤ oldB + 1 := by omega
      have holdnew : oldB + 1 ≤ newB + 1 := by
        dsimp [oldB, newB]
        nlinarith [sq_nonneg (N : ℤ)]
      have hsplit := Finset.sum_Ico_consecutive (f := putnam_2001_b3_term)
        (m := 1) (n := oldB + 1) (k := newB + 1) hle1 holdnew
      rw [Finset.Ico_add_one_right_eq_Icc 1 oldB] at hsplit
      rw [Finset.Ico_add_one_right_eq_Icc (oldB + 1) newB] at hsplit
      rw [Finset.Ico_add_one_right_eq_Icc 1 newB] at hsplit
      have hdecomp :
          (∑ n ∈ Finset.Icc 1 ((N + 1) * (N + 1) + (N + 1)), putnam_2001_b3_term n) =
            (∑ n ∈ Finset.Icc 1 (N * N + N), putnam_2001_b3_term n) +
              (∑ n ∈ Finset.Icc (N * N + N + 1)
                ((N + 1) * (N + 1) + (N + 1)), putnam_2001_b3_term n) := by
        dsimp [oldB, newB] at hsplit
        exact hsplit.symm
      rw [hdecomp, ih]
      have hbraw := putnam_2001_b3_block_sum (N + 1) (Nat.succ_le_succ (Nat.zero_le N))
      have hlow : (N + 1) * (N + 1) - (N + 1) + 1 = N * N + N + 1 := by
        have hsub : (N + 1) * (N + 1) - (N + 1) = N * N + N := by
          apply Nat.sub_eq_of_eq_add
          ring
        rw [hsub]
      rw [hlow] at hbraw
      have hb :
          (∑ n ∈ Finset.Icc (N * N + N + 1)
              ((N + 1) * (N + 1) + (N + 1)), putnam_2001_b3_term n) =
            putnam_2001_b3_A N - putnam_2001_b3_A (N + 2) := by
        simpa [putnam_2001_b3_A, pow_two, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
          Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hbraw
      rw [hb]
      ring

private def putnam_2001_b3_posIcc (B : ℕ) : Finset (Set.Ici (1 : ℕ)) :=
  (Finset.Icc (⟨1, by simp [Set.mem_Ici]⟩ : Set.Ici (1 : ℕ))
      (⟨B + 1, by simp [Set.mem_Ici]⟩ : Set.Ici (1 : ℕ))).filter (fun x => (x : ℕ) ≤ B)

private lemma putnam_2001_b3_mem_posIcc {B : ℕ} {x : Set.Ici (1 : ℕ)} :
    x ∈ putnam_2001_b3_posIcc B ↔ (x : ℕ) ∈ Finset.Icc 1 B := by
  unfold putnam_2001_b3_posIcc
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hxB⟩
    exact ⟨x.2, hxB⟩
  · intro hx
    exact ⟨⟨by exact_mod_cast hx.1, by exact_mod_cast (hx.2.trans (Nat.le_succ B))⟩, hx.2⟩

private lemma putnam_2001_b3_sum_posIcc (B : ℕ) :
    (∑ x ∈ putnam_2001_b3_posIcc B, putnam_2001_b3_posTerm x) =
      ∑ n ∈ Finset.Icc 1 B, putnam_2001_b3_term n := by
  refine Finset.sum_bij'
    (fun x _ => (x : ℕ))
    (fun n hn => (⟨n, (Finset.mem_Icc.mp hn).1⟩ : Set.Ici (1 : ℕ)))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact putnam_2001_b3_mem_posIcc.mp hx
  · intro n hn
    exact putnam_2001_b3_mem_posIcc.mpr hn
  · intro x _
    apply Subtype.ext
    rfl
  · intro n _
    rfl
  · intro x _
    rfl

private lemma putnam_2001_b3_summable_posTerm :
    Summable putnam_2001_b3_posTerm := by
  refine summable_of_sum_le (f := putnam_2001_b3_posTerm) (c := 3)
    (fun n => putnam_2001_b3_posTerm_nonneg n) ?_
  intro u
  let emb : Set.Ici (1 : ℕ) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let image : Finset ℕ := u.map emb
  obtain ⟨B, hB⟩ := Finset.exists_nat_subset_range image
  have himage_subset : image ⊆ Finset.Icc 1 (B * B + B) := by
    intro m hm
    have hmrange : m ∈ Finset.range B := hB hm
    have hlt : m < B := Finset.mem_range.mp hmrange
    have hupper : m ≤ B * B + B := by
      exact (Nat.le_of_lt hlt).trans (Nat.le_add_left B (B * B))
    have hlower : 1 ≤ m := by
      rcases Finset.mem_map.mp hm with ⟨x, _, rfl⟩
      exact x.2
    exact Finset.mem_Icc.mpr ⟨hlower, hupper⟩
  have hmap : (∑ x ∈ image, putnam_2001_b3_term x) =
      ∑ x ∈ u, putnam_2001_b3_posTerm x := by
    dsimp [image, emb, putnam_2001_b3_posTerm]
    exact Finset.sum_map u ⟨Subtype.val, Subtype.val_injective⟩ putnam_2001_b3_term
  calc
    ∑ x ∈ u, putnam_2001_b3_posTerm x = ∑ x ∈ image, putnam_2001_b3_term x := hmap.symm
    _ ≤ ∑ x ∈ Finset.Icc 1 (B * B + B), putnam_2001_b3_term x :=
      Finset.sum_le_sum_of_subset_of_nonneg himage_subset
        (fun x _ _ => putnam_2001_b3_term_nonneg x)
    _ = 3 - putnam_2001_b3_A B - putnam_2001_b3_A (B + 1) :=
      putnam_2001_b3_partial_sum_blocks B
    _ ≤ 3 := by nlinarith [putnam_2001_b3_A_nonneg B, putnam_2001_b3_A_nonneg (B + 1)]

private lemma putnam_2001_b3_tendsto_posIcc :
    Tendsto (fun N : ℕ => putnam_2001_b3_posIcc (N * N + N)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro u
  let emb : Set.Ici (1 : ℕ) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let image : Finset ℕ := u.map emb
  obtain ⟨B, hB⟩ := Finset.exists_nat_subset_range image
  refine ⟨B, ?_⟩
  intro N hN x hx
  rw [putnam_2001_b3_mem_posIcc]
  have hximage : (x : ℕ) ∈ image := by
    dsimp [image, emb]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have hltB : (x : ℕ) < B := Finset.mem_range.mp (hB hximage)
  have hxleN : (x : ℕ) ≤ N := (Nat.le_of_lt hltB).trans hN
  have hupper : (x : ℕ) ≤ N * N + N := hxleN.trans (Nat.le_add_left N (N * N))
  exact Finset.mem_Icc.mpr ⟨x.2, hupper⟩

private lemma putnam_2001_b3_hasSum : HasSum putnam_2001_b3_posTerm 3 := by
  have hnorm : Summable fun n => ‖putnam_2001_b3_posTerm n‖ :=
    summable_norm_iff.mpr putnam_2001_b3_summable_posTerm
  refine hasSum_of_subseq_of_summable hnorm putnam_2001_b3_tendsto_posIcc ?_
  have hsucc : Tendsto (fun N : ℕ => N + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, ?_⟩
    intro a ha
    omega
  have hA0 : Tendsto (fun N : ℕ => putnam_2001_b3_A N) atTop (𝓝 0) :=
    putnam_2001_b3_tendsto_A
  have hA1 : Tendsto (fun N : ℕ => putnam_2001_b3_A (N + 1)) atTop (𝓝 0) :=
    hA0.comp hsucc
  have hlim : Tendsto (fun N : ℕ =>
      3 - putnam_2001_b3_A N - putnam_2001_b3_A (N + 1)) atTop (𝓝 3) := by
    simpa using (tendsto_const_nhds.sub hA0).sub hA1
  convert hlim using 1
  ext N
  rw [putnam_2001_b3_sum_posIcc, putnam_2001_b3_partial_sum_blocks]

/--
For any positive integer $n$, let $\langle n \rangle$ denote the closest integer to $\sqrt{n}$. Evaluate $\sum_{n=1}^\infty \frac{2^{\langle n \rangle}+2^{-\langle n \rangle}}{2^n}$.
-/
theorem putnam_2001_b3
: ∑' n : Set.Ici 1, ((2 : ℝ) ^ (round (Real.sqrt n)) + (2 : ℝ) ^ (-round (Real.sqrt n))) / 2 ^ (n : ℝ) = putnam_2001_b3_solution :=
by
  have h := putnam_2001_b3_hasSum.tsum_eq
  simpa [putnam_2001_b3_solution, putnam_2001_b3_posTerm, putnam_2001_b3_term] using h
