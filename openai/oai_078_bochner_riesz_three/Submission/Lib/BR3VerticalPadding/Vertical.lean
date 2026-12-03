/-
Actual planar populations from finite vertical energy padding.

Adapted from: here:o192
Own proofs by session x0732, first written under
Submission/Obl/br3_rw_upper_edge_fine_collision/ in commits
313dbec, 387199c and 7022cd7. No frozen obligation is assumed.
-/

import Submission.Lib.BR3Transport
import Submission.Lib.BR3TwoSided.Cells
import Submission.Lib.BR3VerticalPadding.Energy

namespace Submission.Lib.BR3VerticalPadding

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

noncomputable def vshift (v : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![x 0, x 1 + v]

noncomputable def verticalGrid (K : ℕ) (j : Fin K) : ℝ := j.val / (K : ℝ)

theorem verticalGrid_injective {K : ℕ} (hK : 0 < K) :
    Function.Injective (verticalGrid K) := by
  intro i j h
  apply Fin.ext
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hij : (i.val : ℝ) = j.val := (div_left_inj' hK').mp h
  exact_mod_cast hij

theorem verticalGrid_separated {K : ℕ} (hK : 0 < K) {i j : Fin K} (hij : i ≠ j) :
    1 / (K : ℝ) ≤ |verticalGrid K i - verticalGrid K j| := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have habs : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hgap : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
      linarith [neg_le_abs ((i.val : ℝ) - j.val)]
    · have hgap : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
      linarith [le_abs_self ((i.val : ℝ) - j.val)]
  dsimp only [verticalGrid]
  rw [← sub_div, abs_div,
    show |(K : ℝ)| = (K : ℝ) from abs_of_pos (Nat.cast_pos.mpr hK)]
  exact div_le_div_of_nonneg_right habs (Nat.cast_nonneg _)

/-- Averaging vertical translations controls one arbitrary vertical strip
at every radius above the translation-grid spacing. -/
theorem vertical_grid_interval_count {K : ℕ} (hK : 0 < K) {r : ℝ}
    (hKr : 1 / (K : ℝ) ≤ r) (a : ℝ) :
    (((Finset.univ : Finset (Fin K)).filter
      (fun j => |a + verticalGrid K j| ≤ 2 * r)).card : ℝ) ≤ 5 * r * K := by
  classical
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hr : 0 < r := (div_pos zero_lt_one hK').trans_le hKr
  let F := (Finset.univ : Finset (Fin K)).filter
    (fun j => |a + verticalGrid K j| ≤ 2 * r)
  let q : Fin K → ℝ := fun j => a + verticalGrid K j + 2 * r
  have hqinj : Function.Injective q := by
    intro i j h
    exact verticalGrid_injective hK (by dsimp [q] at h; linarith)
  have hcount := Submission.Lib.BR3Transport.separated_interval_card_le
    (F.image q) (div_pos zero_lt_one hK') (by positivity : 0 ≤ 4 * r) (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hh := (Finset.mem_filter.mp hj).2
      dsimp [q]
      exact ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩) (by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun h => hxy (congrArg q h)
      simpa only [q, show a + verticalGrid K i + 2 * r -
          (a + verticalGrid K j + 2 * r) = verticalGrid K i - verticalGrid K j by ring]
        using verticalGrid_separated hK hij)
  rw [Finset.card_image_of_injective _ hqinj] at hcount
  have hright : 4 * r / (1 / (K : ℝ)) + 1 ≤ 5 * r * K := by
    have hk : (1 : ℝ) ≤ r * K := (div_le_iff₀ hK').mp hKr
    simp only [div_eq_mul_inv, one_mul, inv_inv]
    nlinarith
  exact hcount.trans hright

theorem vshift_dist (v : ℝ) (x y : Plane) : dist (vshift v x) (vshift v y) = dist x y := by
  have heq (z : Plane) : vshift v z = z + WithLp.toLp 2 ![0, v] := by
    ext i
    fin_cases i <;> simp [vshift]
  rw [heq, heq, dist_add_right]

/-- Interaction energy of two entire translated copies. Locations may
coincide between copies; all original labels remain in this count. -/
noncomputable def verticalCost (S : Finset Plane) (R : ℕ → ℝ) (n : ℕ) (v w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (∑ x ∈ S, ∑ y ∈ S,
      if dist (vshift v x) (vshift w y) ≤ 2 * R k then (1 : ℝ) else 0) / R k

theorem verticalCost_symm (S : Finset Plane) (R : ℕ → ℝ) (n : ℕ) (v w : ℝ) :
    verticalCost S R n v w = verticalCost S R n w v := by
  classical
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  rw [dist_comm]

theorem sum_vertical_grid_ball {K : ℕ} (hK : 0 < K) {r : ℝ}
    (hKr : 1 / (K : ℝ) ≤ r) (x y : Plane) (w : ℝ) :
    (∑ j : Fin K, if dist (vshift (verticalGrid K j) x) (vshift w y) ≤ 2 * r
      then (1 : ℝ) else 0) ≤ 5 * r * K := by
  classical
  have hsub : (Finset.univ : Finset (Fin K)).filter
      (fun j => dist (vshift (verticalGrid K j) x) (vshift w y) ≤ 2 * r) ⊆
      (Finset.univ : Finset (Fin K)).filter
        (fun j => |(x 1 - y 1 - w) + verticalGrid K j| ≤ 2 * r) := by
    intro j hj
    have hjdist := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcoord := Submission.Lib.BR3TwoSided.Cells.abs_coord1_le_dist
      (vshift (verticalGrid K j) x) (vshift w y)
    change |(x 1 + verticalGrid K j) - (y 1 + w)| ≤ _ at hcoord
    convert hcoord.trans hjdist using 1 <;> congr 1 <;> ring
  have heq : (∑ j : Fin K, if dist (vshift (verticalGrid K j) x) (vshift w y) ≤ 2 * r
      then (1 : ℝ) else 0) = (((Finset.univ : Finset (Fin K)).filter
        (fun j => dist (vshift (verticalGrid K j) x) (vshift w y) ≤ 2 * r)).card : ℝ) := by
    simp only [Finset.sum_boole]
  rw [heq]
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (vertical_grid_interval_count hK hKr _)

theorem verticalCost_grid_average (S : Finset Plane) (R : ℕ → ℝ) (n K : ℕ)
    (hK : 0 < K) (hR : ∀ k ≤ n, 1 / (K : ℝ) ≤ R k) (w : ℝ) :
    (∑ j : Fin K, verticalCost S R n (verticalGrid K j) w) ≤
      (K : ℝ) * (5 * (n + 1 : ℕ) * (S.card : ℝ) ^ 2) := by
  classical
  have hRpos (k : ℕ) (hk : k ≤ n) : 0 < R k :=
    (div_pos zero_lt_one (Nat.cast_pos.mpr hK)).trans_le (hR k hk)
  have hsum (k : ℕ) (hk : k ≤ n) :
      (∑ j : Fin K, ∑ x ∈ S, ∑ y ∈ S,
        if dist (vshift (verticalGrid K j) x) (vshift w y) ≤ 2 * R k
          then (1 : ℝ) else 0) ≤ 5 * R k * K * (S.card : ℝ) ^ 2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, ∑ j : Fin K,
          if dist (vshift (verticalGrid K j) x) (vshift w y) ≤ 2 * R k
            then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_comm]
      _ ≤ ∑ _x ∈ S, ∑ _y ∈ S, 5 * R k * K := Finset.sum_le_sum (fun x hx =>
        Finset.sum_le_sum (fun y hy => sum_vertical_grid_ball hK (hR k hk) x y w))
      _ = _ := by simp; ring
  unfold verticalCost
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), 5 * K * (S.card : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [← Finset.sum_div]
      calc
        _ ≤ (5 * R k * K * (S.card : ℝ) ^ 2) / R k :=
          div_le_div_of_nonneg_right (hsum k hkn) (hRpos k hkn).le
        _ = _ := by field_simp [(hRpos k hkn).ne']
    _ = _ := by simp; ring

theorem verticalCost_diag (S : Finset Plane) (R : ℕ → ℝ) (n : ℕ)
    {ρ q C : ℝ} (hρ : 0 < ρ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hC : 1 ≤ C)
    (hNC : Submission.Lib.BR3Incidence.Nonconcentrated ρ q C S)
    (hR : ∀ k ≤ n, ρ ≤ R k) (v : ℝ) :
    verticalCost S R n v v ≤
      2 * C * (n + 1 : ℕ) * ρ ^ (q - 1) * (S.card : ℝ) ^ 2 := by
  classical
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have htwo : (2 : ℝ) ^ q ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq1
  have hcount (r : ℝ) (hr : ρ ≤ r) (z : Plane) :
      ((S.filter (fun y => dist y z ≤ 2 * r)).card : ℝ) ≤ C * (2 * r) ^ q * S.card := by
    by_cases h2r : 2 * r ≤ 1
    · exact hNC z (2 * r) (by linarith) h2r
    · have hpow : 1 ≤ (2 * r) ^ q :=
        Real.one_le_rpow (by linarith : (1 : ℝ) ≤ 2 * r) hq
      exact (Nat.cast_le.mpr (Finset.card_filter_le S _)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le hC hpow))
  unfold verticalCost
  calc
    _ ≤ ∑ _k ∈ Finset.range (n + 1),
        2 * C * ρ ^ (q - 1) * (S.card : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      have hr : 0 < R k := hρ.trans_le (hR k hkn)
      have hpair : (∑ x ∈ S, ∑ y ∈ S,
          if dist (vshift v x) (vshift v y) ≤ 2 * R k then (1 : ℝ) else 0) ≤
          C * (2 * R k) ^ q * (S.card : ℝ) ^ 2 := by
        simp_rw [vshift_dist]
        calc
          _ = ∑ x ∈ S, ((S.filter (fun y => dist y x ≤ 2 * R k)).card : ℝ) := by
            apply Finset.sum_congr rfl
            intro x hx
            simp only [dist_comm, Finset.sum_boole]
          _ ≤ ∑ _x ∈ S, C * (2 * R k) ^ q * S.card :=
            Finset.sum_le_sum (fun x hx => hcount (R k) (hR k hkn) x)
          _ = _ := by simp; ring
      have hfactor : (C * (2 * R k) ^ q) / R k ≤ 2 * C * ρ ^ (q - 1) := by
        calc
          _ = C * (2 : ℝ) ^ q * (R k) ^ (q - 1) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
              Real.rpow_sub hr, Real.rpow_one]
            ring
          _ ≤ C * 2 * ρ ^ (q - 1) := mul_le_mul
            (mul_le_mul_of_nonneg_left htwo hC0)
            (Real.rpow_le_rpow_of_nonpos hρ (hR k hkn) (by linarith))
            (Real.rpow_nonneg hr.le _) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ (C * (2 * R k) ^ q * (S.card : ℝ) ^ 2) / R k :=
          div_le_div_of_nonneg_right hpair hr.le
        _ = ((C * (2 * R k) ^ q) / R k) * (S.card : ℝ) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
    _ = _ := by simp; ring

end Submission.Lib.BR3VerticalPadding
