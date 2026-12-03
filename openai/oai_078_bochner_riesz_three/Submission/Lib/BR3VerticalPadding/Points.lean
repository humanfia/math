/-
Actual planar populations from finite vertical energy padding.

Adapted from: here:o192
Own proofs by session x0732, first written under
Submission/Obl/br3_rw_upper_edge_fine_collision/ in commits
313dbec, 387199c and 7022cd7. No frozen obligation is assumed.
-/

import Submission.Lib.BR3VerticalPadding.Vertical
import Submission.Lib.BR3VerticalPadding.Labels

namespace Submission.Lib.BR3VerticalPadding

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

theorem copies_energy_eq (S : Finset Plane) (R : ℕ → ℝ) (n M : ℕ)
    (v : Fin M → ℝ) :
    (∑ a ∈ ((Finset.univ : Finset (Fin M)) ×ˢ S),
      ∑ k ∈ Finset.range (n + 1),
        (((((Finset.univ : Finset (Fin M)) ×ˢ S)).filter
          (fun b => dist (vshift (v b.1) b.2) (vshift (v a.1) a.2) ≤ 2 * R k)).card : ℝ) /
          R k) = ∑ i : Fin M, ∑ j : Fin M, verticalCost S R n (v i) (v j) := by
  classical
  have hcount (a : Fin M × Plane) (k : ℕ) :
      (((((Finset.univ : Finset (Fin M)) ×ˢ S)).filter
        (fun b => dist (vshift (v b.1) b.2) (vshift (v a.1) a.2) ≤ 2 * R k)).card : ℝ) =
      ∑ j : Fin M, ∑ y ∈ S,
        if dist (vshift (v j) y) (vshift (v a.1) a.2) ≤ 2 * R k then (1 : ℝ) else 0 := by
    rw [← Finset.sum_boole]
    exact Finset.sum_product ..
  simp_rw [hcount]
  rw [Finset.sum_product (Finset.univ : Finset (Fin M)) S]
  unfold verticalCost
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext k
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  rw [dist_comm]

/-- Vertical copies of a planar population of exponent at most one
contain actual separated points of exponent one. The number of copies and
both logarithmic losses are explicit. -/
theorem exists_vertical_padded_points (S : Finset Plane) (R : ℕ → ℝ) (n M K J : ℕ)
    {ρ q C : ℝ} (hS : S.Nonempty) (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hC : 1 ≤ C)
    (hNC : Nonconcentrated ρ q C S)
    (hM : 0 < M) (hK : 0 < K) (hMlarge : ρ ^ (q - 1) ≤ (M : ℝ))
    (hspacing : 1 / (K : ℝ) ≤ ρ)
    (hR : ∀ k ≤ n, ρ ≤ R k)
    (hcover : ∀ r : ℝ, ρ ≤ r → r ≤ 1 → ∃ k ≤ n, r ≤ R k ∧ R k ≤ 2 * r)
    (hcard : ((M * S.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ J) :
    ∃ (f : Fin M → Fin K) (Q : Finset Plane),
      Q ⊆ (((Finset.univ : Finset (Fin M)) ×ˢ S)).image
        (fun a => vshift (verticalGrid K (f a.1)) a.2) ∧ Q.Nonempty ∧
      Nonconcentrated ρ 1
        (10635264 * (2 * (8 * ((2 * C + 5) * (n + 1 : ℕ))) * (J + 1 : ℕ))) Q ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ρ ≤ dist x y := by
  classical
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let A : ℝ := (2 * C + 5) * (n + 1 : ℕ)
  have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hA : 1 ≤ A := by dsimp [A]; nlinarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hRpos : ∀ k ≤ n, 0 < R k := fun k hk => hρ.trans_le (hR k hk)
  have havg (j : Fin K) :
      (∑ i : Fin K, verticalCost S R n (verticalGrid K i) (verticalGrid K j)) ≤
        (Fintype.card (Fin K) : ℝ) * (5 * (n + 1 : ℕ) * (S.card : ℝ) ^ 2) := by
    simpa only [Fintype.card_fin] using
      verticalCost_grid_average S R n K hK
        (fun k hk => hspacing.trans (hR k hk)) (verticalGrid K j)
  obtain ⟨f, hf⟩ := exists_copies_energy
    (fun i j : Fin K => verticalCost S R n (verticalGrid K i) (verticalGrid K j))
    (A := 5 * (n + 1 : ℕ) * (S.card : ℝ) ^ 2)
    (B := 2 * C * (n + 1 : ℕ) * ρ ^ (q - 1) * (S.card : ℝ) ^ 2)
    (by positivity)
    (fun i j => verticalCost_symm S R n _ _)
    (fun i => verticalCost_diag S R n hρ hq hq1 hC hNC hR _)
    havg M
  let L := ((Finset.univ : Finset (Fin M)) ×ˢ S)
  let loc : Fin M × Plane → Plane := fun a => vshift (verticalGrid K (f a.1)) a.2
  have hL : L.Nonempty := Finset.Nonempty.product
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩ hS
  have hLcard : (L.card : ℝ) = (M : ℝ) * S.card := by simp [L]
  have henergy : (∑ a ∈ L, ∑ k ∈ Finset.range (n + 1),
      ((L.filter (fun b => dist (loc b) (loc a) ≤ 2 * R k)).card : ℝ) / R k) ≤
        A * (L.card : ℝ) ^ 2 := by
    change (∑ a ∈ ((Finset.univ : Finset (Fin M)) ×ˢ S),
      ∑ k ∈ Finset.range (n + 1),
        (((((Finset.univ : Finset (Fin M)) ×ˢ S)).filter
          (fun b => dist (vshift (verticalGrid K (f b.1)) b.2)
            (vshift (verticalGrid K (f a.1)) a.2) ≤ 2 * R k)).card : ℝ) / R k) ≤ _
    rw [copies_energy_eq S R n M (fun i => verticalGrid K (f i))]
    apply hf.trans
    have hscale : (M : ℝ) * ρ ^ (q - 1) ≤ (M : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hMlarge (Nat.cast_nonneg (α := ℝ) M)]
    rw [hLcard]
    dsimp [A]
    have hh := mul_le_mul_of_nonneg_right hscale
      (show 0 ≤ 2 * C * (n + 1 : ℕ) * (S.card : ℝ) ^ 2 by positivity)
    nlinarith only [hh]
  obtain ⟨U, hUL, hU, hret, hcounts⟩ :=
    labeled_counts_of_energy L loc R n hL (zero_lt_one.trans_le hA) hRpos henergy
  have hcounts' (z : Plane) (r : ℝ) (hρr : ρ ≤ r) (hr1 : r ≤ 1) :
      ((U.filter (fun a => dist (loc a) z ≤ r)).card : ℝ) ≤ 8 * A * r * U.card := by
    obtain ⟨k, hk, hrk, hkr⟩ := hcover r hρr hr1
    calc
      _ ≤ ((U.filter (fun a => dist (loc a) z ≤ R k)).card : ℝ) := by
        apply Nat.cast_le.mpr (Finset.card_le_card ?_)
        intro a ha
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.trans hrk⟩
      _ ≤ 4 * A * R k * U.card := hcounts z k hk
      _ ≤ 4 * A * (2 * r) * U.card := by gcongr
      _ = _ := by ring
  have hUcard : (U.card : ℝ) ≤ (2 : ℝ) ^ J := by
    apply (Nat.cast_le.mpr (Finset.card_le_card hUL)).trans
    simpa only [L, Finset.card_product, Finset.card_univ, Fintype.card_fin] using hcard
  obtain ⟨Q, hQU, hQ, hQNC, hQsep⟩ :=
    separated_image_of_labeled_counts U loc J hU hρ hρ4 (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 ≤ 8 * A) hUcard (by
        simpa only [Real.rpow_one] using hcounts')
  exact ⟨f, Q, hQU.trans (Finset.image_subset_image hUL), hQ, hQNC, hQsep⟩

end Submission.Lib.BR3VerticalPadding
