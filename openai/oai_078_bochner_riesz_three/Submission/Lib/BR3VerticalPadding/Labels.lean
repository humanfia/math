/-
Actual planar populations from finite vertical energy padding.

Adapted from: here:o192
Own proofs by session x0732, first written under
Submission/Obl/br3_rw_upper_edge_fine_collision/ in commits
313dbec, 387199c and 7022cd7. No frozen obligation is assumed.
-/

import Submission.Lib.BR3VerticalPadding.Classes
import Submission.Lib.BR3UnseparatedSampling

namespace Submission.Lib.BR3VerticalPadding

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- Counting a labeled population through its actual image retains every
multiplicity. No injectivity of the location map is assumed. -/
theorem sum_fiber_card {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (S : Finset X) (q : X → Y) (U : Finset Y) :
    (∑ y ∈ U, ((S.filter (fun x => q x = y)).card : ℝ)) =
      ((S.filter (fun x => q x ∈ U)).card : ℝ) := by
  classical
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp

/-- A finite Frostman law with integer multiplicities has an actual
separated Frostman population, at a logarithmic cost in the label count. -/
theorem separated_image_of_labeled_counts {X : Type*} [DecidableEq X]
    (S : Finset X) (q : X → Plane) (J : ℕ) {δ d C : ℝ}
    (hS : S.Nonempty) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hC : 1 ≤ C)
    (hcard : (S.card : ℝ) ≤ (2 : ℝ) ^ J)
    (hcount : ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
      ((S.filter (fun x => dist (q x) z ≤ r)).card : ℝ) ≤ C * r ^ d * S.card) :
    ∃ V : Finset Plane, V ⊆ S.image q ∧ V.Nonempty ∧
      Nonconcentrated δ d (10635264 * (2 * C * (J + 1 : ℕ))) V ∧
      ∀ x ∈ V, ∀ y ∈ V, x ≠ y → δ ≤ dist x y := by
  classical
  let B := S.image q
  let w : Plane → ℝ := fun y => ((S.filter (fun x => q x = y)).card : ℝ)
  have hmass : (∑ y ∈ B, w y) = S.card := by
    rw [show (∑ y ∈ B, w y) =
      (∑ y ∈ B, ((S.filter (fun x => q x = y)).card : ℝ)) from rfl,
      sum_fiber_card]
    have hf : S.filter (fun x => q x ∈ B) = S := by
      ext x
      simp only [Finset.mem_filter, B, Finset.mem_image]
      exact ⟨fun h => h.1, fun h => ⟨h, ⟨x, h, rfl⟩⟩⟩
    rw [hf]
  have hpos : 0 < ∑ y ∈ B, w y := by rw [hmass]; exact Nat.cast_pos.mpr hS.card_pos
  obtain ⟨U, j, hUB, hU, hj, hw, hretain⟩ :=
    exists_positive_weight_class B w J (by
      intro y hy _
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hm : x ∈ S.filter (fun x' => q x' = q x) := Finset.mem_filter.mpr ⟨hx, rfl⟩
      dsimp [w]
      exact_mod_cast (Finset.one_le_card.mpr ⟨x, hm⟩)) (by
      intro y hy
      exact (Nat.cast_le.mpr (Finset.card_filter_le S _)).trans hcard) hpos
  have htotal : (S.card : ℝ) ≤
      (J + 1 : ℕ) * (2 * (2 : ℝ) ^ j * U.card) := by
    rw [← hmass]
    apply hretain.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      (∑ y ∈ U, w y) ≤ ∑ _y ∈ U, (2 : ℝ) ^ (j + 1) :=
        Finset.sum_le_sum (fun y hy => (hw y hy).2.le)
      _ = _ := by rw [pow_succ]; simp; ring
  have hNC : Nonconcentrated δ d (2 * C * (J + 1 : ℕ)) U := by
    intro z r hδr hr1
    have hr : 0 < r := hδ.trans_le hδr
    have hlo : (2 : ℝ) ^ j * ((U.filter (fun y => dist y z ≤ r)).card : ℝ) ≤
        ∑ y ∈ U.filter (fun y => dist y z ≤ r), w y := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using Finset.sum_le_sum
        (fun y hy => (hw y (Finset.mem_filter.mp hy).1).1)
    have hlocal : (2 : ℝ) ^ j * ((U.filter (fun y => dist y z ≤ r)).card : ℝ) ≤
        C * r ^ d * S.card := by
      apply hlo.trans
      change (∑ y ∈ U.filter (fun y => dist y z ≤ r),
        ((S.filter (fun x => q x = y)).card : ℝ)) ≤ _
      rw [sum_fiber_card]
      apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hcount z r hδr hr1)
      intro x hx
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2⟩
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < (2 : ℝ) ^ j)).mp
    calc
      _ ≤ C * r ^ d * S.card := hlocal
      _ ≤ C * r ^ d * ((J + 1 : ℕ) * (2 * (2 : ℝ) ^ j * U.card)) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
      _ = _ := by ring
  have hconst : 1 ≤ 2 * C * (J + 1 : ℕ) := by
    have hj1 : (1 : ℝ) ≤ (J + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le J)
    nlinarith
  obtain ⟨V, hVU, hV, _, hVNC, hVsep⟩ :=
    Submission.Lib.BR3UnseparatedSampling.separated_frostman_selection
      hδ hδ4 hd hd2 hconst U hU hNC
  exact ⟨V, hVU.trans hUB, hV, hVNC, hVsep⟩

end Submission.Lib.BR3VerticalPadding
