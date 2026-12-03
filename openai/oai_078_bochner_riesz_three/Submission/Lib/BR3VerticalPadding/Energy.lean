/-
Actual planar populations from finite vertical energy padding.

Adapted from: here:o192
Own proofs by session x0732, first written under
Submission/Obl/br3_rw_upper_edge_fine_collision/ in commits
313dbec, 387199c and 7022cd7. No frozen obligation is assumed.
-/

import Mathlib

namespace Submission.Lib.BR3VerticalPadding

open scoped BigOperators

/-- Uniform control of the average interaction of one translate with
every old translate permits arbitrarily many copies with quadratic energy
control. The selection is finite and deterministic. -/
theorem exists_copies_energy {G : Type*} [Fintype G] [Nonempty G]
    (cost : G → G → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hsymm : ∀ g h, cost g h = cost h g)
    (hdiag : ∀ g, cost g g ≤ B)
    (haverage : ∀ h, (∑ g : G, cost g h) ≤ Fintype.card G * A)
    (m : ℕ) : ∃ f : Fin m → G,
      (∑ i : Fin m, ∑ j : Fin m, cost (f i) (f j)) ≤ m * B + (m : ℝ) ^ 2 * A := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨f, hf⟩ := ih
    have havg : (∑ g : G, ∑ j : Fin m, cost g (f j)) ≤
        ∑ _g : G, (m : ℝ) * A := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _j : Fin m, (Fintype.card G : ℝ) * A :=
          Finset.sum_le_sum (fun j _ => haverage (f j))
        _ = _ := by simp; ring
    obtain ⟨g, _, hg⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty havg
    let f' : Fin (m + 1) → G := Fin.cons g f
    refine ⟨f', ?_⟩
    have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        cost (f' i) (f' j)) =
        cost g g + 2 * (∑ j : Fin m, cost g (f j)) +
          (∑ i : Fin m, ∑ j : Fin m, cost (f i) (f j)) := by
      simp only [f', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Finset.sum_add_distrib]
      rw [show (∑ i : Fin m, cost (f i) g) = ∑ i : Fin m, cost g (f i) from
        Finset.sum_congr rfl (fun i _ => hsymm (f i) g)]
      ring
    rw [hsplit]
    push_cast
    nlinarith [hdiag g]

/-- A dyadic interaction bound yields a large labeled subpopulation with
simultaneous ball counts, including coincident locations. -/
theorem labeled_counts_of_energy {X E : Type*} [DecidableEq X] [PseudoMetricSpace E]
    (S : Finset X) (q : X → E) (R : ℕ → ℝ) (n : ℕ) {A : ℝ}
    (hS : S.Nonempty) (hA : 0 < A) (hR : ∀ k ≤ n, 0 < R k)
    (henergy : (∑ x ∈ S, ∑ k ∈ Finset.range (n + 1),
      ((S.filter (fun y => dist (q y) (q x) ≤ 2 * R k)).card : ℝ) / R k) ≤
        A * (S.card : ℝ) ^ 2) :
    ∃ U ⊆ S, U.Nonempty ∧ (S.card : ℝ) ≤ 2 * U.card ∧
      ∀ (z : E) (k : ℕ), k ≤ n →
        ((U.filter (fun x => dist (q x) z ≤ R k)).card : ℝ) ≤
          4 * A * R k * U.card := by
  classical
  let p : X → ℝ := fun x => ∑ k ∈ Finset.range (n + 1),
    ((S.filter (fun y => dist (q y) (q x) ≤ 2 * R k)).card : ℝ) / R k
  have hp (x : X) : 0 ≤ p x := Finset.sum_nonneg (fun k hk =>
    div_nonneg (Nat.cast_nonneg _) (hR k (by have := Finset.mem_range.mp hk; omega)).le)
  let U := S.filter (fun x => p x ≤ 2 * A * S.card)
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have hN : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hbad : 2 * A * S.card * ((S \ U).card : ℝ) ≤ A * (S.card : ℝ) ^ 2 := by
    calc
      _ = ∑ _x ∈ S \ U, 2 * A * S.card := by simp; ring
      _ ≤ ∑ x ∈ S \ U, p x := by
        apply Finset.sum_le_sum
        intro x hx
        have hxS := (Finset.mem_sdiff.mp hx).1
        have hxU := (Finset.mem_sdiff.mp hx).2
        exact (lt_of_not_ge (fun h => hxU (Finset.mem_filter.mpr ⟨hxS, h⟩))).le
      _ ≤ ∑ x ∈ S, p x := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset) (fun x _ _ => hp x)
      _ ≤ _ := henergy
  have hbadcard : 2 * ((S \ U).card : ℝ) ≤ S.card := by
    apply (mul_le_mul_iff_of_pos_left (mul_pos hA hN)).mp
    nlinarith only [hbad]
  have hsplit : ((S \ U).card : ℝ) + U.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hUS
  have hret : (S.card : ℝ) ≤ 2 * U.card := by linarith
  have hU : U.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < U.card := by linarith
    exact_mod_cast this)
  refine ⟨U, hUS, hU, hret, ?_⟩
  intro z k hk
  have hRk : 0 < R k := hR k hk
  by_cases hempty : (U.filter (fun x => dist (q x) z ≤ R k)).Nonempty
  · obtain ⟨x, hx⟩ := hempty
    have hxU := (Finset.mem_filter.mp hx).1
    have hxz := (Finset.mem_filter.mp hx).2
    have hcount : ((U.filter (fun y => dist (q y) z ≤ R k)).card : ℝ) ≤
        ((S.filter (fun y => dist (q y) (q x) ≤ 2 * R k)).card : ℝ) := by
      apply Nat.cast_le.mpr (Finset.card_le_card ?_)
      intro y hy
      obtain ⟨hyU, hyz⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hUS hyU, by
        calc dist (q y) (q x) ≤ dist (q y) z + dist z (q x) := dist_triangle _ _ _
          _ ≤ R k + R k := add_le_add hyz (by simpa only [dist_comm] using hxz)
          _ = _ := by ring⟩
    have hterm :
        ((S.filter (fun y => dist (q y) (q x) ≤ 2 * R k)).card : ℝ) / R k ≤ p x := by
      dsimp only [p]
      apply Finset.single_le_sum (f := fun j =>
        ((S.filter (fun y => dist (q y) (q x) ≤ 2 * R j)).card : ℝ) / R j) (a := k)
      · intro j hj
        exact div_nonneg (Nat.cast_nonneg _)
          (hR j (by have := Finset.mem_range.mp hj; omega)).le
      · exact Finset.mem_range.mpr (by omega)
    have hlocal := (div_le_iff₀ (hR k hk)).mp hterm
    have hpx : p x ≤ 2 * A * S.card := (Finset.mem_filter.mp hxU).2
    calc
      _ ≤ ((S.filter (fun y => dist (q y) (q x) ≤ 2 * R k)).card : ℝ) := hcount
      _ ≤ p x * R k := hlocal
      _ ≤ (2 * A * S.card) * R k := mul_le_mul_of_nonneg_right hpx (hR k hk).le
      _ ≤ (2 * A * (2 * U.card)) * R k := by
        gcongr
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty, Nat.cast_zero]
    positivity

end Submission.Lib.BR3VerticalPadding
