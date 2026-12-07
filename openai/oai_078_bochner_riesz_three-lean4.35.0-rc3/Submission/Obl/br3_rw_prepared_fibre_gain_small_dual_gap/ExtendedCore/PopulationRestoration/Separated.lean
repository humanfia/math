-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/PopulationRestoration/Separated.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree o146, x0738 at 004053fd399b0d2830d12b4885796b81522adfa6, Submission/Obl/br3_rw_fibre_prefix_excess_gain/PopulationRestoration/Separated.lean.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.Translations

/-!
# Removing cross collisions preserves a separated tagged population
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration

open Finset

/-- Delete only tags having a close point in another copy. One deleted tag
can be charged to one actual cross pair. Separation within each copy is kept. -/
theorem separated_tags_of_cross_pairs {X Y E : Type*}
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace E]
    (W : Finset X) (S : Finset Y) (q : X → Y → E) {r : ℝ}
    (hsep : ∀ v ∈ W, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist (q v x) (q v y)) :
    ∃ Q : Finset (X × Y), Q ⊆ W ×ˢ S ∧
      (W.card : ℝ) * S.card ≤ Q.card +
        ∑ v ∈ W, ∑ w ∈ W.erase v, ∑ x ∈ S,
          ((S.filter (fun y => dist (q v x) (q w y) ≤ r)).card : ℝ) ∧
      ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → r ≤ dist (q a.1 a.2) (q b.1 b.2) := by
  classical
  let good (v : X) (x : Y) :=
    ∀ w ∈ W, w ≠ v → ∀ y ∈ S, r < dist (q v x) (q w y)
  let Q := (W ×ˢ S).filter (fun a => good a.1 a.2)
  have hrow (v : X) (hv : v ∈ W) (x : Y) (hx : x ∈ S) :
      (1 : ℝ) ≤ (if good v x then (1 : ℝ) else 0) +
        ∑ w ∈ W.erase v, ((S.filter (fun y => dist (q v x) (q w y) ≤ r)).card : ℝ) := by
    by_cases hgood : good v x
    · rw [ite_eq_left hgood]
      exact le_add_of_nonneg_right (sum_nonneg fun w hw => Nat.cast_nonneg _)
    · rw [ite_eq_right hgood, zero_add]
      dsimp only [good] at hgood
      push Not at hgood
      obtain ⟨w, hw, hwv, y, hy, hdist⟩ := hgood
      have hone : (1 : ℝ) ≤
          ((S.filter (fun y => dist (q v x) (q w y) ≤ r)).card : ℝ) := by
        exact_mod_cast card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hdist⟩⟩
      exact hone.trans (single_le_sum
        (f := fun t => ((S.filter (fun y => dist (q v x) (q t y) ≤ r)).card : ℝ))
        (fun t ht => Nat.cast_nonneg _)
        (mem_erase.mpr ⟨hwv, hw⟩))
  have hcard : (Q.card : ℝ) = ∑ v ∈ W, ∑ x ∈ S, if good v x then (1 : ℝ) else 0 := by
    have h := sum_boole (s := W ×ˢ S) (p := fun a => good a.1 a.2) (R := ℝ)
    rw [sum_product] at h
    exact h.symm
  refine ⟨Q, filter_subset _ _, ?_, ?_⟩
  · calc
      _ = ∑ v ∈ W, ∑ x ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ v ∈ W, ∑ x ∈ S, ((if good v x then (1 : ℝ) else 0) +
          ∑ w ∈ W.erase v,
            ((S.filter (fun y => dist (q v x) (q w y) ≤ r)).card : ℝ)) := by
        exact sum_le_sum fun v hv => sum_le_sum fun x hx => hrow v hv x hx
      _ = Q.card + ∑ v ∈ W, ∑ w ∈ W.erase v, ∑ x ∈ S,
          ((S.filter (fun y => dist (q v x) (q w y) ≤ r)).card : ℝ) := by
        simp only [sum_add_distrib]
        rw [hcard]
        congr 1
        apply sum_congr rfl
        intro v _
        exact sum_comm
  · intro a ha b hb hab
    obtain ⟨haWS, hagood⟩ := mem_filter.mp ha
    obtain ⟨hbWS, hbgood⟩ := mem_filter.mp hb
    obtain ⟨haW, haS⟩ := mem_product.mp haWS
    obtain ⟨hbW, hbS⟩ := mem_product.mp hbWS
    by_cases hfirst : a.1 = b.1
    · have hsecond : a.2 ≠ b.2 := fun h => hab (Prod.ext hfirst h)
      simpa only [hfirst] using hsep b.1 hbW a.2 haS b.2 hbS hsecond
    · exact (hagood b.1 hbW (Ne.symm hfirst) b.2 hbS).le

open Submission.Lib.BR3Incidence (Plane)

/-- Specialization to actual translated source points. -/
theorem separated_translated_tags (W S : Finset Plane) {r : ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y) :
    ∃ Q : Finset (Plane × Plane), Q ⊆ W ×ˢ S ∧
      (W.card : ℝ) * S.card ≤ Q.card +
        ∑ v ∈ W, ∑ w ∈ W.erase v, closePairs S r v w ∧
      ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → r ≤ dist (a.2 + a.1) (b.2 + b.1) := by
  exact separated_tags_of_cross_pairs W S (fun v x => x + v)
    (fun v hv x hx y hy hxy => by simpa only [dist_add_right] using hsep x hx y hy hxy)

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration
