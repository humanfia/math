-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/PopulationRestoration/Translations.lean.
-- Existing source and provenance comments are retained below.
-- Adapted from this LOT tree o146, x0738 at 004053fd399b0d2830d12b4885796b81522adfa6, Submission/Obl/br3_rw_fibre_prefix_excess_gain/PopulationRestoration/Translations.lean.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.Finite
import Submission.Obl.br3_rw_epsilon_gain.TorusGrid
import Submission.Lib.BR3TwoSided.Packing

/-!
# Ball means and close pairs of bounded grid translations

The translation grid is used as an ordinary finite planar set. No reduction
modulo the grid period is made when translating the source population.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3AffineGain.SamplingCore

/-- Translating the source is equivalent to translating the ball centre in
the opposite direction. -/
theorem dist_translated (x v z : Plane) : dist (x + v) z = dist v (z - x) := by
  simp only [dist_eq_norm]
  congr 1
  abel

/-- The exact finite average of translated ball counts. -/
theorem sum_translated_ball (V S : Finset Plane) (z : Plane) (r : ℝ) :
    (∑ v ∈ V, ((S.filter (fun x => dist (x + v) z ≤ r)).card : ℝ)) =
      ∑ x ∈ S, ((V.filter (fun v => dist v (z - x) ≤ r)).card : ℝ) := by
  classical
  calc
    _ = ∑ v ∈ V, ∑ x ∈ S, if dist (x + v) z ≤ r then (1 : ℝ) else 0 := by
      simp only [sum_boole]
    _ = ∑ x ∈ S, ∑ v ∈ V, if dist v (z - x) ≤ r then (1 : ℝ) else 0 := by
      rw [sum_comm]
      simp only [dist_translated]
    _ = _ := by simp only [sum_boole]

/-- A planar translation family with a quadratic ball bound spreads every
source population in expectation. Its source may have any cardinality. -/
theorem sum_translated_ball_le (V S : Finset Plane) {δ C r : ℝ}
    (hV : ∀ z : Plane, ∀ R : ℝ, δ ≤ R →
      ((V.filter (fun v => dist v z ≤ R)).card : ℝ) ≤ C * R ^ 2 * V.card)
    (hr : δ ≤ r) (z : Plane) :
    (∑ v ∈ V, ((S.filter (fun x => dist (x + v) z ≤ r)).card : ℝ)) ≤
      C * r ^ 2 * V.card * S.card := by
  rw [sum_translated_ball]
  calc
    _ ≤ ∑ _x ∈ S, C * r ^ 2 * V.card := sum_le_sum fun x _ => hV (z - x) r hr
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- Number of close source pairs between two translated copies. -/
noncomputable def closePairs (S : Finset Plane) (r : ℝ) (v w : Plane) : ℝ :=
  ∑ x ∈ S, ((S.filter (fun y => dist (x + v) (y + w) ≤ r)).card : ℝ)

theorem closePairs_nonneg (S : Finset Plane) (r : ℝ) (v w : Plane) :
    0 ≤ closePairs S r v w := sum_nonneg fun x _ => Nat.cast_nonneg _

/-- Close pairs between distinct translations have a quadratic mean. -/
theorem sum_closePairs_le (V S : Finset Plane) {δ C r : ℝ}
    (hV : ∀ z : Plane, ∀ R : ℝ, δ ≤ R →
      ((V.filter (fun v => dist v z ≤ R)).card : ℝ) ≤ C * R ^ 2 * V.card)
    (hr : δ ≤ r) :
    (∑ v ∈ V, ∑ w ∈ V.erase v, closePairs S r v w) ≤
      C * r ^ 2 * (V.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2 := by
  classical
  have hrow (v : Plane) : (∑ w ∈ V, closePairs S r v w) ≤
      C * r ^ 2 * V.card * (S.card : ℝ) ^ 2 := by
    simp only [closePairs]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ S, C * r ^ 2 * V.card * S.card := by
        apply sum_le_sum
        intro x hx
        have h := sum_translated_ball_le V S hV hr (x + v)
        simpa only [dist_comm] using h
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  calc
    _ ≤ ∑ v ∈ V, ∑ w ∈ V, closePairs S r v w := by
      apply sum_le_sum
      intro v _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset v V)
        (fun w _ _ => closePairs_nonneg S r v w)
    _ ≤ ∑ _v ∈ V, C * r ^ 2 * V.card * (S.card : ℝ) ^ 2 := sum_le_sum fun v _ => hrow v
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- Independent selection retains the exact square of the selection rate in
the close-pair budget. -/
theorem weighted_closePairs_le (V S : Finset Plane) {δ C r p : ℝ}
    (hV : ∀ z : Plane, ∀ R : ℝ, δ ≤ R →
      ((V.filter (fun v => dist v z ≤ R)).card : ℝ) ≤ C * R ^ 2 * V.card)
    (hr : δ ≤ r) :
    (∑ W ∈ V.powerset, weight V p W *
      ∑ v ∈ W, ∑ w ∈ W.erase v, closePairs S r v w) ≤
      p ^ 2 * (C * r ^ 2 * (V.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2) := by
  rw [weighted_pair_sum]
  exact mul_le_mul_of_nonneg_left (sum_closePairs_le V S hV hr) (sq_nonneg p)

/-- The canonical finite grid supplies bounded translations in the unit
square, with exactly the quadratic ball bound used above. -/
theorem exists_translation_grid (N : ℕ) [NeZero N] :
    ∃ V : Finset Plane, (V.card : ℝ) = (N : ℝ) ^ 2 ∧
      (∀ v ∈ V, ∀ i : Fin 2, 0 ≤ v i ∧ v i ≤ 1) ∧
      ∀ z : Plane, ∀ r : ℝ, 1 / (N : ℝ) ≤ r →
        ((V.filter (fun v => dist v z ≤ r)).card : ℝ) ≤ 100 * r ^ 2 * V.card := by
  classical
  let V := Submission.Obl.br3_rw_epsilon_gain.TorusGrid.cloud
    (univ : Finset (Submission.Obl.br3_rw_epsilon_gain.TorusGrid.Grid N))
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hcard : (V.card : ℝ) = (N : ℝ) ^ 2 := by
    simp only [V, Submission.Obl.br3_rw_epsilon_gain.TorusGrid.cloud_card, card_univ,
      Submission.Obl.br3_rw_epsilon_gain.TorusGrid.Grid, Fintype.card_prod, ZMod.card,
      Nat.cast_mul, pow_two]
  refine ⟨V, hcard, ?_, ?_⟩
  · intro v hv i
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    have h := Submission.Obl.br3_rw_epsilon_gain.TorusGrid.point_in_unit t i
    exact ⟨h.1, h.2.le⟩
  · intro z r hr
    have hsep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → 1 / (N : ℝ) ≤ dist x y := by
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact Submission.Obl.br3_rw_epsilon_gain.TorusGrid.point_separated
        (fun h => hxy (congrArg _ h))
    have h := Submission.Lib.BR3TwoSided.Packing.separated_ball_card
      (by positivity : 0 < 1 / (N : ℝ)) hr V hsep z
    calc
      _ ≤ 100 * (r / (1 / (N : ℝ))) ^ 2 := h
      _ = 100 * r ^ 2 * V.card := by rw [hcard]; field_simp

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration
