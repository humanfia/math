/-
Adapted from this LOT tree, o162, branch x0587, commit b6738e8.
Source: Submission/Obl/br3_rw_small_slope_preprojection_extraction/Longitudinal/CenteredCells.lean.
Module paths and namespaces changed for the frozen o171 child.
-/
/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/CenteredCells.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_measurable_endpoint_sampling.Geometry

/-!
Partitions with separated centers, an inner ball, and an outer ball.
The inner ball allows lower centered populations to be used without a
lower-population assumption on every occupied floor bin.
-/

namespace Submission.Obl.br3_rw_folded_pencil_angle_preparation.Longitudinal

/-- A nearest-center partition of a finite nonempty metric population.
Each cell contains the population in the radius `r/3` ball around its
center, and is contained in the radius `r` ball. -/
theorem exists_centered_partition {E : Type*} [MetricSpace E] [DecidableEq E]
    (P : Finset E) (hP : P.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ (S : Finset E) (cell : E → E), S ⊆ P ∧ S.Nonempty ∧
      (∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → r ≤ dist q q') ∧
      (∀ x, cell x ∈ S) ∧
      (∀ x ∈ P, dist x (cell x) ≤ r) ∧
      (∀ q ∈ S, ∀ x ∈ P, dist x q ≤ r / 3 → cell x = q) ∧
      P.image cell = S := by
  classical
  obtain ⟨S, hSP, hsep, hcover⟩ :=
    Submission.Obl.br3_measurable_endpoint_sampling.finite_separated_cover
      P.finite_toSet.isCompact hr
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hP
    obtain ⟨q, hq, _⟩ := hcover x hx
    exact ⟨q, hq⟩
  have hmin : ∀ x : E, ∃ q ∈ S, ∀ q' ∈ S, dist x q ≤ dist x q' :=
    fun x => Finset.exists_min_image S (dist x) hS
  choose cell hcell hnearest using hmin
  have hinner : ∀ q ∈ S, ∀ x ∈ P, dist x q ≤ r / 3 → cell x = q := by
    intro q hq x _ hx
    by_contra hne
    have hs := hsep (cell x) (hcell x) q hq hne
    have ht := dist_triangle (cell x) x q
    rw [dist_comm (cell x) x] at ht
    have hn := hnearest x q hq
    linarith
  refine ⟨S, cell, hSP, hS, hsep, hcell, ?_, hinner, ?_⟩
  · intro x hx
    obtain ⟨q, hq, hdist⟩ := hcover x hx
    exact (hnearest x q hq).trans hdist
  · apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
      exact hcell x
    · intro q hq
      exact Finset.mem_image.mpr ⟨q, hSP hq,
        hinner q hq q (hSP hq) (by simp; positivity)⟩

/-- The inner ball supplies the actual population comparison for a
cell. The inverse lower-count constant and the radius change are the
only costs. -/
theorem population_comparison_of_inner_ball {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    {P : Finset E} {cell : E → E} {q : E} {r d a B : ℝ}
    (hr : 0 < r) (ha : 0 < a)
    (hinner : ∀ x ∈ P, dist x q ≤ r / 3 → cell x = q)
    (hlower : a * (r / 3) ^ d * P.card ≤
      ((P.filter (fun x => dist x q ≤ r / 3)).card : ℝ))
    (hbudget : a⁻¹ * (3 : ℝ) ^ d ≤ B) :
    (P.card : ℝ) ≤ B * r ^ (-d) *
      (P.filter (fun x => cell x = q)).card := by
  classical
  have hsub : P.filter (fun x => dist x q ≤ r / 3) ⊆
      P.filter (fun x => cell x = q) := by
    intro x hx
    obtain ⟨hxP, hxq⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxP, hinner x hxP hxq⟩
  have hpop := hlower.trans (show
    ((P.filter (fun x => dist x q ≤ r / 3)).card : ℝ) ≤
      (P.filter (fun x => cell x = q)).card by
    exact_mod_cast Finset.card_le_card hsub)
  have hcancel : (a⁻¹ * (3 : ℝ) ^ d * r ^ (-d)) *
      (a * (r / 3) ^ d) = 1 := by
    rw [Real.div_rpow hr.le (by norm_num), Real.rpow_neg hr.le]
    field_simp [ha.ne', (Real.rpow_pos_of_pos hr d).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) d).ne']
  calc
    (P.card : ℝ) = (a⁻¹ * (3 : ℝ) ^ d * r ^ (-d)) *
        (a * (r / 3) ^ d * P.card) := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (a⁻¹ * (3 : ℝ) ^ d * r ^ (-d)) *
        (P.filter (fun x => cell x = q)).card :=
      mul_le_mul_of_nonneg_left hpop (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbudget (by positivity)) (Nat.cast_nonneg _)

end Submission.Obl.br3_rw_folded_pencil_angle_preparation.Longitudinal
