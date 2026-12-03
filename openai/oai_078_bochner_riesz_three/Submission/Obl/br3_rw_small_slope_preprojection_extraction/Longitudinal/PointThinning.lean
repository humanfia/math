/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/PointThinning.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.GraphProjection
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Fragmentation
import Submission.Obl.br3_discrete_high_low.Packing
import Submission.Obl.br3_kt_critical_incidence.MetricColoring

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- Thin a separated planar population by a fixed factor so that the
point and line charts can use the same incidence width. -/
theorem exists_six_separated_subset {δ d C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (P : Finset Plane) (hP : P.Nonempty)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hnc : Nonconcentrated δ d C P) :
    ∃ Q : Finset Plane, Q ⊆ P ∧ Q.Nonempty ∧ P.card ≤ 3600 * Q.card ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 6 * δ ≤ dist x y) ∧
      Nonconcentrated δ d (3600 * C) Q := by
  classical
  have hlocal (x : Plane) (hx : x ∈ P) :
      (P.filter (fun y => dist y x ≤ 6 * δ)).card ≤ 3600 := by
    have hh := Submission.Obl.br3_discrete_high_low.separated_ball_card
      hδ (by linarith : δ ≤ 6 * δ) P hsep x
    have hdiv : 6 * δ / δ = (6 : ℝ) := by field_simp
    rw [hdiv] at hh
    norm_num at hh
    exact_mod_cast hh
  obtain ⟨f, hf⟩ := Submission.Obl.br3_kt_critical_incidence.metric_coloring_of_local_card
    P (by positivity : 0 ≤ 6 * δ) (by norm_num : 0 < (3600 : ℕ)) hlocal
  obtain ⟨Q, c, hQP, hQ, hcard, hcolor⟩ :=
    colored_cell_subset (by norm_num : 0 < (3600 : ℕ)) P hP f
  refine ⟨Q, hQP, hQ, hcard, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (hf x (hQP hx) y (hQP hy) hxy ((hcolor x hx).trans (hcolor y hy).symm)).le
  · apply nonconcentrated_subset_card hnc hδ hQP
    have hcard' : (P.card : ℝ) ≤ 3600 * Q.card := by exact_mod_cast hcard
    nlinarith

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
