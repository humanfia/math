-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/InflatedPoints.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.PopulationRestoration.Main
import Submission.Lib.BR3AffineGain.Affine.DimensionStability

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- The point-restoration theorem also raises the point dimension. Its
translation cost is the dimension increase, with arbitrarily small additional
power losses. All source and translation populations remain explicit. -/
theorem exists_inflated_points {d d' η ε ν : ℝ}
    (hd' : 0 ≤ d') (hd'2 : d' ≤ 2) (hdd' : d ≤ d') (hη : 0 ≤ η)
    (hε : 0 < ε) (hν : 0 < ν) (hgap : 0 < 2 - d' - 2 * η - ν) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ S : Finset Plane, S.Nonempty →
        (∀ x ∈ S, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) →
        Nonconcentrated ρ d (ρ ^ (-η)) S → (S.card : ℝ) ≤ ρ ^ (-d - η) →
        ∃ (W Q : Finset Plane) (tag : Plane → Plane × Plane),
          (∀ v ∈ W, ∀ i : Fin 2, 0 ≤ v i ∧ v i ≤ 1) ∧
          (W.card : ℝ) ≤ 4 * ρ ^ (-(d' - d + η + ν)) ∧ Q.Nonempty ∧
          ρ ^ (-(d' - d + η + ν)) * S.card / 8 ≤ (Q.card : ℝ) ∧
          (∀ x ∈ Q, (tag x).1 ∈ W ∧ (tag x).2 ∈ S ∧ x = (tag x).2 + (tag x).1) ∧
          (∀ x ∈ Q, |x 0| ≤ 2 ∧ |x 1| ≤ 2) ∧
          Nonconcentrated ρ d' (51200 * ρ ^ (-ε)) Q ∧
          ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ρ ≤ dist x y := by
  obtain ⟨D, hD, hrestore⟩ := PopulationRestoration.exists_restored_points
    (d := d') (τ := 2 * η) hd' hd'2 hε hν hgap
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 S hS hbox hsep hNC hcard
  let η' := η + d' - d
  have hηη' : η ≤ η' := by dsimp [η']; linarith
  have hNC' : Nonconcentrated ρ d' (ρ ^ (-η')) S :=
    Submission.Lib.BR3AffineGain.Affine.NormalChart.nonconcentrated_dimension_with_loss
      hρ hηη' (by dsimp [η']; linarith) hNC
  have hA : 1 ≤ ρ ^ (-η') :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by dsimp [η']; linarith)
  have hbudget : ρ ^ (-η') * S.card ≤ ρ ^ (-d' - 2 * η) := by
    calc
      _ ≤ ρ ^ (-η') * ρ ^ (-d - η) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = _ := by rw [← Real.rpow_add hρ]; congr 1; dsimp [η']; ring
  have hpower : ρ ^ (-ν) * ρ ^ (-η') = ρ ^ (-(d' - d + η + ν)) := by
    rw [← Real.rpow_add hρ]
    congr 1
    dsimp [η']
    ring
  obtain ⟨W, Q, tag, hW, hWcard, hQ, hQcard, htag, hQbox, hQNC, hQsep⟩ :=
    hrestore ρ (ρ ^ (-η')) hρ hρD hρ1 hA S hS hbox hsep hNC' hbudget
  refine ⟨W, Q, tag, hW, ?_, hQ, ?_, htag, hQbox, hQNC, hQsep⟩
  · simpa only [mul_assoc, hpower] using hWcard
  · simpa only [mul_assoc, hpower] using hQcard

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore
