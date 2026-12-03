-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/ThinNonconcentration.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.Nonconcentration

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- Retaining a definite total mass and a definite fraction of EACH
surviving old point fibre preserves both original weighted upper laws. -/
theorem weighted_counts_subset {X : Type*} [DecidableEq X]
    (H A : Finset X) (pt ln : X → Plane) {σ s d R L : ℝ}
    (hσ : 0 < σ) (hR : 0 ≤ R) (hAH : A ⊆ H)
    (hmass : (H.card : ℝ) ≤ L * A.card)
    (hrow : ∀ y ∈ A.image pt, ((H.filter (fun x => pt x = y)).card : ℝ) ≤
      L * (A.filter (fun x => pt x = y)).card)
    (hpoint : ∀ (z : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      ((H.filter (fun x => dist (pt x) z ≤ r)).card : ℝ) ≤ R * r ^ d * H.card)
    (hline : ∀ y ∈ H.image pt, ∀ (z : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      ((H.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card : ℝ) ≤
        R * r ^ s * (H.filter (fun x => pt x = y)).card) :
    (∀ (z : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      ((A.filter (fun x => dist (pt x) z ≤ r)).card : ℝ) ≤ (L * R) * r ^ d * A.card) ∧
    (∀ y ∈ A.image pt, ∀ (z : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      ((A.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card : ℝ) ≤
        (L * R) * r ^ s * (A.filter (fun x => pt x = y)).card) := by
  classical
  constructor
  · intro z r hσr hr1
    calc
      _ ≤ ((H.filter (fun x => dist (pt x) z ≤ r)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hAH))
      _ ≤ R * r ^ d * H.card := hpoint z r hσr hr1
      _ ≤ R * r ^ d * (L * A.card) :=
        mul_le_mul_of_nonneg_left hmass (mul_nonneg hR (Real.rpow_nonneg (hσ.le.trans hσr) _))
      _ = _ := by ring
  · intro y hy z r hσr hr1
    calc
      _ ≤ ((H.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hAH))
      _ ≤ R * r ^ s * (H.filter (fun x => pt x = y)).card :=
        hline y (image_subset_image hAH hy) z r hσr hr1
      _ ≤ R * r ^ s * (L * (A.filter (fun x => pt x = y)).card) :=
        mul_le_mul_of_nonneg_left (hrow y hy)
          (mul_nonneg hR (Real.rpow_nonneg (hσ.le.trans hσr) _))
      _ = _ := by ring

end Submission.Obl.br3_ren_wang.WeightedChart
