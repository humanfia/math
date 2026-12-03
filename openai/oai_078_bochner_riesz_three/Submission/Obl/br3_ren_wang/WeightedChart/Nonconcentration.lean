-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/Nonconcentration.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.CountTransfer

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- Original weighted point and conditional line laws become genuine
unweighted ball laws. Pair multiplicity retention pays the point law;
the retained original point-fibre spread pays every individual line law. -/
theorem weighted_counts_nonconcentrated {X : Type*} [DecidableEq X]
    (H : Finset X) (pt ln : X → Plane) (Q : Finset Plane)
    (W : Plane → Finset Plane) (m K : ℕ) {δ s d A B θ : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hB : 1 ≤ B) (hθ : 0 < θ)
    (hQ : Q.Nonempty) (hm : 0 < m) (hK : 0 < K)
    (hQH : Q ⊆ H.image pt) (hcard : ∀ y ∈ Q, (W y).card = m)
    (hmin : ∀ y ∈ Q, ∀ l ∈ W y,
      K ≤ (H.filter (fun x => (pt x, ln x) = (y, l))).card)
    (hret : θ * H.card ≤ K * m * (Q.card : ℝ))
    (hspread : ∀ y ∈ Q, Q.card * ((H.filter (fun x => pt x = y)).card : ℝ) ≤
      B * H.card)
    (hpoint : ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
      ((H.filter (fun x => dist (pt x) z ≤ r)).card : ℝ) ≤ A * r ^ d * H.card)
    (hline : ∀ y ∈ H.image pt, ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
      ((H.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card : ℝ) ≤
        A * r ^ s * (H.filter (fun x => pt x = y)).card) :
    Nonconcentrated δ d (B * A / θ) Q ∧
      ∀ y ∈ Q, Nonconcentrated δ s (B * A / θ) (W y) := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hQ' : (0 : ℝ) < Q.card := Nat.cast_pos.mpr hQ.card_pos
  have hB' : 0 ≤ B := le_trans zero_le_one hB
  constructor
  · intro z r hδr hr1
    have hr : 0 < r := hδ.trans_le hδr
    have hc : (K : ℝ) * m * (Q.filter (fun y => dist y z ≤ r)).card ≤
        (H.filter (fun x => dist (pt x) z ≤ r)).card := by
      exact_mod_cast point_count_transfer H pt ln Q W m K hcard hmin z r
    have hp : ((Q.filter (fun y => dist y z ≤ r)).card : ℝ) ≤
        (A / θ) * r ^ d * Q.card := by
      apply (mul_le_mul_iff_left₀ (mul_pos hθ (mul_pos hK' hm'))).mp
      calc
        _ = θ * (K * m * ((Q.filter (fun y => dist y z ≤ r)).card : ℝ)) := by ring
        _ ≤ θ * ((H.filter (fun x => dist (pt x) z ≤ r)).card : ℝ) := by gcongr
        _ ≤ θ * (A * r ^ d * H.card) := by gcongr; exact hpoint z r hδr hr1
        _ = (A * r ^ d) * (θ * H.card) := by ring
        _ ≤ (A * r ^ d) * (K * m * (Q.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hret (mul_nonneg hA (Real.rpow_nonneg hr.le _))
        _ = _ := by field_simp
    calc
      _ ≤ (A / θ) * r ^ d * Q.card := hp
      _ ≤ (B * A / θ) * r ^ d * Q.card := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
        exact div_le_div_of_nonneg_right (by nlinarith) hθ.le
  · intro y hy z r hδr hr1
    have hr : 0 < r := hδ.trans_le hδr
    have hc : (K : ℝ) * ((W y).filter (fun l => dist l z ≤ r)).card ≤
        (H.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card := by
      exact_mod_cast line_count_transfer H pt ln Q W K hmin hy z r
    rw [hcard y hy]
    apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos hθ hK') hQ')).mp
    calc
      _ = θ * Q.card * (K * (((W y).filter (fun l => dist l z ≤ r)).card : ℝ)) := by ring
      _ ≤ θ * Q.card * ((H.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card : ℝ) := by gcongr
      _ ≤ θ * Q.card * (A * r ^ s * (H.filter (fun x => pt x = y)).card) := by
        gcongr
        exact hline y (hQH hy) z r hδr hr1
      _ = (θ * A * r ^ s) * (Q.card * ((H.filter (fun x => pt x = y)).card : ℝ)) := by ring
      _ ≤ (θ * A * r ^ s) * (B * H.card) :=
        mul_le_mul_of_nonneg_left (hspread y hy) (by positivity)
      _ = (B * A * r ^ s) * (θ * H.card) := by ring
      _ ≤ (B * A * r ^ s) * (K * m * (Q.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hret (by positivity)
      _ = _ := by field_simp

end Submission.Obl.br3_ren_wang.WeightedChart
