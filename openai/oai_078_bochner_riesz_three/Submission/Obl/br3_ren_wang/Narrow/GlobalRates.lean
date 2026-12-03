-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/GlobalRates.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/GlobalRates.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Model

/-!
Available window rates on the global interface. A zero conditional
pencil dimension is handled by the actual zero rate; the positive
dimension theorem is never extended to zero by continuity.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The original union contains an entire positive pencil, for every
pair of dimension parameters. -/
theorem frozen_zero_rate (s d : ℝ) : MI.RFrozen s d 0 := by
  intro α hα
  refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
  intro ρ hρ hρ1 P m T hcfg
  obtain ⟨x, hx⟩ := hcfg.1
  have hcard : (T x).card = m := (hcfg.2.2.2.2.2 x hx).1
  have hU : (m : ℝ) ≤ ((P.biUnion T).card : ℝ) := by
    rw [← hcard]
    exact_mod_cast card_le_card (subset_biUnion_of_mem T hx)
  have hpow : ρ ^ α ≤ 1 := Real.rpow_le_one hρ.le hρ1.le hα.le
  simp only [neg_zero, zero_add, one_mul]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg m) hpow).trans hU

/-- The global positive-pair baseline and endpoint supply the concave
envelope at every positive point dimension. -/
theorem global_frozen_rateEnvelope {γ s d : ℝ} (hγ : 0 < γ)
    (hR : GlobalRate γ) (hend : EndpointFamily)
    (hs : 0 < s) (hs1 : s < 1) (hd : 0 < d) :
    MI.RFrozen s d (rateEnvelope s γ d) := by
  let κ := min (s / 2) (min ((1 - s) / 2) γ)
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by linarith) hγ)
  have hκs : κ ≤ s / 2 := min_le_left _ _
  have hκ1 : κ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκγ : κ ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
  exact frozen_rateEnvelope hκ (by linarith) (by linarith) (by linarith)
    (fun v hv hvtop => hR s v hs hs1 (by linarith) hvtop) (hend s hs hs1) hd

/-- The positive-dimensional envelope with the actual trivial boundary
at pencil dimension zero. -/
noncomputable def availableWindowRate (γ s d : ℝ) : ℝ :=
  if 0 < s then max 0 (rateEnvelope s γ d) else 0

theorem availableWindowRate_nonneg (γ s d : ℝ) : 0 ≤ availableWindowRate γ s d := by
  unfold availableWindowRate
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem availableWindowRate_le_one (γ s d : ℝ) : availableWindowRate γ s d ≤ 1 := by
  unfold availableWindowRate
  split_ifs
  · exact max_le (by norm_num)
      ((min_le_right _ _).trans (min_le_left _ _))
  · norm_num

/-- Every selected nonnegative point dimension has an available rate.
The zero pencil and zero point cases use the original union directly. -/
theorem global_available_window_rate {γ s d : ℝ} (hγ : 0 < γ)
    (hR : GlobalRate γ) (hend : EndpointFamily)
    (hs : 0 ≤ s) (hs1 : s < 1) (hd : 0 ≤ d) :
    MI.RFrozen s d (availableWindowRate γ s d) := by
  classical
  unfold availableWindowRate
  split_ifs with hsp
  · by_cases he : rateEnvelope s γ d ≤ 0
    · rw [max_eq_left he]
      exact frozen_zero_rate s d
    · rw [max_eq_right (le_of_not_ge he)]
      have hdpos : 0 < d := (lt_of_not_ge he).trans_le (min_le_left _ _)
      exact global_frozen_rateEnvelope hγ hR hend hsp hs1 hdpos
  · exact frozen_zero_rate s d

end Submission.Obl.br3_ren_wang.Narrow
