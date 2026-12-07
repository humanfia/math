import Submission.Obl.br3_ren_wang.Supercritical.OriginalProfileCost

namespace Submission.Obl.br3_ren_wang.Supercritical

open Submission.Lib.BR3HalfProfile (envelope)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (RFrozen)

/-- The actual global frozen baseline supplies every dimension needed
by the monotone partition, including zero and dimensions beyond two.
Only the POINT dimension is clipped; the pencil dimension stays positive. -/
theorem global_profile_grid_rate {γ s v : ℝ}
    (hγ : 0 < γ) (hγs : γ ≤ s / 2) (hs : 0 < s) (hs1 : s < 1)
    (hbase : GlobalRate γ) (hend : EndpointFamily) (hv : 0 ≤ v) :
    RFrozen s (min 2 v) (envelope (s / 2 - γ) v) := by
  have hk : 0 ≤ s / 2 - γ := by linarith
  have heq (w : ℝ) : rateEnvelope s γ w = envelope (s / 2 - γ) w := by
    unfold rateEnvelope envelope
    congr 1
    congr 1
    ring
  have hδ : 0 ≤ min 2 v := le_min (by norm_num) hv
  have henv : 0 ≤ envelope (s / 2 - γ) (min 2 v) :=
    le_min hδ (le_min zero_le_one (by linarith))
  have h := global_available_window_rate hγ hbase hend hs.le hs1 hδ
  have havailable : availableWindowRate γ s (min 2 v) = envelope (s / 2 - γ) (min 2 v) := by
    unfold availableWindowRate
    rw [if_pos hs, heq, max_eq_right henv]
  rw [havailable] at h
  have hclip : envelope (s / 2 - γ) (min 2 v) = envelope (s / 2 - γ) v := by
    by_cases hv2 : v ≤ 2
    · rw [min_eq_right hv2]
    · have h2v : 2 ≤ v := (le_of_not_ge hv2)
      rw [min_eq_left h2v]
      have h2 : envelope (s / 2 - γ) 2 = 1 := by
        unfold envelope
        rw [min_eq_left (show 1 ≤ (2 : ℝ) / 2 + (s / 2 - γ) by linarith)]
        norm_num
      have hv' : envelope (s / 2 - γ) v = 1 := by
        unfold envelope
        rw [min_eq_left (show 1 ≤ v / 2 + (s / 2 - γ) by linarith)]
        exact min_eq_right (by linarith)
      rw [h2, hv']
  simpa only [hclip] using h

/-- The actual nonnegative rate for every strictly positive pencil
exponent, including those below twice the defect. Point dimensions are
already clipped by the fixed profile grid; no zero-angle limit is used. -/
theorem global_profile_grid_rate_general {γ s v : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : GlobalRate γ) (hend : EndpointFamily) (hv : 0 ≤ v) (hv2 : v ≤ 2) :
    RFrozen s v (max 0 (envelope (s / 2 - γ) v)) := by
  have h := global_available_window_rate hγ hbase hend hs.le hs1 hv
  have heq : rateEnvelope s γ v = envelope (s / 2 - γ) v := by
    unfold rateEnvelope envelope
    congr 1
    congr 1
    ring
  simpa only [availableWindowRate, if_pos hs, heq] using h

end Submission.Obl.br3_ren_wang.Supercritical
