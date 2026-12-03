import Submission.Obl.br3_ren_wang.ControlledWolffGain
import Submission.Obl.br3_ren_wang.LowerPointPrefixes
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ModelBridge

/-!
The controlled Wolff improvement needs only a point lower law after
accepted sampling and regularization. Pencil populations need no lower
law or prescribed profile.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang

open Finset
open Submission.Lib.BR3Incidence (Plane Configuration)
open Submission.Lib.BR3TwoSided (Lower)

/-- An unconditional strict improvement of the two-lines bound when
the original point population has both upper and lower laws. -/
theorem point_lower_wolff_gain_real {s d : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hsd : 2 * s < d) (hd : d < 2 - s) :
    ∃ e η D c : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (M : ℝ) (T : Plane → Finset Plane), 0 < M →
        Configuration ρ η s d M P T → Lower ρ η d P →
        c * ρ ^ (-(d / 2 + e)) * M ≤ ((P.biUnion T).card : ℝ) := by
  have hdpos : 0 < d := by linarith only [hs, hsd]
  obtain ⟨eB, heB, hB⟩ := SoftProfiles.controlled_wolff_gain hs hs1 hsd hd
  have hB' := Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.b_of_bfrozen hB
  obtain ⟨ψ, ηB, DB, c, hψ, hηB, hDB, hc, hbound⟩ :=
    Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.B.controlled_estimate_real hB'
      hs (by linarith only [hs1]) hdpos (by linarith only [hs, hd])
      (show 0 < eB / 2 by positivity)
  obtain ⟨DP, hDP, hprefix⟩ := exists_lower_point_prefix_allowance hψ
  let η := min ηB (ψ / 2)
  have hη : 0 < η := lt_min hηB (by positivity)
  have hηB' : η ≤ ηB := min_le_left _ _
  have hηψ : η ≤ ψ / 2 := min_le_right _ _
  refine ⟨eB / 2, η, min DB DP, c, by positivity, hη, lt_min hDB hDP, hc, ?_⟩
  intro ρ hρ hρD hρ1 P M T hM cfg hL
  have hpoint := hprefix ρ hρ (hρD.trans_le (min_le_right _ _)) hρ1.le η d
    hηψ hdpos.le P cfg.nonempty cfg.point_sep cfg.point_nc hL
  have hh := hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1
    P M T hM (cfg.weaken hρ hρ1.le hηB' le_rfl le_rfl) hpoint
  have heq : -(d / 2 + eB) + eB / 2 = -(d / 2 + eB / 2) := by ring
  simpa only [heq] using hh

/-- The same estimate for exact natural-pencil configurations. -/
theorem point_lower_wolff_gain {s d : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hsd : 2 * s < d) (hd : d < 2 - s) :
    ∃ e η D c : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Submission.Lib.BR3TwoSided.Configuration ρ η s d P m T → Lower ρ η d P →
        c * ρ ^ (-(d / 2 + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨e, η, D, c, he, hη, hD, hc, hbound⟩ :=
    point_lower_wolff_gain_real hs hs1 hsd hd
  refine ⟨e, η, D, c, he, hη, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 P m T cfg hL
  exact hbound ρ hρ hρD hρ1 P m T (Nat.cast_pos.mpr cfg.2.2.2.2.1)
    cfg.toIncidence hL

/-- Every positive pencil dimension suffices for a strict Wolff gain
on an interior two-sided point population. Weakening the angular
dimension takes place after the accepted removal of sparse caps. -/
theorem point_lower_wolff_gain_of_positive_pencils {s d : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hd2 : d < 2) :
    ∃ e η D c : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (M : ℝ) (T : Plane → Finset Plane), 0 < M →
        Configuration ρ η s d M P T → Lower ρ η d P →
        c * ρ ^ (-(d / 2 + e)) * M ≤ ((P.biUnion T).card : ℝ) := by
  let σ := min (s / 2) (min (d / 8) ((2 - d) / 4))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσs : σ ≤ s / 2 := min_le_left _ _
  have hσd : σ ≤ d / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ2 : σ ≤ (2 - d) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨e, η, D, c, he, hη, hD, hc, hbound⟩ :=
    point_lower_wolff_gain_real (d := d) hσ (by linarith only [hσd, hd2])
      (by linarith only [hd, hσd]) (by linarith only [hd2, hσ2])
  refine ⟨e, η, D, c, he, hη, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 P M T hM cfg hL
  exact hbound ρ hρ hρD hρ1 P M T hM
    (cfg.weaken hρ hρ1.le le_rfl (by linarith only [hσs, hs]) le_rfl) hL

end Submission.Obl.br3_ren_wang
