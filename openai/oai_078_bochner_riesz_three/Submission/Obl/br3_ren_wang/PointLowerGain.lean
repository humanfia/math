import Submission.Obl.br3_ren_wang.LowerPointPrefixes
import Submission.Obl.br3_ren_wang.SoftProfiles.ActualControlled
import Submission.Obl.br3_ren_wang.SoftProfiles.ActualCore
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ModelBridge

namespace Submission.Obl.br3_ren_wang

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Configuration Lower)

/-- The accepted prepared core upgrades a global soft baseline on
configurations with point lower laws alone. Pencils may have arbitrary
profiles: their normalized upper law is the only pencil population
hypothesis. No sparsity or exact multiscale regularity is required. -/
theorem point_lower_gain_of_soft_baseline {γ s d : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) :
    ∃ e η D c : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Configuration ρ η s d P m T → Lower ρ η d P →
        c * ρ ^ (-(((d + s) / 2 - γ) + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  have hdpos : 0 < d := by linarith
  obtain ⟨eB, heB, hB⟩ := SoftProfiles.controlled_gain SoftProfiles.actual_prepared_core
    hγ hbase s d hs hs1 hd hgap hγs
  have hB' := Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.b_of_bfrozen hB
  obtain ⟨ψ, ηB, DB, c, hψ, hηB, hDB, hc, hbound⟩ :=
    Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.B.controlled_estimate hB'
      hs (by linarith) hdpos (by linarith) (show 0 < eB / 2 by positivity)
  obtain ⟨DP, hDP, hprefix⟩ := exists_lower_point_prefix_allowance hψ
  let η := min ηB (ψ / 2)
  let e := eB / 2
  have hη : 0 < η := lt_min hηB (by positivity)
  have hηB' : η ≤ ηB := min_le_left _ _
  have hηψ : η ≤ ψ / 2 := min_le_right _ _
  refine ⟨e, η, min DB DP, c, by dsimp [e]; positivity, hη, by positivity, hc, ?_⟩
  intro ρ hρ hρD hρ1 P m T cfg hL
  have hpoint := hprefix ρ hρ (hρD.trans_le (min_le_right _ _)) hρ1.le η d hηψ hdpos.le
    P cfg.1 cfg.2.2.1 cfg.2.2.2.1 hL
  have hcfgB := cfg.weaken hρ hρ1.le hηB'
  have hh := hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 P m T hcfgB hpoint
  have heq : -(((d + s) / 2 - γ) + eB) + eB / 2 =
      -(((d + s) / 2 - γ) + e) := by dsimp [e]; ring
  simpa only [heq] using hh

end Submission.Obl.br3_ren_wang
