/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CoreParameters.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.FinestDualParameters

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Submission.Lib.BR3TwoSided (Rate)

/-- The original soft baseline also controls the actual reverse pair.
Both margins in the frozen prepared core are used quantitatively. -/
theorem reverse_rate_on_core {κ γ s d : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s)
    (hd : d < 2 - s)
    (hσgap : κ ≤ d - ((d + s) / 2 - γ)) (hsgap : κ ≤ s - 2 * γ)
    (hbase : ∀ v w : ℝ, κ ≤ v → v ≤ 1 - κ → v + κ ≤ w → w ≤ 2 - v →
      Rate v w ((w + v) / 2 - γ)) :
    Rate (d - ((d + s) / 2 - γ)) (s + ((d + s) / 2 - γ)) ((d + s) / 2 - γ) := by
  let t := (d + s) / 2 - γ
  have hσ1 : d - t ≤ 1 - κ := by dsimp [t] at *; linarith
  have hsep : d - t + κ ≤ s + t := by dsimp [t] at *; linarith
  have hsum : s + t ≤ 2 - (d - t) := by linarith
  have hrate := hbase (d - t) (s + t) hσgap hσ1 hsep hsum
  convert hrate using 1
  dsimp [t]
  ring

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
