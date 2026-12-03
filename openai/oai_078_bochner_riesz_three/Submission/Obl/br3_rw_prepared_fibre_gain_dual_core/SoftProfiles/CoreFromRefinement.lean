/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CoreFromRefinement.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.PrimalRefinement

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Submission.Lib.BR3TwoSided (Rate)

/-- The actual original/dual-rate refinement construction suffices for
the literal frozen prepared core. All geometric margins needed in the
refinement follow from the frozen compact-window margins. -/
theorem core_prepared_of_primal_refinement
    (hrefine : ∀ s d t : ℝ, 0 < s → s < 1 → s < t → t < d → s + d < 2 →
      t < 1 → d - t < t → Rate s d t → Rate (d - t) (s + t) t →
      ∀ v : ℝ, 0 < v → PrimalRefinement s d t v) :
    CorePreparedInput := by
  intro _hepsilon _hendpoint _hhighlow κ γ hκ hγ hbase _hahlfors
    s d θ hs hs1 hsd hd hgap _hγs hθ hσgap hsgap
  let t := (d + s) / 2 - γ
  have hspos : 0 < s := hκ.trans_le hs
  have hslt : s < 1 := by linarith
  have hst : s < t := by dsimp [t]; linarith
  have htd : t < d := by dsimp [t] at *; linarith
  have hsd2 : s + d < 2 := by linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  have hσt : d - t < t := by dsimp [t]; linarith
  have hR : Rate s d t := hbase s d hs hs1 hsd hd.le
  have hRdual : Rate (d - t) (s + t) t :=
    reverse_rate_on_core hκ hγ hs hd hσgap hsgap hbase
  exact prepared_power_of_primal_refinement hκ hγ hs hs1 hsd hd hgap hσgap hsgap hθ hbase
    (hrefine s d t hspos hslt hst htd hsd2 ht1 hσt hR hRdual)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
