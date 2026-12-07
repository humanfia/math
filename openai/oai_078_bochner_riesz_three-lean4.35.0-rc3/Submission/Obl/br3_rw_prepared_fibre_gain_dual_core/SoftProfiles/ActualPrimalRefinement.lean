/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/ActualPrimalRefinement.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.PrimalReprepare
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.PrimalRefinement

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3TwoSided (Rate)

/-- The checked original/dual-rate construction supplies the concrete
retained data used by the prepared-core assembly. Extra point-retention
and point-prefix conclusions are unnecessary for this adapter. -/
theorem actual_primal_refinement {s d t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hst : s < t) (htd : t < d)
    (hsd : s + d < 2) (_ht1 : t < 1) (_hσt : d - t < t)
    (hR : Rate s d t) (hRdual : Rate (d - t) (s + t) t)
    (v : ℝ) (hv : 0 < v) : PrimalRefinement s d t v := by
  classical
  have ht : 0 ≤ t := (hs.trans hst).le
  have hd : 0 ≤ d := (hs.trans (hst.trans htd)).le
  have hd2 : d ≤ 2 := by linarith
  have hσ : 0 ≤ d - t := by linarith
  have hσ2 : d - t ≤ 2 := by linarith
  have hΔ2 : s + t ≤ 2 := by linarith
  obtain ⟨a, η, ψ, ha, hη, hψ, J, hJ, hprepare⟩ :=
    RegularDualGain.primal_repreparation hs.le hs1.le hd hd2 ht hσ hσ2 hΔ2 hv hR hRdual
  refine ⟨a, η, ψ, ha, hη, hψ, J, hJ, ?_⟩
  intro N hN
  obtain ⟨D, hD, hprepareN⟩ := hprepare N hN
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hm hcfg hregP hregT hprefix hfailure
  obtain ⟨n', Q, m', W, hscale', hprev', hQP, _hQ, _hQret, hm', hdegree,
      hWT, hcfg', hregP', hregT', hK1, _hbits⟩ :=
    hprepareN ρ hρ hρD hρ1 n hscale hprev P m T hm hcfg hregP hregT hprefix hfailure
  exact ⟨n', Q, m', W, hscale', hprev', hQP, hm', hcfg', hWT, hdegree, hregP', hregT', hK1⟩

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
