/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/BaseRates.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Frozen
import Submission.Obl.br3_rw_epsilon_gain.MiddleUniformGain
import Submission.Obl.br3_rw_critical_endpoint

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- The accepted epsilon gain supplies a common improved incidence rate
on every compact middle parameter window. -/
theorem uniform_epsilon_incidence {κ : ℝ} (hκ : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        IncidenceBound s d (s + e) := by
  obtain ⟨e, η, D, c, he, hη, hD, hc, hgain⟩ :=
    Submission.Obl.br3_rw_epsilon_gain.GeneralAffine.uniform_dimension_gain hκ
  refine ⟨e, he, ?_⟩
  intro s d hs hs1 hsd hd
  apply Estimate.to_incidenceBound
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P m T hm hcfg
  have hh := hgain s d hs hs1 hsd hd ρ hρ hρD (m : ℝ) P T hcfg.toConfiguration
  simpa only [show -(s + e) + (0 : ℝ) = -s - e by ring] using hh

/-- The accepted critical endpoint in the incidence-rate interface. -/
theorem critical_incidence {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    IncidenceBound s (2 - s) 1 := by
  intro α hα
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ :=
    Submission.br3_rw_critical_endpoint s α hs hs1 hα
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P m T hm hcfg
  exact hbound ρ hρ hρD P hcfg.nonempty hcfg.point_bound hcfg.point_sep
    hcfg.point_nc m T hm hcfg.frozen_fibers

/-- The epsilon input in the literal incidence predicate used by the
frozen geometric recurrence. -/
theorem uniform_epsilon_raw_incidence {κ : ℝ} (hκ : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        RawIncidenceBound s d (s + e) := by
  obtain ⟨e, he, hrate⟩ := uniform_epsilon_incidence hκ
  exact ⟨e, he, fun s d hs hs1 hsd hd =>
    rawIncidenceBound_iff.mpr (hrate s d hs hs1 hsd hd)⟩

/-- The literal critical incidence-rate input of the frozen recurrence. -/
theorem critical_raw_incidence {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    RawIncidenceBound s (2 - s) 1 :=
  rawIncidenceBound_iff.mpr (critical_incidence hs hs1)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs
