-- Adapted from this LOT tree, o141/x0512, commit c8f45407ef3172375db8c95b2687f54eda1ae0b1.
-- Sources: Submission/Obl/br3_rw_ahlfors_two_scale_gain/SparseRate.lean
-- and Submission/Obl/br3_rw_ahlfors_two_scale_gain/EndpointRate.lean.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.EndpointTransfer
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpSparseTransfer
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.NoSmallSlopes

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.EndpointLinearRate

open Submission.Lib.BR3TwoSided (Plane Configuration Rate)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- A natural-pencil rate with only a point-population cap added. -/
def SparseRate (s d b : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ η s d P m T → (P.card : ℝ) ≤ ρ ^ (-d - η) →
      c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

/-- Accepted sparse normalization removes the cap without an output
loss, using closure of the incidence exponent. -/
theorem rate_of_sparse {s d b : ℝ} (hs : 0 < s) (hs2 : s ≤ 2)
    (hd : 0 < d) (hd2 : d ≤ 2) (H : SparseRate s d b) : Rate s d b := by
  apply Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs.incidence_iff_two_sided_rate.mp
  apply IncidenceBound.closed_exponent
  intro ε hε
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ := H (ε / 4) (by positivity)
  have hregular : ∃ e η : ℝ, 0 < e ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N →
        Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpSoft.SparseRegularPower
          s d ((b - ε) + e) η N := by
    refine ⟨3 * ε / 4, η, by positivity, hη, ?_⟩
    intro N _
    refine ⟨D, c, hD, hc, ?_⟩
    intro ρ hρ hρD hρ1 n _ _ q _ P hP hbox hsep hnc hPcap m T hm hT _ _ _
    have hcfg : Configuration ρ η s d P m T := ⟨hP, hbox, hsep, hnc, hm, hT⟩
    simpa only [show -((b - ε) + 3 * ε / 4) = -b + ε / 4 by ring] using
      hbound ρ hρ hρD hρ1 P m T hcfg hPcap
  obtain ⟨e, he, hgain⟩ :=
    Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpSoft.gain_of_sparse_regular_power
      hs hs2 hd hd2 hregular
  exact (rawIncidenceBound_iff.mp hgain).mono (by linarith)

/-- The accepted critical endpoint supplies the linear branch `d+s-1`
throughout the strict middle range. No regularity or caps remain. -/
theorem endpoint_linear_incidence_bound {s d : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hsd : s < d) (hd : d ≤ 2 - s) :
    IncidenceBound s d (s + d - 1) := by
  apply Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs.incidence_iff_two_sided_rate.mpr
  apply rate_of_sparse hs (by linarith only [hs1]) (hs.trans hsd)
    (by linarith only [hd, hs])
  intro α hα
  exact Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.EndpointTransfer.sparse_endpoint_rate
    hs hs1 hd
    (Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs.incidence_iff_two_sided_rate.mp
      (Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs.critical_incidence hs hs1)) α hα

end Submission.Obl.br3_ren_wang.EndpointLinearRate
