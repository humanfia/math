import Submission.Obl.br3_rw_critical_endpoint.Core
import Submission.Obl.br3_rw_critical_endpoint.CoreParameters
import Submission.Obl.br3_rw_critical_endpoint.ExponentIteration
import Submission.Obl.br3_discrete_high_low

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

/-- One strict halving improvement of the output loss. -/
theorem bound_step {s a b : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ha : 0 ≤ a) (hgap : a / 2 < b) (hB : Bound s a) : Bound s b := by
  obtain ⟨ηa, ρa, ca, hηa, hρa, hca, hbound⟩ := hB
  obtain ⟨A, hA, hHL⟩ := Submission.br3_discrete_high_low
  have hhighlow : Submission.Lib.BR3HighLow.HighLow A := hHL
  obtain ⟨η, D, hη, hD, hD1, hparams⟩ := core_parameters ha hgap hA hηa hρa hca
  refine ⟨η, D, 1, hη, hD, one_pos, ?_⟩
  intro δ hδ hδD P m T hcfg
  obtain ⟨K, τ, N, J, hK, hN1, hN, hJ1, hJ, hτ, hF1, hF2, hC3, hC4, hC5⟩ :=
    hparams δ hδ hδD
  simpa only [one_mul] using core hs hs1 ha hbound hηa hca hhighlow hA
    hδ (hδD.trans_le hD1) hη.le hK hN1 hN hJ1 hJ hτ hF1 hF2
    (Real.rpow_pos_of_pos hδ _) hC3 hC4 hC5 P m T hcfg

/-- The critical endpoint bound for every positive output loss. -/
theorem bound_all {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∀ α : ℝ, 0 < α → Bound s α :=
  bound_all_of_bootstrap fun _ _ ha _ hgap _ hB => bound_step hs hs1 ha.le hgap hB

end Submission.Obl.br3_rw_critical_endpoint.Boot
