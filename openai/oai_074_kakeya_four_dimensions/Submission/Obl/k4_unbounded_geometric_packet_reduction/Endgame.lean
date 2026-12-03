import Submission.Obl.k4_unbounded_geometric_packet_reduction.PacketSystem

namespace Submission.Obl.k4_unbounded_geometric_packet_reduction

open Submission.Obl.k4_finite_width_output_exclusion

/-- After Q0 fixes its gain and cap tolerance, K0 supplies one maximizing
neighborhood in which prepared packets with the required time cost cannot
exist.  The actual atlas loss remains universally quantified inside each
original problem. -/
theorem FixedBudgetRecovery.packet_guard (hQ : FixedBudgetRecovery)
    {ds kr S₀ η₀ d s m S U : ℝ}
    (hd : 0 ≤ d) (hd1 : d < 1) (hs : 0 < s) (hs1 : s < 1)
    (hsm : s < m) (hS : 0 < S) (hU : 0 < U) (hUm : U < m)
    (hK : ∀ r : ℝ, 0 < r → r < 1 → ∃ a : ℝ, 0 < a ∧
      ∀ p : Data, Near ds kr S₀ η₀ a p → ¬ KnownSystem p r (kr * r / 2)) :
    ∃ c : ℝ, 0 < c ∧ c < min s 1 ∧ ∃ η : ℝ, 0 < η ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (p : Data) (h : ℝ), Near ds kr S₀ η₀ a p →
        h ≤ kr * c / 4 → ¬ ProjectedPacketSystem p h η d s m S U := by
  obtain ⟨c, hc, hcs, η, hη, hrec⟩ := hQ.packets_to_known hd hd1 hs hs1 hsm hS hU hUm
  have hc1 : c < 1 := hcs.trans_le (min_le_right _ _)
  obtain ⟨a, ha, hguard⟩ := hK (c / 2) (by positivity) (by linarith)
  refine ⟨c, hc, hcs, η, hη, a, ha, fun p h hp hh hprep => ?_⟩
  apply hguard p hp
  apply KnownSystem.mono hp.1 _ (hrec p h hp.1 hprep)
  convert hh using 1 <;> ring

end Submission.Obl.k4_unbounded_geometric_packet_reduction
