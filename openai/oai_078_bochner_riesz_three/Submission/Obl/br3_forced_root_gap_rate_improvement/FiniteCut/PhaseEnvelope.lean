-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/PhaseEnvelope.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/PhaseEnvelope.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Systems

/-
Adapted from this LOT tree, o084, session x0308, branch x0308 at 4499414,
Submission/Obl/br3_gevrey_unit_population_moment/Packet/Interface.lean.
Only the scalar-envelope phase definition is needed in addition to the
existing common packet framework. Its original provenance is o060 x0229,
6748492, Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Interface.lean.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

theorem phaseHyp_of_phaseClass {a₀ a₁ A₀ σ : ℝ} {A : ℕ → ℝ}
    {ζ : E2 → E2 → E2} {Φ : ℝ → E2 → E2 → ℝ}
    (h : PhaseClass a₀ a₁ A σ ζ Φ)
    (hA : ∀ k, A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) :
    PhaseHyp a₀ a₁ A₀ σ ζ Φ := by
  obtain ⟨_, hΦ, hζ, hsymm, hdef, hjets, hgrad⟩ := h
  exact ⟨hΦ, hζ, hsymm, hdef, fun k q => (hjets k q).trans (hA k), hgrad⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
