-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootStripEntropy.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.RootReverseInformation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

/-- A physical normal strip in each original source column bounds the
source entropy given the aperture, uniformly for biased full sample laws.
All broad source coordinates and both finite coarsening costs are
derived from the bounded source domain and literal original cap counts. -/
theorem exists_root_strip_entropy_precision {R C η : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, 0 < S.ε → S.ε < min ε₀ 1 →
      ∀ γ g e : ℝ, 0 ≤ e →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((activeRootCap S U z w 0 e).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ 0 e)) →
      ∀ {Ω D : Type} [Fintype Ω] [Fintype D]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace D] [MeasurableSingletonClass D]
        (p : Ω → ℝ) (atom : Ω → Fin S.n) (oldD : Ω → D)
        (frame : D → E2 →ₗᵢ[ℝ] E2) (zv zx : D → E2),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
        (∀ ω, 0 < p ω → S.co (atom ω) ≠ 0) →
        (∀ ω, 0 < p ω → ‖S.V (atom ω)‖ ≤ R ∧ ‖S.X (atom ω)‖ ≤ R) →
        (∀ ω, 0 < p ω →
          |(frame (oldD ω) (S.V (atom ω) - zv (oldD ω))) 1| ≤ C * S.ε ^ e ∧
          |(frame (oldD ω) (S.X (atom ω) - zx (oldD ω))) 1| ≤ C * S.ε ^ e) →
        conditional (tableMeasure p) atom oldD ≤ (g - (1 - γ) * e + η) * S.ℓ := by
  classical
  obtain ⟨ε₀, hε₀, hreverse⟩ := exists_root_reverse_information_precision hR hC hη
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hε hsmall γ g e he hcounts Ω D _ _ _ _ _ _ p atom oldD frame zv zx
    hp hsum hsource hdomain hstrip
  haveI : MeasureTheory.IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hsum
  have hrev := hreverse S hε hsmall γ g e he hcounts p atom oldD id frame zv zx hp hsum hsource
    (fun i i' hh => congrArg (fun i => Cut.rootGridKey (S.ε ^ e) (S.V i) (S.X i)) hh)
    hdomain hstrip
  have hnonneg := information_nonneg (tableMeasure p)
    (X := atom) (Y := oldD) (Z := atom)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  change information (tableMeasure p) atom oldD atom ≤
    (g - (1 - γ) * e + η) * S.ℓ - conditional (tableMeasure p) atom oldD at hrev
  linarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
