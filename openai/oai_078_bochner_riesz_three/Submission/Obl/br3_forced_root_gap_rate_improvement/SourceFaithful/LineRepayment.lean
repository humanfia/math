-- Adapted from this LOT tree, obligation o139, session x0595, commit 202bae3c56812acc4e3661f1de6ebd09fd2907b4
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/LineRepayment.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineTransportInformation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace PacketSystem

/-- Actual faithful-line repayment on the ORIGINAL full sample law.
The cell, coarsened aperture, clock, faithful law, classical estimate and
before-credit information comparison are all constructed from the native
candidate geometry and literal source caps. No entropy, classical bound,
information comparison or incoming independence is supplied as a premise. -/
theorem exists_line_repayment_data
    (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B : ClassBounds) (hB : B.Valid) {γ η Cv K : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) (hCv : 0 ≤ Cv) (hK : 0 ≤ K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < min ε₀ 1 →
      ∀ b a g θ : ℝ, 0 ≤ b → b ≤ a → a + S.t ≤ S.HP / 2 → 0 ≤ θ → θ ≤ η / 8 →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b₀ a₀ : ℝ),
        0 ≤ b₀ → b₀ ≤ a₀ → a₀ ≤ S.HP / 2 →
        ((activeRootCap S U z w b₀ a₀).card : ℝ) ≤ (1 / S.ε) ^ (g - apWeight γ b₀ a₀)) →
      ∀ {Ω D : Type} [Fintype Ω] [Fintype D]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace D] [MeasurableSingletonClass D]
        (p : Ω → ℝ) (site : Ω → Fin S.m) (atom : Ω → Fin S.n) (oldD : Ω → D)
        (aperture : D → Aperture) (ov ox : ℤ → E2),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
        (∀ ω, 0 < p ω → S.co (atom ω) ≠ 0) →
        (∀ ω, 0 < p ω → S.Compat (site ω) (aperture (oldD ω))) →
        (∀ ω, 0 < p ω → b ≤ (aperture (oldD ω)).b ∧ a ≤ (aperture (oldD ω)).a) →
        (∀ ω, 0 < p ω → ‖S.V (atom ω) - S.W (site ω)‖ ≤ Cv * S.ε ^ a) →
        (∀ ω, 0 < p ω →
          ‖S.Y (site ω) - S.X (atom ω) - (S.c (site ω) - (1 / 2 : ℝ)) • S.V (atom ω)‖ ≤
            K * S.ε ^ (-θ) * (S.ε ^ (a + S.t) / 2)) →
        let clock := fun ω => S.box (S.c (site ω))
        let position := fun ω => S.X (atom ω) +
          (S.boxCenter (clock ω) - (1 / 2 : ℝ)) • S.V (atom ω)
        let key := fun ω => Cut.lineGridKey (S.ε ^ a) (S.ε ^ (a + S.t) / 2)
          (ov (clock ω)) (ox (clock ω)) (S.V (atom ω)) (position ω)
        ∃ data : LineTransportData S Ω,
          Function.Injective data.cellDecode ∧
          (∀ ω, data.cellDecode (data.cell ω) = (clock ω, key ω)) ∧
          Function.Injective data.decode ∧ Function.Surjective data.coarse ∧
          (∀ ω, (data.decode (data.coarse ω)).1 = clock ω) ∧
          (∀ j, ((data.clock j).val : ℤ) = (data.decode j).1) ∧
          conditional (tableMeasure p) data.coarse oldD ≤ η * S.ℓ ∧
          data.FaithfulGeometry p site atom b a ∧
          apWeight γ b a + (conditional (tableMeasure p) atom oldD +
            2 * conditional (tableMeasure p) data.oldClock atom +
            information (tableMeasure p) atom oldD data.cell) / S.ℓ ≤ g + γ * S.t + 2 * η := by
  obtain ⟨ε₀, hε₀, hfactory⟩ := exists_line_transport_data htransport B hB hγ hγ1 hη hCv hK
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS hsmall b a g θ hb hba hL hθ hθη hcounts Ω D _ _ _ _ _ _
    p site atom oldD aperture ov ox hp hsum hsource hcomp hdepth hnear htransport
  dsimp only
  obtain ⟨data, hFinj, hF, hinj, hsurj, hYtime, hclock, hcost, hfaith, hclass⟩ :=
    hfactory S hS hsmall b a g θ hb hba hL hθ hθη hcounts
      p site atom oldD aperture ov ox hp hsum hsource hcomp hdepth hnear htransport
  have hF' (ω : Ω) : data.cellDecode (data.cell ω) = (S.box (S.c (site ω)),
      LineTransportData.sourceKey S a ov ox (atom ω) (S.box (S.c (site ω)))) := by
    simpa only [LineTransportData.sourceKey] using hF ω
  have hrepay := data.repayment_bound p hp hsum site atom oldD b a γ g η ov ox
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS)
    hFinj hF' hYtime hclock (fun z hz => (hfaith z hz).1) hcost hclass
  exact ⟨data, hFinj, hF, hinj, hsurj, hYtime, hclock, hcost, hfaith, hrepay⟩

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
