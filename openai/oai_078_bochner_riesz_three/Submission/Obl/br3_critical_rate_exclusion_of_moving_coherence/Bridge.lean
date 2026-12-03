import Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence.Interfaces
import Submission.Obl.br3_packet_preliminary_rate.Frozen

namespace Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence

/-- At gap zero the added root-width constraint is automatic from admissibility. -/
theorem gapGrowth_zero_iff (γ β : ℝ) :
    GapGrowth 0 γ β ↔ Submission.Obl.br3_packet_preliminary_rate.RawPacketGrowth γ β := by
  constructor
  · intro h R a₀ a₁ A M J H₀ H₁ τ hB ν hν
    obtain ⟨e₀, he₀, h⟩ := h R a₀ a₁ A M J H₀ H₁ τ hB ν hν
    refine ⟨e₀, he₀, ?_⟩
    intro e Λ t σ ζ Φ
    dsimp only
    intro n V X η u χ m c W Y ψ χ' hsys he K hroot k π dk U z w b a hπ
    apply h e Λ t σ ζ Φ n V X η u χ m c W Y ψ χ' hsys he K
    · exact ⟨fun k q U z w b a hq htotal hba hsupp _ =>
        hroot.1 k q U z w b a hq htotal hba hsupp, hroot.2⟩
    · exact Or.inl rfl
    · exact hπ
  · intro h R a₀ a₁ A M J H₀ H₁ τ hB ν hν
    obtain ⟨e₀, he₀, h⟩ := h R a₀ a₁ A M J H₀ H₁ τ hB ν hν
    refine ⟨e₀, he₀, ?_⟩
    intro e Λ t σ ζ Φ
    dsimp only
    intro n V X η u χ m c W Y ψ χ' hsys he K
    intro hroot _ k π dk U z w b a hπ
    apply h e Λ t σ ζ Φ n V X η u χ m c W Y ψ χ' hsys he K
    · refine ⟨?_, hroot.2⟩
      intro k q U z w b a hq htotal hba hsupp
      exact hroot.1 k q U z w b a hq htotal hba hsupp (fun i j _ => (hba j).1)
    · exact hπ

end Submission.Obl.br3_critical_rate_exclusion_of_moving_coherence
