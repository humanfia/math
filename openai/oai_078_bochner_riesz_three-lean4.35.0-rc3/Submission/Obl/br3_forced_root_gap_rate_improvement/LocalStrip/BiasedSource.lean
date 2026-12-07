import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.SourceEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.SourceScore

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

set_option maxHeartbeats 600000

/-- The two biased source entropy lower bounds used by alignment, from
the actual score comparison, physical cap counts, candidate geometry and
an explicit numerical precision guard. No entropy premise is assumed. -/
theorem exists_biased_source_entropy_precision
    (B : ClassBounds) (hB : B.Valid) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < min ε₀ 1 →
      ∀ γ g e h δ : ℝ, 0 ≤ e → 0 ≤ h → S.t = 2 * h → S.ρt ≤ S.ε ^ e →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((PacketSystem.activeRootCap S U z w 0 e).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ 0 e)) →
      ∀ (j : Fin 16) (off : Fin 4 → ℝ) (F : Finset (Fin S.n)) (Rc : ℝ),
      (∀ i ∈ F, S.co i ≠ 0) →
      ∀ (N : FiniteMenu (query S (C * S.ρt) j off))
        (Times : FiniteMenu (fun O : Fin S.m => S.box (S.c O)))
        {k : ℕ} (D : Fin k → Aperture) {Ω : Type} [Fintype Ω]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω)
        (hne : ∀ ω, 0 < p.probability ω →
          (candidates S (C * S.ρt) j off Rc F
            (query S (C * S.ρt) j off (p.site ω))).Nonempty),
      (∀ ω, 0 < p.probability ω → e ≤ (D (p.label ω)).a) →
      (∀ ω, 0 < p.probability ω →
        apWeight γ (D (p.label ω)).b (D (p.label ω)).a ≤ (1 - γ) * e + 2 * η) →
      ∀ (mass : Fin S.m → ℝ), (∀ O, 0 ≤ mass O) →
      ∀ Cm Ca m : ℝ, 0 < Cm → 0 < Ca → 0 < m →
      (∀ ω, 0 < p.probability ω → S.mass (p.site ω) ≤ Cm * mass (p.site ω)) →
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query S (C * S.ρt) j off O = q), mass O) ≤
        Ca * ((candidates S (C * S.ρt) j off Rc F q).card : ℝ) * m) →
      ∀ n : ℕ, (Rc + S.ρ0) / S.ρ0 + 1 ≤ n →
      Real.log 2 + 3 * Real.log (2 * n + 1 : ℕ) +
        (3 / 2 : ℝ) * (Real.log Cm + Real.log Ca) ≤ η * S.ℓ →
      Real.log (F.card : ℝ) + (3 / 2 : ℝ) * Real.log m + (g / 2 - δ) * S.ℓ ≤ p.score γ →
      let pc := p.candidateExtension (fun ω => query S (C * S.ρt) j off (p.site ω))
        (candidates S (C * S.ρt) j off Rc F) hne
      Real.log (F.card : ℝ) - (δ + 2 * h + 3 * η) * S.ℓ ≤
          entropy (tableMeasure pc.probability) Prod.snd ∧
        (g - (1 - γ) * e - 2 * δ - (4 * h + 4 * η)) * S.ℓ ≤
          conditional (tableMeasure pc.probability) Prod.snd (fun z => p.label z.1) := by
  obtain ⟨ε₀, hε₀, hb⟩ := exists_candidate_source_entropy_precision B hB hC hη
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS heps γ g e h δ he hh htime hscale hcounts j off F Rc hsource
    N Times k D Ω _ _ _ p hne ha hweight mass hm Cm Ca m hCm hCa hmpos hdom hagg n hn hcost hlower pc
  have ht : 0 ≤ S.t := by rw [htime]; positivity
  have hell := PacketSystem.logPrecision_pos hS
  have hTD := hb S hS heps ht γ g e he hscale hcounts j off F Rc hsource D p hne ha
  have hT := candidate_source_entropy_le_log_class p (C * S.ρt) j off F Rc hne
  have hU := candidate_source_score_upper hS ht p (C * S.ρt) j off F Rc N Times hne
    mass hm hCm hCa hmpos hdom hagg n hn (γ := γ)
  dsimp only at hTD hT hU
  rw [htime] at hU
  have hW : (∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a) ≤
      (1 - γ) * e + 2 * η := by
    calc
      _ ≤ ∑ ω, p.probability ω * ((1 - γ) * e + 2 * η) := by
        apply Finset.sum_le_sum
        intro ω _
        rcases (p.nonneg ω).eq_or_lt with hz | hω
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hweight ω hω) hω.le
      _ = _ := by rw [← Finset.sum_mul, p.total, one_mul]
  have hW' := mul_le_mul_of_nonneg_left hW (show 0 ≤ S.ℓ / 2 by positivity)
  have hηell : 0 ≤ η * S.ℓ := mul_nonneg hη.le hell.le
  change entropy (tableMeasure pc.probability) Prod.snd ≤ _ at hT
  change conditional (tableMeasure pc.probability) Prod.snd (fun z => p.label z.1) ≤ _ at hTD
  change p.score γ ≤ _ at hU
  constructor <;> nlinarith only [hlower, hU, hTD, hT, hW', hcost, hηell]

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
