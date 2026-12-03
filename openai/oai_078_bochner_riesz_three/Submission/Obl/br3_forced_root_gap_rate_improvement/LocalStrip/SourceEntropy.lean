import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.SourceGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.RootStripEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleCandidates
import Submission.Lib.BR3PacketScore.ListBound

set_option maxHeartbeats 600000

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

/-- The biased source marginal is supported on the literal retained
class. Its entropy is therefore at most the logarithm of that class size. -/
theorem candidate_source_entropy_le_log_class
    {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : ExtendedLaw S D Ω) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (F : Finset (Fin S.n)) (Rc : ℝ)
    (hne : ∀ ω, 0 < p.probability ω →
      (candidates S width j off Rc F (query S width j off (p.site ω))).Nonempty) :
    let pc := p.candidateExtension (fun ω => query S width j off (p.site ω))
      (candidates S width j off Rc F) hne
    entropy (tableMeasure pc.probability) Prod.snd ≤ Real.log (F.card : ℝ) := by
  intro pc
  letI : IsProbabilityMeasure (tableMeasure pc.probability) :=
    tableMeasure_probability _ pc.nonneg pc.total
  have hb := Submission.Lib.BR3PacketScore.conditional_le_mean_log_lists
    pc.probability pc.nonneg pc.total Prod.snd (fun _ => ()) (fun _ => F)
    (fun z hz => (Finset.mem_filter.mp (p.candidateExtension_support _ _ hne hz).2).1)
  have hpair : entropy (tableMeasure pc.probability) (fun z : Ω × Fin S.n => (z.2, ())) =
      entropy (tableMeasure pc.probability) Prod.snd :=
    entropy_comp_injective (tableMeasure pc.probability)
      (Measurable.of_discrete : Measurable (Prod.snd : Ω × Fin S.n → Fin S.n))
      (fun i : Fin S.n => (i, ())) (fun _ _ he => congrArg Prod.fst he)
  unfold conditional at hb
  rw [hpair, entropy_const, sub_zero, ← Finset.sum_mul, pc.total, one_mul] at hb
  exact hb

/-- Actual coarse-grid candidate geometry gives the preliminary biased
source entropy upper bound, uniformly before every system, class and
stochastic endpoint law. No source entropy or intersection premise remains. -/
theorem exists_candidate_source_entropy_precision
    (B : ClassBounds) (hB : B.Valid) {C η : ℝ} (hC : 0 < C) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, S.InClass B → S.ε < min ε₀ 1 →
      0 ≤ S.t → ∀ γ g e : ℝ, 0 ≤ e → S.ρt ≤ S.ε ^ e →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
        ((PacketSystem.activeRootCap S U z w 0 e).card : ℝ) ≤
          (1 / S.ε) ^ (g - apWeight γ 0 e)) →
      ∀ (j : Fin 16) (off : Fin 4 → ℝ) (F : Finset (Fin S.n)) (Rc : ℝ),
      (∀ i ∈ F, S.co i ≠ 0) →
      ∀ {k : ℕ} (D : Fin k → Aperture) {Ω : Type} [Fintype Ω]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω)
        (hne : ∀ ω, 0 < p.probability ω →
          (candidates S (C * S.ρt) j off Rc F
            (query S (C * S.ρt) j off (p.site ω))).Nonempty),
      (∀ ω, 0 < p.probability ω → e ≤ (D (p.label ω)).a) →
      let pc := p.candidateExtension (fun ω => query S (C * S.ρt) j off (p.site ω))
        (candidates S (C * S.ρt) j off Rc F) hne
      conditional (tableMeasure pc.probability) Prod.snd (fun z => p.label z.1) ≤
        (g - (1 - γ) * e + η) * S.ℓ := by
  obtain ⟨ε₀, hε₀, hb⟩ := PacketSystem.exists_root_strip_entropy_precision
    (R := B.R) (C := 4 * C + 2) (zero_le_one.trans hB.2.2.2.2.1)
    (by positivity) hη
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hS heps ht γ g e he hscale hcount j off F Rc hsource k D Ω _ _ _ p hne ha pc
  apply hb S hS.1 heps γ g e he hcount pc.probability Prod.snd (fun z => p.label z.1)
    (fun a => (D a).U) (fun a => (D a).z)
    (fun a => (D a).w + ((1 : ℝ) / 2 - S.boxCenter (D a).k) • (D a).z)
    pc.nonneg pc.total
  · intro z hz
    exact hsource _ (Finset.mem_filter.mp (p.candidateExtension_support _ _ hne hz).2).1
  · intro z _
    exact (PacketSystem.inClass_atomWindow hS z.2).imp_right fun h => h.1
  · intro z hz
    have hp := (p.candidateExtension_support _ _ hne hz).1
    exact candidate_root_normal_strips hS ht hC j off (p.support z.1 hp).2.1
      (ha z.1 hp) hscale (p.candidateExtension_support _ _ hne hz).2

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
