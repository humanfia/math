import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.CandidateEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.ContributorScore
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.ClockEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.EncodedCandidates

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

set_option maxHeartbeats 600000

/-- The source score upper comparison on the ACTUAL candidate law.
Physical candidate masses, their aggregate Bessel bound and literal
candidate geometry give every entropy cost. All old incoming labels stay
on the first sample coordinate. -/
theorem candidate_source_score_upper
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B) (ht : 0 ≤ S.t)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (p : ExtendedLaw S D Ω)
    (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ) (F : Finset (Fin S.n)) (Rc : ℝ)
    (N : FiniteMenu (query S width j off))
    (Times : FiniteMenu (fun O : Fin S.m => S.box (S.c O)))
    (hne : ∀ ω, 0 < p.probability ω →
      (candidates S width j off Rc F (query S width j off (p.site ω))).Nonempty)
    (mass : Fin S.m → ℝ) (hm : ∀ O, 0 ≤ mass O)
    {Cm Ca m γ : ℝ} (hCm : 0 < Cm) (hCa : 0 < Ca) (hmpos : 0 < m)
    (hdom : ∀ ω, 0 < p.probability ω → S.mass (p.site ω) ≤ Cm * mass (p.site ω))
    (hagg : ∀ q, (∑ O ∈ Finset.univ.filter (fun O => query S width j off O = q), mass O) ≤
      Ca * ((candidates S width j off Rc F q).card : ℝ) * m)
    (n : ℕ) (hn : (Rc + S.ρ0) / S.ρ0 + 1 ≤ n) :
    let pc := p.candidateExtension (fun ω => query S width j off (p.site ω))
      (candidates S width j off Rc F) hne
    p.score γ ≤ entropy (tableMeasure pc.probability) Prod.snd +
      (1 / 2 : ℝ) * conditional (tableMeasure pc.probability) Prod.snd (fun z => p.label z.1) +
      (S.ℓ / 2) * (∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a) +
      (3 / 2 : ℝ) * Real.log m + S.t * S.ℓ + Real.log 2 +
      3 * Real.log (2 * n + 1 : ℕ) + (3 / 2 : ℝ) * (Real.log Cm + Real.log Ca) := by
  intro pc
  obtain ⟨ω₀, -, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun ω _ => p.nonneg ω)).mp (show (0 : ℝ) < ∑ ω, p.probability ω by rw [p.total]; norm_num)
  letI : Nonempty (Fin Times.count) := ⟨Times.index (p.site ω₀)⟩
  let cand := candidates S width j off Rc F
  let cq : Fin N.count → Fin Times.count := fun q => Times.encode ((N.decode q).2.1)
  let cd : Fin k → Fin Times.count := fun a => Times.encode ((D a).k)
  have hcq (O : Fin S.m) : cq (N.index O) = Times.index O := by
    dsimp only [cq]
    rw [N.decode_index]
    exact Times.encode_key O
  have hne' (ω : Ω) (hω : 0 < p.probability ω) :
      (cand (N.decode (N.index (p.site ω)))).Nonempty := by
    rw [N.decode_index]
    exact hne ω hω
  have hprob := p.candidateExtension_encode_probability N cand hne hne'
  have htime (ω : Ω) (hω : 0 < p.probability ω) : cq (N.index (p.site ω)) = cd (p.label ω) := by
    dsimp only [cq, cd]
    rw [N.decode_index]
    apply congrArg Times.encode
    exact (p.support ω hω).2.1.1
  have hmass (ω : Ω) (_ : 0 < p.probability ω) :
      Submission.Lib.BR3PacketScore.coarsenMass N.index mass (N.index (p.site ω)) ≤
        (Ca * m) * ((cand (N.decode (N.index (p.site ω))))).card := by
    rw [coarsenMass_finiteMenu, N.decode_index]
    have heq : Ca * ((candidates S width j off Rc F (query S width j off (p.site ω))).card : ℝ) * m =
        (Ca * m) * ((cand (query S width j off (p.site ω))).card : ℝ) := by
      dsimp only [cand]
      ring
    exact (hagg (query S width j off (p.site ω))).trans_eq heq
  have hc := p.contributor_upper_of_dominated_mass mass hm N.index
    (fun q => cand (N.decode q)) hne' cq cd htime hCm (mul_pos hCa hmpos)
    (PacketSystem.logPrecision_pos hS).le hdom hmass (γ := γ)
  dsimp only at hc
  rw [hprob] at hc
  simp only [hcq] at hc
  rw [Real.log_mul hCa.ne' hmpos.ne'] at hc
  have hQ := candidate_query_entropy
    (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS)
    width j off N p F Rc hne (fun ω => Times.index (p.site ω)) Times.decode
    (fun ω _ => Times.decode_index (p.site ω)) n hn
  have hCT := pc.clock_entropy_le hS ht (fun z => Times.index (p.site z.1)) Prod.snd
    Times.decode Times.decode_injective (fun z _ => Times.decode_index (p.site z.1))
  letI : IsProbabilityMeasure (tableMeasure pc.probability) :=
    tableMeasure_probability _ pc.nonneg pc.total
  have hswap := conditional_comp_injective (tableMeasure pc.probability)
    (Measurable.of_discrete : Measurable (fun z : Ω × Fin S.n => N.index (p.site z.1)))
    (Measurable.of_discrete : Measurable (fun z : Ω × Fin S.n => (Times.index (p.site z.1), z.2)))
    Prod.swap Prod.swap_injective
  change conditional (tableMeasure pc.probability) (fun z => N.index (p.site z.1))
      (fun z => (z.2, Times.index (p.site z.1))) =
    conditional (tableMeasure pc.probability) (fun z => N.index (p.site z.1))
      (fun z => (Times.index (p.site z.1), z.2)) at hswap
  dsimp only at hQ
  rw [← hswap] at hQ
  change p.score γ ≤ _
  change p.score γ ≤ _ at hc
  change conditional (tableMeasure pc.probability) _ _ ≤ _ at hQ
  linarith only [hc, hQ, hCT]

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
