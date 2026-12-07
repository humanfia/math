import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleCandidates
import Submission.Lib.BR3PacketScore.ContributorChain
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere
import Submission.Obl.br3_forced_root_gap_rate_improvement.ScoreTransfer

namespace Submission.Obl.br3_forced_root_gap_rate_improvement
open scoped BigOperators Classical
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore
open Submission.Lib.BR3PacketAssembly
open Submission.Obl.br3_packet_preliminary_rate
open MeasureTheory

/-- Coarsening physical sites commutes with taking their joint sample table. -/
theorem coarsenTable_sample {Ω O D Q : Type*}
    [Fintype Ω] [Fintype O] [Fintype D] [Fintype Q] [DecidableEq Q]
    (p : Ω → ℝ) (site : Ω → O) (label : Ω → D) (query : O → Q) :
    coarsenTable query (FiniteObservations.table p site label) =
      FiniteObservations.table p (fun ω => query (site ω)) label := by
  funext q d
  unfold coarsenTable FiniteObservations.table fiberMass
  simp only [Finset.sum_filter]
  calc
    _ = ∑ a : O, ∑ ω : Ω, if query a = q then
        (if (site ω, label ω) = (a, d) then p ω else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : query a = q <;> simp [ha, Prod.mk.injEq]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.sum_eq_single (site ω)]
      · by_cases hq : query (site ω) = q <;> by_cases hd : label ω = d <;>
          simp [Prod.mk.injEq, hq, hd]
      · intro a _ ha
        simp [Prod.mk.injEq, Ne.symm ha]
      · simp


/-- Accepted physical score coarsening, on arbitrary full sample laws. -/
theorem frozenScore_coarsen_sample {Ω O D Q : Type*}
    [Fintype Ω] [Fintype O] [Fintype D] [Fintype Q] [DecidableEq Q]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (site : Ω → O) (label : Ω → D) (query : O → Q)
    (mass : O → ℝ) (hm : ∀ o, 0 ≤ mass o)
    (hpos : ∀ ω, 0 < p ω → 0 < mass (site ω)) (wt : D → ℝ) (ell : ℝ) :
    frozenScore (FiniteObservations.table p site label) mass wt ell ≤
      frozenScore (FiniteObservations.table p (fun ω => query (site ω)) label)
        (coarsenMass query mass) wt ell := by
  have hn := FiniteObservations.table_nonneg hp site label
  have hsum : ∑ o, ∑ d, FiniteObservations.table p site label o d = 1 := by
    rw [FiniteObservations.table_total, hpsum]
  have hsupport := FiniteObservations.table_property_of_support hp site label
    (fun o _ => 0 < mass o) hpos
  rw [frozenScore_eq_packetScoreNat _ hn,
    frozenScore_eq_packetScoreNat _ (FiniteObservations.table_nonneg hp _ label)]
  have h := packetScoreNat_le_coarsen query (FiniteObservations.table p site label)
    mass wt ell hn hsum hm hsupport
  rw [coarsenTable_sample] at h
  exact h

namespace ExtendedLaw

/-- The actual uniform candidate law supplies the biased source entropy
comparison while keeping the whole old sample as its first coordinate. -/
theorem contributor_upper_of_coarse_mass
    {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {Ω Q T C : Type*} [Fintype Ω] [Fintype Q] [Fintype T] [Fintype C]
    [DecidableEq Q]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (p : ExtendedLaw S D Ω) (mass : Fin S.m → ℝ) (hm : ∀ O, 0 ≤ mass O)
    (hpos : ∀ ω, 0 < p.probability ω → 0 < mass (p.site ω))
    (query : Fin S.m → Q) (cand : Q → Finset T)
    (hne : ∀ ω, 0 < p.probability ω → (cand (query (p.site ω))).Nonempty)
    (clock : Q → C) (apclock : Fin k → C)
    (htime : ∀ ω, 0 < p.probability ω → clock (query (p.site ω)) = apclock (p.label ω))
    {K γ : ℝ} (hK : 0 < K)
    (hmass : ∀ ω, 0 < p.probability ω →
      coarsenMass query mass (query (p.site ω)) ≤ K * (cand (query (p.site ω))).card) :
    let pc := p.candidateExtension (fun ω => query (p.site ω)) cand hne
    frozenScore p.physicalTable mass (fun a => apWeight γ (D a).b (D a).a) S.ℓ ≤ entropy (tableMeasure pc.probability) Prod.snd +
      (1 / 2 : ℝ) * conditional (tableMeasure pc.probability) Prod.snd (fun z => p.label z.1) +
      conditional (tableMeasure pc.probability) (fun z => clock (query (p.site z.1))) Prod.snd +
      (3 / 2 : ℝ) * conditional (tableMeasure pc.probability) (fun z => query (p.site z.1))
        (fun z => (z.2, clock (query (p.site z.1)))) +
      (3 / 2 : ℝ) * Real.log K +
      (S.ℓ / 2) * ∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a := by
  intro pc
  let q : Ω → Q := fun ω => query (p.site ω)
  let mu := tableMeasure pc.probability
  letI : IsProbabilityMeasure mu := tableMeasure_probability _ pc.nonneg pc.total
  have hcoarse := frozenScore_coarsen_sample p.probability p.nonneg p.total
    p.site p.label query mass hm hpos
    (fun a => apWeight γ (D a).b (D a).a) S.ℓ
  conv at hcoarse => rhs; rw [frozenScore_jointTable p.probability p.nonneg p.total]
  have hlog : (∑ ω, p.probability ω * Real.log (coarsenMass query mass (q ω))) ≤
      Real.log K + ∑ ω, p.probability ω * Real.log ((cand (q ω)).card : ℝ) := by
    have hpoint (ω : Ω) : p.probability ω * Real.log (coarsenMass query mass (q ω)) ≤
        p.probability ω * Real.log K +
          p.probability ω * Real.log ((cand (q ω)).card : ℝ) := by
      rcases (p.nonneg ω).eq_or_lt with hz | hω
      · simp [← hz]
      · have hn : (0 : ℝ) < (cand (q ω)).card := Nat.cast_pos.mpr (hne ω hω).card_pos
        have hmpos : 0 < coarsenMass query mass (q ω) := by
          apply (hpos ω hω).trans_le
          exact Finset.single_le_sum (fun o _ => hm o)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        rw [← mul_add, ← Real.log_mul hK.ne' hn.ne']
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hmpos (hmass ω hω)) hω.le
    have hs := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpoint ω
    rwa [Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul] at hs
  have hmu : mu = tableMeasure (candidateTable p.probability q cand) := rfl
  have hind : conditional mu Prod.snd (fun z : Ω × T => (q z.1, p.label z.1)) =
      conditional mu Prod.snd (fun z => q z.1) := by
    rw [hmu]
    rw [candidate_conditional_entropy_refinement p.probability p.nonneg p.total q cand hne
      (fun ω => (q ω, p.label ω)) Prod.fst (fun _ => rfl),
      candidate_conditional_entropy p.probability p.nonneg p.total q cand hne]
  have hCD : (fun z : Ω × T => clock (q z.1)) =ᵐ[mu] fun z => apclock (p.label z.1) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive
      pc.probability pc.nonneg] with z hz
    exact htime z.1 (p.candidateExtension_support _ _ hne hz).1
  have hc := contributor_score_le_ae mu (T := Prod.snd) (Z := fun z => q z.1)
    (D := fun z => p.label z.1) (C := fun z => clock (q z.1))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete clock (fun _ => rfl) apclock Measurable.of_discrete hCD hind
  rw [hmu] at hc
  rw [candidate_conditional_entropy p.probability p.nonneg p.total q cand hne,
    entropy_candidate_old p.probability p.nonneg p.total q cand hne q,
    conditional_candidate_old p.probability p.nonneg p.total q cand hne q p.label] at hc
  change frozenScore p.physicalTable mass (fun a => apWeight γ (D a).b (D a).a) S.ℓ ≤ _
  change frozenScore p.physicalTable mass (fun a => apWeight γ (D a).b (D a).a) S.ℓ ≤ _ at hcoarse
  rw [← hmu] at hc
  dsimp only [mu, q] at hc hlog ⊢
  apply hcoarse.trans
  calc
    _ ≤ entropy (tableMeasure p.probability) q +
        (1 / 2 : ℝ) * conditional (tableMeasure p.probability) q p.label +
        (3 / 2 : ℝ) * (Real.log K + ∑ ω, p.probability ω * Real.log ((cand (q ω)).card : ℝ)) +
        (S.ℓ / 2) * ∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a := by
      exact add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 3 / 2))) le_rfl
    _ = (entropy (tableMeasure p.probability) q +
        (1 / 2 : ℝ) * conditional (tableMeasure p.probability) q p.label +
        (3 / 2 : ℝ) * ∑ ω, p.probability ω * Real.log ((cand (q ω)).card : ℝ)) +
        (3 / 2 : ℝ) * Real.log K +
        (S.ℓ / 2) * ∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a := by ring
    _ ≤ _ := add_le_add (add_le_add hc le_rfl) le_rfl

/-- Candidate mass domination may hold only on the actual sampled sites.
The source comparison charges that physical domination, then uses the
aggregate candidate mass; it never sums the old sample probabilities as masses. -/
theorem contributor_upper_of_dominated_mass
    {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {Ω Q T C : Type*} [Fintype Ω] [Fintype Q] [Fintype T] [Fintype C]
    [DecidableEq Q]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (p : ExtendedLaw S D Ω) (mass : Fin S.m → ℝ) (hm : ∀ O, 0 ≤ mass O)
    (query : Fin S.m → Q) (cand : Q → Finset T)
    (hne : ∀ ω, 0 < p.probability ω → (cand (query (p.site ω))).Nonempty)
    (clock : Q → C) (apclock : Fin k → C)
    (htime : ∀ ω, 0 < p.probability ω → clock (query (p.site ω)) = apclock (p.label ω))
    {Cm K γ : ℝ} (hCm : 0 < Cm) (hK : 0 < K) (hell : 0 ≤ S.ℓ)
    (hdom : ∀ ω, 0 < p.probability ω → S.mass (p.site ω) ≤ Cm * mass (p.site ω))
    (hmass : ∀ ω, 0 < p.probability ω →
      coarsenMass query mass (query (p.site ω)) ≤ K * (cand (query (p.site ω))).card) :
    let pc := p.candidateExtension (fun ω => query (p.site ω)) cand hne
    p.score γ ≤ entropy (tableMeasure pc.probability) Prod.snd +
      (1 / 2 : ℝ) * conditional (tableMeasure pc.probability) Prod.snd (fun z => p.label z.1) +
      conditional (tableMeasure pc.probability) (fun z => clock (query (p.site z.1))) Prod.snd +
      (3 / 2 : ℝ) * conditional (tableMeasure pc.probability) (fun z => query (p.site z.1))
        (fun z => (z.2, clock (query (p.site z.1)))) +
      (3 / 2 : ℝ) * (Real.log Cm + Real.log K) +
      (S.ℓ / 2) * ∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a := by
  intro pc
  letI : IsProbabilityMeasure (tableMeasure p.probability) :=
    tableMeasure_probability _ p.nonneg p.total
  have hpositive (ω : Ω) (hω : 0 < p.probability ω) : 0 < mass (p.site ω) :=
    pos_of_mul_pos_right ((p.support ω hω).2.2.trans_le (hdom ω hω)) hCm.le
  have hmcomp := frozenScore_sample_transfer_le p.probability p.nonneg p.total
    p.site p.label p.site p.label id (fun _ _ => rfl) S.mass mass
    (fun a => apWeight γ (D a).b (D a).a) (fun a => apWeight γ (D a).b (D a).a)
    (c := 0) (ambiguity := 0) hell hCm
    (fun ω hω => ⟨(p.support ω hω).2.2, hdom ω hω⟩) (fun _ _ => by simp)
    (by
      have he : entropy (tableMeasure p.probability) (fun ω => (p.label ω, p.label ω)) =
          entropy (tableMeasure p.probability) p.label :=
        entropy_comp_injective (tableMeasure p.probability)
          (Measurable.of_discrete : Measurable p.label) (fun a : Fin k => (a, a))
          (fun _ _ he => congrArg Prod.fst he)
      unfold conditional
      rw [he]
      simp)
  have hc := contributor_upper_of_coarse_mass p mass hm hpositive query cand hne
    clock apclock htime hK hmass (γ := γ)
  dsimp only at hc
  change p.score γ ≤ _ at hmcomp
  simp only [mul_zero, add_zero] at hmcomp
  change _ ≤ _ + (3 / 2 : ℝ) * Real.log K + _ at hc
  change p.score γ ≤ _
  dsimp only [pc]
  change frozenScore (FiniteObservations.table p.probability p.site p.label) mass _ _ ≤ _ at hc
  linarith only [hmcomp, hc]

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
