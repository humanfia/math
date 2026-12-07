import Submission.Obl.br3_forced_root_gap_rate_improvement.MassCoarsening
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.ContributorScore
import Submission.Lib.BR3PacketAssembly.CandidateConditional

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open MeasureTheory
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore
open Submission.Lib.BR3PacketAssembly
open Submission.Obl.br3_packet_preliminary_rate

namespace ExtendedLaw

/-- Coherent score comparison on the original full sample and its actual
uniform candidate extension. Both mass bounds concern ENTIRE physical
fibers. The two query costs may subsequently be filled by native geometry. -/
theorem coherent_upper_of_fiber_mass
    {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {Ω Q Z T C : Type*} [Fintype Ω] [Fintype Q] [Fintype Z] [Fintype T] [Fintype C]
    [DecidableEq Q] [DecidableEq Z]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (p : ExtendedLaw S D Ω) (query : Fin S.m → Q) (fine : Fin S.m → Z)
    (recover : Z → Q) (hquery : ∀ O, query O = recover (fine O))
    (cand : Q → Finset T)
    (hne : ∀ ω, 0 < p.probability ω → (cand (query (p.site ω))).Nonempty)
    (clock : Ω → C) (mc : Fin S.m → ℝ) (hmc : ∀ O, 0 ≤ mc O)
    {Cm Ca Cp m γ credit gain eQ eZ : ℝ}
    (hCm : 0 < Cm) (hCa : 0 < Ca) (hCp : 0 < Cp) (hm : 0 < m) (hell : 0 ≤ S.ℓ)
    (hdom : ∀ ω, 0 < p.probability ω → S.mass (p.site ω) ≤ Cm * mc (p.site ω))
    (hagg : ∀ q, coarsenMass query mc q ≤ Ca * ((cand q).card : ℝ) * m)
    (hpoint : ∀ ω, 0 < p.probability ω →
      coarsenMass fine mc (fine (p.site ω)) ≤ Cp * ((cand (query (p.site ω))).card : ℝ) * m)
    (hCpCost : Real.log Cp ≤ credit - gain + Real.log Ca) :
    let pc := p.candidateExtension (fun ω => query (p.site ω)) cand hne
    conditional (tableMeasure pc.probability) (fun z => query (p.site z.1))
      (fun z => (clock z.1, z.2)) ≤ eQ →
    conditional (tableMeasure pc.probability) (fun z => fine (p.site z.1))
      (fun z => (z.2, p.label z.1)) ≤ eZ →
    p.score γ ≤ entropy (tableMeasure pc.probability) Prod.snd + (3 / 2 : ℝ) * Real.log m +
      (1 / 2 : ℝ) *
        (S.ℓ * (∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a) +
          conditional (tableMeasure pc.probability) Prod.snd (fun z => p.label z.1) +
          2 * conditional (tableMeasure pc.probability) (fun z => clock z.1) Prod.snd +
          credit - gain) +
      eQ + (1 / 2 : ℝ) * eZ + (3 / 2 : ℝ) * (Real.log Cm + Real.log Ca) := by
  intro pc hQ hZ
  let q : Ω → Q := fun ω => query (p.site ω)
  let z : Ω → Z := fun ω => fine (p.site ω)
  let mz := coarsenMass fine mc
  let Bc := ∑ ω, p.probability ω * Real.log ((cand (q ω)).card : ℝ)
  let M := ∑ ω, p.probability ω * Real.log (mz (z ω))
  have hpc : pc.probability = candidateTable p.probability q cand := rfl
  rw [hpc] at hQ hZ ⊢
  change conditional (tableMeasure (candidateTable p.probability q cand)) (fun v => z v.1)
    (fun v => (v.2, p.label v.1)) ≤ eZ at hZ
  have hmcpos (ω : Ω) (hω : 0 < p.probability ω) : 0 < mc (p.site ω) :=
    pos_of_mul_pos_right ((p.support ω hω).2.2.trans_le (hdom ω hω)) hCm.le
  have hmz : ∀ v, 0 ≤ mz v := fun v => Finset.sum_nonneg fun O _ => hmc O
  have hmzpos (ω : Ω) (hω : 0 < p.probability ω) : 0 < mz (z ω) := by
    exact (hmcpos ω hω).trans_le (Finset.single_le_sum (fun O _ => hmc O)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  have hnc (ω : Ω) (hω : 0 < p.probability ω) : (0 : ℝ) < (cand (q ω)).card :=
    Nat.cast_pos.mpr (hne ω hω).card_pos
  have hlog (c : ℝ) (hc : 0 < c) :
      (∑ ω, p.probability ω * Real.log (c * ((cand (q ω)).card : ℝ) * m)) =
        Bc + Real.log m + Real.log c := by
    calc
      _ = ∑ ω, (p.probability ω * Real.log ((cand (q ω)).card : ℝ) +
          p.probability ω * Real.log m + p.probability ω * Real.log c) := by
        apply Finset.sum_congr rfl
        intro ω _
        rcases (p.nonneg ω).eq_or_lt with hz | hω
        · simp [← hz]
        · rw [Real.log_mul (mul_pos hc (hnc ω hω)).ne' hm.ne',
            Real.log_mul hc.ne' (hnc ω hω).ne']
          ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul, Bc]
  have hagg' (v : Q) : coarsenMass recover mz v ≤ Ca * ((cand v).card : ℝ) * m := by
    rw [show mz = coarsenMass fine mc from rfl, coarsenMass_comp]
    have he : recover ∘ fine = query := funext fun O => (hquery O).symm
    rw [he]
    exact hagg v
  have hag := conditional_coarsened_log_mass_le p.probability p.nonneg p.total
    z recover mz (fun v => Ca * ((cand v).card : ℝ) * m) hmz hmzpos hagg'
  have hq : recover ∘ z = q := funext fun ω => (hquery (p.site ω)).symm
  rw [hq] at hag
  simp only [show ∀ ω, recover (z ω) = q ω from fun ω => congrFun hq ω] at hag
  rw [hlog Ca hCa] at hag
  have hpt := MassEntropy.log_mass_le p.probability (fun ω => mz (z ω))
    (fun ω => Cp * ((cand (q ω)).card : ℝ) * m) p.nonneg hmzpos hpoint
  rw [hlog Cp hCp] at hpt
  have hchain1 := candidate_entropy_chain_le p.probability p.nonneg p.total q cand hne
    z clock recover (fun ω => hquery (p.site ω)) hQ
  have hbalance := candidate_conditional_balance p.probability p.nonneg p.total q cand hne
    z p.label recover (fun ω => hquery (p.site ω))
  dsimp only at hchain1 hbalance
  have hchain2 : conditional (tableMeasure (candidateTable p.probability q cand)) (fun v => z v.1)
      (fun v => p.label v.1) + Bc ≤
      conditional (tableMeasure (candidateTable p.probability q cand)) Prod.snd (fun v => p.label v.1) + eZ := by
    change _ + Bc = _ + _ at hbalance
    linarith only [hbalance, hZ]
  have hag' : conditional (tableMeasure (candidateTable p.probability q cand)) (fun v => z v.1)
      (fun v => q v.1) + M ≤ Bc + Real.log m + Real.log Ca := by
    rw [conditional_candidate_old p.probability p.nonneg p.total q cand hne z q]
    exact hag
  have hpt' : M ≤ Bc + Real.log m + credit - gain + Real.log Ca := by
    linarith only [hpt, hCpCost]
  have hcoh := Submission.Lib.BR3PacketCredit.coherent_entropy_repayment hchain1 hchain2
    hag' (by simpa only [one_mul] using hpt')
    (w := S.ℓ * ∑ ω, p.probability ω * apWeight γ (D (p.label ω)).b (D (p.label ω)).a)
    (d := 1) (h := gain) (k := credit) (e3 := Real.log Ca) (e4 := Real.log Ca)
  rw [entropy_candidate_old p.probability p.nonneg p.total q cand hne z,
    conditional_candidate_old p.probability p.nonneg p.total q cand hne z p.label] at hcoh
  have htrans := frozenScore_sample_transfer_le p.probability p.nonneg p.total
    p.site p.label p.site p.label id (fun _ _ => rfl) S.mass mc
    (fun a => apWeight γ (D a).b (D a).a) (fun a => apWeight γ (D a).b (D a).a)
    (c := 0) (ambiguity := 0) hell hCm
    (fun ω hω => ⟨(p.support ω hω).2.2, hdom ω hω⟩) (fun _ _ => by simp)
    (by
      have hdup : entropy (tableMeasure p.probability) (fun ω => (p.label ω, p.label ω)) =
          entropy (tableMeasure p.probability) p.label :=
        entropy_comp_injective (tableMeasure p.probability)
          (Measurable.of_discrete : Measurable p.label) (fun a : Fin k => (a, a))
          (fun _ _ he => congrArg Prod.fst he)
      unfold conditional
      rw [hdup]
      simp)
  have hcoarse := frozenScore_coarsen_sample p.probability p.nonneg p.total p.site p.label fine
    mc hmc hmcpos (fun a => apWeight γ (D a).b (D a).a) S.ℓ
  rw [frozenScore_jointTable p.probability p.nonneg p.total,
    frozenScore_jointTable p.probability p.nonneg p.total] at hcoarse
  change p.score γ ≤ _ at htrans
  simp only [mul_zero, add_zero] at htrans
  rw [frozenScore_jointTable p.probability p.nonneg p.total] at htrans
  dsimp only [q, z, M, Bc, mz] at hcoh ⊢
  change p.score γ ≤ _
  linarith only [htrans, hcoarse, hcoh]

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
