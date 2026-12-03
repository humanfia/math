/-
Adapted from: here:o033
-/

import Submission.Lib.BR3PacketAssembly.ResampledInformation
import Submission.Lib.BR3PacketCredit.CandidateLaw

/-!
The actual uniform candidate law has the exact conditional entropy log N.
Refining the old observations preserves this identity whenever they still
determine the query. This supplies the candidate-count cancellations in the
coherent entropy calculation, including zero-probability fibers.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketAssembly

open scoped Classical

variable {Ω Q T S : Type*} [Fintype Ω] [Fintype Q] [Fintype T] [Fintype S]
  [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace T] [MeasurableSpace S]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass Q]
  [MeasurableSingletonClass T] [MeasurableSingletonClass S]

noncomputable def candidateTable (p : Ω → ℝ) (query : Ω → Q) (candidates : Q → Finset T)
    (z : Ω × T) : ℝ :=
  Submission.Lib.BR3PacketCredit.uniformCandidateLaw p query candidates z.1 z.2

omit [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Ω]
  [MeasurableSingletonClass Q] [MeasurableSingletonClass T] in
theorem candidateTable_probability (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty) :
    IsProbabilityMeasure (tableMeasure (candidateTable p query candidates)) := by
  have hspec := Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec
    p query candidates hp hpsum hne
  exact tableMeasure_probability _ (fun z => hspec.1 z.1 z.2)
    (by simpa only [Fintype.sum_prod_type, candidateTable] using hspec.2.2.1)

/-- The candidate extension preserves the entire old observation law,
including every stochastic incoming tag carried by the original sample. -/
theorem candidate_old_map_eq (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty) (H : Ω → S) :
    (tableMeasure (candidateTable p query candidates)).map (fun z => H z.1) =
      (tableMeasure p).map H := by
  have hspec := Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec
    p query candidates hp hpsum hne
  have hq : ∀ z, 0 ≤ candidateTable p query candidates z := fun z => hspec.1 z.1 z.2
  have hrow : ∀ ω, (∑ t, candidateTable p query candidates (ω, t)) = p ω := hspec.2.1
  exact tableMeasure_map_eq_of_fibers (candidateTable p query candidates) p hq hp
    (fun z => H z.1) H (fiberMass_old_of_row_sums _ p hrow H)

theorem entropy_candidate_old (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty) (H : Ω → S) :
    entropy (tableMeasure (candidateTable p query candidates)) (fun z => H z.1) =
      entropy (tableMeasure p) H := by
  unfold entropy
  rw [candidate_old_map_eq p hp hpsum query candidates hne H]

theorem conditional_candidate_old {U : Type*} [Fintype U] [MeasurableSpace U]
    [MeasurableSingletonClass U]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty) (H : Ω → S) (K : Ω → U) :
    conditional (tableMeasure (candidateTable p query candidates)) (fun z => H z.1)
      (fun z => K z.1) = conditional (tableMeasure p) H K := by
  unfold conditional
  rw [entropy_candidate_old p hp hpsum query candidates hne (fun ω => (H ω, K ω)),
    entropy_candidate_old p hp hpsum query candidates hne K]

/-- Incoming endpoint statistics survive both literal extensions. The
faithful coarse label may depend on the newly sampled atom. -/
theorem conditional_candidate_resampling_old {U P G : Type*}
    [Fintype U] [Fintype P] [Fintype G]
    [MeasurableSpace U] [MeasurableSpace P] [MeasurableSpace G]
    [MeasurableSingletonClass U] [MeasurableSingletonClass P] [MeasurableSingletonClass G]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty)
    (coarse : Ω × T → P) (old : Ω × T → G) (H : Ω → S) (K : Ω → U) :
    conditional (tableMeasure (resampledTable (candidateTable p query candidates) coarse old))
      (fun z => H z.1.1) (fun z => K z.1.1) = conditional (tableMeasure p) H K := by
  have hq : ∀ z, 0 ≤ candidateTable p query candidates z := fun z =>
    (Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec
      p query candidates hp hpsum hne).1 z.1 z.2
  rw [conditional_resampling_old _ hq coarse old (fun z => H z.1) (fun z => K z.1),
    conditional_candidate_old p hp hpsum query candidates hne H K]

theorem candidate_conditional_entropy (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty) :
    conditional (tableMeasure (candidateTable p query candidates)) Prod.snd
      (fun z => query z.1) =
        ∑ ω, p ω * Real.log (candidates (query ω)).card := by
  let q := candidateTable p query candidates
  have hspec := Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec
    p query candidates hp hpsum hne
  have hq : ∀ z, 0 ≤ q z := fun z => hspec.1 z.1 z.2
  have hrow : ∀ ω, (∑ t, q (ω, t)) = p ω := hspec.2.1
  have hqsum : ∑ z, q z = 1 := by
    simpa only [Fintype.sum_prod_type, q, candidateTable] using hspec.2.2.1
  have hquery (c : Q) : fiberMass q (fun z => query z.1) c = fiberMass p query c :=
    fiberMass_old_of_row_sums q p hrow query c
  have hjoint (c : Q) (t : T) :
      fiberMass q (fun z => (z.2, query z.1)) (t, c) =
        if t ∈ candidates c then fiberMass p query c / (candidates c).card else 0 := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ ω, if query ω = c then q (ω, t) else 0 := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hc : query ω = c <;> simp [Prod.mk.injEq, hc]
      _ = _ := hspec.2.2.2.2 c t
  have hpoint (z : Ω × T) :
      q z * (Real.log (fiberMass q (fun v => query v.1) (query z.1)) -
        Real.log (fiberMass q (fun v => (v.2, query v.1)) (z.2, query z.1))) =
      q z * Real.log (candidates (query z.1)).card := by
    rcases (hq z).eq_or_lt with hz | hpos
    · simp [← hz]
    · have hpz : 0 < p z.1 := hpos.trans_le (by
        rw [← hrow z.1]
        exact Finset.single_le_sum (fun t _ => hq (z.1, t)) (Finset.mem_univ z.2))
      have ht : z.2 ∈ candidates (query z.1) := by
        by_contra hn
        simp [q, candidateTable, Submission.Lib.BR3PacketCredit.uniformCandidateLaw, hn] at hpos
      have hN : (0 : ℝ) < (candidates (query z.1)).card :=
        Nat.cast_pos.mpr (hne z.1 hpz).card_pos
      have hmass := fiber_mass_pos p hp query z.1 hpz
      rw [hquery, hjoint, ite_eq_left ht, Real.log_div hmass.ne' hN.ne']
      ring
  rw [conditional_table_eq_sum q hq hqsum]
  simp_rw [hpoint]
  simpa only [Fintype.sum_prod_type, q, candidateTable] using
    hspec.2.2.2.1 (fun ω => Real.log (candidates (query ω)).card)

omit [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q] in
/-- Any finer endpoint observation still gives the same uniform atom entropy. -/
theorem candidate_conditional_entropy_refinement (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty)
    (H : Ω → S) (recover : S → Q) (hquery : ∀ ω, query ω = recover (H ω)) :
    conditional (tableMeasure (candidateTable p query candidates)) Prod.snd
      (fun z => H z.1) =
        ∑ ω, p ω * Real.log (candidates (query ω)).card := by
  have hne' (ω : Ω) (hω : 0 < p ω) : (candidates (recover (H ω))).Nonempty := by
    simpa only [hquery] using hne ω hω
  have heq : candidateTable p query candidates =
      candidateTable p H (fun s => candidates (recover s)) := by
    funext z
    simp only [candidateTable, Submission.Lib.BR3PacketCredit.uniformCandidateLaw, hquery]
  rw [heq]
  simpa only [hquery] using candidate_conditional_entropy p hp hpsum H
    (fun s => candidates (recover s)) hne'

/-- The uniform candidate atom is independent of every other endpoint label
given the query, on the actual extended table. -/
theorem candidate_information_zero (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty) (X : Ω → S) :
    information (tableMeasure (candidateTable p query candidates)) Prod.snd
      (fun z => X z.1) (fun z => query z.1) = 0 := by
  rw [information_eq_conditional,
    candidate_conditional_entropy p hp hpsum query candidates hne,
    candidate_conditional_entropy_refinement p hp hpsum query candidates hne
      (fun ω => (X ω, query ω)) Prod.snd (fun _ => rfl), sub_self]

omit [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q] in
/-- The unconditional candidate-count entropy balance, with the entire old
observation retained in the candidate law. -/
theorem candidate_entropy_balance (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty)
    (Z : Ω → S) (recover : S → Q) (hquery : ∀ ω, query ω = recover (Z ω)) :
    let μ := tableMeasure (candidateTable p query candidates)
    entropy μ (fun z => Z z.1) + (∑ ω, p ω * Real.log (candidates (query ω)).card) =
      entropy μ Prod.snd + conditional μ (fun z => Z z.1) Prod.snd := by
  dsimp only
  rw [← candidate_conditional_entropy_refinement p hp hpsum query candidates hne Z recover hquery]
  unfold conditional
  rw [entropy_swap _ (Measurable.of_discrete : Measurable (Prod.snd : Ω × T → T))
    (Measurable.of_discrete : Measurable (fun z : Ω × T => Z z.1))]
  ring

variable {DType CType : Type*} [Fintype DType] [Fintype CType]
  [MeasurableSpace DType] [MeasurableSpace CType]
  [MeasurableSingletonClass DType] [MeasurableSingletonClass CType]

omit [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q] in
/-- The conditional candidate-count balance used for the second entropy
chain inequality in the coherent repayment calculation. -/
theorem candidate_conditional_balance (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty)
    (Z : Ω → S) (D : Ω → DType) (recover : S → Q)
    (hquery : ∀ ω, query ω = recover (Z ω)) :
    let μ := tableMeasure (candidateTable p query candidates)
    conditional μ (fun z => Z z.1) (fun z => D z.1) +
        (∑ ω, p ω * Real.log (candidates (query ω)).card) =
      conditional μ Prod.snd (fun z => D z.1) +
        conditional μ (fun z => Z z.1) (fun z => (z.2, D z.1)) := by
  dsimp only
  rw [← candidate_conditional_entropy_refinement p hp hpsum query candidates hne
    (fun ω => (Z ω, D ω)) (fun z => recover z.1) hquery]
  unfold conditional
  rw [entropy_swap_front _
    (Measurable.of_discrete : Measurable (Prod.snd : Ω × T → T))
    (Measurable.of_discrete : Measurable (fun z : Ω × T => Z z.1))
    (Measurable.of_discrete : Measurable (fun z : Ω × T => D z.1))]
  ring

/-- The first entropy chain bound now follows from the actual uniform
candidate law and the geometric query-prediction cost. -/
theorem candidate_entropy_chain_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hpsum : ∑ ω, p ω = 1) (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty)
    (Z : Ω → S) (C : Ω → CType) (recover : S → Q)
    (hquery : ∀ ω, query ω = recover (Z ω)) {η : ℝ}
    (hgeometry : conditional (tableMeasure (candidateTable p query candidates))
      (fun z => query z.1) (fun z => (C z.1, z.2)) ≤ η) :
    let μ := tableMeasure (candidateTable p query candidates)
    entropy μ (fun z => Z z.1) ≤ entropy μ Prod.snd -
      (∑ ω, p ω * Real.log (candidates (query ω)).card) +
      conditional μ (fun z => C z.1) Prod.snd +
      conditional μ (fun z => Z z.1) (fun z => query z.1) + η := by
  let μ := tableMeasure (candidateTable p query candidates)
  have := candidateTable_probability p hp hpsum query candidates hne
  have hbal := candidate_entropy_balance p hp hpsum query candidates hne Z recover hquery
  have htri₁ := conditional_triangle μ
    (X := fun z => Z z.1) (P := fun z => query z.1) (Z := Prod.snd)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have htri₂ := conditional_triangle μ
    (X := fun z => query z.1) (P := fun z => C z.1) (Z := Prod.snd)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hmono := conditional_monotone μ
    (X := fun z => Z z.1) (Y := Prod.snd) (Z := fun z => query z.1)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hswap := conditional_comp_injective μ
    (Measurable.of_discrete : Measurable (fun z : Ω × T => Z z.1))
    (Measurable.of_discrete : Measurable (fun z : Ω × T => (query z.1, z.2)))
    Prod.swap Prod.swap_injective
  change conditional μ (fun z => Z z.1) (fun z => (z.2, query z.1)) =
    conditional μ (fun z => Z z.1) (fun z => (query z.1, z.2)) at hswap
  rw [hswap] at hmono
  linarith

end Submission.Lib.BR3PacketAssembly
