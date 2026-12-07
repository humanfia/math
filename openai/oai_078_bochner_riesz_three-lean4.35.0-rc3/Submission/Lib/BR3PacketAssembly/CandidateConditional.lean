/-
Adapted from: here:o033
-/

import Submission.Lib.BR3PacketAssembly.CandidateInformation
import Submission.Lib.BR3PacketCredit.Repayment

/-!
Candidate entropy and coherent repayment under one assembled law. The
localizer stays in the conditioning throughout: incoming credit is not
assumed separately on its individual fibers.
-/

open MeasureTheory ProbabilityTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Submission.Lib.BR3PacketAssembly

open scoped Classical

variable {Ω Q T S CType DType JType : Type*}
  [Fintype Ω] [Fintype Q] [Fintype T] [Fintype S]
  [Fintype CType] [Fintype DType] [Fintype JType]
  [MeasurableSpace Ω] [MeasurableSpace Q] [MeasurableSpace T] [MeasurableSpace S]
  [MeasurableSpace CType] [MeasurableSpace DType] [MeasurableSpace JType]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass Q]
  [MeasurableSingletonClass T] [MeasurableSingletonClass S]
  [MeasurableSingletonClass CType] [MeasurableSingletonClass DType]
  [MeasurableSingletonClass JType]

private theorem conditional_pair_with_condition (μ : Measure Ω) (X : Ω → S) (Y : Ω → T) :
    conditional μ (fun ω => (X ω, Y ω)) Y = conditional μ X Y := by
  have h := entropy_comp_injective μ
    (Measurable.of_discrete : Measurable (fun ω => (X ω, Y ω)))
    (fun q : S × T => (q, q.2)) (by
      intro a b hab
      exact congrArg Prod.fst hab)
  unfold conditional
  change entropy μ ((fun q : S × T => (q, q.2)) ∘ (fun ω => (X ω, Y ω))) -
      entropy μ Y = _
  rw [h]

/-- The first coherent chain inequality, with the actual localizer J kept
in every particle/time term and the exact candidate-count expectation. -/
theorem candidate_entropy_chain_conditional_le
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty)
    (Z : Ω → S) (C : Ω → CType) (J : Ω → JType) (recover : S → Q)
    (hquery : ∀ ω, query ω = recover (Z ω)) {η : ℝ}
    (hgeometry : conditional (tableMeasure (candidateTable p query candidates))
      (fun z => query z.1) (fun z => (C z.1, z.2, J z.1)) ≤ η) :
    let μ := tableMeasure (candidateTable p query candidates)
    conditional μ (fun z => Z z.1) (fun z => J z.1) ≤
      conditional μ Prod.snd (fun z => J z.1) -
      (∑ ω, p ω * Real.log (candidates (query ω)).card) +
      conditional μ (fun z => C z.1) (fun z => (z.2, J z.1)) +
      conditional μ (fun z => Z z.1) (fun z => query z.1) + η := by
  let μ := tableMeasure (candidateTable p query candidates)
  have := candidateTable_probability p hp hpsum query candidates hne
  have hbal := candidate_conditional_balance p hp hpsum query candidates hne Z J recover hquery
  have htri₁ := conditional_triangle μ (X := fun z => Z z.1)
    (P := fun z => query z.1) (Z := fun z => (z.2, J z.1))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have htri₂ := conditional_triangle μ (X := fun z => query z.1)
    (P := fun z => (C z.1, z.2, J z.1)) (Z := fun z => (z.2, J z.1))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [conditional_pair_with_condition μ (fun z => C z.1) (fun z => (z.2, J z.1))] at htri₂
  have hdup := conditional_comp_injective μ
    (X := fun z => query z.1) (Y := fun z => (C z.1, z.2, J z.1))
    Measurable.of_discrete Measurable.of_discrete
    (fun q : CType × (T × JType) => (q, q.2)) (by
      intro a b hab
      exact congrArg Prod.fst hab)
  change conditional μ (fun z => query z.1) (fun z => ((C z.1, z.2, J z.1), z.2, J z.1)) =
    conditional μ (fun z => query z.1) (fun z => (C z.1, z.2, J z.1)) at hdup
  rw [hdup] at htri₂
  have hmono := conditional_monotone μ (X := fun z => Z z.1)
    (Y := fun z => (z.2, J z.1)) (Z := fun z => query z.1)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have hswap := conditional_comp_injective μ
    (X := fun z => Z z.1) (Y := fun z => (query z.1, z.2, J z.1))
    Measurable.of_discrete Measurable.of_discrete Prod.swap Prod.swap_injective
  change conditional μ (fun z => Z z.1) (fun z => ((z.2, J z.1), query z.1)) =
    conditional μ (fun z => Z z.1) (fun z => (query z.1, z.2, J z.1)) at hswap
  rw [hswap] at hmono
  dsimp only
  linarith

/-- The two exact entropy balances cancel B1 under the assembled candidate
law. Only the displayed geometric lists and the two analytic coherence
bounds remain as premises. Their errors keep their actual coefficients. -/
theorem candidate_coherent_entropy_repayment
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (query : Ω → Q) (candidates : Q → Finset T)
    (hne : ∀ ω, 0 < p ω → (candidates (query ω)).Nonempty)
    (Z : Ω → S) (D : Ω → DType) (C : Ω → CType) (J : Ω → JType)
    (recover : S → Q) (hquery : ∀ ω, query ω = recover (Z ω))
    {M logm w k d h η₁ η₂ e₃ e₄ : ℝ} :
    let μ := tableMeasure (candidateTable p query candidates)
    let B := ∑ ω, p ω * Real.log (candidates (query ω)).card
    conditional μ (fun z => query z.1) (fun z => (C z.1, z.2, J z.1)) ≤ η₁ →
    conditional μ (fun z => Z z.1) (fun z => (z.2, D z.1, J z.1)) ≤ η₂ →
    conditional μ (fun z => Z z.1) (fun z => query z.1) + M ≤ B + logm + e₃ →
    M ≤ B + logm + k - d * h + e₄ →
    conditional μ (fun z => Z z.1) (fun z => J z.1) +
        (1 / 2 : ℝ) * conditional μ (fun z => Z z.1) (fun z => (D z.1, J z.1)) +
        (3 / 2 : ℝ) * M + (1 / 2 : ℝ) * w ≤
      conditional μ Prod.snd (fun z => J z.1) + (3 / 2 : ℝ) * logm +
        (1 / 2 : ℝ) * (w + conditional μ Prod.snd (fun z => (D z.1, J z.1)) +
          2 * conditional μ (fun z => C z.1) (fun z => (z.2, J z.1)) + k - d * h) +
        η₁ + (1 / 2 : ℝ) * η₂ + e₃ + (1 / 2 : ℝ) * e₄ := by
  intro μ B hQ hZ haggregate hpointwise
  have hchain₁ := candidate_entropy_chain_conditional_le p hp hpsum query candidates hne
    Z C J recover hquery hQ
  have hbalance := candidate_conditional_balance p hp hpsum query candidates hne
    Z (fun ω => (D ω, J ω)) recover hquery
  have hchain₂ : conditional μ (fun z => Z z.1) (fun z => (D z.1, J z.1)) + B ≤
      conditional μ Prod.snd (fun z => (D z.1, J z.1)) + η₂ := by
    linarith
  exact Submission.Lib.BR3PacketCredit.coherent_entropy_repayment
    hchain₁ hchain₂ haggregate hpointwise

end Submission.Lib.BR3PacketAssembly
