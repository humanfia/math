/-
Adapted from: here:o002
Alternating compression developed in o002 by x0012.
The readable interface definitions originate with x0023, commit 4155461.
-/

import Submission.Obl.DeploymentIteration.Interfaces
import Submission.Lib.DeploymentCore
import Submission.Lib.GraphingTools
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false

namespace Submission.Obl.DeploymentIteration

open MeasureTheory
open Submission.Lib.DeploymentCore Submission.Lib.GraphingTools
open scoped ENNReal NNReal BigOperators

variable {Z : Type} [MeasurableSpace Z] {ν : Measure Z}

/-- Union of two countable graphing families. -/
noncomputable def graphingUnion (E F : FixedPrice.Graphing ν) : FixedPrice.Graphing ν :=
  Families.ofCountable (Sum.elim E F)

theorem step_graphingUnion (E F : FixedPrice.Graphing ν) (x y : Z) :
    FixedPrice.Graphing.Step (graphingUnion E F) x y ↔
      FixedPrice.Graphing.Step E x y ∨ FixedPrice.Graphing.Step F x y := by
  rw [graphingUnion, Families.step_ofCountable]
  simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, FixedPrice.Graphing.Step]

theorem generated_graphingUnion (E F : FixedPrice.Graphing ν) :
    Generated ν (graphingUnion E F) = Generated ν E ⊔ Generated ν F := by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro x y h
    rcases (step_graphingUnion E F x y).mp h with h | h
    · exact (show Generated ν E ≤ Generated ν E ⊔ Generated ν F from le_sup_left) (Relation.EqvGen.rel _ _ h)
    · exact (show Generated ν F ≤ Generated ν E ⊔ Generated ν F from le_sup_right) (Relation.EqvGen.rel _ _ h)
  · apply sup_le
    · apply Setoid.eqvGen_le
      intro x y h
      exact Relation.EqvGen.rel _ _ ((step_graphingUnion E F x y).mpr (Or.inl h))
    · apply Setoid.eqvGen_le
      intro x y h
      exact Relation.EqvGen.rel _ _ ((step_graphingUnion E F x y).mpr (Or.inr h))

/-- A Borel subrelation supplied by an ambient enumeration can be joined measurably to
any graphing relation. -/
theorem borel_sup_generated [MeasurableEq Z] {R U : Setoid Z}
    (ψ : FixedPrice.Graphing ν) (hψ : Direct ν R ψ) (hUR : U ≤ R) (hU : Borel U)
    (E : FixedPrice.Graphing ν) : Borel (U ⊔ Generated ν E) := by
  let A := GraphingOps.subrelation ψ U.r hU
  have hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ U.r x y :=
    GraphingOps.step_subrelation ψ U.r hU (fun x y h => (hψ x y).mp (hUR h))
  have hgenA : Generated ν A = U := by
    apply le_antisymm
    · exact Setoid.eqvGen_le (fun x y h => (hA x y).mp h)
    · intro x y h
      exact Relation.EqvGen.rel _ _ ((hA x y).mpr h)
  rw [← hgenA, ← generated_graphingUnion]
  exact GraphingOps.measurableSet_rel _

/-- The invariants needed for a finite compression stage. -/
structure IterState (ν : Measure Z) (R RL RB RH : Setoid Z) where
  S : Setoid Z
  QA : Setoid Z
  QB : Setoid Z
  EA : FixedPrice.Graphing ν
  EB : FixedPrice.Graphing ν
  borelS : Borel S
  borelA : Borel QA
  borelB : Borel QB
  supplied : S ≤ RH
  suppliedA : S ≤ QA
  suppliedB : S ≤ QB
  factorA : QA ≤ RL
  factorB : QB ≤ RB
  genA : QA = S ⊔ Generated ν EA
  genB : QB = S ⊔ Generated ν EB
  join : QA ⊔ QB = R
  finiteA : FixedPrice.Graphing.cost EA ≠ ⊤
  finiteB : FixedPrice.Graphing.cost EB ≠ ⊤

namespace IterState

variable {R RL RB RH : Setoid Z}

noncomputable def cost (s : IterState ν R RL RB RH) : ENNReal :=
  FixedPrice.Graphing.cost s.EA + FixedPrice.Graphing.cost s.EB

def swap (s : IterState ν R RL RB RH) : IterState ν R RB RL RH where
  S := s.S
  QA := s.QB
  QB := s.QA
  EA := s.EB
  EB := s.EA
  borelS := s.borelS
  borelA := s.borelB
  borelB := s.borelA
  supplied := s.supplied
  suppliedA := s.suppliedB
  suppliedB := s.suppliedA
  factorA := s.factorB
  factorB := s.factorA
  genA := s.genB
  genB := s.genA
  join := sup_comm s.QB s.QA ▸ s.join
  finiteA := s.finiteB
  finiteB := s.finiteA

theorem cost_swap (s : IterState ν R RL RB RH) : s.swap.cost = s.cost :=
  add_comm _ _

/-- Compress the left factor after supplying its intersection with the amalgam. -/
theorem compress_left [MeasurableEq Z] [IsFiniteMeasure ν]
    (ψ : FixedPrice.Graphing ν) (hψ : Direct ν R ψ) (hcomp : Compressor ν R)
    (hHRB : RH ≤ RB) (hRLR : RL ≤ R) (hRH : Borel RH)
    (s : IterState ν R RL RB RH) (e : ℝ≥0) (he : 0 < e) :
    ∃ t : IterState ν R RL RB RH,
      s.S ≤ t.S ∧ s.QA ≤ t.QA ∧ s.QB ≤ t.QB ∧ s.QA ⊓ RH ≤ t.S ∧
        t.cost + IntegralSize ν s.S ≤ s.cost + IntegralSize ν t.S + e := by
  let T := s.QA ⊓ RH
  have hST : s.S ≤ T := le_inf s.suppliedA s.supplied
  have hTQ : T ≤ s.QA := inf_le_left
  have hTR : T ≤ R := hTQ.trans (s.factorA.trans hRLR)
  have hTb : Borel T := s.borelA.inter hRH
  have hEQ : Edges ν s.EA s.QA := by
    intro i z hz
    rw [s.genA]
    exact (show Generated ν s.EA ≤ s.S ⊔ Generated ν s.EA from le_sup_right)
      (Relation.EqvGen.rel _ _ ⟨i, hz, rfl⟩)
  obtain ⟨F, hF, hgen, hcost⟩ :=
    hcomp s.S T s.QA s.EA (e : ENNReal) hST hTQ (s.factorA.trans hRLR)
      s.borelS hTb s.borelA hEQ s.genA s.finiteA (ENNReal.coe_pos.mpr he)
  have hFfin : FixedPrice.Graphing.cost F ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ ((le_self_add.trans hcost) : _)
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨s.finiteA, kappa_ne_top ν (fun z => T.refl z)⟩, ENNReal.coe_ne_top⟩
  have hEBQB : Generated ν s.EB ≤ s.QB := by
    calc
      Generated ν s.EB ≤ s.S ⊔ Generated ν s.EB := le_sup_right
      _ = s.QB := s.genB.symm
  have hQBnew : s.QB ≤ T ⊔ Generated ν s.EB := by
    calc
      s.QB = s.S ⊔ Generated ν s.EB := s.genB
      _ ≤ T ⊔ Generated ν s.EB := sup_le_sup hST le_rfl
  have hQAR : s.QA ≤ R := s.factorA.trans hRLR
  have hQBR : s.QB ≤ R := by
    calc
      s.QB ≤ s.QA ⊔ s.QB := le_sup_right
      _ = R := s.join
  have hnewjoin : s.QA ⊔ (T ⊔ Generated ν s.EB) = R := by
    apply le_antisymm (sup_le hQAR (sup_le hTR (hEBQB.trans hQBR)))
    calc
      R = s.QA ⊔ s.QB := s.join.symm
      _ ≤ s.QA ⊔ (T ⊔ Generated ν s.EB) := sup_le_sup le_rfl hQBnew
  let t : IterState ν R RL RB RH := {
    S := T
    QA := s.QA
    QB := T ⊔ Generated ν s.EB
    EA := F
    EB := s.EB
    borelS := hTb
    borelA := s.borelA
    borelB := borel_sup_generated ψ hψ hTR hTb s.EB
    supplied := inf_le_right
    suppliedA := hTQ
    suppliedB := le_sup_left
    factorA := s.factorA
    factorB := sup_le (inf_le_right.trans hHRB) (hEBQB.trans s.factorB)
    genA := hgen
    genB := rfl
    join := hnewjoin
    finiteA := hFfin
    finiteB := s.finiteB }
  refine ⟨t, hST, le_rfl, ?_, le_rfl, ?_⟩
  · exact hQBnew
  · simpa only [cost, IntegralSize, kappa, add_assoc, add_comm, add_left_comm] using
      add_le_add hcost (le_refl (FixedPrice.Graphing.cost s.EB))

/-- The analogous operation on the right factor, obtained by interchanging the factors. -/
theorem compress_right [MeasurableEq Z] [IsFiniteMeasure ν]
    (ψ : FixedPrice.Graphing ν) (hψ : Direct ν R ψ) (hcomp : Compressor ν R)
    (hHRL : RH ≤ RL) (hRBR : RB ≤ R) (hRH : Borel RH)
    (s : IterState ν R RL RB RH) (e : ℝ≥0) (he : 0 < e) :
    ∃ t : IterState ν R RL RB RH,
      s.S ≤ t.S ∧ s.QA ≤ t.QA ∧ s.QB ≤ t.QB ∧ s.QB ⊓ RH ≤ t.S ∧
        t.cost + IntegralSize ν s.S ≤ s.cost + IntegralSize ν t.S + e := by
  obtain ⟨t, hS, hA, hB, hcap, hc⟩ :=
    compress_left ψ hψ hcomp hHRL hRBR hRH s.swap e he
  refine ⟨t.swap, hS, hB, hA, hcap, ?_⟩
  change t.swap.cost + IntegralSize ν s.S ≤ s.cost + IntegralSize ν t.S + e
  rw [cost_swap]
  change t.cost + IntegralSize ν s.S ≤ s.swap.cost + IntegralSize ν t.S + e at hc
  rw [cost_swap] at hc
  exact hc

/-- One stage processes the factor selected by the parity of its index. -/
theorem next_exists [MeasurableEq Z] [IsFiniteMeasure ν]
    (ψ : FixedPrice.Graphing ν) (hψ : Direct ν R ψ) (hcomp : Compressor ν R)
    (hHRL : RH ≤ RL) (hHRB : RH ≤ RB) (hRLR : RL ≤ R) (hRBR : RB ≤ R)
    (hRH : Borel RH) (n : ℕ) (s : IterState ν R RL RB RH) (e : ℝ≥0) (he : 0 < e) :
    ∃ t : IterState ν R RL RB RH,
      s.S ≤ t.S ∧ s.QA ≤ t.QA ∧ s.QB ≤ t.QB ∧
        (if n % 2 = 0 then s.QA else s.QB) ⊓ RH ≤ t.S ∧
        t.cost + IntegralSize ν s.S ≤ s.cost + IntegralSize ν t.S + e := by
  by_cases hn : n % 2 = 0
  · obtain ⟨t, hS, hA, hB, hcap, hc⟩ := compress_left ψ hψ hcomp hHRB hRLR hRH s e he
    exact ⟨t, hS, hA, hB, by simpa only [if_pos hn] using hcap, hc⟩
  · obtain ⟨t, hS, hA, hB, hcap, hc⟩ := compress_right ψ hψ hcomp hHRL hRBR hRH s e he
    exact ⟨t, hS, hA, hB, by simpa only [if_neg hn] using hcap, hc⟩

/-- The original subdivided edge families give the first stage, with identity supplied. -/
def initial [MeasurableEq Z]
    (EA0 EB0 : FixedPrice.Graphing ν)
    (hEA : Edges ν EA0 RL) (hEB : Edges ν EB0 RB)
    (hjoin : Generated ν EA0 ⊔ Generated ν EB0 = R)
    (hfinA : FixedPrice.Graphing.cost EA0 ≠ ⊤) (hfinB : FixedPrice.Graphing.cost EB0 ≠ ⊤) :
    IterState ν R RL RB RH where
  S := ⊥
  QA := Generated ν EA0
  QB := Generated ν EB0
  EA := EA0
  EB := EB0
  borelS := measurableSet_eq_fun measurable_fst measurable_snd
  borelA := GraphingOps.measurableSet_rel EA0
  borelB := GraphingOps.measurableSet_rel EB0
  supplied := bot_le
  suppliedA := bot_le
  suppliedB := bot_le
  factorA := Setoid.eqvGen_le (fun x y ⟨i, hi, he⟩ => he ▸ hEA i x hi)
  factorB := Setoid.eqvGen_le (fun x y ⟨i, hi, he⟩ => he ▸ hEB i x hi)
  genA := by simp
  genB := by simp
  join := hjoin
  finiteA := hfinA
  finiteB := hfinB

end IterState

/-- Alternate the two compression operations, with positive summable errors. -/
theorem deployment_iteration [MeasurableEq Z] [IsFiniteMeasure ν]
    (R RL RB RH : Setoid Z) (ψ : FixedPrice.Graphing ν)
    (hψ : Direct ν R ψ) (hcomp : Compressor ν R)
    (hHRL : RH ≤ RL) (hHRB : RH ≤ RB) (hRLR : RL ≤ R) (hRBR : RB ≤ R)
    (hRH : Borel RH) (EA0 EB0 : FixedPrice.Graphing ν)
    (hEA : Edges ν EA0 RL) (hEB : Edges ν EB0 RB)
    (hjoin : Generated ν EA0 ⊔ Generated ν EB0 = R)
    (hfinA : FixedPrice.Graphing.cost EA0 ≠ ⊤) (hfinB : FixedPrice.Graphing.cost EB0 ≠ ⊤)
    (e : ENNReal) (he : 0 < e) :
    ∃ (S QA QB : ℕ → Setoid Z) (EA EB : ℕ → FixedPrice.Graphing ν),
      Stages ν R RL RB RH EA0 EB0 e S QA QB EA EB := by
  classical
  obtain ⟨err, herr, hsum⟩ := ENNReal.exists_pos_sum_of_countable he.ne' ℕ
  let s0 : IterState ν R RL RB RH := IterState.initial EA0 EB0 hEA hEB hjoin hfinA hfinB
  let advance : ℕ → IterState ν R RL RB RH → IterState ν R RL RB RH := fun n s =>
    Classical.choose (IterState.next_exists ψ hψ hcomp hHRL hHRB hRLR hRBR hRH n s (err n) (herr n))
  let run : ℕ → IterState ν R RL RB RH := fun n => Nat.rec s0 (fun n s => advance n s) n
  have hnext (n : ℕ) :
      (run n).S ≤ (run (n+1)).S ∧ (run n).QA ≤ (run (n+1)).QA ∧
      (run n).QB ≤ (run (n+1)).QB ∧
      (if n % 2 = 0 then (run n).QA else (run n).QB) ⊓ RH ≤ (run (n+1)).S ∧
      (run (n+1)).cost + IntegralSize ν (run n).S ≤
        (run n).cost + IntegralSize ν (run (n+1)).S + (err n : ENNReal) :=
    Classical.choose_spec (IterState.next_exists ψ hψ hcomp hHRL hHRB hRLR hRBR hRH
      n (run n) (err n) (herr n))
  refine ⟨(fun n => (run n).S), (fun n => (run n).QA), (fun n => (run n).QB),
    (fun n => (run n).EA), (fun n => (run n).EB), ?_⟩
  refine ⟨rfl, monotone_nat_of_le_succ (fun n => (hnext n).1),
    monotone_nat_of_le_succ (fun n => (hnext n).2.1),
    monotone_nat_of_le_succ (fun n => (hnext n).2.2.1), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(run n).borelS, (run n).borelA, (run n).borelB⟩
  · intro n
    exact ⟨(run n).supplied, (run n).suppliedA, (run n).suppliedB,
      (run n).factorA, (run n).factorB⟩
  · intro n
    exact ⟨(run n).genA, (run n).genB, (run n).join⟩
  · intro k
    constructor
    · simpa using (hnext (2*k)).2.2.2.1
    · simpa [Nat.add_mod] using (hnext (2*k+1)).2.2.2.1
  · intro n
    have hmass (n : ℕ) : IntegralSize ν (run n).S ≠ ⊤ :=
      kappa_ne_top ν (fun z => (run n).S.refl z)
    have ht := compression_telescoping (cost := fun n => (run n).cost)
      (error := fun n => (err n : ENNReal)) hmass (fun n => (hnext n).2.2.2.2) n
    have hmass0 : IntegralSize ν (run 0).S = ν Set.univ := kappa_eq ν
    rw [hmass0] at ht
    have hpartial : (∑ j ∈ Finset.range n, (err j : ENNReal)) ≤ e :=
      (ENNReal.sum_le_tsum (Finset.range n)).trans hsum.le
    exact ht.trans (add_le_add le_rfl hpartial)

end Submission.Obl.DeploymentIteration
