import Submission.TerminalCanonicalExterior
import Submission.TerminalMatching

open scoped BigOperators

namespace Submission.TerminalPfaffianExpansion

open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorCenter
open Submission.Helpers
open Submission.TerminalCanonicalExpansion
open Submission.TerminalCanonicalExterior
open Submission.TerminalCentralForm
open Submission.TerminalCentralPfaffian
open Submission.TerminalCoefficientScaling
open Submission.TerminalDividedExpansion
open Submission.TerminalMatching
open Submission.TerminalMatchingExterior
open Submission.TerminalMatrix

variable {L : ℕ} [NeZero L]

theorem prod_smul
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → ℝ)
    (x : ι → CentralExterior (Terminal L)) :
    (∏ a ∈ s, r a • x a) =
      (∏ a ∈ s, r a) • ∏ a ∈ s, x a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simpa [ha, ih, smul_smul, mul_comm]

theorem expansionTerm_evenExpansion
    (A : EvenBondSet L) (i : Fin 4) (t : ℝ) :
    expansionTerm i t (evenExpansionSym A : Multiset (FormIndex L)) =
      (t ^ A.1.card * ∏ e ∈ A.1, terminalBondSign i e) •
        matchingExterior A.1 := by
  rw [expansionTerm, Fintype.prod_sum_type]
  change
    (∏ p : IsingSite L,
        normalizedPower
          (Multiset.count (Sum.inl p) (evenExpansionMultiset A))
          (centralFormTerm i t (Sum.inl p))) *
      (∏ e : IsingBond L,
        normalizedPower
          (Multiset.count (Sum.inr e) (evenExpansionMultiset A))
          (centralFormTerm i t (Sum.inr e))) = _
  simp_rw [count_evenExpansionMultiset_inl,
    count_evenExpansionMultiset_inr]
  change canonicalLocalProduct A *
      (∏ e : IsingBond L,
        normalizedPower (if e ∈ A.1 then 1 else 0)
          ((t * terminalBondSign i e) •
            centralEdgeWedge (terminalBondStart e) (terminalBondEnd e))) = _
  have hnormalized (e : IsingBond L) :
      normalizedPower (if e ∈ A.1 then 1 else 0)
          ((t * terminalBondSign i e) •
            centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)) =
        if e ∈ A.1 then
          (t * terminalBondSign i e) •
            centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)
        else 1 := by
    by_cases he : e ∈ A.1 <;> simp [he]
  simp_rw [hnormalized]
  rw [Finset.prod_ite_mem_eq,
    prod_smul A.1 (fun e => t * terminalBondSign i e)
      (fun e => centralEdgeWedge
        (terminalBondStart e) (terminalBondEnd e))]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const]
  rw [mul_smul_comm]
  apply congrArg (fun z : CentralExterior (Terminal L) =>
    (t ^ A.1.card * ∏ e ∈ A.1, terminalBondSign i e) • z)
  simpa [externalMatchingFactor, matchingExterior] using
    canonicalLocalProduct_mul_external A

theorem coefficient_expansionTerm_evenExpansion
    (A : EvenBondSet L) (i : Fin 4) (t : ℝ) :
    centralTopCoefficient
        (expansionTerm i t
          (evenExpansionSym A : Multiset (FormIndex L))) =
      t ^ A.1.card * (∏ e ∈ A.1, terminalBondSign i e) *
        matchingCoefficient A.1 := by
  rw [expansionTerm_evenExpansion, centralTopCoefficient_smul]
  rfl

theorem centralTerminalCoefficient_eq_sum_evenBondSet
    (i : Fin 4) (t : ℝ) :
    centralTopCoefficient (L := L)
        (normalizedPower (2 * L ^ 2)
          (centralTerminalForm (L := L) i t)) =
      ∑ A : EvenBondSet L,
        t ^ A.1.card * (∏ e ∈ A.1, terminalBondSign i e) *
          matchingCoefficient A.1 := by
  classical
  rw [centralTerminalCoefficient_expansion]
  let S :=
    (Finset.univ : Finset (FormIndex L)).sym (2 * L ^ 2)
  let I : Finset (Sym (FormIndex L) (2 * L ^ 2)) :=
    (Finset.univ : Finset (EvenBondSet L)).image evenExpansionSym
  have hIS : I ⊆ S := by
    intro k hk
    change k ∈ (Finset.univ : Finset (EvenBondSet L)).image
      evenExpansionSym at hk
    rw [Finset.mem_image] at hk
    obtain ⟨A, _, rfl⟩ := hk
    exact evenExpansionSym_mem A
  have hzero :
      ∀ k ∈ S, k ∉ I →
        centralTopCoefficient
          (expansionTerm i t (k : Multiset (FormIndex L))) = 0 := by
    intro k _ hk
    by_contra hcoeff
    apply hk
    change k ∈ (Finset.univ : Finset (EvenBondSet L)).image
      evenExpansionSym
    rw [Finset.mem_image]
    let A : EvenBondSet L :=
      ⟨edgeSupport (k : Multiset (FormIndex L)),
        edgeSupport_isEvenSubgraph_of_coefficient_ne hcoeff⟩
    exact ⟨A, Finset.mem_univ A,
      (eq_evenExpansionSym_of_coefficient_ne hcoeff).symm⟩
  change S.sum (fun k =>
      centralTopCoefficient
        (expansionTerm i t (k : Multiset (FormIndex L)))) = _
  rw [← Finset.sum_subset hIS hzero]
  change I.sum (fun k =>
      centralTopCoefficient
        (expansionTerm i t (k : Multiset (FormIndex L)))) = _
  change ((Finset.univ : Finset (EvenBondSet L)).image
      evenExpansionSym).sum (fun k =>
        centralTopCoefficient
          (expansionTerm i t (k : Multiset (FormIndex L)))) = _
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro A _
    exact coefficient_expansionTerm_evenExpansion A i t
  · exact evenExpansionSym_injective.injOn

end Submission.TerminalPfaffianExpansion
