import Submission.PfaffianEdges
import Submission.TerminalMatrix
import Submission.TerminalPfaffian

open scoped BigOperators

namespace Submission.TerminalExpansion

open Submission.ExteriorPfaffian Submission.PfaffianEdges
open Submission.TerminalMatrix Submission.TerminalPfaffian

noncomputable instance terminalLinearOrder (L : ℕ) [NeZero L] :
    LinearOrder (Terminal L) :=
  LinearOrder.lift' (terminalFinEquiv L) (terminalFinEquiv L).injective

noncomputable def terminalLocalMatrix (L : ℕ) [NeZero L] :
    Matrix (Terminal L) (Terminal L) ℝ :=
  fun x y => terminalLocalEntry x y

noncomputable def terminalExternalMatrix (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) : Matrix (Terminal L) (Terminal L) ℝ :=
  fun x y => terminalExternalEntry i t x y

def localPair : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

theorem terminalMatrix_eq_local_add_external (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) :
    terminalMatrix L i t = terminalLocalMatrix L + terminalExternalMatrix L i t := by
  rfl

theorem terminalLocalMatrix_eq_sum_edges (L : ℕ) [NeZero L] :
    terminalLocalMatrix L =
      ∑ p : LeanEval.Analysis.IsingPhaseTransition.IsingSite L,
        ∑ k : Fin 6,
          orientedEdgeMatrix (p, (localPair k).1) (p, (localPair k).2) 1 := by
  classical
  ext x y
  rcases x with ⟨p, d⟩
  rcases y with ⟨q, e⟩
  simp_rw [Matrix.sum_apply]
  by_cases hpq : p = q
  · subst q
    rw [Finset.sum_eq_single p]
    · fin_cases d <;> fin_cases e <;>
        norm_num [terminalLocalMatrix, terminalLocalEntry, localEntry,
          orientedEdgeMatrix, localPair, Fin.sum_univ_six, Fin.isValue,
          Fin.ext_iff] <;> decide
    · intro r _ hr
      simp [orientedEdgeMatrix, Ne.symm hr]
    · simp
  · simp only [terminalLocalMatrix, terminalLocalEntry, hpq, if_false]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro r _
    by_cases hpr : p = r
    · have hqr : q ≠ r := by
        intro h
        exact hpq (hpr.trans h.symm)
      simp [orientedEdgeMatrix, hpr, hqr]
    · simp [orientedEdgeMatrix, hpr]

theorem terminalExternalMatrix_eq_sum_edges (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) :
    terminalExternalMatrix L i t =
      ∑ e : Submission.Helpers.IsingBond L,
        orientedEdgeMatrix (terminalBondStart e) (terminalBondEnd e)
          (t * terminalBondSign i e) := by
  classical
  ext x y
  simp_rw [Matrix.sum_apply]
  simp only [terminalExternalMatrix, terminalExternalEntry]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hstart :
      x = terminalBondStart e ∧ y = terminalBondEnd e
  · simp [orientedEdgeMatrix, hstart]
  · by_cases hend :
        x = terminalBondEnd e ∧ y = terminalBondStart e
    · simp [orientedEdgeMatrix, hend]
    · simp [orientedEdgeMatrix, hend]

theorem skewTwoForm_terminalExternalMatrix (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) :
    skewTwoForm (terminalExternalMatrix L i t) =
      ∑ e : Submission.Helpers.IsingBond L,
        (t * terminalBondSign i e) •
          edgeWedge (terminalBondStart e) (terminalBondEnd e) := by
  rw [terminalExternalMatrix_eq_sum_edges, skewTwoForm_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact skewTwoForm_orientedEdgeMatrix (terminalBondStart_ne_end e) _

theorem skewTwoForm_terminalMatrix (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) :
    skewTwoForm (terminalMatrix L i t) =
      skewTwoForm (terminalLocalMatrix L) +
        ∑ e : Submission.Helpers.IsingBond L,
          (t * terminalBondSign i e) •
            edgeWedge (terminalBondStart e) (terminalBondEnd e) := by
  rw [terminalMatrix_eq_local_add_external, skewTwoForm_add,
    skewTwoForm_terminalExternalMatrix]

end Submission.TerminalExpansion
