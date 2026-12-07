import Submission.KacWardFinite

open scoped BigOperators

namespace Submission.TerminalSquare

open Submission.Helpers Submission.TorusSectors

def negativeSector : Fin 4 → Fin 2 × Fin 2
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (1, 0)
  | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (1, 1)

def torusSectorSign (i : Fin 4) (a b : Fin 2) : ℝ :=
  if (a, b) = negativeSector i then -1 else 1

theorem torusSectorSign_sq (i : Fin 4) (a b : Fin 2) :
    torusSectorSign i a b ^ 2 = 1 := by
  simp only [torusSectorSign]
  split_ifs <;> norm_num

theorem torusSignedPolynomial_eq_weightedEvenSubgraphs
    (L : ℕ) [NeZero L] (t : ℝ) (i : Fin 4) :
    torusSignedPolynomial L t i =
      ∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset,
        if IsEvenSubgraph A then
          torusSectorSign i (horizontalParity A) (verticalParity A) *
            t ^ A.card
        else 0 := by
  classical
  rw [torusSignedPolynomial]
  fin_cases i <;>
    simp only [signedSector, sectorPolynomial, sub_eq_add_neg]
  all_goals
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A _
    by_cases heven : IsEvenSubgraph A
    · generalize horizontalParity A = a
      generalize verticalParity A = b
      fin_cases a <;> fin_cases b <;>
        simp [heven, torusSectorSign, negativeSector]
    · simp [heven]

theorem sectorPolynomial_zero (L : ℕ) [NeZero L] (a b : Fin 2) :
    sectorPolynomial L a b 0 = if a = 0 ∧ b = 0 then 1 else 0 := by
  classical
  rw [sectorPolynomial]
  let f : Finset (IsingBond L) → ℝ := fun A =>
    if IsEvenSubgraph A ∧ horizontalParity A = a ∧ verticalParity A = b then
      0 ^ A.card else 0
  change (∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset, f A) = _
  calc
    (∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset, f A) = f ∅ := by
      apply Finset.sum_eq_single ∅
      · intro A _ hA
        have hcard : A.card ≠ 0 :=
          Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
        simp [f, hcard]
      · simp
    _ = if a = 0 ∧ b = 0 then 1 else 0 := by
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
        simp [f, horizontalParity, verticalParity, parityFin, ha, hb,
          eq_comm]

theorem torusSignedPolynomial_zero (L : ℕ) [NeZero L] (i : Fin 4) :
    torusSignedPolynomial L 0 i = if i = 0 then -1 else 1 := by
  fin_cases i <;>
    simp [torusSignedPolynomial, signedSector, sectorPolynomial_zero]

theorem det_terminalMatrix_zero (L : ℕ) [NeZero L] (i : Fin 4) :
    (TerminalMatrix.terminalMatrix L i 0).det = 1 := by
  rw [TerminalFourier.det_terminalMatrix_eq_modeProduct]
  simp [SymbolLimit.squareSymbol]

theorem terminalSquareIdentity_zero :
    KacWardFinite.TerminalSquareIdentity 0 := by
  intro L _ _ i
  rw [torusSignedPolynomial_zero, det_terminalMatrix_zero]
  split_ifs <;> norm_num

end Submission.TerminalSquare
