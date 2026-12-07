import Submission.ExteriorRelabel
import Submission.KacWardFinite
import Submission.TerminalCentralPfaffian
import Submission.TerminalPfaffian

namespace Submission.TerminalCoefficientSquare

open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorPfaffian Submission.ExteriorRelabel
open Submission.KacWardFinite Submission.PfaffianGaussian
open Submission.TerminalCentralForm Submission.TerminalCentralPfaffian
open Submission.TerminalDividedExpansion
open Submission.TerminalMatrix Submission.TerminalPfaffian

theorem centralTerminalCoefficient_sq_eq_det
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    centralTopCoefficient (L := L)
        (normalizedPower (2 * L ^ 2)
          (centralTerminalForm (L := L) i t)) ^ 2 =
      (terminalMatrix L i t).det := by
  let hcard : Fintype.card (Terminal L) = 2 * (2 * L ^ 2) :=
    card_terminal L
  have hskew :
      ∀ x y, terminalMatrix L i t y x =
        -terminalMatrix L i t x y :=
    terminalMatrix_swap L i t
  have hrelabel :
      skewPfaffian (2 * L ^ 2) (by simp)
          (terminalFinMatrix L i t) ^ 2 =
        skewPfaffian (2 * L ^ 2) hcard
          (terminalMatrix L i t) ^ 2 := by
    simpa only [terminalFinMatrix] using
      skewPfaffian_reindex_equiv_sq
        (2 * L ^ 2) hcard (by simp)
        (terminalFinEquiv L) (terminalMatrix L i t)
  calc
    centralTopCoefficient (L := L)
          (normalizedPower (2 * L ^ 2)
            (centralTerminalForm (L := L) i t)) ^ 2 =
        exteriorPfaffian (2 * L ^ 2) (terminalMatrix L i t) ^ 2 := by
      rw [centralTerminalCoefficient_eq_exteriorPfaffian]
    _ = skewPfaffian (2 * L ^ 2) hcard
          (terminalMatrix L i t) ^ 2 := by
      rw [skewPfaffian_eq_exteriorPfaffian_of_skew
        (2 * L ^ 2) hcard (terminalMatrix L i t) hskew]
    _ = skewPfaffian (2 * L ^ 2) (by simp)
          (terminalFinMatrix L i t) ^ 2 := hrelabel.symm
    _ = terminalPfaffian L i t ^ 2 := rfl
    _ = (terminalMatrix L i t).det :=
      terminalPfaffian_sq_eq_det L i t

theorem centralTerminalCoefficient_sq_eq_frequencyProduct
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    centralTopCoefficient (L := L)
        (normalizedPower (2 * L ^ 2)
          (centralTerminalForm (L := L) i t)) ^ 2 =
      KacWardLimit.frequencyProduct L
        (KacWardLimit.sectorShiftX i)
        (KacWardLimit.sectorShiftY i) t := by
  rw [centralTerminalCoefficient_sq_eq_det,
    det_terminalMatrix_eq_frequencyProduct]

end Submission.TerminalCoefficientSquare
