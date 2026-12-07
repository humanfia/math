import Submission.PfaffianSquare
import Submission.TerminalFourier

namespace Submission.TerminalPfaffian

open Submission.PfaffianSquare Submission.SymbolLimit
open Submission.TerminalFourier Submission.TerminalMatrix

@[simp]
theorem card_terminal (L : ℕ) [NeZero L] :
    Fintype.card (Terminal L) = 2 * (2 * L ^ 2) := by
  simp [Terminal]
  ring

def finTerminalIndexEquiv (L : ℕ) :
    FinTerminal L ≃ Fin (2 * (2 * L ^ 2)) :=
  (((Equiv.prodComm (Fin L) (Fin L)).trans finProdFinEquiv).prodCongr
    (Equiv.refl (Fin 4))) |>.trans <|
      finProdFinEquiv |>.trans <| finCongr (by ring)

noncomputable def terminalFinEquiv (L : ℕ) [NeZero L] :
    Terminal L ≃ Fin (2 * (2 * L ^ 2)) :=
  (finTerminalEquiv L).symm |>.trans <| finTerminalIndexEquiv L

@[simp]
theorem finTerminalIndexEquiv_val (L : ℕ) (x : FinTerminal L) :
    (finTerminalIndexEquiv L x).val =
      x.2.val + 4 * (x.1.1.val + L * x.1.2.val) := by
  rfl

theorem finTerminalIndexEquiv_lt_iff (L : ℕ) (x y : FinTerminal L) :
    finTerminalIndexEquiv L x < finTerminalIndexEquiv L y ↔
      x.1.1.val + L * x.1.2.val < y.1.1.val + L * y.1.2.val ∨
        (x.1.1.val + L * x.1.2.val =
          y.1.1.val + L * y.1.2.val ∧ x.2 < y.2) := by
  rw [Fin.lt_def, finTerminalIndexEquiv_val,
    finTerminalIndexEquiv_val]
  omega

@[simp]
theorem terminalFinEquiv_finTerminalEquiv_val (L : ℕ) [NeZero L]
    (x : FinTerminal L) :
    (terminalFinEquiv L (finTerminalEquiv L x)).val =
      x.2.val + 4 * (x.1.1.val + L * x.1.2.val) := by
  change
    (finTerminalIndexEquiv L
      ((finTerminalEquiv L).symm (finTerminalEquiv L x))).val =
        x.2.val + 4 * (x.1.1.val + L * x.1.2.val)
  rw [Equiv.symm_apply_apply]
  exact finTerminalIndexEquiv_val L x

noncomputable def terminalFinMatrix (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) :
    Matrix (Fin (2 * (2 * L ^ 2))) (Fin (2 * (2 * L ^ 2))) ℝ :=
  Matrix.reindex (terminalFinEquiv L) (terminalFinEquiv L)
    (terminalMatrix L i t)

@[simp]
theorem terminalFinMatrix_finTerminalEquiv (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) (x y : FinTerminal L) :
    terminalFinMatrix L i t
        (terminalFinEquiv L (finTerminalEquiv L x))
        (terminalFinEquiv L (finTerminalEquiv L y)) =
      terminalMatrix L i t (finTerminalEquiv L x) (finTerminalEquiv L y) := by
  simp [terminalFinMatrix]

theorem terminalFinMatrix_swap (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) (x y : Fin (2 * (2 * L ^ 2))) :
    terminalFinMatrix L i t y x = -terminalFinMatrix L i t x y := by
  change terminalMatrix L i t ((terminalFinEquiv L).symm y)
      ((terminalFinEquiv L).symm x) =
    -terminalMatrix L i t ((terminalFinEquiv L).symm x)
      ((terminalFinEquiv L).symm y)
  exact terminalMatrix_swap L i t _ _

noncomputable def terminalPfaffian (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) : ℝ :=
  PfaffianGaussian.finSkewPfaffian (2 * L ^ 2) (terminalFinMatrix L i t)

theorem terminalPfaffian_sq_eq_det (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) :
    terminalPfaffian L i t ^ 2 = (terminalMatrix L i t).det := by
  calc
    terminalPfaffian L i t ^ 2 = (terminalFinMatrix L i t).det := by
      exact finSkewPfaffian_sq_eq_det (2 * L ^ 2)
        (terminalFinMatrix L i t) (terminalFinMatrix_swap L i t)
    _ = (terminalMatrix L i t).det :=
      Matrix.det_reindex_self (terminalFinEquiv L) (terminalMatrix L i t)

theorem terminalPfaffian_sq_eq_modeProduct (L : ℕ) [NeZero L]
    (i : Fin 4) (t : ℝ) :
    terminalPfaffian L i t ^ 2 =
      ∏ q : FinSite L,
        squareSymbol t (((q.1 : ℝ) + sectorShiftX i) / L)
          (((q.2 : ℝ) + sectorShiftY i) / L) := by
  rw [terminalPfaffian_sq_eq_det, det_terminalMatrix_eq_modeProduct]

end Submission.TerminalPfaffian
