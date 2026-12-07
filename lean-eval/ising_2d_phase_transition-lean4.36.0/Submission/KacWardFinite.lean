import Submission.KacWardLimit
import Submission.SectorLimit
import Submission.TerminalFourier

open scoped BigOperators Pointwise

namespace Submission.KacWardFinite

open Submission.KacWardLimit Submission.SectorLimit
open Submission.SymbolLimit Submission.ShiftedSymbolLimit
open Submission.TerminalFourier Submission.TerminalMatrix

theorem frequencyProduct_eq_modeProduct
    (L : ℕ) [NeZero L] (a b t : ℝ) :
    frequencyProduct L a b t =
      ∏ q : ModeIndex L,
        squareSymbol t (((q 0 : ℝ) + a) / L)
          (((q 1 : ℝ) + b) / L) := by
  classical
  letI : Fintype (LatticePoint L) :=
    (latticePoints_finite L).fintype
  rw [frequencyProduct]
  calc
    (∏ p : LatticePoint L,
        squareSymbol t (p.1 0 + a / L) (p.1 1 + b / L)) =
      ∏ q : ModeIndex L,
        squareSymbol t ((modeLatticeEquiv L q).1 0 + a / L)
          ((modeLatticeEquiv L q).1 1 + b / L) :=
      ((modeLatticeEquiv L).prod_comp fun p : LatticePoint L =>
        squareSymbol t (p.1 0 + a / L) (p.1 1 + b / L)).symm
    _ = ∏ q : ModeIndex L,
        squareSymbol t (((q 0 : ℝ) + a) / L)
          (((q 1 : ℝ) + b) / L) := by
      apply Finset.prod_congr rfl
      intro q _
      change squareSymbol t ((q 0 : ℝ) / L + a / L)
          ((q 1 : ℝ) / L + b / L) = _
      congr 1 <;> ring

theorem frequencyProduct_eq_finSiteProduct
    (L : ℕ) [NeZero L] (a b t : ℝ) :
    frequencyProduct L a b t =
      ∏ q : FinSite L,
        squareSymbol t (((q.1 : ℝ) + a) / L)
          (((q.2 : ℝ) + b) / L) := by
  rw [frequencyProduct_eq_modeProduct]
  simpa using
    (finTwoArrowEquiv (Fin L)).prod_comp
      (fun q : FinSite L =>
        squareSymbol t (((q.1 : ℝ) + a) / L)
          (((q.2 : ℝ) + b) / L))

theorem sectorShiftX_eq (i : Fin 4) :
    TerminalFourier.sectorShiftX i = KacWardLimit.sectorShiftX i := by
  fin_cases i <;> rfl

theorem sectorShiftY_eq (i : Fin 4) :
    TerminalFourier.sectorShiftY i = KacWardLimit.sectorShiftY i := by
  fin_cases i <;> rfl

theorem det_terminalMatrix_eq_frequencyProduct
    (L : ℕ) [NeZero L] (i : Fin 4) (t : ℝ) :
    (terminalMatrix L i t).det =
      frequencyProduct L (KacWardLimit.sectorShiftX i)
        (KacWardLimit.sectorShiftY i) t := by
  rw [TerminalFourier.det_terminalMatrix_eq_modeProduct,
    frequencyProduct_eq_finSiteProduct, ← sectorShiftX_eq,
    ← sectorShiftY_eq]

def TerminalSquareIdentity (t : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ i : Fin 4,
      TorusSectors.torusSignedPolynomial L t i ^ 2 =
        (terminalMatrix L i t).det

theorem kacWardSquareIdentity_of_terminal
    {t : ℝ} (hterminal : TerminalSquareIdentity t) :
    KacWardLimit.KacWardSquareIdentity t := by
  intro L _ hL i
  calc
    TorusSectors.torusSignedPolynomial L t i ^ 2 =
        (terminalMatrix L i t).det := hterminal L hL i
    _ = KacWardLimit.frequencyProduct L
        (KacWardLimit.sectorShiftX i)
        (KacWardLimit.sectorShiftY i) t :=
      det_terminalMatrix_eq_frequencyProduct L i t

end Submission.KacWardFinite
