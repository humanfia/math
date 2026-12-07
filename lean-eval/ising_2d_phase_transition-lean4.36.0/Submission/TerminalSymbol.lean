import Mathlib

open scoped Matrix

namespace Submission.TerminalSymbol

/-- Fourier block of the terminal-graph skew matrix. Opposite Fourier
modes are transposes of one another, although an individual block need not
be skew-symmetric. -/
def terminalSymbolMatrix {R : Type*} [CommRing R]
    (t z zi w wi : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 1 + t * z, 1;
     -1, 0, 1, 1 + t * w;
     -(1 + t * zi), -1, 0, 1;
     -1, -(1 + t * wi), -1, 0]

/-- The terminal-graph block has the same determinant as the Kac--Ward
transition block. -/
theorem det_terminalSymbolMatrix {R : Type*} [CommRing R]
    (t z zi w wi : R) (hz : z * zi = 1) (hw : w * wi = 1) :
    (terminalSymbolMatrix t z zi w wi).det =
      (1 + t ^ 2) ^ 2 - t * (1 - t ^ 2) * (z + zi + w + wi) := by
  have h12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  have hzFactor : (1 + t * z) * (1 + t * zi) =
      1 + t * (z + zi) + t ^ 2 := by
    calc
      (1 + t * z) * (1 + t * zi) =
          1 + t * (z + zi) + t ^ 2 * (z * zi) := by ring
      _ = 1 + t * (z + zi) + t ^ 2 := by rw [hz]; ring
  have hwFactor : (1 + t * w) * (1 + t * wi) =
      1 + t * (w + wi) + t ^ 2 := by
    calc
      (1 + t * w) * (1 + t * wi) =
          1 + t * (w + wi) + t ^ 2 * (w * wi) := by ring
      _ = 1 + t * (w + wi) + t ^ 2 := by rw [hw]; ring
  calc
    (terminalSymbolMatrix t z zi w wi).det =
        4 + ((1 + t * z) * (1 + t * zi)) *
            ((1 + t * w) * (1 + t * wi)) -
          (2 + t * (z + zi)) * (2 + t * (w + wi)) := by
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, terminalSymbolMatrix,
        h12, h22, h32]
      ring
    _ = (1 + t ^ 2) ^ 2 - t * (1 - t ^ 2) *
          (z + zi + w + wi) := by
      rw [hzFactor, hwFactor]
      ring

end Submission.TerminalSymbol
