import Submission.TorusSectors

open scoped Matrix

namespace Submission.KacWardSymbol

/-- The four-direction Fourier block of the square-lattice Kac--Ward
transition operator.  `zⁱ` and `wⁱ` stand for the inverse Fourier modes,
while `r` and `q` are the left- and right-quarter-turn phases. -/
def symbolMatrix {R : Type*} [CommRing R]
    (t z zi w wi r q : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1 - t * z, -t * z * r, 0, -t * z * q;
     -t * w * q, 1 - t * w, -t * w * r, 0;
     0, -t * zi * q, 1 - t * zi, -t * zi * r;
     -t * wi * r, 0, -t * wi * q, 1 - t * wi]

/-- The determinant of a Fourier block is Onsager's square-lattice symbol. -/
theorem det_symbolMatrix {R : Type*} [CommRing R]
    (t z zi w wi r q : R)
    (hz : z * zi = 1) (hw : w * wi = 1)
    (hrq : r * q = 1) (hturn : r ^ 2 + q ^ 2 = 0) :
    (symbolMatrix t z zi w wi r q).det =
      (1 + t ^ 2) ^ 2 - t * (1 - t ^ 2) * (z + zi + w + wi) := by
  have h12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, symbolMatrix, h12, h32]
  have hfour : r ^ 4 + q ^ 4 = -2 := by
    linear_combination (r ^ 2 + q ^ 2) * hturn - 2 * (r * q + 1) * hrq
  have htwo :
      z * zi + w * wi + (1 - r * q) * (z + zi) * (w + wi) = 2 := by
    rw [hz, hw, hrq]
    ring
  have hthree :
      (2 * (r * q) - 1) *
          (z * zi * (w + wi) + w * wi * (z + zi)) =
        z + zi + w + wi := by
    rw [hz, hw, hrq]
    ring
  have hfour' :
      z * zi * w * wi *
          (-4 * (r * q) + 2 * (r * q) ^ 2 - (r ^ 4 + q ^ 4) + 1) = 1 := by
    rw [hz]
    simp only [one_mul]
    rw [hw, hrq, hfour]
    norm_num
  linear_combination t ^ 2 * htwo + t ^ 3 * hthree + t ^ 4 * hfour'

end Submission.KacWardSymbol
