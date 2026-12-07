import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Bounds
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Representation

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Matrix MvPolynomial
noncomputable section

/-- Actual points of an affine velocity pencil in native coordinates. -/
def rowPoint (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ) (s t : ℝ) : Fin 4 → ℝ :=
  ![x 0+t, x 1+t*(v 0+s*e 0), x 2+t*(v 1+s*e 1), x 3+t*(v 2+s*e 2)]

theorem affinePoint_rowPoint (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ) (s t : ℝ) :
    affinePoint (rowPoint x v e s t) =
      affinePoint x + t • (affineDirection v + s • pencilDirection e) := by
  funext i
  fin_cases i <;> simp [rowPoint, affinePoint, affineDirection, pencilDirection] <;> ring

/-- The center is fixed by the ORIGINAL quadratic, before any event,
intercept group, direction, pencil, or base point is selected. -/
def criticalLevel (P : MvPolynomial (Fin 4) ℝ) : ℝ :=
  (homogeneousMatrix P).det / (quadraticBlock (homogeneousMatrix P)).det

/-- Actual constant fits on a three-direction, three-time pencil force
concentration about the single critical level of a nonsingular quadratic.
Every coefficient, point and velocity cost is displayed quantitatively. -/
theorem critical_level_of_pencil (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ) (c : ℝ)
    {E H K : ℝ} (hE : 0 ≤ E) (hH : 0 ≤ H) (hK : 1 ≤ K)
    (hentries : ∀ i j, |homogeneousMatrix P i j| ≤ H) (hc : |c| ≤ H)
    (hx : ∀ i, |x i| ≤ K) (hv : ∀ i, |v i| ≤ K) (he : ∀ i, |e i| ≤ K)
    (hdet : (quadraticBlock (homogeneousMatrix P)).det ≠ 0)
    (hfit : ∀ i j : Fin 3, |eval (rowPoint x v e (signedGrid i) (signedGrid j)) P - c| ≤ E) :
    |e 0|^2 * |(quadraticBlock (homogeneousMatrix P)).det| * |c-criticalLevel P| ≤
      480*E*(50*H*K^2)^4 := by
  let A := homogeneousMatrix P
  have hlevel := levelMatrix_symm A (homogeneousMatrix_symm P) c
  have hfit' : ∀ i j : Fin 3,
      |(levelMatrix A c).toBilin' (affinePoint x + signedGrid j •
          (affineDirection v + signedGrid i • pencilDirection e))
        (affinePoint x + signedGrid j •
          (affineDirection v + signedGrid i • pencilDirection e))| ≤ E := by
    intro i j
    rw [← affinePoint_rowPoint,
      homogeneousMatrix_level_eval P hP c (rowPoint x v e (signedGrid i) (signedGrid j))]
    exact hfit i j
  have h := determinant_of_bounded_pencil_fits (levelMatrix A c) hlevel x v e hE
    (by positivity : 0 ≤ 2*H) hK (levelMatrix_bound A c hH hentries hc) hx hv he hfit'
  have hidentity : |(levelMatrix A c).det| =
      |(quadraticBlock A).det| * |c-criticalLevel P| := by
    rw [det_levelMatrix, ← abs_mul]
    have heq : A.det - c*(quadraticBlock A).det =
        -((quadraticBlock A).det*(c-criticalLevel P)) := by
      dsimp [criticalLevel]
      change A.det - c*(quadraticBlock A).det =
        -((quadraticBlock A).det*(c-A.det/(quadraticBlock A).det))
      have hdetA : (quadraticBlock A).det ≠ 0 := hdet
      field_simp [hdetA]
      <;> ring
    rw [heq, abs_neg]
  rw [hidentity] at h
  convert h using 1 <;> ring

/-- A well-conditioned pencil and Hessian give an ordinary intercept
window, with the exact quantitative loss and no selected-source prior. -/
theorem critical_level_window (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ) (c : ℝ)
    {E H K r minorFloor : ℝ} (hE : 0 ≤ E) (hH : 0 ≤ H) (hK : 1 ≤ K)
    (hr : 0 < r) (hminorFloor : 0 < minorFloor) (hsep : r ≤ |e 0|)
    (hminor : minorFloor ≤ |(quadraticBlock (homogeneousMatrix P)).det|)
    (hentries : ∀ i j, |homogeneousMatrix P i j| ≤ H) (hc : |c| ≤ H)
    (hx : ∀ i, |x i| ≤ K) (hv : ∀ i, |v i| ≤ K) (he : ∀ i, |e i| ≤ K)
    (hfit : ∀ i j : Fin 3, |eval (rowPoint x v e (signedGrid i) (signedGrid j)) P - c| ≤ E) :
    |c-criticalLevel P| ≤ 480*E*(50*H*K^2)^4/(r^2*minorFloor) := by
  have hdet : (quadraticBlock (homogeneousMatrix P)).det ≠ 0 := by
    exact abs_pos.mp (hminorFloor.trans_le hminor)
  have h := critical_level_of_pencil P hP x v e c hE hH hK hentries hc hx hv he hdet hfit
  apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hr) hminorFloor)).mpr
  calc
    |c-criticalLevel P| * (r^2*minorFloor) ≤
        |c-criticalLevel P| * (|e 0|^2*|(quadraticBlock (homogeneousMatrix P)).det|) := by
      gcongr
    _ ≤ _ := by simpa only [mul_assoc, mul_comm, mul_left_comm] using h

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
