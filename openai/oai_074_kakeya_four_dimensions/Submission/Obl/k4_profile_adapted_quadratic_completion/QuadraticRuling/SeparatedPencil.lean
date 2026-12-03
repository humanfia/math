import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.CriticalLevel
import Submission.Lib.K4PotentialPlaneMenus.SeparatedInterpolation

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Matrix MvPolynomial
open Submission.Lib.K4PotentialPlaneMenus
noncomputable section

/-- Three ACTUAL separated scalar directions suffice. The source need
not contain any prescribed direction or any equally spaced witnesses. -/
theorem grid_fits_of_separated_pencil (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ)
    (s : Fin 3 → ℝ) (c : ℝ) {K E : ℝ} (hK : 1 ≤ K) (hE : 0 ≤ E)
    (hs : ∀ i, |s i| ≤ K) (hsep : ∀ i j, i ≠ j → K⁻¹ ≤ |s i-s j|)
    (hfit : ∀ i j : Fin 3, |eval (rowPoint x v e (s i) (signedGrid j)) P-c| ≤ E) :
    ∀ i j : Fin 3, |eval (rowPoint x v e (signedGrid i) (signedGrid j)) P-c| ≤
      3*E*(K*(1+K))^2 := by
  intro i j
  let t := signedGrid j
  let p := lineRestrR P (rowPoint x v e 0 t) ![0,t*e 0,t*e 1,t*e 2] - Polynomial.C c
  have hp : p.natDegree ≤ 2 := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le ((natDegree_lineRestrR_le _ _ _).trans hP) (by simp)
  have heval (u : ℝ) : p.eval u = eval (rowPoint x v e u t) P-c := by
    rw [Polynomial.eval_sub, Polynomial.eval_C, eval_lineRestrR]
    have hvec : (fun k : Fin 4 => rowPoint x v e 0 t k +
        u * (![0,t*e 0,t*e 1,t*e 2] : Fin 4 → ℝ) k) = rowPoint x v e u t := by
      funext k
      fin_cases k <;> simp [rowPoint] <;> ring
    rw [hvec]
  have hsample (k : Fin 3) : |p.eval (s k)| ≤ E := by
    rw [heval]
    exact hfit k j
  have h := polynomial_bound_of_separated_values 2 p hp s K E hK hE hs hsep hsample (signedGrid i)
  rw [heval] at h
  have hi : |signedGrid i| ≤ 1 := by fin_cases i <;> norm_num [signedGrid]
  apply h.trans
  norm_num only [Nat.cast_ofNat] 
  gcongr

/-- A nearby actual witness grid supplies the separated pencil without
assuming the line parameters are precisely on an algebraic ruling. -/
theorem separated_fits_of_nearby_points (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ)
    (s : Fin 3 → ℝ) (point : Fin 3 → Fin 3 → Fin 4 → ℝ) (c : ℝ)
    {E H K δ : ℝ} (hE : 0 ≤ E) (hH : 0 ≤ H) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |homogeneousMatrix P i j| ≤ H)
    (hp : ∀ i j k, |point i j k| ≤ K)
    (ht : ∀ i j k, |rowPoint x v e (s i) (signedGrid j) k| ≤ K)
    (hclose : ∀ i j k, |rowPoint x v e (s i) (signedGrid j) k-point i j k| ≤ δ)
    (hfit : ∀ i j, |eval (point i j) P-c| ≤ E) :
    ∀ i j : Fin 3, |eval (rowPoint x v e (s i) (signedGrid j)) P-c| ≤ E+50*H*K*δ := by
  intro i j
  let a := affinePoint (rowPoint x v e (s i) (signedGrid j))
  let b := affinePoint (point i j)
  have ha : ∀ k, |a k| ≤ K := by
    intro k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa [a, affinePoint] using hK
    · simpa only [a, affinePoint_castSucc] using ht i j k
  have hb : ∀ k, |b k| ≤ K := by
    intro k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa [b, affinePoint] using hK
    · simpa only [b, affinePoint_castSucc] using hp i j k
  have hab : ∀ k, |a k-b k| ≤ δ := by
    intro k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa [a,b,affinePoint] using hδ
    · simpa only [a,b,affinePoint_castSucc] using hclose i j k
  have h := quadratic_lipschitz (homogeneousMatrix P) a b hH
    (zero_le_one.trans hK) hδ hA ha hb hab
  rw [homogeneousMatrix_eval P hP, homogeneousMatrix_eval P hP] at h
  calc
    _ = |(eval (rowPoint x v e (s i) (signedGrid j)) P-eval (point i j) P)+
        (eval (point i j) P-c)| := by congr 1; ring
    _ ≤ |eval (rowPoint x v e (s i) (signedGrid j)) P-eval (point i j) P|+
        |eval (point i j) P-c| := abs_add_le _ _
    _ ≤ _ := by linarith [hfit i j]

/-- Nondegenerate quadratics concentrate every nearby separated actual
pencil at one original-polynomial intercept. In particular the center
cannot vary with the base cell or the selected velocity witnesses. -/
theorem critical_level_of_nearby_separated_rows (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 4 → ℝ) (v e : Fin 3 → ℝ)
    (s : Fin 3 → ℝ) (point : Fin 3 → Fin 3 → Fin 4 → ℝ) (c : ℝ)
    {E H K δ r minorFloor : ℝ} (hE : 0 ≤ E) (hH : 0 ≤ H) (hK : 1 ≤ K)
    (hδ : 0 ≤ δ) (hr : 0 < r) (hminorFloor : 0 < minorFloor)
    (hsep : r ≤ |e 0|)
    (hminor : minorFloor ≤ |(quadraticBlock (homogeneousMatrix P)).det|)
    (hA : ∀ i j, |homogeneousMatrix P i j| ≤ H) (hc : |c| ≤ H)
    (hx : ∀ i, |x i| ≤ K) (hv : ∀ i, |v i| ≤ K) (he : ∀ i, |e i| ≤ K)
    (hs : ∀ i, |s i| ≤ K)
    (hscalarSep : ∀ i j, i ≠ j → K⁻¹ ≤ |s i-s j|)
    (hp : ∀ i j k, |point i j k| ≤ K)
    (ht : ∀ i j k, |rowPoint x v e (s i) (signedGrid j) k| ≤ K)
    (hclose : ∀ i j k, |rowPoint x v e (s i) (signedGrid j) k-point i j k| ≤ δ)
    (hfit : ∀ i j, |eval (point i j) P-c| ≤ E) :
    |c-criticalLevel P| ≤
      480*(3*(E+50*H*K*δ)*(K*(1+K))^2)*(50*H*K^2)^4/(r^2*minorFloor) := by
  have hrows := separated_fits_of_nearby_points P hP x v e s point c
    hE hH hK hδ hA hp ht hclose hfit
  have hgrid := grid_fits_of_separated_pencil P hP x v e s c hK
    (by positivity : 0 ≤ E+50*H*K*δ) hs hscalarSep hrows
  exact critical_level_window P hP x v e c (by positivity) hH hK hr hminorFloor
    hsep hminor hA hc hx hv he hgrid

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
