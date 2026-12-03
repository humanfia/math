/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/NativeCoordinates.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/NativeCoordinates.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/NativeCoordinates.lean. Existing attributions are retained below.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Interface
import Submission.Obl.k4_stable_native_signal_oscillation.BasePolynomials
import Submission.Obl.k4_quadratic_atlas_normalization.Curvature

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Analytic

noncomputable section

open MvPolynomial
open Submission.Obl.k4_quadratic_atlas_normalization Submission.Obl.k4_stable_native_signal_oscillation

lemma vec_eq_snoc (z : Base) (w : ℝ) :
    (![z 0, z 1, z 2, w] : Fin 4 → ℝ) = Fin.snoc (fun i : Fin 3 => z i) w := by
  funext i
  fin_cases i <;> rfl

/-- The hidden-quadratic coefficient of the native equation. -/
def nativeA (S : Poly) : ℝ := curvature S (3 : Fin 4) / 2

/-- The hidden-linear coefficient of the native equation. -/
def nativeB (S : Poly) : MvPolynomial (Fin 3) ℝ := restrictBase (pderiv (3 : Fin 4) S)

/-- The constant coefficient of the native equation of the group test `S - P`. -/
def nativeC (S : Poly) (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  restrictBase S - P

lemma totalDegree_nativeB (S : Poly) (hS : S.totalDegree ≤ 2) : (nativeB S).totalDegree ≤ 1 :=
  (totalDegree_restrictBase _).trans (by
    have := Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le S (3 : Fin 4)
    omega)

lemma totalDegree_nativeC (S : Poly) (P : MvPolynomial (Fin 3) ℝ) {d : ℕ}
    (hS : S.totalDegree ≤ 2) (h2 : 2 ≤ d) (hP : P.totalDegree ≤ d) :
    (nativeC S P).totalDegree ≤ d :=
  (totalDegree_sub _ _).trans (max_le ((totalDegree_restrictBase S).trans (hS.trans h2)) hP)

lemma fin_three_eq_last : (3 : Fin 4) = Fin.last 3 := rfl

/-- The group equation in normalized coordinates is the native quadratic equation. -/
theorem native_equation (S : Poly) (hS : S.totalDegree ≤ 2) (P : MvPolynomial (Fin 3) ℝ)
    (z : Base) (w : ℝ) :
    eval ![z 0, z 1, z 2, w] S - eval (fun i => z i) P =
      nativeA S * w ^ 2 + eval (fun i => z i) (nativeB S) * w +
        eval (fun i => z i) (nativeC S P) := by
  rw [vec_eq_snoc]
  have h := eval_snoc_quadratic S hS (fun i : Fin 3 => z i) w
  rw [h]
  simp only [nativeA, nativeB, nativeC, eval_sub, fin_three_eq_last]
  ring

/-- Its hidden derivative. -/
theorem native_derivative (S : Poly) (hS : S.totalDegree ≤ 2) (z : Base) (w : ℝ) :
    eval ![z 0, z 1, z 2, w] (pderiv (3 : Fin 4) S) =
      2 * nativeA S * w + eval (fun i => z i) (nativeB S) := by
  simp only [nativeA, nativeB, fin_three_eq_last]
  have hdeg : (pderiv (Fin.last 3) S).totalDegree ≤ 2 :=
    (Submission.Obl.k4_quadratic_slope_volume.totalDegree_pderiv_le S (Fin.last 3)).trans
      (by omega)
  rw [vec_eq_snoc]
  have h := eval_snoc_quadratic (pderiv (Fin.last 3) S) hdeg (fun i : Fin 3 => z i) w
  have hsecond : pderiv (Fin.last 3) (pderiv (Fin.last 3) S) = C (curvature S (Fin.last 3)) :=
    second_pderiv_eq_curvature S hS (Fin.last 3)
  have hthird : curvature (pderiv (Fin.last 3) S) (Fin.last 3) = 0 := by
    rw [curvature, hsecond]
    simp
  rw [h, hsecond, hthird]
  simp only [eval_restrictBase, eval_C, zero_mul, zero_div, add_zero]
  ring


end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Analytic
