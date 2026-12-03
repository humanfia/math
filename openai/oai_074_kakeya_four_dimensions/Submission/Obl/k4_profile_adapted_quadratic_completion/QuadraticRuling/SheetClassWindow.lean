import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.RootClamped
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Whole reference windows from one native sheet signal

On a fixed original-packet sheet, the signal `P(base, sheet(base))` is common to EVERY
intercept class. Its actual first-derivative bound controls the full-core oscillation.
A same-sign hidden derivative floor on that sheet then places every nearby original
reference point in the globally fixed class graph window. No real-root-domain or
curvature restriction on the CLASS polynomial is needed.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open MeasureTheory Set MvPolynomial

noncomputable section

abbrev SheetBase := EuclideanSpace ℝ (Fin 3)

def sheetSignal (P : MvPolynomial (Fin 4) ℝ) (ψ : SheetBase → ℝ) (x : SheetBase) : ℝ :=
  eval (Fin.snoc (fun i => x i) (ψ x)) P

/-- A genuine derivative bound of one fixed native-sheet signal bounds its oscillation
between any two points in the same core. -/
theorem sheetSignal_oscillation (P : MvPolynomial (Fin 4) ℝ) (ψ : SheetBase → ℝ)
    {G : ℝ} (hG : 0 ≤ G)
    (hf : ∀ x ∈ Metric.closedBall (0 : SheetBase) 1, DifferentiableAt ℝ (sheetSignal P ψ) x)
    (hder : ∀ x ∈ Metric.closedBall (0 : SheetBase) 1, ‖fderiv ℝ (sheetSignal P ψ) x‖ ≤ G)
    {x y : SheetBase} (hx : x ∈ Metric.closedBall (0 : SheetBase) 1)
    (hy : y ∈ Metric.closedBall (0 : SheetBase) 1) :
    |sheetSignal P ψ y - sheetSignal P ψ x| ≤ 2 * G := by
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le hf hder (convex_closedBall (0 : SheetBase) 1) hx hy
  have hdist : ‖y - x‖ ≤ 2 := by
    have hx' : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hy' : ‖y‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
    exact (norm_sub_le _ _).trans (by linarith)
  have hh' : |sheetSignal P ψ y - sheetSignal P ψ x| ≤ G * ‖y - x‖ := by
    simpa only [Real.norm_eq_abs] using hh
  exact hh'.trans ((mul_le_mul_of_nonneg_left hdist hG).trans_eq (by ring))

/-- A whole original reference core is enclosed by ONE fixed intercept-class graph whenever
its original native sheet has a true signal gradient bound and a same-sign hidden floor.
The reference points need only be near that native sheet; they need not belong to the class. -/
theorem class_window_of_native_sheet (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (ψ : SheetBase → ℝ) (positive : Bool)
    {B b E G η c : ℝ} (hB : 0 < B) (hb : 0 < b) (hG : 0 ≤ G)
    (hf : ∀ x ∈ Metric.closedBall (0 : SheetBase) 1, DifferentiableAt ℝ (sheetSignal P ψ) x)
    (hder : ∀ x ∈ Metric.closedBall (0 : SheetBase) 1, ‖fderiv ℝ (sheetSignal P ψ) x‖ ≤ G)
    (hfloor : ∀ x ∈ Metric.closedBall (0 : SheetBase) 1,
      b ≤ |eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) P)|)
    (hsign : ∀ x ∈ Metric.closedBall (0 : SheetBase) 1,
      decide (0 ≤ eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) P)) = positive)
    {x₀ : SheetBase} (hx₀ : x₀ ∈ Metric.closedBall (0 : SheetBase) 1)
    (hanchor : |sheetSignal P ψ x₀ - c| ≤ E)
    {x : SheetBase} (hx : x ∈ Metric.closedBall (0 : SheetBase) 1) (w : ℝ)
    (hnear : |B * w - B * ψ x| ≤ η) :
    |B * w - B * realRootGraph (P - C c) positive (fun i => x i)| ≤
      η + 2 * B * (E + 2 * G) / b := by
  have hshift : (P - C c).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le hP (by simp))
  have hpd : pderiv (3 : Fin 4) (P - C c) = pderiv (3 : Fin 4) P := by simp
  have hfit : |eval (Fin.snoc (fun i => x i) (ψ x)) (P - C c)| ≤ E + 2 * G := by
    rw [map_sub, eval_C]
    change |sheetSignal P ψ x - c| ≤ _
    have hosc := sheetSignal_oscillation P ψ hG hf hder hx₀ hx
    exact (abs_sub_le _ (sheetSignal P ψ x₀) _).trans (by linarith)
  have hroot := realRootGraph_error_of_floor (P - C c) hshift (fun i => x i) (ψ x) hb hfit
    (by rw [hpd]; exact hfloor x hx)
  rw [hpd, hsign x hx] at hroot
  have hscaled : |B * ψ x - B * realRootGraph (P - C c) positive (fun i => x i)| ≤
      2 * B * (E + 2 * G) / b := by
    rw [← mul_sub, abs_mul, abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left hroot hB.le).trans_eq (by ring)
  exact (abs_sub_le _ (B * ψ x) _).trans (add_le_add hnear hscaled)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
