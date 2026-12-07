import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ActualClassWindow

/-! A high-degree potential changes only the constant term of the original
quadratic at each fixed base point. The common signed root/vertex window
therefore still uses the accepted quadratic root-error estimate. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.MovingPotentialWindow

open MeasureTheory Set Metric MvPolynomial
open Submission.Lib.K4QuadraticSheets
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

noncomputable section
set_option autoImplicit false

/-- The center is a single global function of the physical base. Its
potential may have arbitrary degree and size. -/
def windowCenter (B : ℝ) (Q : Poly) (potential : Base → ℝ) (offset : ℝ)
    (positive : Bool) (u : Base) : ℝ :=
  B*realRootGraph (Q-C (potential u+offset)) positive (fun i => u i)

/-- Moving the constant term leaves the hidden quadratic and linear
coefficients unchanged. This formula also describes the clamped vertex. -/
theorem root_moving_constant (Q : Poly) (c : ℝ) (positive : Bool) (u : Fin 3 → ℝ) :
    realRootGraph (Q-C c) positive u =
      if qc Q=0 then -(qg Q u-c)/qb Q u else
        (-qb Q u+(if positive then 1 else -1)*
          Real.sqrt ((qb Q u)^2-2*qc Q*(qg Q u-c)))/qc Q := by
  simp only [realRootGraph,qdisc,qc,qb,qg,map_sub,pderiv_C,sub_zero,eval_C]
  rfl

/-- No root-domain restriction is needed for the measurable common window. -/
theorem measurable_windowCenter (B : ℝ) (Q : Poly) {potential : Base → ℝ}
    (hp : Measurable potential) (offset : ℝ) (positive : Bool) :
    Measurable (windowCenter B Q potential offset positive) := by
  have hqb : Measurable (fun u : Base => qb Q (fun i => u i)) := by
    exact (pderiv (Fin.last 3) Q).continuous_eval.comp (by fun_prop) |>.measurable
  have hqg : Measurable (fun u : Base => qg Q (fun i => u i)) := by
    exact Q.continuous_eval.comp (by fun_prop) |>.measurable
  unfold windowCenter
  simp_rw [root_moving_constant]
  by_cases hc : qc Q=0
  · simp only [hc,ite_true]
    exact ((hqg.sub (hp.add_const offset)).neg.div hqb).const_mul B
  · simp only [hc,ite_false]
    have hs := ((hqb.pow_const 2).sub
      ((hqg.sub (hp.add_const offset)).const_mul (2*qc Q))).sqrt
    exact ((hqb.neg.add (hs.const_mul (if positive then 1 else -1))).div_const (qc Q)).const_mul B

/-- A gradient bound on the shifted signal controls the entire reference
window. Only the original quadratic supplies the hidden floor and sign. -/
theorem window_of_sheet (Q : Poly) (hQ : Q.totalDegree ≤ 2)
    (ψ potential : Base → ℝ) (positive : Bool)
    {B floor E G η offset : ℝ} (hB : 0 < B) (hfloor : 0 < floor) (hG : 0 ≤ G)
    (hf : ∀ x ∈ closedBall (0 : Base) 1,
      DifferentiableAt ℝ (fun y => sheetSignal Q ψ y-potential y) x)
    (hder : ∀ x ∈ closedBall (0 : Base) 1,
      ‖fderiv ℝ (fun y => sheetSignal Q ψ y-potential y) x‖ ≤ G)
    (hhidden : ∀ x ∈ closedBall (0 : Base) 1,
      floor ≤ |eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Q)|)
    (hsign : ∀ x ∈ closedBall (0 : Base) 1,
      decide (0 ≤ eval (Fin.snoc (fun i => x i) (ψ x)) (pderiv (3 : Fin 4) Q))=positive)
    {anchor : Base} (hanchor : anchor ∈ closedBall (0 : Base) 1)
    (hanchorFit : |sheetSignal Q ψ anchor-potential anchor-offset| ≤ E)
    {x : Base} (hx : x ∈ closedBall (0 : Base) 1) (w : ℝ)
    (hnear : |B*w-B*ψ x| ≤ η) :
    |B*w-windowCenter B Q potential offset positive x| ≤ η+2*B*(E+2*G)/floor := by
  have hd := Convex.norm_image_sub_le_of_norm_fderiv_le hf hder
    (convex_closedBall (0 : Base) 1) hanchor hx
  have ha : ‖anchor‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hanchor
  have hxn : ‖x‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hx
  have hdist : ‖x-anchor‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have hosc : |(sheetSignal Q ψ x-potential x)-(sheetSignal Q ψ anchor-potential anchor)| ≤
      2*G := by
    have hd' : |(sheetSignal Q ψ x-potential x)-(sheetSignal Q ψ anchor-potential anchor)| ≤
        G*‖x-anchor‖ := by simpa only [Real.norm_eq_abs] using hd
    exact hd'.trans ((mul_le_mul_of_nonneg_left hdist hG).trans_eq (by ring))
  have hfit : |eval (Fin.snoc (fun i => x i) (ψ x)) (Q-C (potential x+offset))| ≤ E+2*G := by
    rw [map_sub,eval_C]
    change |sheetSignal Q ψ x-(potential x+offset)| ≤ _
    have ht := abs_sub_le (sheetSignal Q ψ x-potential x)
      (sheetSignal Q ψ anchor-potential anchor) offset
    have he : sheetSignal Q ψ x-(potential x+offset) =
      sheetSignal Q ψ x-potential x-offset := by ring
    rw [he]
    linarith
  have hr := realRootGraph_error_of_floor (Q-C (potential x+offset))
    ((totalDegree_sub _ _).trans (max_le hQ (by rw [totalDegree_C]; omega))) (fun i => x i) (ψ x) hfloor hfit
      (by simpa only [map_sub,pderiv_C,sub_zero] using hhidden x hx)
  simp only [map_sub,pderiv_C,sub_zero,hsign x hx] at hr
  have hrs : |B*ψ x-windowCenter B Q potential offset positive x| ≤ 2*B*(E+2*G)/floor := by
    rw [windowCenter,← mul_sub,abs_mul,abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left hr hB.le).trans_eq (by ring)
  exact (abs_sub_le _ (B*ψ x) _).trans (add_le_add hnear hrs)

end
end Submission.Obl.k4_profile_adapted_degree_reduction.MovingPotentialWindow
