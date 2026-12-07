import Submission.Lib.K4QuadraticSheets.QuadTest
import Submission.Lib.K4HiddenQuadratic

/-!
# Two measurable real root graphs of a quadratic class

The graphs are fixed by the polynomial before any incidence is selected. The accepted nearest
quadratic root theorem identifies a regular approximate root with the graph having its actual
hidden derivative sign. No local root choice or coefficient-dependent conditioning is assumed.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4QuadraticSheets

noncomputable section

/-- The two real quadratic formulas; the linear case uses its unique real formula. -/
def realRootGraph (P : MvPolynomial (Fin 4) ℝ) (positive : Bool) (z : Fin 3 → ℝ) : ℝ :=
  if qc P = 0 then -qg P z / qb P z else
    (-qb P z + (if positive then 1 else -1) * Real.sqrt (qdisc P z)) / qc P

theorem measurable_realRootGraph (P : MvPolynomial (Fin 4) ℝ) (positive : Bool) :
    Measurable (realRootGraph P positive) := by
  have hsnoc : Continuous (fun z : Fin 3 → ℝ => (Fin.snoc z 0 : Fin 4 → ℝ)) := by
    fun_prop
  have hg : Measurable (qg P) := P.continuous_eval.comp hsnoc |>.measurable
  have hb : Measurable (qb P) := (pderiv (Fin.last 3) P).continuous_eval.comp hsnoc |>.measurable
  have hd : Measurable (qdisc P) := (hb.pow_const 2).sub (hg.const_mul (2 * qc P))
  by_cases hc : qc P = 0
  · have he : realRootGraph P positive = (fun z => -qg P z / qb P z) := by
      funext z
      exact if_pos hc
    rw [he]
    exact hg.neg.div hb
  · have he : realRootGraph P positive = (fun z =>
        (-qb P z + (if positive then 1 else -1) * Real.sqrt (qdisc P z)) / qc P) := by
      funext z
      exact if_neg hc
    rw [he]
    exact (hb.neg.add (hd.sqrt.const_mul (if positive then 1 else -1))).div
      (measurable_const (a := qc P))

/-- A regular exact root is the one global graph selected by its hidden derivative sign. -/
theorem realRootGraph_eq_of_root (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (z : Fin 3 → ℝ) (w : ℝ) (hroot : eval (Fin.snoc z w) P = 0)
    (hder : eval (Fin.snoc z w) (pderiv (3 : Fin 4) P) ≠ 0) :
    realRootGraph P (decide (0 ≤ eval (Fin.snoc z w) (pderiv (3 : Fin 4) P))) z = w := by
  have hd := eval_snoc_pderiv P hP z w
  have hv := eval_snoc_quadratic P hP z w
  have hdisc := pderiv_sq_eq_qdisc_of_root P hP z w hroot
  change eval (Fin.snoc z w) (pderiv (3 : Fin 4) P) = qb P z + qc P * w at hd
  change eval (Fin.snoc z w) (pderiv (3 : Fin 4) P) ^ 2 = qdisc P z at hdisc
  rw [hd] at hder hdisc ⊢
  by_cases hc : qc P = 0
  · rw [realRootGraph, if_pos hc]
    rw [hc, zero_mul, add_zero] at hder
    rw [hroot, hc] at hv
    apply (div_eq_iff hder).mpr
    nlinarith
  · rw [realRootGraph, if_neg hc]
    have hsqrt : Real.sqrt (qdisc P z) = |qb P z + qc P * w| := by
      rw [← hdisc, Real.sqrt_sq_eq_abs]
    rw [hsqrt]
    have hsign : (if decide (0 ≤ qb P z + qc P * w) then (1 : ℝ) else -1) *
        |qb P z + qc P * w| = qb P z + qc P * w := by
      by_cases hpos : 0 ≤ qb P z + qc P * w
      · simp [hpos, abs_of_nonneg hpos]
      · simp [hpos, abs_of_neg (not_le.mp hpos)]
    rw [hsign]
    apply (div_eq_iff hc).mpr
    ring

/-- The accepted nearest-root construction is one of the two globally fixed measurable
graphs, with the sharp residual-over-derivative error and the SAME derivative branch. -/
theorem regular_point_near_realRootGraph (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 4 → ℝ)
    (hder : eval x (pderiv (3 : Fin 4) P) ≠ 0)
    (hsmall : 2 * |eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) * eval x P| ≤
      (eval x (pderiv (3 : Fin 4) P)) ^ 2 / 2) :
    let w := realRootGraph P (decide (0 ≤ eval x (pderiv (3 : Fin 4) P))) (Fin.init x)
    eval (Fin.snoc (Fin.init x) w) P = 0 ∧
      |w - x 3| ≤ 2 * |eval x P| / |eval x (pderiv (3 : Fin 4) P)| ∧
      0 < eval (Fin.snoc (Fin.init x) w) (pderiv (3 : Fin 4) P) *
        eval x (pderiv (3 : Fin 4) P) := by
  obtain ⟨w, hw, hdist, hsign, -⟩ :=
    Submission.Lib.K4HiddenQuadratic.exists_nearest_root_update P hP x (3 : Fin 4) hder hsmall
  have hu : Function.update x (3 : Fin 4) w = (Fin.snoc (Fin.init x) w : Fin 4 → ℝ) := by
    ext i
    fin_cases i <;> rfl
  rw [hu] at hw hsign
  have hrootDer : eval (Fin.snoc (Fin.init x) w) (pderiv (3 : Fin 4) P) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hsign
    exact (lt_irrefl 0) hsign
  have hbits : decide (0 ≤ eval (Fin.snoc (Fin.init x) w) (pderiv (3 : Fin 4) P)) =
      decide (0 ≤ eval x (pderiv (3 : Fin 4) P)) := by
    rcases mul_pos_iff.mp hsign with hpos | hneg
    · simp only [hpos.1.le, hpos.2.le, decide_true]
    · simp only [not_le.mpr hneg.1, not_le.mpr hneg.2, decide_false]
  have hgraph := realRootGraph_eq_of_root P hP (Fin.init x) w hw hrootDer
  rw [hbits] at hgraph
  dsimp only
  rw [hgraph]
  exact ⟨hw, hdist, hsign⟩

/-- An explicit curvature/value budget and a true hidden derivative floor give the same
root graph with a uniform error. -/
theorem realRootGraph_close_of_bounds (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (x : Fin 4 → ℝ) {b E A : ℝ}
    (hb : 0 < b) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hfit : |eval x P| ≤ E) (hfloor : b ≤ |eval x (pderiv (3 : Fin 4) P)|)
    (hcurv : |eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P))| ≤ A)
    (hsmall : 4 * A * E ≤ b ^ 2) :
    |realRootGraph P (decide (0 ≤ eval x (pderiv (3 : Fin 4) P))) (Fin.init x) - x 3| ≤
      2 * E / b := by
  have hder : eval x (pderiv (3 : Fin 4) P) ≠ 0 :=
    abs_pos.mp (hb.trans_le hfloor)
  have hsq : b ^ 2 ≤ (eval x (pderiv (3 : Fin 4) P)) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hb.le hfloor 2
  have hprod : |eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) * eval x P| ≤ A * E := by
    rw [abs_mul]
    exact mul_le_mul hcurv hfit (abs_nonneg _) hA
  have h := regular_point_near_realRootGraph P hP x hder (by nlinarith)
  apply h.2.1.trans
  calc
    _ ≤ 2 * E / |eval x (pderiv (3 : Fin 4) P)| :=
      div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hb hfloor

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
