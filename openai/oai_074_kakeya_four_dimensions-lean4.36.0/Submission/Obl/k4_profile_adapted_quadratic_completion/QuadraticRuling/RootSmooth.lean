import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.RealRoots
import Submission.Obl.k4_prescribed_polynomial_visibility.PolynomialSmooth

/-!
# Smooth domains of the two fixed quadratic root graphs

Smoothness is proved on the actual simple-root domain. The graph outside that domain remains
measurable, but no derivative there is used. This distinction permits the local area formula
without imposing a global discriminant or coefficient bound.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4QuadraticSheets

noncomputable section

set_option maxHeartbeats 600000 in
private theorem smooth_zero_hidden (P : MvPolynomial (Fin 4) ℝ) (order : WithTop ℕ∞) :
    ContDiff ℝ order (fun z : Fin 3 → ℝ => eval (Fin.snoc z 0) P) := by
  have hcoord : ContDiff ℝ order (fun z : Fin 3 → ℝ =>
      (WithLp.toLp 2 (Fin.snoc z 0) : EuclideanSpace ℝ (Fin 4))) := by
    apply (contDiff_piLp 2).mpr
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [WithLp.ofLp_toLp, Fin.snoc_last] using
        (contDiff_const : ContDiff ℝ order (fun _ : Fin 3 → ℝ => (0 : ℝ)))
    · simpa only [WithLp.ofLp_toLp, Fin.snoc_castSucc] using contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i
  convert (Submission.Obl.k4_prescribed_polynomial_visibility.contDiff_polynomial_eval P order).comp
    hcoord using 1
  funext z
  change eval (Fin.snoc z 0) P = eval (WithLp.ofLp (WithLp.toLp 2 (Fin.snoc z 0))) P
  rw [WithLp.ofLp_toLp]

/-- The polynomial value, hidden derivative and discriminant are smooth on the whole base. -/
theorem root_coefficients_smooth (P : MvPolynomial (Fin 4) ℝ) (order : WithTop ℕ∞) :
    ContDiff ℝ order (qg P) ∧ ContDiff ℝ order (qb P) ∧ ContDiff ℝ order (qdisc P) := by
  have hg : ContDiff ℝ order (qg P) := smooth_zero_hidden P order
  have hb : ContDiff ℝ order (qb P) := smooth_zero_hidden (pderiv (Fin.last 3) P) order
  exact ⟨hg, hb, (hb.pow 2).sub (contDiff_const.mul hg)⟩

/-- Each fixed root graph is smooth at every point in its genuine simple-root domain. -/
theorem realRootGraph_contDiffAt (P : MvPolynomial (Fin 4) ℝ) (positive : Bool)
    (order : WithTop ℕ∞) (z : Fin 3 → ℝ)
    (hlinear : qc P = 0 → qb P z ≠ 0)
    (hquadratic : qc P ≠ 0 → 0 < qdisc P z) :
    ContDiffAt ℝ order (realRootGraph P positive) z := by
  obtain ⟨hg, hb, hd⟩ := root_coefficients_smooth P order
  by_cases hc : qc P = 0
  · have he : realRootGraph P positive = (fun x => -qg P x / qb P x) := by
      funext x
      exact if_pos hc
    rw [he]
    exact hg.contDiffAt.neg.div hb.contDiffAt (hlinear hc)
  · have he : realRootGraph P positive = (fun x =>
        (-qb P x + (if positive then 1 else -1) * Real.sqrt (qdisc P x)) / qc P) := by
      funext x
      exact if_neg hc
    rw [he]
    exact (hb.contDiffAt.neg.add
      (contDiffAt_const.mul (hd.contDiffAt.sqrt (ne_of_gt (hquadratic hc))))).div contDiffAt_const hc

/-- The same two formulas solve the actual quadratic equation and have nonzero hidden
partial on their simple domain. They are not merely measurable approximations. -/
theorem realRootGraph_spec (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (positive : Bool) (z : Fin 3 → ℝ)
    (hlinear : qc P = 0 → qb P z ≠ 0)
    (hquadratic : qc P ≠ 0 → 0 < qdisc P z) :
    eval (Fin.snoc z (realRootGraph P positive z)) P = 0 ∧
      eval (Fin.snoc z (realRootGraph P positive z)) (pderiv (3 : Fin 4) P) ≠ 0 := by
  let w := realRootGraph P positive z
  by_cases hc : qc P = 0
  · have hw : w = -qg P z / qb P z := if_pos hc
    have hb := hlinear hc
    have hder : eval (Fin.snoc z w) (pderiv (3 : Fin 4) P) = qb P z := by
      change eval (Fin.snoc z w) (pderiv (Fin.last 3) P) = _
      rw [eval_snoc_pderiv P hP, hc, zero_mul, add_zero]
    refine ⟨?_, hder.trans_ne hb⟩
    change eval (Fin.snoc z w) P = 0
    rw [eval_snoc_quadratic P hP, hc, zero_div, zero_mul, add_zero, hw]
    field_simp [hb] <;> ring
  · let σ : ℝ := if positive then 1 else -1
    have hσ : σ ^ 2 = 1 := by cases positive <;> norm_num [σ]
    have hσne : σ ≠ 0 := by intro hz; rw [hz] at hσ; norm_num at hσ
    have hdisc := hquadratic hc
    have hw : w = (-qb P z + σ * Real.sqrt (qdisc P z)) / qc P := if_neg hc
    have hder : eval (Fin.snoc z w) (pderiv (3 : Fin 4) P) = σ * Real.sqrt (qdisc P z) := by
      change eval (Fin.snoc z w) (pderiv (Fin.last 3) P) = _
      rw [eval_snoc_pderiv P hP, hw]
      field_simp [hc] <;> ring
    have hderne : eval (Fin.snoc z w) (pderiv (3 : Fin 4) P) ≠ 0 := by
      rw [hder]
      exact mul_ne_zero hσne (ne_of_gt (Real.sqrt_pos.mpr hdisc))
    refine ⟨?_, hderne⟩
    have hid : 2 * qc P * eval (Fin.snoc z w) P =
        (eval (Fin.snoc z w) (pderiv (3 : Fin 4) P)) ^ 2 - qdisc P z := by
      have he := pderiv_sq_eq_qdisc_add P hP z w
      change eval (Fin.snoc z w) (pderiv (3 : Fin 4) P) ^ 2 =
        qdisc P z + 2 * qc P * eval (Fin.snoc z w) P at he
      linear_combination -he
    rw [hder, mul_pow, hσ, one_mul, Real.sq_sqrt hdisc.le, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_left (mul_ne_zero (by norm_num) hc)

/-- A regular approximate root with small curvature error lies in that genuine smooth domain.
This uses its true original derivative and value, rather than a coefficient conditioning bound. -/
theorem root_domain_of_regular_point (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) (hder : eval x (pderiv (3 : Fin 4) P) ≠ 0)
    (hsmall : 2 * |eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) * eval x P| ≤
      (eval x (pderiv (3 : Fin 4) P)) ^ 2 / 2) :
    (qc P = 0 → qb P (Fin.init x) ≠ 0) ∧ 0 < qdisc P (Fin.init x) := by
  have hx : (Fin.snoc (Fin.init x) (x 3) : Fin 4 → ℝ) = x := by
    ext i
    fin_cases i <;> rfl
  have hfirst := eval_snoc_pderiv P hP (Fin.init x) (x 3)
  have hdisc := pderiv_sq_eq_qdisc_add P hP (Fin.init x) (x 3)
  have hsecond := eval_pderiv2_eq_qc P hP x
  rw [hx] at hfirst hdisc
  change eval x (pderiv (3 : Fin 4) P) = qb P (Fin.init x) + qc P * x 3 at hfirst
  change eval x (pderiv (3 : Fin 4) P) ^ 2 =
    qdisc P (Fin.init x) + 2 * qc P * eval x P at hdisc
  change eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) = qc P at hsecond
  refine ⟨?_, ?_⟩
  · intro hc
    rw [hc, zero_mul, add_zero] at hfirst
    exact fun hz => hder (hfirst.trans hz)
  · rw [hsecond] at hsmall
    have hpos : 0 < (eval x (pderiv (3 : Fin 4) P)) ^ 2 := sq_pos_of_ne_zero hder
    nlinarith [le_abs_self (qc P * eval x P)]

/-- The open domain on which both fixed formulas are simple smooth roots. -/
def realRootDomain (P : MvPolynomial (Fin 4) ℝ) : Set (Fin 3 → ℝ) :=
  if qc P = 0 then {z | qb P z ≠ 0} else {z | 0 < qdisc P z}

theorem mem_realRootDomain_iff (P : MvPolynomial (Fin 4) ℝ) (z : Fin 3 → ℝ) :
    z ∈ realRootDomain P ↔ (qc P = 0 → qb P z ≠ 0) ∧ (qc P ≠ 0 → 0 < qdisc P z) := by
  by_cases hc : qc P = 0 <;> simp [realRootDomain, hc]

theorem isOpen_realRootDomain (P : MvPolynomial (Fin 4) ℝ) : IsOpen (realRootDomain P) := by
  obtain ⟨_, hb, hd⟩ := root_coefficients_smooth P 1
  by_cases hc : qc P = 0
  · rw [realRootDomain, if_pos hc]
    exact isOpen_ne_fun hb.continuous continuous_const
  · rw [realRootDomain, if_neg hc]
    exact isOpen_lt continuous_const hd.continuous

theorem realRootGraph_contDiffOn (P : MvPolynomial (Fin 4) ℝ) (positive : Bool)
    (order : WithTop ℕ∞) : ContDiffOn ℝ order (realRootGraph P positive) (realRootDomain P) := by
  intro z hz
  obtain ⟨hl, hq⟩ := (mem_realRootDomain_iff P z).mp hz
  exact (realRootGraph_contDiffAt P positive order z hl hq).contDiffWithinAt

theorem regular_point_in_realRootDomain (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x : Fin 4 → ℝ) (hder : eval x (pderiv (3 : Fin 4) P) ≠ 0)
    (hsmall : 2 * |eval x (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) P)) * eval x P| ≤
      (eval x (pderiv (3 : Fin 4) P)) ^ 2 / 2) : Fin.init x ∈ realRootDomain P := by
  obtain ⟨hl, hq⟩ := root_domain_of_regular_point P hP x hder hsmall
  exact (mem_realRootDomain_iff P (Fin.init x)).mpr ⟨hl, fun _ => hq⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
