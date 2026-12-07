import Submission.Lib.GaussianTransport.GaussianMatrixMean

open Set

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.HessianTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A global lower Hessian bound integrates to the quadratic supporting inequality. -/
theorem quadratic_lower {V : E → ℝ} (hV : ContDiff ℝ 2 V) {c : ℝ}
    (hbound : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) (x v : E) :
    V x + fderiv ℝ V x v + c / 2 * ‖v‖ ^ 2 ≤ V (x + v) := by
  have hd := hV.differentiable (by norm_num)
  have hd2 := (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  let a : ℝ := c / 2 * ‖v‖ ^ 2
  let g : ℝ → ℝ := fun t => V (x + t • v) - a * t ^ 2
  let g' : ℝ → ℝ := fun t => fderiv ℝ V (x + t • v) v - 2 * a * t
  let g'' : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ V) (x + t • v) v v - 2 * a
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hg (t : ℝ) : HasDerivAt g (g' t) t := by
    have hv := (hd _).hasFDerivAt.comp_hasDerivAt t (hp t)
    have hq := ((hasDerivAt_id t).pow 2).const_mul a
    convert! hv.sub hq using 1 <;> simp [g'] <;> ring
  have hg' (t : ℝ) : HasDerivAt g' (g'' t) t := by
    have hcomp := (hd2 _).hasFDerivAt.comp_hasDerivAt t (hp t)
    have hcomp' := hcomp.clm_apply (hasDerivAt_const t v)
    have hq := (hasDerivAt_id t).const_mul (2 * a)
    convert! hcomp'.sub hq using 1 <;> simp [g'']
  have hconv : ConvexOn ℝ univ g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (show ContinuousOn g univ from (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt).continuousOn)
      (fun t _ => (hg t).hasDerivWithinAt) (fun t _ => (hg' t).hasDerivWithinAt)
    intro t _
    have hh := hbound (x + t • v) v
    dsimp [g'', a]
    linarith
  have ht := Submission.Lib.GaussianTransport.convex_tangent_le hconv (hg 0) 1
  simp only [g, g', zero_smul, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, sub_zero, one_smul, one_pow, mul_one, sub_zero] at ht
  dsimp [a] at ht
  linarith

/-- The matching upper Hessian bound gives a quadratic upper tangent. -/
theorem quadratic_upper {V : E → ℝ} (hV : ContDiff ℝ 2 V) {C : ℝ}
    (hbound : ∀ x v, fderiv ℝ (fderiv ℝ V) x v v ≤ C * ‖v‖ ^ 2) (x v : E) :
    V (x + v) ≤ V x + fderiv ℝ V x v + C / 2 * ‖v‖ ^ 2 := by
  have hd := hV.differentiable (by norm_num)
  have hd2 := (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have he : fderiv ℝ (fun y => -V y) = fun y => -fderiv ℝ V y :=
    funext fun y => (hd y).hasFDerivAt.neg.fderiv
  have hh (y w : E) : fderiv ℝ (fderiv ℝ (fun z => -V z)) y w w =
      -fderiv ℝ (fderiv ℝ V) y w w := by
    rw [he]
    convert! congrArg (fun A : E →L[ℝ] (E →L[ℝ] ℝ) => A w w)
      (hd2 y).hasFDerivAt.neg.fderiv using 1
  have hb : ∀ y w, -C * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun z => -V z)) y w w := by
    intro y w
    rw [hh]
    linarith [hbound y w]
  have ht := quadratic_lower hV.neg hb x v
  rw [he] at ht
  simp only [ContinuousLinearMap.neg_apply] at ht
  linarith

/-- A lower Hessian bound controls the centered second difference. -/
theorem central_lower {V : E → ℝ} (hV : ContDiff ℝ 2 V) {c : ℝ}
    (hbound : ∀ x v, c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v) (x v : E) :
    c * ‖v‖ ^ 2 ≤ V (x + v) + V (x - v) - 2 * V x := by
  have hp := quadratic_lower hV hbound x v
  have hm := quadratic_lower hV hbound x (-v)
  simp only [map_neg, norm_neg, ← sub_eq_add_neg] at hm
  linarith

/-- An upper Hessian bound controls the centered second difference. -/
theorem central_upper {V : E → ℝ} (hV : ContDiff ℝ 2 V) {C : ℝ}
    (hbound : ∀ x v, fderiv ℝ (fderiv ℝ V) x v v ≤ C * ‖v‖ ^ 2) (x v : E) :
    V (x + v) + V (x - v) - 2 * V x ≤ C * ‖v‖ ^ 2 := by
  have hp := quadratic_upper hV hbound x v
  have hm := quadratic_upper hV hbound x (-v)
  simp only [map_neg, norm_neg, ← sub_eq_add_neg] at hm
  linarith

end Submission.Obl.Root.HessianTaylor
