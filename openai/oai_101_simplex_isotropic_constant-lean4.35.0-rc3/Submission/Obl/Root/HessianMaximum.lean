import Mathlib

open Set Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.HessianMaximum

/-- The second derivative at a local maximum is nonpositive. -/
theorem deriv2_nonpos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ}
    (hx : IsLocalMax f x) : deriv (deriv f) x ≤ 0 := by
  have ht := Real.taylor_tendsto (n := 2) convex_univ (mem_univ x) hf.contDiffOn
  simp only [nhdsWithin_univ] at ht
  have ht' := ht.mono_left (show 𝓝[≠] x ≤ 𝓝 x from nhdsWithin_le_nhds)
  have hzero := hx.deriv_eq_zero
  have hpoly (t : ℝ) : taylorWithinEval f 2 univ x t =
      f x + deriv (deriv f) x / 2 * (t - x) ^ 2 := by
    norm_num [taylorWithinEval_succ, iteratedDerivWithin_univ,
      iteratedDeriv_succ, hzero]
    ring
  simp only [hpoly] at ht'
  have hb : (0 : ℝ) ≤ -(deriv (deriv f) x / 2) := by
    apply le_of_tendsto ht'
    filter_upwards [hx.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htx
    have hne : t - x ≠ 0 := sub_ne_zero.mpr htx
    apply (div_le_iff₀ (sq_pos_of_ne_zero hne)).mpr
    nlinarith
  linarith

/-- Restriction to a line identifies the scalar second derivative with the Hessian. -/
theorem deriv2_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    deriv (deriv (fun t : ℝ => f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hd := hf.differentiable (by norm_num)
  have hd2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hp (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have he : deriv (fun t : ℝ => f (x + t • v)) = fun t => fderiv ℝ f (x + t • v) v :=
    funext fun t => ((hd _).hasFDerivAt.comp_hasDerivAt t (hp t)).deriv
  have hh := ((hd2 _).hasFDerivAt.comp_hasDerivAt 0 (hp 0)).clm_apply (hasDerivAt_const 0 v)
  simp only [Function.comp_def, zero_smul, add_zero, map_zero] at hh
  rw [he, hh.deriv]

/-- The Hessian quadratic form is nonpositive at a local maximum. -/
theorem hessian_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E} (hx : IsLocalMax f x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  let g : ℝ → ℝ := fun t => f (x + t • v)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgm : IsLocalMax g 0 := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    have hx' : IsLocalMax f (x + (0 : ℝ) • v) := by simpa using hx
    exact IsLocalMax.comp_continuous (g := fun t : ℝ => x + t • v) (b := 0) hx' hc.continuousAt
  exact (deriv2_line hf x v) ▸ deriv2_nonpos hg hgm

end Submission.Obl.Root.HessianMaximum
