import Submission.Lib.CliffordAngular

/-! # A necessary mixed-derivative identity at the center of the angular graph -/
open Filter Set Submission.Lib.CliffordAngular.Angular
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAngularCenter

def defect (l : ℝ) (G : Function2) (z : ℝ × ℝ) :=
  value l (jet G z) z.1 z.2 (G z)

variable {G : ℝ × ℝ → ℝ} {l : ℝ}

set_option maxHeartbeats 800000 in
theorem defect_smooth (hg : ContDiff ℝ ∞ G) (l : ℝ) : ContDiff ℝ 1 (defect l G) := by
  have ha := dr_smooth hg
  have hb := dt_smooth hg
  have hc := dr_smooth ha
  have hd := dt_smooth ha
  have hd' := dr_smooth hb
  have he := dt_smooth hb
  have h : ContDiff ℝ ∞ (fun z => (G z, record l (jet G z) z.1 z.2)) := by
    apply hg.prodMk
    rw [contDiff_pi]
    intro i
    delta record jet
    fin_cases i <;> dsimp <;> fun_prop
  exact (contDiff_pi.mp (eval_smooth.comp (h.of_le (by simp)))) 2

theorem axis_dt (hf : ContDiff ℝ ∞ G) (r t : ℝ) :
    HasDerivAt (fun s => G (r,s)) (dt G (r,t)) t :=
  ((hf.differentiable (by simp)) (r,t)).hasFDerivAt.comp_hasDerivAt t
    (show HasDerivAt (fun s : ℝ => (r,s)) (0,1) t from
      (hasDerivAt_const t r).prodMk (hasDerivAt_id' t))

theorem mixed (hf : ContDiff ℝ ∞ G) (x : ℝ × ℝ) :
    dt (dr G) x = dr (dt G) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun z => fderiv ℝ G z (1,0)) x (0,1) =
    fderiv ℝ (fun z => fderiv ℝ G z (0,1)) x (1,0)
  rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hs.eq (0,1) (1,0)

/-- For each small positive r, (r,0) has an open neighborhood inside
the strip. Pass to the center after differentiating there. -/
theorem center_vanish (hg : ContDiff ℝ ∞ G) (ho : ∀ r, G (r,0) = 0)
    (h : ∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 → value l (jet G (r,t)) r t (G (r,t)) = 0) :
    dt (defect l G) (0,0) = 0 := by
  have htd : Continuous (dt (defect l G)) :=
    ((defect_smooth hg l).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht := (htd.comp
    (show Continuous (fun r : ℝ => (r,(0:ℝ))) by fun_prop)).continuousAt (x := 0)
  refine tendsto_nhds_unique_of_eventuallyEq
    (ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with r hr hr'
  have hv : defect l G =ᶠ[𝓝 (r,0)] fun _ => (0:ℝ) := by
    have he : |G (r,0)| < r - (0:ℝ)^2 := by simpa [ho] using (show 0 < r from hr)
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hr'),
      (isOpen_lt hg.continuous.abs (continuous_fst.sub (continuous_snd.pow 2))).mem_nhds
        (show (r,(0 : ℝ)) ∈ {z : ℝ × ℝ | |G z| < z.1-z.2^2} from he)] with z hz hz'
    exact h z.1 z.2 hz.le hz'.le
  change fderiv ℝ (defect l G) (r,0) (0,1) = 0
  rw [hv.fderiv_eq]
  simp

set_option maxHeartbeats 1200000 in
theorem center_derivative (hg : ContDiff ℝ ∞ G) (ho : ∀ r, G (r,0) = 0) (l : ℝ) :
    let b := dt G (0,0)
    HasDerivAt (fun t => defect l G (0,t))
      (b * (8 + (9 - 2*l)*b^2 + 16 * b * dt (dr G) (0,0))) 0 := by
  have hz : dr G (0,0) = 0 := by
    have hv : HasDerivAt (fun r : ℝ => (r,(0:ℝ))) (1,0) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _)
    have hd := ((hg.differentiable (by simp)) (0,0)).hasFDerivAt.comp_hasDerivAt
      (f := fun r : ℝ => (r,(0:ℝ))) 0 hv
    exact hd.unique (show HasDerivAt (fun r : ℝ => G (r,0)) 0 0 by
      simp_rw [ho]
      exact hasDerivAt_const _ _)
  have t := hasDerivAt_id' (0:ℝ)
  have y := axis_dt hg 0 0
  have a := axis_dt (dr_smooth hg) 0 0
  have b := axis_dt (dt_smooth hg) 0 0
  have c := axis_dt (dr_smooth (dr_smooth hg)) 0 0
  have d := (axis_dt (dt_smooth (dr_smooth hg)) 0 0).fun_add
    (axis_dt (dr_smooth (dt_smooth hg)) 0 0)
  have e := axis_dt (dt_smooth (dt_smooth hg)) 0 0
  -- Differentiate the drift, speed, square and axial terms on r = 0.
  have D := (((y.fun_add y).fun_sub ((a.const_mul 2).mul_const 0)).fun_sub (b.fun_mul t))
  have M := (a.const_mul 2).fun_add D
  have N := (((((M.fun_pow 2).mul_const 0).fun_add
    (((M.const_mul 2).fun_mul b).fun_mul t)).fun_add (b.fun_pow 2)).fun_add
    (((t.fun_pow 2).const_sub 0).const_mul 4)).fun_sub ((M.const_mul 4).fun_mul y)
  have C := ((((M.mul_const 0).fun_add (b.fun_mul t)).fun_sub (y.const_mul 2)).fun_add
    (D.const_mul (l*(1-0))))
  have V := M.fun_sub C
  have T := (((a.const_mul 10).fun_add ((c.const_mul 4).mul_const 0)).fun_add
    ((d.const_mul 2).fun_mul t)).fun_add e
  have S := (((((a.const_mul 2).mul_const 0).fun_sub (y.const_mul 2)).fun_add
    ((c.const_mul 4).mul_const (0^2))).fun_add
    (((d.const_mul 2).mul_const 0).fun_mul t)).fun_add (e.fun_mul (t.fun_pow 2))
  -- H1 is the trace term times normal speed squared. H2 and H3
  -- come from the Hessian and the radial factor in the normal term.
  have H1 := (N.fun_add ((D.fun_pow 2).const_mul (l*(1-0)))).fun_mul
    ((T.fun_add (S.const_mul (0+l*(1-0)-2))).fun_add (D.const_mul (6+l-0-l*(1-0))))
  have N' := (((((V.fun_pow 2).mul_const 0).fun_add
    (((V.const_mul 2).fun_mul b).fun_mul t)).fun_add (b.fun_pow 2)).fun_add
    (((t.fun_pow 2).const_sub 0).const_mul 4)).fun_sub ((V.const_mul 4).fun_mul y)
  have Q := (((V.fun_pow 2).add_const 4).fun_mul y).fun_sub
    ((V.const_mul 4).fun_mul ((t.fun_pow 2).const_sub 0))
  have R := ((V.mul_const 0).fun_add (b.fun_mul t)).fun_sub (y.const_mul 2)
  have Z := (V.fun_mul t).fun_add b
  have H2 := (((((a.const_mul 2).fun_mul N').fun_sub (Q.const_mul 2)).fun_add
    ((c.const_mul 4).fun_mul (R.fun_pow 2))).fun_add
    (((d.const_mul 2).fun_mul R).fun_mul Z)).fun_add (e.fun_mul (Z.fun_pow 2))
  have H3 := D.fun_mul ((N.fun_add ((D.fun_pow 2).const_mul (l^2*(1-0)))).fun_sub (C.fun_pow 2))
  have hf := H1.fun_sub (H2.fun_add H3)
  dsimp only
  convert hf using 1
  · rfl
  · simp only [ho,hz,← mixed hg,mul_zero,zero_mul,zero_add,add_zero,zero_sub,
      sub_zero,zero_pow (by decide : 2 ≠ 0)]
    ring

/-- The physical strip determines the mixed derivative at the tip even
though the fixed-r section there consists of a single point. -/
theorem compatibility (hg : ContDiff ℝ ∞ G) (ho : ∀ r, G (r,0) = 0)
    (hb : dt G (0,0) ≠ 0)
    (h : ∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 → value l (jet G (r,t)) r t (G (r,t)) = 0) :
    let b := dt G (0,0)
    8 + (9 - 2*l)*b^2 + 16 * b * dr (dt G) (0,0) = 0 := by
  have hc := (center_derivative hg ho l).unique
    (show HasDerivAt (fun t => defect l G (0,t)) (dt (defect l G) (0,0)) 0 from
      ((defect_smooth hg l).differentiable one_ne_zero (0,0)).hasFDerivAt.comp_hasDerivAt 0
        (show HasDerivAt (fun t : ℝ => ((0:ℝ),t)) (0,1) 0 from
          (hasDerivAt_const _ _).prodMk (hasDerivAt_id' 0)))
  rw [center_vanish hg ho h,mixed hg] at hc
  exact (mul_eq_zero.mp hc).resolve_left hb

theorem slope_neg (hg : ContDiff ℝ ∞ G) (ho : ∀ r, G (r,0) = 0)
    (hb : 0 < dt G (0,0)) (hl : l ≤ 1)
    (h : ∀ r t, r ≤ 1 → |G (r,t)| ≤ r-t^2 → value l (jet G (r,t)) r t (G (r,t)) = 0) :
    dr (dt G) (0,0) < 0 := by
  have hc := compatibility hg ho hb.ne' h
  dsimp only at hc
  have hn := mul_nonneg (by linarith : 0 ≤ 9 - 2*l) (sq_nonneg (dt G (0,0)))
  exact neg_of_mul_neg_right (by linarith : 16 * dt G (0,0) * dr (dt G) (0,0) < 0)
    (by positivity)

end Submission.Lib.CliffordAngularCenter
