import Submission.Lib.CliffordGraph.Basic
import Submission.Lib.CliffordAngular.Coordinates

/-! # Angular slopes and transversality of signed block graphs -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Submission.Lib.CliffordPolynomial (jacobi)
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGraph

open Submission.Lib.CliffordAngular
variable {p : Point} {z : Base} {g : Scalar} {H : Profile} {a : ℝ}

theorem at_closed_face {E : Type} [TopologicalSpace E] [T2Space E]
    {f u : Point → E} (hf : ContinuousAt f p) (hu : ContinuousAt u p)
    (hs : 0 ≤ p.2) (h : ∀ y : Point, 0 < y.2 → f y = u y) : f p = u p := by
  let c := fun t : ℝ => (p.1,p.2+t)
  have ht : Tendsto c (𝓝[>] 0) (𝓝 p) := by
    have hc : ContinuousAt c 0 := by dsimp [c]; fun_prop
    have he : c 0 = p := Prod.ext rfl (add_zero _)
    exact he ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hu.tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin] with t h₀ using h (c t) (add_pos_of_nonneg_of_pos hs h₀)

theorem move_ne (S : Symm) (ha : 0 < a) (hp : p ≠ 0) : move S a p ≠ 0 := by
  intro hz
  have h₁ : a • S.L p.1 = 0 := congrArg Prod.fst hz
  have h₂ : a^2 * p.2 = 0 := congrArg Prod.snd hz
  have hx := S.inv p.1
  rw [(smul_eq_zero.mp h₁).resolve_left ha.ne',map_zero] at hx
  exact hp (Prod.ext hx.symm ((mul_eq_zero.mp h₂).resolve_left (pow_ne_zero 2 ha.ne')))

theorem gx_closed (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 ≤ p.2) (hp : p ≠ 0) :
    gx H (move S a p) = S.sign • S.L (gx H p) := by
  have hd (y : Point) (hy : y ≠ 0) := (gx_smooth (regular_near hh.1 hy).self_of_nhds).continuousAt
  exact at_closed_face ((hd _ (move_ne S ha hp)).comp (move S a).continuous.continuousAt)
    ((S.sign • S.L).continuous.continuousAt.comp (hd _ hp)) hs
    (fun _ h => gx_move hh S ha h)

theorem eq_closed (hh : Variation H) (S : Symm) (ha : 0 < a) (hs : 0 ≤ p.2) (hp : p ≠ 0) :
    equation 0 H (move S a p) = S.sign / a * equation 0 H p := by
  have hd (y : Point) (hy : y ≠ 0) := (smooth_eqn (regular_near hh.1 hy)).continuousAt
  exact at_closed_face ((hd _ (move_ne S ha hp)).comp (move S a).continuous.continuousAt)
    ((continuousAt_const (y := S.sign / a)).mul (hd _ hp)) hs
    (fun _ h => equation_move hh S ha h)

theorem solves (hg : Shape g) (he : Equation g) : Solves 0 (profile g) := by
  intro p hs hp hz
  obtain ⟨hd,S,_,hm⟩ := represent hs hp hz
  conv => lhs; rw [← hm]
  rw [eq_closed (profile_variation hg) S (rad_pos hp) (chart_nonneg hd) (chart_ne hd),
    he _ hd,mul_zero]

theorem slope (hg : Shape g) {x v : X} {s : ℝ} (hs : 0 ≤ s) (hm : mass (x,s) = 1)
    (ht : dot x v = 0) :
    fderiv ℝ (profile g) (x,s) (v,0) =
      2 * dot (Mode.refl x) v + fderiv ℝ g (q x,x 4) (-2*x 4*v 4,v 4) := by
  let y : ℝ → X := fun t => x + t • v
  let c : ℝ → Point := fun t => (y t,s)
  have h₀ : y 0 = x := by simp [y]
  have e : c 0 = (x,s) := Prod.ext h₀ rfl
  have hp : (x,s) ≠ (0 : Point) := by
    intro h
    have hm' : mass 0 = 0 := by delta mass dot; simp
    rw [h,hm'] at hm
    exact zero_ne_one hm
  have hy : HasDerivAt y v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hc : HasDerivAt c (v,0) 0 := hy.prodMk (hasDerivAt_const _ _)
  have ht' : HasDerivAt (fun t => y t 4) (v 4) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (v 4)).const_add (x 4))
  have hd : HasDerivAt (fun t => dot (y t) (y t)) 0 0 := by
    have h := ((Mode.radius_smooth.differentiable (by simp) (y 0)).hasFDerivAt.comp_hasDerivAt 0 hy)
    have hd : fderiv ℝ Mode.radius (y 0) v = 0 := by
      rw [h₀]
      exact (dot_deriv x v).trans (by rw [ht,mul_zero])
    rw [hd] at h
    exact h
  have hL : HasDerivAt (fun t => L (y t)) (2 * dot (Mode.refl x) v) 0 := by
    have h := ((Mode.bX_smooth.differentiable (by simp) (y 0)).hasFDerivAt.comp_hasDerivAt 0 hy)
    rw [Mode.bX_deriv,h₀] at h
    exact h
  have hq : HasDerivAt (fun t => q (y t)) (-2*x 4*v 4) 0 := by
    have he : (fun t => q (y t)) = fun t => dot (y t) (y t) - y t 4 ^ 2 := by
      funext t; rw [dot_q,add_sub_cancel_right]
    rw [he]
    simpa [h₀] using hd.fun_sub (ht'.fun_pow 2)
  have hr : rad (c 0) = 1 := e.symm ▸ norm_rad (p := (x,s)) hs hm
  have dr : HasDerivAt (fun t => rad (c t)) 0 0 := by
    have h : HasDerivAt (fun t => mass (c t)) 0 0 := hd.add_const s
    have h' := h.sqrt (by rw [e,hm]; norm_num)
    simpa only [zero_div,rad_eq (p := c _) hs] using h'
  have hu : HasDerivAt (fun t => coord (c t)) (-2*x 4*v 4,v 4) 0 := by
    have hr' : rad (c 0) ≠ 0 := hr.trans_ne one_ne_zero
    have h₁ := hq.fun_div (dr.fun_pow 2) (pow_ne_zero 2 hr')
    have h₂ := ht'.fun_div dr hr'
    simpa only [hr,one_pow,mul_one,mul_zero,sub_zero,div_one] using! h₁.prodMk h₂
  have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t => coord (c t)) 0
    (hg.smooth.differentiable (by simp) (coord (c 0))).hasFDerivAt hu
  have hh := (hL.fun_div dr (by rw [hr]; norm_num)).fun_add (dr.fun_mul hcomp)
  have he := (((profile_smooth (e.symm ▸ hp) hg.smooth).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).unique hh
  have h0c : coord (c 0) = (q x,x 4) := by rw [coord,hr,e,one_pow,div_one,div_one]
  rw [h0c,hr,e] at he
  simp only [mul_zero,sub_zero,zero_mul,one_pow,div_one,one_mul,mul_one,
    zero_add] at he
  exact he

def exchange (x : X) : X :=
  ![B x*x 0,B x*x 1,-A x*x 2,-A x*x 3,0]

def tilt (x : X) : X :=
  ![-x 4*x 0,-x 4*x 1,-x 4*x 2,-x 4*x 3,q x]

theorem exchange_tangent (x : X) : dot x (exchange x) = 0 := by
  delta dot exchange A B
  simp [Fin.sum_univ_succ]
  ring

theorem tilt_tangent (x : X) : dot x (tilt x) = 0 := by
  delta dot tilt q A B
  simp [Fin.sum_univ_succ]
  ring

theorem exchange_diff (x : X) : 2 * dot (Mode.refl x) (exchange x) = 4*(A x*B x) := by
  delta dot exchange A B
  simp only [Mode.refl_apply]
  delta Mode.sign
  simp [Fin.sum_univ_succ]
  ring

theorem tilt_diff (x : X) : 2 * dot (Mode.refl x) (tilt x) = -2*x 4*L x := by
  delta dot tilt L A B
  simp only [Mode.refl_apply]
  delta Mode.sign
  simp [Fin.sum_univ_succ]
  ring

theorem chart_direction (hg : Shape g) (hz : z ∈ domain g) :
    ∃ v : X, dot (chart g z).1 v = 0 ∧ fderiv ℝ (profile g) (chart g z) (v,0) ≠ 0 := by
  let x := (chart g z).1
  have hq : q x = z.1 := (chart_q hz).1
  have hl : L x = -g z := (chart_q hz).2
  have ht : x 4 = z.2 := rfl
  have hd (v : X) (e : dot x v = 0) :
      fderiv ℝ (profile g) (chart g z) (v,0) =
        2 * dot (Mode.refl x) v + fderiv ℝ g z (-2*z.2*v 4,v 4) := by
    have h := slope hg (x := x) (chart_nonneg hz) (chart_mass hz) e
    rw [hq,ht] at h
    exact h
  rcases (abs_nonneg _ |>.trans hz.1).eq_or_lt with h|h
  · have h₀ := abs_nonpos_iff.mp (hz.1.trans_eq h.symm)
    have ht₀ : z.2 = 0 := by
      by_contra hn
      have hm : (0,z.2) = z := Prod.ext h rfl
      exact hg.pole _ (by linarith [hz.2]) hn (by rw [hm]; exact h₀)
    have hx : x = 0 := by
      apply (dot_eq_zero _).mp
      rw [dot_q,hq,ht,ht₀,← h]
      norm_num
    let v : X := ![0,0,0,0,1]
    have hv : dot x v = 0 := by simp [hx,dot_def]
    refine ⟨v,hv,?_⟩
    rw [hd _ hv,hx,map_zero,show dot 0 v = 0 by simp [dot_def],mul_zero,zero_add,
       show z = (0,0) from Prod.ext h.symm ht₀]
    simpa only [show v 4 = 1 from rfl,mul_zero,zero_mul] using hg.center
  by_cases ha : A x * B x = 0
  · have hb : |g z| = z.1 := by
      rw [← abs_neg,← hl,← hq,L,q]
      rcases mul_eq_zero.mp ha with e|e
      · rw [e,zero_add,zero_sub,abs_neg,abs_of_nonneg (B_nonneg _)]
      · rw [e,add_zero,sub_zero,abs_of_nonneg (A_nonneg _)]
    refine ⟨tilt x,tilt_tangent x,?_⟩
    rw [hd _ (tilt_tangent _),tilt_diff,hl,ht,show tilt x 4 = q x from rfl,hq,
      neg_mul,neg_mul_neg]
    simpa only [neg_mul] using hg.side z hz h hb
  · refine ⟨exchange x,exchange_tangent x,?_⟩
    rw [hd _ (exchange_tangent _),exchange_diff,show exchange x 4 = 0 from rfl,mul_zero,
      show ((0,0):Base) = 0 from rfl,map_zero,add_zero]
    exact mul_ne_zero (by norm_num) ha

theorem direction (hg : Shape g) (hs : 0 ≤ p.2) (hp : p ≠ 0) (hz : profile g p = 0) :
    ∃ v : X, dot p.1 v = 0 ∧ fderiv ℝ (profile g) p (v,0) ≠ 0 := by
  obtain ⟨hd,S,hS,he⟩ := represent hs hp hz
  obtain ⟨v,hv,hv'⟩ := chart_direction hg hd
  refine ⟨S.L v,?_,?_⟩
  · conv => lhs; rw [← he]
    rw [move_apply,dot_left,S.iso,hv,mul_zero]
  · rw [fderiv_dot] at hv' ⊢
    conv => lhs; rw [← he]
    rw [gx_closed (profile_variation hg) S (rad_pos hp) (chart_nonneg hd) (chart_ne hd),
      hS,one_smul,S.iso]
    exact hv'

theorem transverse (hg : Shape g) : Transverse (profile g) := fun _ _ hs hx hz =>
  direction hg hs (fun h => hx (congrArg Prod.fst h)) hz

theorem regular (hg : Shape g) : Regular (profile g) := by
  intro p hs hp hz
  obtain ⟨v,_,hv⟩ := direction hg hs hp hz
  apply (dot_nonneg _).lt_of_ne
  intro he
  apply hv
  rw [fderiv_dot,(dot_eq_zero _).mp he.symm]
  simp [dot_def]

theorem admissible (hg : Shape g) : Admissible (profile g) :=
  let h := profile_variation hg
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,nonflat hg,regular hg⟩
