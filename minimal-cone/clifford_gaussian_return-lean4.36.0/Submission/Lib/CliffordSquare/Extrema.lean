import Submission.Lib.CliffordSquare.Peak
import Submission.Lib.CliffordJacobi.Contact

/-! # Maximum tests on the strip -/
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordJacobi (second_test)
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSquare

variable {f : ℝ × ℝ → ℝ} {l r x : ℝ}

theorem inner_max {u g : ℝ → ℝ} {b : ℝ}
    (hu : ContDiffAt ℝ ∞ u x) (hm : IsLocalMax u x)
    (hg : ∀ᶠ y in 𝓝 x, HasDerivAt u (g y) y) (hd : HasDerivAt g b x) :
    g x = 0 ∧ b ≤ 0 := by
  refine ⟨hg.self_of_nhds.deriv.symm.trans hm.deriv_eq_zero,?_⟩
  let c (t : ℝ) := x+t
  have hc : ContDiffAt ℝ ∞ c 0 := by unfold c; fun_prop
  have hc0 : c 0 = x := add_zero _
  have he : HasDerivAt (deriv u) b x :=
    hd.congr_of_eventuallyEq (hg.mono fun t ht => ht.deriv)
  have he' := he.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add x) hc0.symm
  have hu' : ContDiffAt ℝ ∞ u (c 0) := hc0.symm ▸ hu
  have hm' : IsLocalMax u (c 0) := hc0.symm ▸ hm
  apply second_test (hu'.comp _ hc) (hm'.comp_continuous hc.continuousAt)
  have e : deriv (u ∘ c) = fun t => deriv u (x+t) :=
    funext (deriv_comp_const_add u x)
  rw [e]
  simpa only [Function.comp_def,mul_one] using he'

theorem max_zero {u : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hm : IsMaxOn u (Icc 0 a) 0) (hd : HasDerivAt u b 0) :
    b ≤ 0 := by
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds ha)] with t ht ht'
  rw [smul_eq_mul,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le
    (sub_nonpos.mpr (hm ⟨le_of_lt ht,ht'.le⟩))

theorem max_one {u : ℝ → ℝ} {b : ℝ}
    (hm : IsMaxOn u I 1) (hd : HasDerivAt u b 1) :
    0 ≤ b := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with t ht ht'
  rw [smul_eq_mul]
  apply mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt ht))
  exact sub_nonpos.mpr (hm ⟨by linarith, add_le_of_nonpos_right (le_of_lt ht)⟩)

theorem along_r (hf : ContDiffAt ℝ ∞ f (r,x)) :
    HasDerivAt (fun t => f (t,x)) (dr f (r,x)) r :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))

theorem along_x (hf : ContDiffAt ℝ ∞ f (r,x)) :
    HasDerivAt (fun t => f (r,t)) (dt f (r,x)) x :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x r).prodMk (hasDerivAt_id' x))

theorem radial_peak (hf : Regular f) (hl : 0 ≤ l) (hr : 0 < r) (hr' : r ≤ 1)
    (hm : IsMaxOn (fun t => f (t,x)) I r) : radialPeak l r (jet f (r,x)) := by
  rcases hr'.eq_or_lt with rfl|hi
  · have hp := max_one hm (along_r (hf _ hr _))
    have hn : driftR l 1 ≤ 0 := by simp [driftR]; linarith
    have h0 : radial l 1 = 0 := by simp [radial]
    exact ⟨Or.inr h0, by rw [h0,zero_mul,zero_add]; exact mul_nonpos_of_nonpos_of_nonneg hn hp⟩
  have hs := hf r hr x
  have hu : ContDiffAt ℝ ∞ (fun t => f (t,x)) r :=
    hs.comp r (contDiffAt_id.prodMk contDiffAt_const)
  have hg : ∀ᶠ t in 𝓝 r, HasDerivAt (fun y => f (y,x)) (dr f (t,x)) t :=
    (eventually_gt_nhds hr).mono fun t ht => along_r (hf t ht x)
  have hd : HasDerivAt (fun y => dr f (y,x)) (dr (dr f) (r,x)) r :=
    along_r (d_smooth hs _)
  obtain ⟨h1,h2⟩ := inner_max hu (hm.isLocalMax (Icc_mem_nhds hr hi)) hg hd
  have h0 : 0 ≤ radial l r := by
    have ht := sub_nonneg.mpr hr'
    delta radial
    positivity
  refine ⟨Or.inl h1,?_⟩
  simp only [jet,h1,mul_zero,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos h0 h2

theorem unperturbed (hf : Regular f) (hr : 0 < r) (hx : x ∈ I)
    (hm : IsMaxOn (fun t => f (r,t)) I x) (hy : f (r,x) < 1) :
    angularPeak x (jet f (r,x)) := by
  have hs := hf r hr x
  rcases hx.2.eq_or_lt with he|h1
  · subst x
    exact Or.inr ⟨rfl,max_one hm (along_x hs),hy⟩
  left
  rcases hx.1.eq_or_lt with he|h0
  · subst x
    refine ⟨h1,max_zero zero_lt_one hm (along_x hs),by norm_num,by simp,Or.inl hy⟩
  have hu : ContDiffAt ℝ ∞ (fun t => f (r,t)) x :=
    hs.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasDerivAt (fun t => dt f (r,t)) (dt (dt f) (r,x)) x :=
    along_x (d_smooth hs _)
  obtain ⟨hp,hq⟩ := inner_max hu (hm.isLocalMax (Icc_mem_nhds h0 h1))
    (Eventually.of_forall fun t => along_x (hf r hr t)) hd
  simp only [jet,hp,mul_zero,sub_zero]
  exact ⟨h1,le_rfl,by norm_num,mul_nonpos_of_nonneg_of_nonpos h0.le
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.2) hq),Or.inl hy⟩

def boost (ε x : ℝ) := ε/(1-x)

theorem boost_d (ε : ℝ) (hx : x < 1) :
    HasDerivAt (boost ε) (ε/(1-x)^2) x := by
  delta boost
  simpa only [zero_mul,one_mul,neg_mul,mul_neg,mul_one,sub_neg_eq_add,zero_add]
    using (hasDerivAt_const x ε).fun_div ((hasDerivAt_id' x).const_sub 1)
      (sub_pos.mpr hx).ne'

theorem boost_dd (ε : ℝ) (hx : x < 1) :
    HasDerivAt (fun t => ε/(1-t)^2) (2*ε/(1-x)^3) x := by
  have hd := (hasDerivAt_const x ε).fun_div (((hasDerivAt_id' x).const_sub 1).pow 2)
    (pow_ne_zero 2 (sub_pos.mpr hx).ne')
  convert hd using 1
  dsimp
  have he := (sub_pos.mpr hx).ne'
  field_simp
  ring

theorem perturbed {a ε : ℝ} (hf : Regular f) (hr : 0 < r) (hx : 0 ≤ x) (hx' : x < a)
    (ha : a < 1) (hε : 0 < ε) (he : ε ≤ (1-a)^2/8)
    (hm : IsMaxOn (fun t => f (r,t)+boost ε t) (Icc 0 a) x) :
    angularPeak x (jet f (r,x)) := by
  have hx1 := lt_trans hx' ha
  have hs := hf r hr x
  have hp := sub_pos.mpr hx1
  have hh : 0 < ε/(1-x)^2 := by positivity
  have hd (y : ℝ) (hy : y < 1) :
      HasDerivAt (fun t => f (r,t)+boost ε t) (dt f (r,y)+ε/(1-y)^2) y :=
    (along_x (hf r hr y)).fun_add (boost_d ε hy)
  left
  rcases hx.eq_or_lt with rfl|h0
  · have hq := max_zero hx' hm (hd _ hx1)
    have hq' : dt f (r,0) < 0 := by linarith
    exact ⟨hx1,hq'.le,by norm_num,by simp,Or.inr hq'⟩
  have hu : ContDiffAt ℝ ∞ (fun t => f (r,t)+boost ε t) x :=
    (hs.comp x (contDiffAt_const.prodMk contDiffAt_id)).add
      (contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) hp.ne')
  have hg : HasDerivAt (fun t => dt f (r,t)) (dt (dt f) (r,x)) x :=
    along_x (d_smooth hs _)
  obtain ⟨hp',hq⟩ := inner_max hu (hm.isLocalMax (Icc_mem_nhds h0 hx'))
    ((eventually_lt_nhds hx1).mono hd) (hg.fun_add (boost_dd ε hx1))
  have hb : dt f (r,x) < 0 := by linarith
  have hs' : ε/(1-x)^2 ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hw : (1-x)*(2*ε/(1-x)^3) = 2*(ε/(1-x)^2) := by field_simp
  refine ⟨hx1,hb.le,?_,mul_nonpos_of_nonneg_of_nonpos hx ?_,Or.inr hb⟩
  · simp only [jet]
    nlinarith
  · simp only [jet]
    linarith only [hp',hw,mul_nonpos_of_nonneg_of_nonpos hp.le hq]

end Submission.Lib.CliffordSquare
