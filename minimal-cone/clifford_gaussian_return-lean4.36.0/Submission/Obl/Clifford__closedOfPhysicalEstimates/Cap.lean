import Submission.Obl.Clifford__closedOfPhysicalEstimates.Descent

/-! # A single cap on every sphere -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordGraph
open Submission.Lib.CliffordJacobi (dir contact)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Cap

open Peak (triangle triangle_compact)
variable {g : Scalar} {r y : ℝ} {z : Base}

def radius (z : Base) := z.1 + z.2^2
def T (z : Base) : Base := (-2*z.2,1)
def side (g : Scalar) (z : Base) := z.1 + g z
def velocity (g : Scalar) (z : Base) := dir (T z) (side g) z
def orientation (g : Scalar) (z : Base) := velocity g (0,0) * velocity g z

theorem side_d (h : Shape g) (z v : Base) :
    dir v (side g) z = v.1 + dir v g z := by
  have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  delta dir
  rw [show fderiv ℝ (side g) z = _ from (hd.fun_add
    (h.smooth.differentiable (by simp) z).hasFDerivAt).fderiv]
  rfl

theorem velocity_ne (h : Shape g) (hz : z ∈ triangle) (he : side g z = 0) :
    velocity g z ≠ 0 := by
  have hy : g z = -z.1 := eq_neg_of_add_eq_zero_right he
  rcases hz.1.eq_or_lt with hq | hq
  · have ht : z.2 = 0 := by
      by_contra hne
      apply h.pole z.2 (by linarith [hz.2]) hne
      rw [hq,show (z.1,z.2) = z by rfl,hy]
      linarith
    have h₀ : z = (0,0) := Prod.ext hq.symm ht
    rw [velocity,side_d h,h₀]
    simpa [T,dir] using h.center
  have he' : |g z| = z.1 := by rw [hy,abs_neg,abs_of_pos hq]
  have hs := h.side z ⟨he'.le,hz.2⟩ hq he'
  have hv : (-2*z.2*z.1,z.1) = z.1 • T z := by
    ext <;> simp [T,mul_comm]
  rw [hv,map_smul,smul_eq_mul,hy] at hs
  intro hn
  apply hs
  rw [velocity,side_d h] at hn
  change -2*z.2 + fderiv ℝ g z (T z) = 0 at hn
  linear_combination z.1 * hn

theorem orientation_cont (h : Shape g) : Continuous (orientation g) := by
  have hd : ContDiff ℝ ∞ (side g) := contDiff_fst.add h.smooth
  exact continuous_const.mul ((hd.continuous_fderiv (by simp)).clm_apply
    ((continuous_const.mul continuous_snd).prodMk continuous_const))

theorem negative_radius (z v : Base) :
    dir v (-radius) z = -(v.1+2*z.2*v.2) := by
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have h₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  have hd := (h₁.fun_add (h₂.fun_mul h₂)).neg
  have he : -radius = -(fun w : Base => w.1+w.2*w.2) := by funext w; simp [radius,pow_two]
  rw [he,dir,show fderiv ℝ (-(fun w : Base => w.1+w.2*w.2)) z = _ from hd.fderiv]
  simp
  ring

/-- If the angle had the wrong sign, take the offending point of least
radius. An extremum on the side contradicts transversality. -/
theorem orientation_pos (h : Shape g) (hz : z ∈ triangle) (he : side g z = 0) :
    0 < orientation g z := by
  have h₀ : side g (0,0) = 0 := by
    have hh := h.odd (0,0)
    simp [turn] at hh
    simp [side]; linarith
  have ht₀ : ((0,0) : Base) ∈ triangle := ⟨le_rfl,by norm_num⟩
  have hn := velocity_ne h ht₀ h₀
  have hf : ContDiff ℝ ∞ (side g) := contDiff_fst.add h.smooth
  have hr : ContDiff ℝ ∞ radius := contDiff_fst.add (contDiff_snd.pow 2)
  by_contra! hbad
  let S := triangle ∩ {w | side g w = 0} ∩ {w | orientation g w ≤ 0}
  have hs : IsCompact S := (triangle_compact.inter_right
    (isClosed_eq hf.continuous continuous_const)).inter_right
      (isClosed_le (orientation_cont h) continuous_const)
  obtain ⟨w,⟨⟨hw,hw'⟩,hw''⟩,hm⟩ := hs.exists_isMinOn ⟨z,⟨hz,he⟩,hbad⟩ hr.continuous.continuousOn
  change side g w = 0 at hw'
  change orientation g w ≤ 0 at hw''
  have hu := velocity_ne h hw hw'
  have hb : orientation g w < 0 := hw''.lt_of_ne (mul_ne_zero hn hu)
  have hq : 0 < w.1 := by
    rcases hw.1.eq_or_lt with hq | hq
    · have hy : w.2 = 0 := by
        by_contra hh
        apply h.pole w.2 (by linarith [hw.2]) hh
        rw [hq,show (w.1,w.2) = w by rfl]
        delta side at hw'
        linarith
      rw [show w = (0,0) from Prod.ext hq.symm hy,orientation] at hb
      exact False.elim (not_lt_of_ge (mul_self_nonneg _) hb)
    exact hq
  have hmax : ∀ᶠ u in 𝓝 w, side g u = 0 → (-radius) u ≤ (-radius) w := by
    filter_upwards [continuous_fst.continuousAt (Ioi_mem_nhds hq),
      (orientation_cont h).continuousAt (Iio_mem_nhds hb)] with u h₁ h₂ h₃
    apply neg_le_neg
    rcases le_total (radius u) 1 with h₄ | h₄
    · exact hm (show u ∈ S from ⟨⟨⟨h₁.le,h₄⟩,h₃⟩,(show orientation g u < 0 from h₂).le⟩)
    exact le_trans hw.2 h₄
  have hu' : dir ((velocity g w)⁻¹ • T w) (side g) w = 1 := by
    rw [dir,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hu
  obtain ⟨a,ha,_⟩ := contact (F := -radius) hf.contDiffAt hw' hu' hr.neg.contDiffAt hmax
  have hx : a * velocity g w = 0 := by
    rw [velocity,← ha,negative_radius]
    simp [T]
  have ha₀ := (mul_eq_zero.mp hx).resolve_right hu
  have hh := ha (1,0)
  norm_num [negative_radius,ha₀] at hh

theorem crossing {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (h : ∀ x ∈ Icc a b, f x = 0 → 0 < deriv f x)
    (ha : f a = 0) (hb : f b = 0) : ¬ a < b := by
  intro hab
  have hs (x : ℝ) (hx : x ∈ Icc a b) (he : f x = 0) :
      ∀ᶠ t in 𝓝[≠] x, 0 < f t / (t-x) := by
    have hp := h x hx he
    have hd : DifferentiableAt ℝ f x := differentiableAt_of_deriv_ne_zero hp.ne'
    simpa only [slope_def_field,he,sub_zero] using
      (hd.hasDerivAt.tendsto_slope.eventually (lt_mem_nhds hp))
  obtain ⟨x,hx,ht⟩ := ((show ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b from Ioo_mem_nhdsGT hab).and
    ((hs a ⟨le_rfl,hab.le⟩ ha).filter_mono (nhdsGT_le_nhdsNE a))).exists
  have hfx : 0 < f x := (div_pos_iff_of_pos_right (sub_pos.mpr hx.1)).mp ht
  obtain ⟨y,⟨hy,he⟩,hm⟩ :=
    ((isCompact_Icc (a := x) (b := b)).inter_right (isClosed_eq hf (continuous_const (y := 0))))
      |>.exists_isMinOn ⟨b,⟨hx.2.le,le_rfl⟩,hb⟩ continuous_id.continuousOn
  change f y = 0 at he
  have hxy : x < y := hy.1.lt_of_ne (fun h => hfx.ne' ((congrArg f h).trans he))
  obtain ⟨u,hu,hv⟩ := ((show ∀ᶠ u in 𝓝[<] y, u ∈ Ioo x y from Ioo_mem_nhdsLT hxy).and
    ((hs y ⟨(hx.1.trans hxy).le,hy.2⟩ he).filter_mono (nhdsLT_le_nhdsNE y))).exists
  have hfu : f u < 0 := by
    rcases div_pos_iff.mp hv with h | h
    · exact False.elim ((sub_neg.mpr hu.2).not_ge h.2.le)
    · exact h.1
  obtain ⟨w,hw,hw'⟩ :=
    intermediate_value_Ioo' hu.1.le hf.continuousOn (show 0 ∈ Ioo (f u) (f x) from ⟨hfu,hfx⟩)
  have hle : y ≤ w := hm (a := w) ⟨⟨hw.1.le,(hw.2.trans hu.2).le.trans hy.2⟩,hw'⟩
  exact (hw.2.trans hu.2).not_ge hle

def arc (r y : ℝ) : Base := (r-y^2,y)

theorem arc_d (h : Shape g) (r y : ℝ) :
    HasDerivAt (fun u => velocity g (0,0) * side g (arc r u)) (orientation g (arc r y)) y := by
  have hd : ContDiff ℝ ∞ (side g) := contDiff_fst.add h.smooth
  have hp : HasDerivAt (arc r) (T (arc r y)) y := by
    have ht := hasDerivAt_id' y
    simpa [arc,T] using! ((ht.fun_pow 2).const_sub r).prodMk ht
  exact ((hd.differentiable (by simp) (arc r y)).hasFDerivAt.comp_hasDerivAt y hp).const_mul _

theorem side_unique (h : Shape g) (hr : r ≤ 1) {x y : ℝ}
    (hx : side g (arc r x) = 0) (hx' : x^2 ≤ r)
    (hy : side g (arc r y) = 0) (hy' : y^2 ≤ r) : x = y := by
  let f := fun u => velocity g (0,0) * side g (arc r u)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun u => (arc_d h r u).continuousAt
  have hn : velocity g (0,0) ≠ 0 := by
    rw [velocity,side_d h]
    simpa [dir,T] using h.center
  have he (a b : ℝ) (ha : side g (arc r a) = 0) (ha' : a^2 ≤ r)
      (hb : side g (arc r b) = 0) (hb' : b^2 ≤ r) : ¬ a < b := by
    apply crossing hc _ (by simp [f,ha]) (by simp [f,hb])
    intro t ht hz
    have hsq : t^2 ≤ r := by
      rcases le_total t 0 with h₁ | h₁
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    rw [show deriv f t = _ from (arc_d h r t).deriv]
    exact orientation_pos h ⟨sub_nonneg.mpr hsq,by simpa [arc] using hr⟩
      ((mul_eq_zero.mp hz).resolve_left hn)
  exact le_antisymm (not_lt.mp (he y x hy hy' hx hx')) (not_lt.mp (he x y hx hx' hy hy'))

def gap (g : Scalar) (r y : ℝ) := r-y^2 - |g (arc r y)|

theorem gap_cont (h : Shape g) (r : ℝ) : Continuous (gap g r) := by
  have hc : Continuous (arc r) :=
    (continuous_const.sub (continuous_id.pow 2)).prodMk continuous_id
  exact (continuous_const.sub (continuous_id.pow 2)).sub (h.smooth.continuous.comp hc).abs

theorem gap_even (h : Shape g) (r y : ℝ) : gap g r (-y) = gap g r y := by
  rw [gap,gap,neg_sq,show arc r (-y) = turn (arc r y) by simp [arc,turn],h.odd,abs_neg]

theorem gap_root (h : Shape g) (hz : gap g r y = 0) :
    ∃ t, side g (arc r t) = 0 ∧ t^2 ≤ r ∧ |t| = |y| := by
  have hy := sub_eq_zero.mp hz
  have hs := sub_nonneg.mp (hy.symm ▸ abs_nonneg (g (arc r y)) : 0 ≤ r-y^2)
  rcases le_total (g (arc r y)) 0 with hv | hv
  · rw [abs_of_nonpos hv] at hy
    exact ⟨y,show r-y^2+g (arc r y) = 0 by linarith,hs,rfl⟩
  · rw [abs_of_nonneg hv] at hy
    refine ⟨-y,?_,by rwa [neg_sq],abs_neg _⟩
    change r-(-y)^2+g (arc r (-y)) = 0
    rw [neg_sq,show arc r (-y) = turn (arc r y) by simp [arc,turn],h.odd,hy,add_neg_cancel]

theorem gap_unique (h : Shape g) (hr : r ≤ 1) {x : ℝ}
    (hx : gap g r x = 0) (hy : gap g r y = 0) : |x| = |y| := by
  obtain ⟨u,hu,hu',he⟩ := gap_root h hx
  obtain ⟨v,hv,hv',he'⟩ := gap_root h hy
  rw [← he,← he',side_unique h hr hu hu' hv hv']

/-- At a positive squared radius r the domain cuts out a single interval,
strict in its interior. Each endpoint is a collapsed orbit. -/
theorem section_interval (h : Shape g) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ c ∈ Ioo 0 (Real.sqrt r), gap g r c = 0 ∧
      ∀ y : ℝ, (0 ≤ gap g r y ↔ |y| ≤ c) ∧ (0 < gap g r y ↔ |y| < c) := by
  have hp := Real.sqrt_pos.mpr hr.1
  have hz : 0 < gap g r 0 := by
    have h₀ : g (r,0) = 0 := by
      have hs := h.odd (r,0)
      simp [turn] at hs
      linarith
    simpa [gap,arc,h₀] using hr.1
  have hn : gap g r (Real.sqrt r) < 0 := by
    have ha := abs_pos.mpr (h.pole (Real.sqrt r) (by rw [Real.sq_sqrt hr.1.le]; exact hr.2) hp.ne')
    simpa [gap,arc,Real.sq_sqrt hr.1.le] using ha
  obtain ⟨c,hc',he⟩ := intermediate_value_Ioo' hp.le (gap_cont h r).continuousOn
    (show (0:ℝ) ∈ Ioo _ _ from ⟨hn,hz⟩)
  have hu (x : ℝ) (hx : 0 ≤ x) (hv : gap g r x = 0) : x = c := by
    simpa only [abs_of_nonneg hx,abs_of_pos hc'.1] using gap_unique h hr.2 hv he
  refine ⟨c,hc',he,?_⟩
  intro y
  have he' : gap g r |y| = gap g r y := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · rw [abs_of_nonpos hy,gap_even h]
  rw [← he']
  rcases lt_trichotomy |y| c with hl | hl | hl
  · have hy : 0 < gap g r |y| := by
      by_contra! hb
      obtain ⟨x,hx,hv⟩ := intermediate_value_Icc' (abs_nonneg y) (gap_cont h r).continuousOn
        (show 0 ∈ Icc _ _ from ⟨hb,hz.le⟩)
      exact (hx.2.trans_lt hl).ne (hu x hx.1 hv)
    exact ⟨iff_of_true hy.le hl.le,iff_of_true hy hl⟩
  · simp [hl,he]
  · have hy : gap g r |y| < 0 := by
      by_contra! hb
      have hh : |y| ≤ Real.sqrt r := by
        apply Real.le_sqrt_of_sq_le
        delta gap at hb
        linarith [abs_nonneg (g (arc r |y|))]
      obtain ⟨x,hx,hv⟩ := intermediate_value_Icc' hh (gap_cont h r).continuousOn
        (show 0 ∈ Icc _ _ from ⟨hn.le,hb⟩)
      exact (hl.trans_le hx.1).ne (hu x ((abs_nonneg _).trans hx.1) hv).symm
    exact ⟨iff_of_false hy.not_ge hl.not_ge,iff_of_false hy.le.not_gt hl.le.not_gt⟩
end Submission.Obl.Clifford__closedOfPhysicalEstimates.Cap
