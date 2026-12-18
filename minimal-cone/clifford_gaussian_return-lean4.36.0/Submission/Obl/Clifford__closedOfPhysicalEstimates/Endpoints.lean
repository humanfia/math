import Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
import Submission.Obl.Clifford__closedOfPhysicalEstimates.Intrinsic

/-! # Quantitative control of the endpoints

Use straight chords in the (r,y) plane to compare the two endpoints.
Every contact is physical since y² ≤ r is convex. Consequently the
Lipschitz constant requires derivative bounds only on actual sides. -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordGraph
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch

open Cap (arc radius)
variable {g : Scalar} {s r y : ℝ} {z : Base}

structure Oriented (g : Scalar) (s : ℝ) : Prop where
  shape : Shape g
  sign : |s| = 1
  up : 0 < s * fderiv ℝ g (0,0) (0,1)

theorem orient (h : Shape g) : ∃ s : ℝ, Oriented g s := by
  rcases h.center.lt_or_gt with he | he
  · exact ⟨-1,h,by norm_num,by simpa⟩
  · exact ⟨1,h,abs_one,by simpa⟩

theorem Oriented.change (h : Oriented g s) : Shape ((-s) • g) := by
  have hn : -s ≠ 0 := neg_ne_zero.mpr (abs_pos.mp (by rw [h.sign]; norm_num))
  have he (z : Base) : |((-s) • g) z| = |g z| := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_neg,h.sign,one_mul]
  have hd (z v : Base) : fderiv ℝ ((-s) • g) z v = (-s)*fderiv ℝ g z v := by
    rw [((h.shape.smooth.differentiable (by simp) z).hasFDerivAt.const_smul (-s)).fderiv]
    rfl
  refine ⟨contDiff_const.smul h.shape.smooth,?_,?_,?_,?_⟩
  · intro z
    rw [Pi.smul_apply,h.shape.odd,smul_neg]
    rfl
  · rw [hd]
    exact mul_ne_zero hn h.shape.center
  · intro t ht hne
    exact mul_ne_zero hn (h.shape.pole _ ht hne)
  · intro z hz hq hb
    rw [he] at hb
    rw [hd,Pi.smul_apply,smul_eq_mul,mul_left_comm (2*z.2),← mul_add]
    exact mul_ne_zero hn (h.shape.side z ⟨hb.le,hz.2⟩ hq hb)

theorem Oriented.velocity (h : Oriented g s) (r y : ℝ) :
    Cap.velocity ((-s) • g) (arc r y) = -speed g s r y := by
  rw [Cap.velocity,Cap.side_d h.change,Submission.Lib.CliffordJacobi.dir,
    ((h.shape.smooth.differentiable (by simp) _).hasFDerivAt.const_smul (-s)).fderiv]
  change -2*y + (-s)*fderiv ℝ g (arc r y) (-2*y,1) = _
  rw [speed]
  ring

theorem Oriented.out (h : Oriented g s) (hr : r ≤ 1) (hy : y^2 ≤ r)
    (he : height g s r y = 0) : 0 < speed g s r y := by
  have ht : arc r y ∈ Peak.triangle :=
    ⟨sub_nonneg.mpr hy,by simpa [arc] using hr⟩
  have hs : Cap.side ((-s) • g) (arc r y) = 0 := by
    change r-y^2 + (-s)*g (arc r y) = 0
    unfold height at he
    linarith
  have hv := Cap.orientation_pos h.change ht hs
  have hv₀ : Cap.velocity ((-s) • g) (0,0) < 0 := by
    have h₀ := h.velocity 0 0
    simpa [speed,arc] using (h₀.trans_lt (neg_neg_of_pos (show 0 < speed g s 0 0 by simpa [speed,arc] using h.up)))
  rw [Cap.orientation,h.velocity r y] at hv
  exact neg_neg_iff_pos.mp (neg_of_mul_pos_right hv hv₀.le)

theorem Oriented.root (h : Oriented g s) (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c^2 ≤ r ∧ height g s r c = 0 ∧
      ∀ t : ℝ, (|g (arc r t)| ≤ r-t^2 ↔ |t| ≤ c) := by
  rcases hr.1.eq_or_lt with h₀|h₀
  · subst r
    have he := Stability.origin (a := g) ⟨h.shape.smooth,h.shape.odd⟩
    refine ⟨0,le_rfl,by norm_num,by simp [height,arc,he],fun t => ⟨?_,?_⟩⟩
    · intro hh
      have ht : t = 0 := by nlinarith only [hh,abs_nonneg (g (arc 0 t))]
      simp [ht]
    · intro ht
      simp [abs_nonpos_iff.mp ht,arc,he]
  obtain ⟨c,hc,he,hc'⟩ := Cap.section_interval h.shape ⟨h₀,hr.2⟩
  have he' : Cap.gap ((-s) • g) r c = 0 := by
    simpa [Cap.gap,abs_mul,h.sign] using he
  obtain ⟨t,ht,ht',ht''⟩ := Cap.gap_root h.change he'
  rw [abs_of_pos hc.1] at ht''
  have hh : height g s r t = 0 := by
    change r-t^2 + (-s)*g (arc r t) = 0 at ht
    unfold height
    linarith
  have hn : 0 ≤ t := by
    by_contra! ht₀
    have hv := h.out hr.2 ht' hh
    have hs : ∀ᶠ x in 𝓝[≠] t, 0 < height g s r x / (x-t) := by
      simpa only [slope_def_field,hh,sub_zero] using
        ((height_d h.shape.smooth s r t).tendsto_slope.eventually (lt_mem_nhds hv))
    obtain ⟨x,hx,hv'⟩ := ((show ∀ᶠ x in 𝓝[>] t, x ∈ Ioo t 0 from Ioo_mem_nhdsGT ht₀).and
      (hs.filter_mono (nhdsGT_le_nhdsNE t))).exists
    have hm := (div_pos_iff_of_pos_right (sub_pos.mpr hx.1)).mp hv'
    have hx' : |x| ≤ c := by rw [← ht'',abs_of_neg hx.2,abs_of_neg ht₀]; linarith [hx.1]
    have hg := (hc' x).1.mpr hx'
    have hb := le_abs_self (s * g (arc r x))
    rw [abs_mul,h.sign,one_mul] at hb
    unfold height at hm
    unfold Cap.gap at hg
    linarith only [hb,hm,hg]
  rw [abs_of_nonneg hn] at ht''
  subst c
  exact ⟨t,hn,ht',hh,fun x => sub_nonneg.symm.trans (hc' x).1⟩

def radial (g : Scalar) (s r y : ℝ) := s * fderiv ℝ g (arc r y) (1,0) - 1
def seg (a b t : ℝ) := a + t*(b-a)

theorem seg_d (a b t : ℝ) : HasDerivAt (seg a b) (b-a) t := by
  simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (b-a)).const_add a

theorem height_seg (hg : ContDiff ℝ ∞ g) (s r u y v t : ℝ) :
    HasDerivAt (fun p => height g s (seg r u p) (seg y v p))
      (radial g s (seg r u t) (seg y v t) * (u-r) + speed g s (seg r u t) (seg y v t) * (v-y)) t := by
  let R := seg r u t
  let Y := seg y v t
  have hq := (seg_d r u t).sub ((seg_d y v t).fun_pow 2)
  have hd := (((hg.differentiable (by simp) (arc R Y)).hasFDerivAt.comp_hasDerivAt t
    (hq.prodMk (seg_d y v t))).const_mul s).sub hq
  have he : ((u-r- (2:ℕ) * seg y v t ^ (2-1) * (v-y),v-y) : Base) =
      (u-r) • ((1,0) : Base) + (v-y) • ((-2*Y,1) : Base) := by
    ext <;> norm_num [Y]; ring
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hd
  convert hd using 1
  · rfl
  unfold radial speed
  dsimp [R,Y]
  ring

variable {M δ : ℝ}

structure Control (g : Scalar) (s M δ : ℝ) : Prop extends Oriented g s where
  bound : 0 ≤ M
  pos : 0 < δ
  estimates : ∀ r y : ℝ, r ≤ 1 → y^2 ≤ r → height g s r y = 0 →
    |radial g s r y| ≤ M ∧ δ ≤ speed g s r y

theorem Control.chord (h : Control g s M δ)
    {r u y v : ℝ} (hr : r ≤ 1) (hu : u ≤ 1)
    (hy : y^2 ≤ r) (hv : v^2 ≤ u)
    (he : height g s r y = 0) (hf : height g s u v = 0) :
    δ * (v-y) ≤ M * |u-r| := by
  by_contra! hb
  have hp : 0 < v-y := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg h.bound (abs_nonneg _)) hb) h.pos.le
  let F := fun t => height g s (seg r u t) (seg y v t)
  have hc : Continuous F := continuous_iff_continuousAt.mpr
    fun t => (height_seg h.shape.smooth s r u y v t).continuousAt
  refine Cap.crossing hc ?_ (by simpa [F,seg] using he) (by simpa [F,seg] using hf)
    (show (0:ℝ) < 1 from zero_lt_one)
  intro t ht ht'
  have ht₁ : seg r u t ≤ 1 := by
    unfold seg
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hr),
      mul_nonneg ht.1 (sub_nonneg.mpr hu)]
  have ht₂ : (seg y v t)^2 ≤ seg r u t := by
    have hnn := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (v-y))
    unfold seg
    linarith only [hnn,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy),
      mul_nonneg ht.1 (sub_nonneg.mpr hv)]
  obtain ⟨h₁,h₂⟩ := h.estimates _ _ ht₁ ht₂ ht'
  have hl := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (u-r))
  rw [← abs_mul] at hl
  rw [show deriv F t = _ from (height_seg h.shape.smooth s r u y v t).deriv]
  linarith only [(abs_le.mp hl).1,mul_le_mul_of_nonneg_right h₂ hp.le,hb]

theorem Control.endpoints (h : Control g s M δ) :
    ∃ c : Endpoints, Data g s c ∧ region c = domain g ∧
      (∀ r ∈ Icc (0:ℝ) 1, (c r)^2 ≤ r ∧ δ ≤ speed g s r (c r)) ∧
      LipschitzOnWith (Real.toNNReal (M / δ)) c (Icc 0 1) := by
  choose! a ha hb he hdom using fun r : ℝ => h.toOriented.root (r := r)
  have hl : LipschitzOnWith (Real.toNNReal (M / δ)) a (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro r hr u hu
    rw [Real.coe_toNNReal _ (div_nonneg h.bound h.pos.le),Real.dist_eq,Real.dist_eq,
      div_mul_eq_mul_div,le_div_iff₀ h.pos,mul_comm _ δ]
    have h₁ := h.chord hu.2 hr.2 (hb u hu) (hb r hr) (he u hu) (he r hr)
    have h₂ := h.chord hr.2 hu.2 (hb r hr) (hb u hu) (he r hr) (he u hu)
    rw [abs_sub_comm] at h₂
    rcases le_total (a u) (a r) with hh|hh
    · rwa [abs_of_nonneg (sub_nonneg.mpr hh)]
    · rwa [abs_sub_comm (a r),abs_of_nonneg (sub_nonneg.mpr hh)]
  let p (r : ℝ) := max 0 (min r 1)
  have hp (r : ℝ) : p r ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have hq (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : p r = r := by
    simp [p,min_eq_left hr.2,max_eq_right hr.1]
  let c := a ∘ p
  have hc : Continuous c := hl.continuousOn.comp_continuous (by unfold p; fun_prop) hp
  have heq : EqOn c a (Icc 0 1) := fun r hr => congrArg a (hq r hr)
  have hd : region c = domain g := by
    ext z
    have hh (hr : radius z ∈ Icc (0:ℝ) 1) : |g z| ≤ z.1 ↔ |z.2| ≤ c (radius z) := by
      rw [heq hr]
      simpa [arc,radius] using hdom (radius z) hr z.2
    exact ⟨fun hw => ⟨(hh hw.1).mpr hw.2,hw.1.2⟩,fun hw => by
      have hr : radius z ∈ Icc (0:ℝ) 1 :=
        ⟨add_nonneg ((abs_nonneg _).trans hw.1) (sq_nonneg _),hw.2⟩
      exact ⟨hr,(hh hr).mp hw.1⟩⟩
  refine ⟨c,⟨⟨h.shape.smooth,h.shape.odd⟩,h.sign,hc,?_,hd.subset,?_,?_⟩,
    hd,?_,?_⟩
  · intro r hr
    rw [heq hr]
    exact ha r hr
  · intro r hr
    rw [heq hr]
    exact he r hr
  · intro r hr
    rw [heq hr]
    exact h.out hr.2 (hb r hr) (he r hr)
  · intro r hr
    rw [heq hr]
    exact ⟨hb r hr,(h.estimates r _ hr.2 (hb r hr) (he r hr)).2⟩
  · rw [lipschitzOnWith_iff_dist_le_mul] at hl ⊢
    intro r hr u hu
    rw [heq hr,heq hu]
    exact hl _ hr _ hu

theorem Oriented.control (h : Oriented g s) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hb : ∀ z ∈ domain g, ‖fderiv ℝ g z‖ ≤ M)
    (hd : ∀ z ∈ domain g, g z = s*z.1 → δ ≤ |fderiv ℝ g z (-2*z.2,1) + 2*s*z.2|) :
    Control g s (M+1) δ := by
  refine ⟨h,by positivity,hδ,fun r y hr hy he => ?_⟩
  have hs : s*s = 1 := by rw [← sq,← sq_abs,h.sign,one_pow]
  have hv := sub_eq_zero.mp he
  have he' : g (arc r y) = s*(r-y^2) := by rw [← hv,← mul_assoc,hs,one_mul]
  have hm : arc r y ∈ domain g := by
    constructor
    · rw [he',abs_mul,h.sign,one_mul,abs_of_nonneg (sub_nonneg.mpr hy)]
      exact le_rfl
    · simpa [arc] using hr
  constructor
  · unfold radial
    apply le_trans (abs_sub _ _)
    rw [abs_one,abs_mul,h.sign,one_mul]
    have h₁ := (fderiv ℝ g (arc r y)).le_of_opNorm_le (hb _ hm) (1,0)
    exact add_le_add_left (by simpa using h₁) 1
  · rw [← abs_of_pos (h.out hr hy he)]
    have hh := hd _ hm he'
    have hf : speed g s r y = s * (fderiv ℝ g (arc r y) (-2*y,1) + 2*s*y) := by
      rw [speed]
      linear_combination (-2*y) * hs
    rw [hf,abs_mul,h.sign,one_mul]
    exact hh

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
