import Mathlib
import Submission.Lib.CliffordGauge

/-! # Inverse function data for the tube on the zero section

Adapted from: here:o003
The final linear algebra uses the same finite dimensional argument as
`invertible` in Clifford__radialParametrizations/Inverse.lean.

The augmented ambient map adds the two section constraints as output
coordinates. Its inverse near the compact zero section can be restricted
to recover the base point, tube parameter and dilation factor. The idea
for this map and the transverse identity is due to x0007 on o002.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section

namespace Submission.Obl.Clifford__interiorJetBounds.Frame
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge Submission.Lib.CliffordReturn

variable {H : Profile} {q : Point}

def level (p : Point) := dot p.1 p.1 + p.2

def base (H : Profile) := {p ∈ unitSection | H p = 0}

def tau (p : Point) := Real.smoothTransition (2 * p.2 - 1)
def den (p : Point) := dot p.1 p.1 + tau p
def coeff (H : Profile) (p : Point) := (den p)⁻¹ * dot p.1 (gx H p)
def normal (H : Profile) (p : Point) := gx H p - coeff H p • p.1

theorem smooth_level : ContDiff ℝ ∞ level := by
  delta level dot
  fun_prop

theorem compact_section : IsCompact unitSection := by
  have hc := smooth_level.continuous
  refine ((isCompact_closedBall (0 : X) 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_eq hc continuous_const)) ?_
  rintro ⟨x,s⟩ ⟨hs,he⟩
  change dot x x + s = 1 at he
  change 0 ≤ s at hs
  change x ∈ Metric.closedBall (0:X) 1 ∧ s ∈ Icc (0:ℝ) 1
  rw [Metric.mem_closedBall, dist_zero_right]
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_,hs,by linarith [dot_nonneg x]⟩
  intro i
  have hi : x i * x i ≤ dot x x :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
  nlinarith

theorem section_ne (hp : q ∈ unitSection) : q ≠ 0 := by
  rintro rfl
  have h : dot (0:X) 0 + 0 = 1 := hp.2
  simp [dot_def] at h

theorem compact_base (hh : Admissible H) : IsCompact (base H) :=
  compact_section.of_isClosed_subset
    (compact_section.isClosed.isClosed_eq
      (hh.smooth.continuousOn.mono (fun _ hp => section_ne hp)) continuousOn_const)
    (fun _ hp => hp.1)

theorem den_pos (hq : q ∈ unitSection) : 0 < den q := by
  by_cases hx : q.1 = 0
  · have he : dot q.1 q.1 + q.2 = 1 := hq.2
    rw [(dot_eq_zero _).mpr hx, zero_add] at he
    delta den tau
    rw [(dot_eq_zero _).mpr hx, he, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  exact add_pos_of_pos_of_nonneg
    ((dot_nonneg q.1).lt_of_ne (Ne.symm (mt (dot_eq_zero _).mp hx)))
    (Real.smoothTransition.nonneg _)

theorem dot_comm (x y : X) : dot x y = dot y x := by
  simp [dot_def, mul_comm]

theorem normal_ne (hh : Admissible H) (ht : Transverse H) (hq : q ∈ base H) :
    normal H q ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp h
  by_cases hx : q.1 = 0
  · rw [hx, smul_zero] at e
    exact (hh.regular q hq.1.1 (section_ne hq.1) hq.2).ne' ((dot_eq_zero _).mpr e)
  obtain ⟨v,hv,hd⟩ := ht q.1 q.2 hq.1.1 hx hq.2
  apply hd
  change fderiv ℝ H q (v,0) = 0
  rw [fderiv_dot,e,dot_right,dot_comm v,hv,mul_zero]

theorem dot_normal (hq : q ∈ unitSection) :
    dot q.1 (normal H q) = coeff H q * tau q := by
  have he : gx H q = normal H q + coeff H q • q.1 := (sub_add_cancel _ _).symm
  have h : den q * coeff H q = dot q.1 (gx H q) := by
    delta coeff
    rw [← mul_assoc, mul_inv_cancel₀ (den_pos hq).ne', one_mul]
  rw [he,dot_add_right,dot_right] at h
  delta den at h
  linarith

theorem transverse (hh : Admissible H) (ht : Transverse H) (hq : q ∈ base H) :
    0 < fderiv ℝ H q (normal H q,0) := by
  have he : gx H q = normal H q + coeff H q • q.1 := (sub_add_cancel _ _).symm
  have hp := (dot_nonneg (normal H q)).lt_of_ne
    (Ne.symm (mt (dot_eq_zero _).mp (normal_ne hh ht hq)))
  have htau : 0 ≤ tau q := Real.smoothTransition.nonneg _
  rw [fderiv_dot,he,dot_add_right,dot_right,dot_comm (normal H q) q.1,dot_normal hq.1,← mul_assoc]
  exact add_pos_of_pos_of_nonneg hp (mul_nonneg (mul_self_nonneg _) htau)

set_option maxHeartbeats 500000 in
theorem smooth_tube {r : ℝ} (hh : Admissible H) (hne : q ≠ 0) (hpos : 0 < den q) :
    ContDiffAt ℝ ∞ (fun p : Point × ℝ => tube H p.1 p.2) (q,r) := by
  have hs : ContDiffAt ℝ ∞ H q :=
    hh.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hne)
  have hg : ContDiffAt ℝ ∞ (gx H) q :=
    contDiffAt_pi.mpr fun _ => (deriv_smooth hs).clm_apply contDiffAt_const
  have ht : ContDiffAt ℝ ∞ tau q :=
    Real.smoothTransition.contDiffAt.comp _ (by fun_prop)
  have hd : ContDiffAt ℝ ∞ den q := by
    exact (show ContDiffAt ℝ ∞ (fun p : Point => dot p.1 p.1) q by delta dot; fun_prop).add ht
  have hi := hd.inv hpos.ne'
  have dp : ContDiff ℝ ∞ (fun z : X × X => dot z.1 z.2) := by delta dot; fun_prop
  have hc : ContDiffAt ℝ ∞ (coeff H) q := by
    exact hi.mul (dp.contDiffAt.comp (f := fun p : Point => (p.1, gx H p)) q (contDiffAt_fst.prodMk hg))
  have hv : ContDiffAt ℝ ∞ (normal H) q := hg.sub (hc.smul contDiffAt_fst)
  have hh' := hv.comp (f := Prod.fst) (q,r) contDiffAt_fst
  have hdot : ContDiffAt ℝ ∞ (fun p : Point × ℝ => dot (normal H p.1) (normal H p.1)) (q,r) :=
    dp.contDiffAt.comp (f := fun p : Point × ℝ => (normal H p.1, normal H p.1)) _ (hh'.prodMk hh')
  have hden : 0 < 1 + (den q)⁻¹ * r^2 * dot (normal H q) (normal H q) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg (inv_pos.mpr hpos).le (sq_nonneg _)) (dot_nonneg _))
  have hsq := (contDiffAt_const (c := (1:ℝ)) |>.add
    (((hi.comp (f := Prod.fst) (q,r) contDiffAt_fst).mul (contDiffAt_snd.pow 2)).mul hdot)).sqrt hden.ne'
  exact ((hsq.inv (Real.sqrt_pos.mpr hden).ne').smul
    (contDiffAt_fst.fst.add (contDiffAt_snd.smul hh'))).prodMk contDiffAt_fst.snd

theorem tube_zero (H : Profile) (q : Point) : tube H q 0 = q := by
  change ((Real.sqrt (1 + (den q)⁻¹ * (0:ℝ)^2 * dot (normal H q) (normal H q)))⁻¹ •
    (q.1 + (0:ℝ) • normal H q), q.2) = q
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,Real.sqrt_one,
    inv_one,zero_smul,one_smul,Prod.mk.eta]

theorem tube_deriv (H : Profile) (q : Point) :
    HasDerivAt (tube H q) (normal H q,0) 0 := by
  let v := normal H q
  have d := hasDerivAt_id' (0:ℝ)
  have ds : HasDerivAt (fun r : ℝ => 1 + (den q)⁻¹ * r^2 * dot v v) 0 0 := by
    simpa using ((((d.pow 2).const_mul (den q)⁻¹).mul_const (dot v v)).const_add 1)
  have da : HasDerivAt (fun r : ℝ => (Real.sqrt (1 + (den q)⁻¹ * r^2 * dot v v))⁻¹) 0 0 := by
    have hr := (ds.sqrt (by simp)).inv (by simp)
    simp at hr
    exact hr
  have dt : HasDerivAt (fun r : ℝ => q.1 + r • v) v 0 := by
    simpa using (d.smul_const v).const_add q.1
  have he := (da.smul dt).prodMk (hasDerivAt_const (0:ℝ) q.2)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, Real.sqrt_one,
    inv_one, one_smul, zero_smul] at he
  exact he

theorem deriv_pos (hh : Admissible H) (ht : Transverse H) (hq : q ∈ base H) :
    0 < deriv (fun r => H (tube H q r)) 0 := by
  have hd : HasFDerivAt H (fderiv ℝ H q) (tube H q 0) := by
    rw [tube_zero]
    exact ((hh.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds
      (section_ne hq.1))).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp_hasDerivAt 0 (tube_deriv H q)).deriv.symm ▸ transverse hh ht hq

def dilate (a : ℝ) (q : Point) : Point := (a • q.1, a^2 * q.2)
def radial (q : Point) : Point := (q.1, 2*q.2)

theorem dilate_one (q : Point) : dilate 1 q = q := by
  delta dilate
  simp

theorem dilate_deriv (q : Point) :
    HasDerivAt (fun a => dilate a q) (radial q) 1 := by
  have d := hasDerivAt_id' (1 : ℝ)
  delta radial dilate
  simpa using (d.smul_const q.1).prodMk ((d.pow 2).mul_const q.2)

theorem level_deriv (hq : q ∈ unitSection) :
    fderiv ℝ level q (radial q) = 2 := by
  have hl : HasFDerivAt level (fderiv ℝ level q) (dilate 1 q) := by
    rw [dilate_one]
    exact (smooth_level.differentiable (by simp) q).hasFDerivAt
  have he : (level ∘ fun a => dilate a q) = fun a : ℝ => a^2 := by
    funext a
    change dot (a • q.1) (a • q.1) + a ^ 2 * q.2 = _
    rw [dot_left,dot_right,← mul_assoc,← sq,← mul_add,hq.2,mul_one]
  have hd := hl.comp_hasDerivAt (f := fun a => dilate a q) 1 (dilate_deriv q)
  rw [he] at hd
  simpa using hd.unique ((hasDerivAt_id' (1:ℝ)).pow 2)

theorem radial_ker (hh : Admissible H) (hq : q ∈ base H) :
    fderiv ℝ H q (radial q) = 0 := by
  have hl : HasFDerivAt H (fderiv ℝ H q) (dilate 1 q) := by
    rw [dilate_one]
    exact ((hh.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds
      (section_ne hq.1))).differentiableAt (by simp)).hasFDerivAt
  have he : (H ∘ fun a => dilate a q) =ᶠ[𝓝 (1:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with a ha
    exact (hh.homog q.1 q.2 hq.1.1 a ha).trans (by rw [Prod.mk.eta,hq.2,mul_zero])
  exact (hl.comp_hasDerivAt (f := fun a => dilate a q) 1 (dilate_deriv q)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

abbrev Domain := Point × ℝ × ℝ

def frame (H : Profile) (u : Domain) : Domain :=
  (dilate u.2.2 (tube H u.1 u.2.1), H u.1, level u.1)

def core (H : Profile) : Set Domain := base H ×ˢ {(0,1)}

theorem compact_core (hh : Admissible H) : IsCompact (core H) :=
  (compact_base hh).prod isCompact_singleton

theorem frame_core {p : Domain} (hp : p ∈ core H) : frame H p = (p.1,0,1) := by
  rcases p with ⟨q,t⟩
  have h : t = (0,1) := hp.2
  subst t
  exact Prod.ext ((dilate_one _).trans (tube_zero H q)) (Prod.ext hp.1.2 hp.1.1.2)

theorem inj_core (H : Profile) : InjOn (frame H) (core H) := by
  intro p hp z hz e
  rw [frame_core hp,frame_core hz] at e
  have he := congrArg (fun u : Domain => u.1) e
  exact Prod.ext he
    ((show p.2 = (0,1) from hp.2).trans (show z.2 = (0,1) from hz.2).symm)

theorem smooth_frame (hh : Admissible H) :
    ∀ᶠ p in 𝓝ˢ (core H), ContDiffAt ℝ ∞ (frame H) p := by
  rw [eventually_nhdsSet_iff_forall]
  intro p hp
  have hd : Continuous den := by
    delta den dot tau
    have := Real.smoothTransition.continuous
    fun_prop
  filter_upwards [continuousAt_fst.eventually (isOpen_compl_singleton.mem_nhds
    (section_ne hp.1.1)), (hd.comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (den_pos hp.1.1))] with z hz hden
  have h₁ := (smooth_tube (r := z.2.1) hh hz hden).comp
    (f := fun u : Domain => (u.1,u.2.1)) z (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have h₂ := hh.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hz)
  exact ((contDiffAt_snd.snd.smul h₁.fst).prodMk
    ((contDiffAt_snd.snd.pow 2).mul h₁.snd)).prodMk
    ((h₂.comp z contDiffAt_fst).prodMk (smooth_level.contDiffAt.comp z contDiffAt_fst))

variable {L : Domain →L[ℝ] Domain}

theorem frame_diff_base (hh : Admissible H) (hq : q ∈ base H)
    (hL : HasFDerivAt (frame H) L (q,0,1)) (v : Point) :
    L (v,0,0) = (v, fderiv ℝ H q v, fderiv ℝ level q v) := by
  have d : HasFDerivAt (fun p : Point => (p,(0:ℝ),(1:ℝ))) _
      q := (hasFDerivAt_id (𝕜 := ℝ) q).prodMk (hasFDerivAt_const ((0,1):ℝ × ℝ) q)
  have h := hL.comp (f := fun p : Point => (p,0,1)) q d
  have he : frame H ∘ (fun p : Point => (p,(0:ℝ),(1:ℝ))) =
      fun p => (p,H p,level p) := by
    funext p
    exact Prod.ext ((dilate_one _).trans (tube_zero H p)) rfl
  rw [he] at h
  have dh := ((hh.smooth.contDiffAt (isOpen_compl_singleton.mem_nhds
      (section_ne hq.1))).differentiableAt (by simp)).hasFDerivAt
  have h' := h.unique ((hasFDerivAt_id (𝕜 := ℝ) q).prodMk
    (dh.prodMk (smooth_level.differentiable (by simp) q).hasFDerivAt))
  exact DFunLike.congr_fun h' v

theorem frame_diff_normal (hL : HasFDerivAt (frame H) L (q,0,1)) :
    L (0,1,0) = ((normal H q,0),0,0) := by
  have d := (hasDerivAt_const (0:ℝ) q).prodMk
    ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (1:ℝ)))
  have h := hL.comp_hasDerivAt (f := fun t => (q,t,1)) 0 d
  have he : frame H ∘ (fun t => (q,t,1)) = fun t => (tube H q t,H q,level q) := by
    funext t
    exact Prod.ext (dilate_one _) rfl
  rw [he] at h
  exact h.unique ((tube_deriv H q).prodMk (hasDerivAt_const _ _))

theorem frame_diff_radial (hL : HasFDerivAt (frame H) L (q,0,1)) :
    L (0,0,1) = (radial q,0,0) := by
  have d := (hasDerivAt_const (1:ℝ) q).prodMk
    ((hasDerivAt_const (1:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (1:ℝ)))
  have h := hL.comp_hasDerivAt (f := fun a => (q,0,a)) 1 d
  have he : frame H ∘ (fun a => (q,0,a)) = fun a => (dilate a q,H q,level q) := by
    funext a
    exact Prod.ext (congrArg (dilate a) (tube_zero H q)) rfl
  rw [he] at h
  exact h.unique ((dilate_deriv q).prodMk (hasDerivAt_const _ _))

theorem frame_ker (hh : Admissible H) (ht : Transverse H) (hq : q ∈ base H)
    (hL : HasFDerivAt (frame H) L (q,0,1)) {u : Domain} (hu : L u = 0) : u = 0 := by
  rcases u with ⟨v,r,a⟩
  have e : (v,r,a) = (v,0,0) + r • ((0,1,0) : Domain) + a • ((0,0,1) : Domain) := by
    simp [Prod.smul_mk, Prod.mk_add_mk]
  rw [e, map_add, map_add, map_smul, map_smul, frame_diff_base hh hq hL,
    frame_diff_normal hL, frame_diff_radial hL] at hu
  have he : v + r • ((normal H q,0):Point) + a • radial q = 0 :=
    congrArg Prod.fst hu
  have hz := congrArg Prod.snd hu
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, Prod.mk_zero_zero,
    smul_zero, add_zero] at hz
  have h₁ : fderiv ℝ H q v = 0 := congrArg Prod.fst hz
  have h₂ : fderiv ℝ level q v = 0 := congrArg Prod.snd hz
  have hn := congrArg (fderiv ℝ H q) he
  rw [map_add, map_add, map_smul, map_smul, h₁, radial_ker hh hq, smul_zero,
    zero_add, add_zero, map_zero, smul_eq_mul] at hn
  have hr := (mul_eq_zero.mp hn).resolve_right (transverse hh ht hq).ne'
  subst r
  rw [zero_smul, add_zero] at he
  have hs := congrArg (fderiv ℝ level q) he
  rw [map_add, map_smul, h₂, level_deriv hq.1, zero_add, map_zero, smul_eq_mul] at hs
  have ha : a = 0 := by linarith
  subst a
  rw [zero_smul, add_zero] at he
  rw [he]
  rfl

/-- The augmented frame has invertible differential on the compact
core, as required by the inverse function theorem. -/
theorem frame_invertible (hh : Admissible H) (ht : Transverse H) (p : Domain) (hp : p ∈ core H) :
    (fderiv ℝ (frame H) p).IsInvertible := by
  rcases p with ⟨q,t⟩
  have h : t = (0,1) := hp.2
  subst t
  have hd := ((smooth_frame hh).self_of_nhdsSet _ hp).differentiableAt (by simp)
  let L := fderiv ℝ (frame H) (q,0,1)
  have hin : Function.Injective L := by
    intro x y he
    exact sub_eq_zero.mp (frame_ker hh ht hp.1 hd.hasFDerivAt
      ((map_sub L x y).trans (sub_eq_zero.mpr he)))
  have hsur : Function.Surjective L.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hin
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hin)
    (LinearMap.range_eq_top.mpr hsur), rfl⟩

end Submission.Obl.Clifford__interiorJetBounds.Frame
