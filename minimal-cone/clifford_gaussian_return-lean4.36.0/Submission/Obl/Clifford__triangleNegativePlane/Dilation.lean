import Submission.Obl.Clifford__triangleKernelEnergy.KernelEnergy

open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy

open Submission.Obl.Clifford__triangleKernelEnergy
open Submission.Lib.CliffordTriangle.Triangle
open Submission.Lib.CliffordTriangle.Cylinder hiding strip pair
noncomputable section
namespace Submission.Obl.Clifford__triangleNegativePlane
set_option autoImplicit false

variable {A F W Y g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-! The exact radial change rescales r/(1-r) by 1+2s.  The transformed
second order coefficients are unchanged, and only the drift changes.
Compare this path to the straight line used in the definition of the Hessian. -/

def rate (A : Function2) (p : Point) := amp A p + 2 * p.1 * dr (amp A) p

def dilation (A : Function2) (p : Point) := (1 - p.1) * rate A p

theorem rate_smooth (h : Data A) : ContDiff ℝ ∞ (rate A) :=
  (amp_smooth h).add ((contDiff_const.mul contDiff_fst).mul (dr_smooth (amp_smooth h)))

theorem dilation_smooth (h : Data A) : ContDiff ℝ ∞ (dilation A) :=
  (contDiff_const.sub contDiff_fst).mul (rate_smooth h)

theorem dilation_even (h : Data A) (r z : ℝ) : dilation A (r,-z) = dilation A (r,z) := by
  have hv (r z : ℝ) : amp A (r,-z) = amp A (r,z) := by simp only [amp, mul_neg, h.even]
  have hd (z : ℝ) := Euler.dR ((amp_smooth h).differentiable (by simp) (r,z))
  have hl := hd (-z)
  simp only [hv] at hl
  simp only [dilation,rate,hv,hl.unique (hd z)]

theorem dilation_variation (h : Data A) (hp : p ∈ strip) :
    variation (dilation A) p = Euler.speedR p.1 * dr (shape A) p := by
  have e := congrArg (fun v : Space => v.2.2.1) (vel_eq (amp_smooth h) hp.1.1)
  change Real.sqrt p.1 * (1-p.1) * rate A p = _ at e
  rw [variation,dilation,← mul_assoc]
  exact e

theorem rate_eq (h : Data A) (hp : p ∈ strip) :
    Real.sqrt p.1 * rate A p = 2 * p.1 * dr (shape A) p := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hp.1.2.ne')
  have hd := dilation_variation h hp
  dsimp only [variation,dilation,Euler.speedR] at hd
  linear_combination hd

def radius (s r : ℝ) := (1 + 2*s) * r / (1 + 2*s*r)
def changeR (s : ℝ) (p : Point) := (radius s p.1, p.2)
def shiftedShape (A : Function2) (s : ℝ) (p : Point) := shape A (changeR s p)

theorem radius_zero (r : ℝ) : radius 0 r = r := by simp [radius]

theorem changeR_zero (p : Point) : changeR 0 p = p := by simp [changeR, radius_zero]

theorem radius_deriv (r : ℝ) : HasDerivAt (fun s => radius s r) (Euler.speedR r) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).const_mul 2
  refine (((h.const_add 1).mul_const r).fun_div ((h.mul_const r).const_add 1)
    (by norm_num)).congr_deriv ?_
  simp only [Euler.speedR]
  ring

theorem changeR_smooth (p : Point) :
    ContDiffAt ℝ ∞ (Function.uncurry changeR) (0,p) := by
  unfold Function.uncurry changeR radius
  fun_prop (disch := norm_num)

theorem dilation_contact (h : Data A) :
    Motion.Contact (Euler.bend A (dilation A)) (shiftedShape A) := by
  refine ⟨Motion.bend_smooth h (dilation_smooth h), ?_, ?_, ?_⟩
  · intro x hx
    have hb : ContDiffAt ℝ ∞ (shape A) (changeR 0 x) := by
      rw [changeR_zero]
      exact shape_smooth h _ _ hx.1.1
    exact hb.comp (0,x) (changeR_smooth x)
  · intro x _
    simp [Euler.bend,shiftedShape,changeR_zero]
  · intro x hx
    refine ⟨_, Motion.bend_d A (dilation A) x, ?_⟩
    have hb := (shape_smooth h x.1 x.2 hx.1.1).differentiableAt (by simp)
    have hd := (Euler.dR hb).comp_of_eq 0 (radius_deriv x.1) (radius_zero x.1).symm
    rw [dilation_variation h hx,mul_comm]
    exact hd

theorem op_smooth (r z : ℝ) :
    ContDiff ℝ ∞ (fun t => op 0 r z (Motion.asJet t)) := by
  dsimp only [op, Cylinder.strip, Motion.asJet, rAxis, Cylinder.pair, lower, lengthSq,
    latitude, block, Cylinder.prod, tAxis]
  fun_prop

theorem dilation_linear (h : Data A) (hp : p ∈ strip) {y : ℝ}
    (hd : HasDerivAt (fun s => op 0 p.1 p.2 (jet (shiftedShape A s) p)) y 0) :
    HasDerivAt (fun s => op 0 p.1 p.2 (jet (Euler.bend A (dilation A) s) p)) y 0 := by
  obtain ⟨v,hv,hv'⟩ := ((dilation_contact h).jets.map (op_smooth p.1 p.2)).speed p hp
  exact hv.congr_deriv (hv'.unique hd)

def stretch (s r : ℝ) := (1 + 2*s) / (1 + 2*s*r)^2

def curvature (s r : ℝ) := -4*s*(1 + 2*s) / (1 + 2*s*r)^3

def radialMap (s : ℝ) (p : Point) := radius s p.1

variable {s : ℝ}

theorem radialMap_smooth (hs : 1 + 2*s*p.1 ≠ 0) :
    ContDiffAt ℝ ∞ (radialMap s) p := by
  unfold radialMap radius
  fun_prop (disch := exact hs)

theorem radialMap_first (hs : 1 + 2*s*p.1 ≠ 0) :
    dr (radialMap s) p = stretch s p.1 ∧ dt (radialMap s) p = 0 := by
  have hd := (radialMap_smooth hs).differentiableAt (by simp)
  have hi := hasDerivAt_id' p.1
  have hr := (hi.const_mul (1 + 2*s)).fun_div ((hi.const_mul (2*s)).const_add 1) hs
  refine ⟨(Euler.dR hd).unique (hr.congr_deriv ?_), (Euler.dZ hd).unique
    (hasDerivAt_const p.2 (radius s p.1))⟩
  unfold stretch
  ring

theorem jet_radialMap (hs : 1 + 2*s*p.1 ≠ 0) :
    jet (radialMap s) p =
      ⟨radius s p.1,stretch s p.1,0,curvature s p.1,0,0⟩ := by
  have hn : ∀ᶠ q in 𝓝 p, 1 + 2*s*q.1 ≠ 0 :=
    (show Continuous (fun q : Point => 1 + 2*s*q.1) by fun_prop).continuousAt.eventually_ne hs
  have hr : dr (radialMap s) =ᶠ[𝓝 p] fun q => stretch s q.1 :=
    hn.mono fun _ h => (radialMap_first h).1
  have hz : dt (radialMap s) =ᶠ[𝓝 p] fun _ => 0 :=
    hn.mono fun _ h => (radialMap_first h).2
  have hd : DifferentiableAt ℝ (fun q : Point => stretch s q.1) p := by
    unfold stretch
    fun_prop (disch := exact pow_ne_zero 2 hs)
  have he := (hasDerivAt_const p.1 (1 + 2*s)).fun_div
    ((((hasDerivAt_id' p.1).const_mul (2*s)).const_add 1).fun_pow 2) (pow_ne_zero 2 hs)
  have h₂ : dr (fun q => stretch s q.1) p = curvature s p.1 := by
    refine (Euler.dR hd).unique (he.congr_deriv ?_)
    unfold curvature
    norm_num
    field_simp
    ring
  have h₃ : dt (fun q => stretch s q.1) p = 0 :=
    (Euler.dZ hd).unique (hasDerivAt_const p.2 (stretch s p.1))
  rw [jet,hr.eq_of_nhds,hz.eq_of_nhds]
  unfold dr at h₂ hr
  unfold dt at h₃ hz
  unfold dr dt
  rw [hr.fderiv_eq,hz.fderiv_eq,h₂,h₃,fderiv_const_apply]
  simp [radialMap]

theorem jet_shiftedShape (h : Data A) (hs : 1 + 2*s*p.1 ≠ 0)
    (hx : changeR s p ∈ strip) :
    jet (shiftedShape A s) p =
      composeR (stretch s p.1) (curvature s p.1) (jet (shape A) (changeR s p)) := by
  have hb := shape_smooth h (radius s p.1) p.2 hx.1.1
  change jet (fun q => shape A (radialMap s q,q.2)) p = _
  rw [jet_comp (g := radialMap s) (h := Prod.snd) hb (radialMap_smooth hs) contDiffAt_snd,
    jet_radialMap hs,jet_snd]
  simp only [composite,composeR,lin,quad,radialMap,changeR,Jet.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,?_⟩ <;> ring

theorem latitude_R (z v w : ℝ) (J : Jet) :
    latitude z (composeR v w J) = composeR v w (latitude z J) := by
  simp only [latitude,composeR,Cylinder.prod,tAxis,Jet.mk.injEq]
  and_intros <;> first | trivial | ring

theorem block_R (z v w : ℝ) (J : Jet) :
    block z (composeR v w J) = composeR v w (block z J) := by
  simp only [block,composeR,Cylinder.prod,tAxis,Jet.mk.injEq]
  and_intros <;> first | trivial | ring

set_option maxHeartbeats 1000000 in
theorem strip_R (B L H r t v w : ℝ) (U V : Jet) :
    Cylinder.strip B L H (rAxis r) (composeR v w U) (composeR v w V) =
    Cylinder.strip (B*v^2) (L*v+B*w) (H*v+B*w) (rAxis t) U V := by
  dsimp only [Cylinder.strip,Cylinder.pair,rAxis,composeR,lower,lengthSq]
  ring

theorem strip_drift (B L H r d : ℝ) (U V : Jet) :
    Cylinder.strip B (L+d) H (rAxis r) U V =
      Cylinder.strip B L H (rAxis r) U V +
        d * (V.a*U.b - V.b*U.a) * density B (rAxis r) U V := by
  dsimp only [Cylinder.strip,lower,density]
  ring

theorem coefficients {r : ℝ} (hs : 1 + 2*s*r ≠ 0) :
    radial 0 r * stretch s r ^ 2 = radial 0 (radius s r) ∧
    driftR 0 r * stretch s r + radial 0 r * curvature s r =
      driftR 0 (radius s r) + s * (4*r^2*stretch s r) ∧
    halfDeriv 0 r * stretch s r + radial 0 r * curvature s r =
      halfDeriv 0 (radius s r) := by
  simp only [radial,driftR,halfDeriv,radius,stretch,curvature,zero_mul,add_zero,sub_zero]
  generalize he : 1 + 2*s*r = d at hs ⊢
  and_intros <;> field_simp <;> subst d <;> ring

theorem op_shift {r : ℝ} (hs : 1 + 2*s*r ≠ 0) (z : ℝ) (J : Jet) :
    op 0 r z (composeR (stretch s r) (curvature s r) J) =
      op 0 (radius s r) z J +
        s * (4*r^2*stretch s r) * (-(z*(1+J.y^2)) * J.a) *
          area (radial 0 (radius s r)) z J.y J.a J.b := by
  have hdet : (block z J).a * (latitude z J).b - (block z J).b * (latitude z J).a =
      -(z*(1+J.y^2)) * J.a := by
    dsimp only [block,latitude,tAxis,Cylinder.prod]
    ring
  obtain ⟨hB,hD,hH⟩ := coefficients hs
  unfold op
  rw [latitude_R, block_R, strip_R (t := radius s r), hB,hD,hH,strip_drift,hdet,density_eq]

def response (A : Function2) (p : Point) :=
  -(p.2 * (1 + shape A p ^ 2)) * dr (shape A) p * mass (base A p)

theorem response_cont (h : Data A) (hp : p ∈ strip) : ContinuousAt (response A) p := by
  have hb : ContDiffAt ℝ ∞ (shape A) p := shape_smooth h _ _ hp.1.1
  have hr : ContinuousAt (dr (shape A)) p :=
    ((hb.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have hm : Continuous mass := by unfold mass area; fun_prop
  exact (((continuousAt_snd.mul (continuousAt_const.add (hb.continuousAt.pow 2))).neg).mul hr).mul
    (hm.comp (base_cont h)).continuousAt

theorem shifted_eq (h : Data A) (he : Equation 0 A)
    (hs : 1 + 2*s*p.1 ≠ 0) (hx : changeR s p ∈ strip) :
    op 0 p.1 p.2 (jet (shiftedShape A s) p) =
      s * (4*p.1^2 * stretch s p.1 * response A (changeR s p)) := by
  let q := changeR s p
  have heq := he q.1 q.2 hx.1.1 hx.1.2.le (abs_le.mpr ⟨hx.2.1.le,hx.2.2.le⟩)
  have hf := Euler.frame_bend h h.smooth hx 0
  simp only [Euler.bend,zero_smul,add_zero,Euler.line_zero] at hf
  have hm : mass (base A q) = Euler.M (shape A) q := by
    rw [← Euler.mass_eq, hf]
  rw [jet_shiftedShape h hs hx,op_shift hs]
  change op 0 q.1 q.2 (jet (shape A) q) + _ = s * (_ * response A q)
  rw [heq,zero_add,response,hm]
  dsimp only [jet,Euler.M,q,changeR]
  ring

theorem op_dilation (h : Data A) (he : Equation 0 A) (hp : p ∈ strip) :
    HasDerivAt (fun s => op 0 p.1 p.2 (jet (Euler.bend A (dilation A) s) p))
      (4 * p.1^2 * response A p) 0 := by
  have hc : Tendsto (fun s => changeR s p) (𝓝 0) (𝓝 p) := by
    have hh : ContinuousAt (fun s => changeR s p) 0 :=
      (radius_deriv p.1).continuousAt.prodMk_nhds continuousAt_const
    simpa only [changeR_zero] using hh.tendsto
  have hv : Tendsto (fun s => stretch s p.1) (𝓝 0) (𝓝 1) := by
    have hs : ContinuousAt (fun s => stretch s p.1) 0 := by
      unfold stretch
      fun_prop (disch := norm_num)
    simpa [stretch] using hs.tendsto
  have hd : Tendsto (fun s => 4*p.1^2 * stretch s p.1 * response A (changeR s p))
      (𝓝 0) (𝓝 (4*p.1^2 * response A p)) := by
    simpa only [Function.comp_apply,mul_one] using (hv.const_mul (4*p.1^2)).mul ((response_cont h hp).tendsto.comp hc)
  apply dilation_linear h hp
  have hh : ∀ᶠ s : ℝ in 𝓝 0, 1 + 2*s*p.1 ≠ 0 :=
    (show Continuous (fun s : ℝ => 1 + 2*s*p.1) by fun_prop).continuousAt.eventually_ne
      (by norm_num)
  have hz := shifted_eq (s := 0) (p := p) h he (by norm_num) (by rwa [changeR_zero])
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (hd.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh,
    mem_nhdsWithin_of_mem_nhds (hc (Euler.region.openSet.mem_nhds hp))] with s hs hn hx
  rw [zero_add,hz,zero_mul,sub_zero,shifted_eq h he hn hx,smul_eq_mul,
    inv_mul_cancel_left₀ (show s ≠ 0 from hs)]

/-- Factor multiplying the nonsingular radial derivative in the
linearized weak equation. We use the continuous extension of rho. -/
def factor (A : Function2) (p : Point) :=
  2*p.1^3 * weight p.1 * p.2^2 * (1 + shape A p ^ 2)^2 / lag (base A p)

def forcing (A : Function2) (p : Point) := factor A p * rate A p

theorem forcing_cont (h : Data A) : ContinuousOn (forcing A) closedStrip := by
  have hb : Continuous (shape A) := (vel_cont (amp_smooth h)).snd.fst
  have hf : Continuous (fun p : Point =>
      2*p.1^3 * weight p.1 * p.2^2 * (1 + shape A p ^ 2)^2) := by
    have hw := weight_cont
    fun_prop
  have hm : Continuous mass := by unfold mass area; fun_prop
  have hl : Continuous (fun p => lag (base A p)) := (hm.comp (base_cont h)).sqrt
  exact (hf.continuousOn.div hl.continuousOn (fun _ hp =>
    (Real.sqrt_pos.mpr (mass_pos h hp)).ne')).mul (rate_smooth h).continuous.continuousOn

theorem forcing_eq (h : Data A) (hp : p ∈ strip) (Y : Function2) :
    Euler.multiplier A p * (4 * p.1^2 * response A p) * variation Y p =
      -(forcing A p * Y p) := by
  have hm := mass_pos h (strip_subset hp)
  have hl : 0 < lag (base A p) := Real.sqrt_pos.mpr hm
  have hr : 2*p.1*dr (shape A) p * Real.sqrt p.1 = p.1 * rate A p := by
    rw [← rate_eq h hp,mul_right_comm,Real.mul_self_sqrt hp.1.1.le]
  rw [Euler.multiplier,Euler.weight,response,variation,forcing,factor,weight_eq hp.1.2]
  calc
    _ = -(2*p.1^2 * rho p.1 * p.2^2 * (1 + shape A p ^ 2)^2 / lag (base A p) *
        (2*p.1*dr (shape A) p * Real.sqrt p.1) * Y p) := by field_simp; ring
    _ = _ := by rw [hr]; ring

theorem weak_dilation (h : Data A) (he : Equation 0 A)
    (Y : Function2) (hy : ContDiff ℝ ∞ Y) :
    form A (dilation A) Y = -(∫ x in strip, forcing A x * Y x) := by
  have hi : IntegrableOn (fun x => -(forcing A x * Y x)) strip :=
    (((forcing_cont h).mul hy.continuous.continuousOn).neg.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set strip_subset
  rw [← integral_neg]
  refine Euler.weak h (dilation_smooth h) hy hi (fun p hp => ?_)
  exact ((Euler.defect_deriv h he (dilation_smooth h) hp (op_dilation h he hp)).mul_const
    (variation Y p)).congr_deriv (forcing_eq h hp Y)

theorem forcing_product (A : Function2) (p : Point) :
    forcing A p * dilation A p =
      2*p.1^3 * weight p.1 * p.2^2 * (1 + shape A p ^ 2)^2 / lag (base A p) *
        (1 - p.1) * rate A p ^ 2 := by
  unfold forcing factor dilation
  ring

theorem weight_positive {r : ℝ} (hr : r < 1) : 0 < weight r := by
  rw [weight_eq hr, rho]
  have := sub_pos.mpr hr
  positivity

theorem forcing_nonneg (h : Data A) (p : Point) (hp : p ∈ strip) :
    0 ≤ forcing A p * dilation A p := by
  rw [forcing_product]
  have hr := hp.1.1
  have hu := sub_pos.mpr hp.1.2
  have hw := weight_positive hp.1.2
  have hl : 0 < lag (base A p) := Real.sqrt_pos.mpr (mass_pos h (strip_subset hp))
  positivity

theorem forcing_pos (h : Data A) (hp : p ∈ strip) (hz : p.2 ≠ 0)
    (hd : dilation A p ≠ 0) : 0 < forcing A p * dilation A p := by
  rw [forcing_product]
  have hr := hp.1.1
  have hu := sub_pos.mpr hp.1.2
  have hw := weight_positive hp.1.2
  have hl : 0 < lag (base A p) := Real.sqrt_pos.mpr (mass_pos h (strip_subset hp))
  have ht : rate A p ≠ 0 := right_ne_zero_of_mul hd
  positivity

theorem positive_sample (h : Data A) :
    ∃ p ∈ strip, 0 < dilation A p ∧ 0 < forcing A p * dilation A p := by
  obtain ⟨c,hc,hb⟩ := h.bound
  have hv : 0 < dilation A (0,1/2) := by
    simpa [dilation,rate,amp] using hc.trans_le (hb (0,0))
  have hh : Continuous (fun r => dilation A (r,1/2)) :=
    (dilation_smooth h).continuous.comp (continuous_id.prodMk continuous_const)
  have hx : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < dilation A (r,1/2) :=
    (hh.continuousAt.continuousWithinAt (s := Ioi 0)).eventually (lt_mem_nhds hv)
  have hi : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨r,hr,hy⟩ := (hi.and hx).exists
  have hp : (r,1/2) ∈ strip := ⟨hr,by norm_num⟩
  exact ⟨_,hp,hy,forcing_pos h hp (by norm_num) hy.ne'⟩

theorem negative_sample (h : Data A)
    (hn : ∃ r z : ℝ, 0 < r ∧ r < 1 ∧ 0 < z ∧ z < 1 ∧ dr (shape A) (r,z) < 0) :
    ∃ p ∈ strip, dilation A p < 0 ∧ 0 < forcing A p * dilation A p := by
  obtain ⟨r,z,hr,hu,hz,hv,hd⟩ := hn
  have hp : (r,z) ∈ strip := ⟨⟨hr,hu⟩,⟨by dsimp; linarith, hv⟩⟩
  have hs : 0 < Euler.speedR r := by
    unfold Euler.speedR
    have := sub_pos.mpr hu
    positivity
  have hn' : dilation A (r,z) < 0 := by
    apply neg_of_mul_neg_right _ (Real.sqrt_nonneg r)
    change variation (dilation A) (r,z) < 0
    rw [dilation_variation h hp]
    exact mul_neg_of_pos_of_neg hs hd
  exact ⟨_,hp,hn',forcing_pos h hp hz.ne' hn'.ne⟩

end Submission.Obl.Clifford__triangleNegativePlane
