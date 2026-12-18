import Submission.Obl.Clifford__gaussianDriveStep.Reconstruct

/-! Linearization along converging normalized increments and along moving chart points. -/
open Filter Set
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordAngular.Angular (dt)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordTriangle.Triangle (chart)
open Submission.Lib.CliffordStrip (Signed Regular strip)
open Submission.Lib.CliffordAngularProfile (change total change_angular change_domain)
open Submission.Lib.CliffordCenterDrive (normSq operator)
open Submission.Lib.CliffordStrip (strict strict_subset)
open Submission.Obl.Clifford__stripDrivenStep
open Submission.Obl.Clifford__prescribedLocalStep
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianDriveStep

variable {A G f U : Shape} {p : Pair} {t b : ℝ} {Z : Family}

/-- A vanishing normalized defect, even for varying directions, gives the
linearized equation in the limiting direction. -/
theorem first_order {ι : Type} {l : Filter ι} [l.NeBot] {z : ι → Pair}
    (h : Chart A G) (hf : ContDiff ℝ ∞ f) (hs : Solves 1 f t A)
    (hZ : ContDiff ℝ ∞ (Function.uncurry Z)) (hp : p ∈ domain)
    (hz : Tendsto z l (𝓝 0)) (hn : ∀ᶠ i in l, (z i).1 ≠ 0)
    (hv : Tendsto (fun i => (z i).1⁻¹ * defect 1 f (t+(z i).1*b) (moved A Z (z i)) p)
      l (𝓝 0)) :
    deriv (fun s : ℝ => defect 1 f (t+s*b) (A+s • Z 0) p) 0 = 0 := by
  let B := fun x : ℝ × Pair => A + x.1 • Z x.2
  let H := fun x : ℝ × Pair => defect 1 f (t+x.1*b) (B x) p
  have hb : ContDiff ℝ ∞ (Function.uncurry B) :=
    (h.data.smooth.comp contDiff_snd).add (contDiff_fst.fst.smul
      (hZ.comp (contDiff_fst.snd.prodMk contDiff_snd)))
  have hzero : ∀ y, B (0,y) = A := by simp [B]
  have hd : ContDiffAt ℝ 1 H (0,0) := by
    obtain ⟨hx,hm,hr,hc⟩ := Jets.coeffs hp hb
    have hn : ContDiff ℝ ∞ (fun x => speedSq 0 (B x) p) :=
      (hr.pair hr hx).add (contDiff_const.mul ((hr.ax hx).pow 2))
    have hn' : speedSq 0 (B (0,0)) p ≠ 0 := by
      rw [hzero,speed_eq h.data.smooth h.reg.smooth (.of_forall h.eq) hp]
      exact mul_ne_zero (pow_ne_zero _ (positive_ratio hp (h.data.slope p)).ne')
        (positive_norm h.reg ((h.mem p).mpr hp)).ne'
    have hy : ContDiff ℝ ∞ (fun x => (t+x.1*b)*f (chart (B x) p)) :=
      (contDiff_const.add (contDiff_fst.mul contDiff_const)).mul
        (hf.comp (hx.fst.prodMk hx.snd.fst))
    unfold H defect
    rw [show CliffordProfile.scale 1 = 0 by simp [CliffordProfile.scale]]
    exact ((Jets.smooth_op hx hr hm hc 0).contDiffAt.sub
      (hy.contDiffAt.mul ((hn.contDiffAt.sqrt hn').pow 3))).of_le (by simp)
  let J (s : ℝ) := (s,(0 : Pair))
  have hj : HasDerivAt J (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hq := Differences.quotient hd (tendsto_const_nhds.prodMk_nhds hz)
    (tendsto_const_nhds (x := J 1)) hz.fst_nhds hn
  change deriv (H ∘ J) 0 = 0
  rw [((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hj).deriv]
  refine tendsto_nhds_unique hq (hv.congr' ?_)
  filter_upwards with i
  simp [H,J,Prod.smul_mk,hs _ hp,moved,B]

/-- At a solution with zero parameter derivative, the entire differential
vanishes, so evaluation may follow any differentiable arc in the plane. -/
theorem total_zero {P : ℝ × Pair → ℝ} (hg : Regular G)
    (hd : ∀ y ∈ strip G, ContDiffAt ℝ ∞ P (0,y))
    (he : ∀ y ∈ strip G, P (0,y) = 0)
    (ht : ∀ y ∈ strict G, deriv (fun s => P (s,y)) 0 = 0)
    (hp : p ∈ strip G) :
    HasFDerivAt (𝕜 := ℝ) P 0 (0,p) := by
  have ho : IsOpen (strict G) :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt hg.smooth.continuous.abs (continuous_fst.sub (continuous_snd.pow 2)))
  have hzero (y : Pair) (hy : y ∈ strict G) : fderiv ℝ P (0,y) = 0 := by
    have h := ((hd _ (strict_subset G hy)).differentiableAt (by simp)).hasFDerivAt
    have h₁ : fderiv ℝ P (0,y) (1,0) = 0 := by
      have hx := h.comp_hasDerivAt (f := fun s => (s,y)) 0
        ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
      exact hx.deriv.symm.trans (ht y hy)
    have h₂ : (fun w : Pair => P (0,w)) =ᶠ[𝓝 y] (fun _ => 0) :=
      (ho.eventually_mem hy).mono fun _ hw => he _ (strict_subset G hw)
    have hv := h₂.fderiv_eq (𝕜 := ℝ)
    rw [show fderiv ℝ (fun w => P (0,w)) y = _ from
      (h.comp (f := fun w => (0,w)) y
        ((hasFDerivAt_const (0:ℝ) y).prodMk (hasFDerivAt_id y))).fderiv,fderiv_const_apply] at hv
    apply ContinuousLinearMap.ext
    rintro ⟨s,v⟩
    have h₃ : fderiv ℝ P (0,y) (0,v) = 0 := DFunLike.congr_fun hv v
    rw [show ((s,v) : ℝ × Pair) = s • ((1,0) : ℝ × Pair) + (0,v) by simp,
      map_add,map_smul,h₁,h₃,smul_zero,zero_add]
    rfl
  have : (𝓝[strict G] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hg.dense.symm ▸ hp)
  have hv : Tendsto (fun y : Pair => ((0:ℝ),y)) (𝓝[strict G] p) (𝓝 (0,p)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have ht' := ((hd _ hp).continuousAt_fderiv (by simp)).tendsto.comp hv
  have eq : fderiv ℝ P (0,p) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq ht' tendsto_const_nhds
      (eventually_mem_nhdsWithin.mono fun _ hy => hzero _ hy)
  rw [← eq]
  exact ((hd _ hp).differentiableAt (by simp)).hasFDerivAt

set_option maxHeartbeats 600000 in
theorem angular_zero (hg : Regular G) (hf : Signed f) (hu : Signed U)
    (he : ∀ y ∈ strip G, operator f t G y = 0)
    (ht : ∀ y ∈ strict G, deriv (fun s : ℝ => operator f t (G+s • U) y) 0 = 0)
    (hp : p ∈ strip G) :
    HasFDerivAt (𝕜 := ℝ) (fun x : ℝ × Pair => operator f t (G+x.1 • U) x.2) 0 (0,p) := by
  refine total_zero hg ?_ (fun y hy => by simpa using he y hy) ht hp
  intro y hy
  have hs := contDiff_pi.mp (CliffordCenterDrive.polynomial.comp
    (CliffordCenterDrive.samples_smooth hg.toSigned hu))
  have hq : ContDiff ℝ ∞ (fun x : ℝ × Pair => normSq (G+x.1 • U) x.2) := hs 0
  have hd : ContDiff ℝ ∞ (fun x : ℝ × Pair =>
    CliffordAngularCenter.defect 0 (G+x.1 • U) x.2) := hs 2
  have hn : normSq (G+(0:ℝ) • U) y ≠ 0 := by simpa using (positive_norm hg hy).ne'
  exact hd.contDiffAt.sub ((contDiffAt_const.mul (hf.smooth.comp contDiff_snd).contDiffAt).mul
    (((hq.contDiffAt (x := ((0:ℝ),y))).sqrt hn).pow 3))

open Submission.Obl.Clifford__triangleFirstBound
  (forcing forcing_mul forcing_even forcing_smooth atHeight sample level plane reciprocal)
open Submission.Obl.Clifford__stripDrivenStep.Graph (ratio)

theorem Chart.null (h : Chart A G) (hf : Signed f) (hs : Solves 1 f t A)
    (hk : TrivialKernel 1 f t A) (hu : Signed U)
    (ht : ∀ y ∈ strict G, deriv (fun s : ℝ => operator f t (G+s • U) y) 0 = 0) :
    ∀ y ∈ strip G, U y = 0 := by
  obtain ⟨m,hm⟩ := reciprocal h.data h.reg.toSigned h.eq
  have hn : Signed (-U) := ⟨hu.smooth.neg,by simp [hu.odd]⟩
  let F := fun x : ℝ × Triple => forcing A (-U) m x.2
  have he : EvenDrive F := ⟨(forcing_smooth h.data hn.smooth hm).comp contDiff_snd,
    fun _ => forcing_even h.data hn hm⟩
  obtain ⟨Z,hZ,ha,hv,hr⟩ := recover h hm he
  let j := fun s : ℝ => (s,(0:ℝ))
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have hj' : Tendsto j (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    (hj.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl : Linearized 1 f t A (Z 0) 0 := by
    refine ⟨ha 0,fun p hp => ?_⟩
    apply first_order h hf.smooth hs hZ hp hj' self_mem_nhdsWithin
    let B := fun s => moved A Z (j s)
    have e0 : B 0 = A := moved_zero A Z
    let Y := fun s => chart (B s) p
    have hy : ContDiff ℝ ∞ Y := contDiff_const.prodMk
      (contDiff_const.mul ((moved_sm h.data.smooth hZ).comp (hj.prodMk contDiff_const)))
    have hy0 : Y 0 = chart A p := congrArg (fun a => chart a p) e0
    let P := fun x : ℝ × Pair => operator f t (G+x.1 • U) x.2
    have hd : HasFDerivAt (𝕜 := ℝ) P 0 (0,Y 0) := by
      rw [hy0]
      exact angular_zero h.reg hf hu (h.prescribed hs) ht ((h.mem p).mpr hp)
    have hw : HasDerivAt (fun s => operator f t (G+s • U) (Y s)) 0 0 :=
      hd.comp_hasDerivAt (f := fun s => (s,Y s)) 0
        ((hasDerivAt_id' _).prodMk (hy.differentiable (by simp) 0).hasDerivAt)
    have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hw
    simp only [zero_add,zero_smul,add_zero,hy0,h.prescribed hs _ ((h.mem p).mpr hp),
      sub_zero,smul_eq_mul] at hlim
    have hc : Continuous (fun s => ratio (B s) p) := by
      have hx : Continuous (fun s => B s p) :=
        (moved_sm h.data.smooth hZ).continuous.comp (hj.continuous.prodMk continuous_const)
      have hr' := (abs_nonneg _).trans hp.1
      exact ((family_slope h hZ).continuous.comp (hj.continuous.prodMk continuous_const)).div
        (continuous_const.add (continuous_const.mul (hx.pow 2))) (fun _ => by positivity)
    have hm' := (((hc.pow 3).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))).mul hlim
    rw [mul_zero] at hm'
    apply hm'.congr'
    filter_upwards [hj'.eventually hr] with s hsr
    have heq := (hsr (-U) hn (fun _ => rfl) p hp).2 f t
    rw [smul_neg,sub_neg_eq_add] at heq
    rw [mul_zero,add_zero,heq,mul_left_comm]
    rfl
  intro y hy
  obtain ⟨p,rfl⟩ := CliffordTriangle.Triangle.chart_surjective h.data y
  have hp := (h.mem p).mp hy
  have heq : forcing A (-U) m (atHeight p 0) = 0 := (hv p hp).symm.trans (hk _ hl p hp)
  have hz := forcing_mul hn (hm.inverse p hp).self_of_nhds
  rw [heq,mul_zero,zero_mul] at hz
  simpa [sample,level,atHeight,plane,chart,CliffordTriangle.Triangle.time] using hz.symm

theorem Chart.kernel (h : Chart A G) (hf : Signed f) (hs : Solves 1 f t A)
    (hk : TrivialKernel 1 f t A) :
    CliffordTransport.KernelTest (change f) t (change G) := by
  have hg := CliffordAngularProfile.shape h.reg
  apply (CliffordAnchor.kernel_iff hg).mpr
  intro k hu hl z hz
  have hodd : CliffordGraph.SmoothOdd (change G) := ⟨hg.smooth,hg.odd⟩
  have hd := fun y hy => CliffordCenterDrive.transfer hodd hu hl (y := y) hy
  simp only [change_angular,mul_zero,add_zero] at hd
  have he := h.null hf hs hk (CliffordCenterDrive.signed_angular hu) hd
    _ ((change_domain G z).mp hz)
  simpa [CliffordGraph.angular,total] using he

end Submission.Obl.Clifford__gaussianDriveStep
