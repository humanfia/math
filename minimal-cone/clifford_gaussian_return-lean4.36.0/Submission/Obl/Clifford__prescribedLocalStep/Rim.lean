import Submission.Obl.Clifford__prescribedLocalStep.Motion
import Submission.Lib.CliffordPrescribedPath
import Submission.Obl.Clifford__collarJetBounds.RimSymbol
import Submission.Obl.Clifford__collarJetBounds.Collar.Transport
import Submission.Obl.Clifford__collarJetBounds.Fiber

/-! # The spatial prescription in the ambient rim equation

Adapt the symbol proof in o020, RimSymbol, and the transport proof in
o020, Collar/Transport.lean. The only change to the differential law at
zero shift is a smooth lower term. It stays constant along the line of
pure height slopes, so the required inward drift is unchanged.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
open Submission.Lib Submission.Lib.CliffordProfile
open Submission.Lib.CliffordGraph (Scalar SmoothOdd)
open Submission.Lib.CliffordGauge (Point InBall unitSection)
open Submission.Lib.CliffordRim
open Submission.Lib.CliffordPrescribedPath (RimLaws OnPath Detected)
open Submission.Obl.Clifford__collarJetBounds
open Submission.Obl.Clifford__collarJetBounds.RimSymbol
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep.ForcedRim

variable {f : Scalar} {H w V : Profile} {o p : Point} {δ l u t r : ℝ}
  {b : Move} {z : Args}

def spatial (H : Profile) (b : Move) (z : Args) : X :=
  fun i => gx H (point b z) i + z.2.2.2.2 (jac H b z (axis i,0))

def load (f : Scalar) (H : Profile) (b : Move) (z : Args) : ℝ :=
  drive f (point b z, spatial H b z)

def adjusted (f : Scalar) (t : ℝ) (H : Profile) (b : Move) : Law :=
  {law H b with lower := fun z => (law H b).lower z - t * load f H b z}

theorem load_time (h : Patch H b p 0) (r a : ℝ) :
    load f H b (ztime p r a) = force f H (b (p,0)) := by
  let z := ztime p r a
  have ha : At H b z := h
  have he : point b z = b (p,0) := by simp [point,z,ztime]
  have hs : spatial H b z = gx H (b (p,0)) := by
    funext i
    rw [spatial,he]
    change _ + a * (jac H b z (axis i,0)).2 = _
    rw [jac_height ha,mul_zero,add_zero]
  change drive f (point b z,spatial H b z) = _
  rw [he,hs]
  rfl

theorem spatial_smooth (h : At H b z) : ContDiffAt ℝ ∞ (spatial H b) z := by
  obtain ⟨hp,_,_,hj⟩ := slope_jac_smooth h
  have hs : ContDiffAt ℝ ∞ H (point b z) :=
    (show Patch H b z.1 z.2.2.2.1 from h).at_end
  have hg := (CliffordStationary.gx_smooth hs).comp z hp
  exact contDiffAt_pi.mpr fun i => (contDiffAt_pi.mp hg i).add
    (contDiffAt_snd.snd.snd.snd.clm_apply (hj.clm_apply
      (contDiffAt_const (c := ((axis i,0) : Point)))))

theorem load_near (hf : SmoothOdd f) (hh : Admissible H) (ho : o ∈ unitSection)
    (hz : H o = 0) (hb : Fiber H δ o b) (r : ℝ) :
    ∀ᶠ z in 𝓝 ((o,0,r,0) : Args), ContDiffAt ℝ ∞ (load f H b) z := by
  let a : Args := (o,0,r,0)
  have hn := Collar.section_ne ho
  have hc : Continuous (fun z : Args => (z.1,z.2.2.2.1)) := by fun_prop
  have ha : ∀ᶠ z in 𝓝 a, At H b z := (hc.tendsto a).eventually (patch_near hh hn hz hb)
  have hs := spatial_smooth ha.self_of_nhds
  have h₀ : spatial H b a = gx H o := by
    funext i
    rw [spatial,show point b a = o from point_base ha.self_of_nhds hz r]
    exact add_zero _
  have hd : ContinuousAt (fun z => dot (spatial H b z) (spatial H b z)) a :=
    (show Continuous (fun v : X => dot v v) by delta dot; fun_prop).continuousAt.comp hs.continuousAt
  have hpos : 0 < dot (spatial H b a) (spatial H b a) := by
    rw [h₀]
    exact hh.regular o ho.1 hn hz
  filter_upwards [ha,hd.eventually (lt_mem_nhds hpos)] with z h hq
  have hne : point b z ≠ 0 := (show Patch H b z.1 z.2.2.2.1 from h).end_ne
  exact (drive_smooth hf hne (x := spatial H b z) hq).comp z
    ((slope_jac_smooth h).1.prodMk (spatial_smooth h))

theorem regular (hf : SmoothOdd f) (hh : Admissible H) (he : Forced f t H)
    (ho : o ∈ unitSection) (hz : H o = 0) (hb : Fiber H δ o b) :
    CliffordRim.Regular (adjusted f t H b) o := by
  have hn := Collar.section_ne ho
  have hp := patch_near hh hn hz hb
  have h : Patch H b o 0 := hp.self_of_nhds
  constructor
  · intro r _
    have hc : ContinuousAt (fun y : Args => (y.1,y.2.2.2.1)) (o,0,r,0) := by fun_prop
    filter_upwards [hc.eventually hp,load_near hf hh ho hz hb r] with z hq hf'
    obtain ⟨hx,hm,hn',hl⟩ := coeff_smooth (H := H) (b := b) (z := z) hq
    exact ⟨hx,hm,hn',hl.sub (contDiffAt_const.mul hf')⟩
  · intro r _ v hv
    obtain ⟨hd,hj⟩ := fiber_derivatives h hb hz r
    have ha : At H b (o,0,r,0) := h
    change 0 < ∑ i, ∑ j, A H b (o,0,r,0) (pair (some i) (some j)) * v i * v j
    delta A
    rw [point_base h hz,slope_base h hz]
    exact positive ho.1 (vec_height ha) hd hj v hv
  · intro r _
    have ha : At H b (o,0,r,0) := h
    change 0 < divided (slope H b (o,0,r,0)) (jac H b (o,0,r,0)) none
    rw [divided_eq _ (jac_height ha),slope_base h hz]
    simpa only [dot_def,sq] using! hh.regular o ho.1 hn hz
  · intro r _
    have eq : (fun a : ℝ => (adjusted f t H b).lower (o,0,r,0,a • sdir)) =
        fun a => (law H b).lower (o,0,r,0,a • sdir) - t * force f H (b (o,0)) := by
      funext a
      exact congrArg (fun x => (law H b).lower (ztime o r a) - t*x) (load_time h r a)
    change 0 < deriv (fun a : ℝ => (adjusted f t H b).lower (o,0,r,0,a • sdir)) 0
    rw [eq,deriv_sub_const]
    exact inward hh h hz ho.1 r
  · have hc : ContinuousAt (fun y : Point => (y,(0:ℝ))) o := by fun_prop
    filter_upwards [hc.eventually hp] with y hy hys r _
    have hq := he (b (y,-0)) (hys.trans (ge_of_eq hy.height)) hy.end_ne
      (hy.level.trans (neg_zero : -(0:ℝ) = 0))
    rw [neg_zero] at hq
    have ht : (adjusted f t H b).lower (ztime y r 0) = 0 := by
      change (law H b).lower (ztime y r 0) - t * load f H b (ztime y r 0) = 0
      rw [low_time hy,load_time hy,hq,mul_zero,add_zero,sub_self]
    simpa only [ztime,zero_smul] using! ht

open Submission.Obl.Clifford__collarJetBounds.Collar (half)
open Submission.Lib.CliffordPrescribedPath (eval residual)

/-- Add the inverse-fiber trace to the unforced transport identity, for
recovering the spatial first derivative at the moving zero. -/
def Ready (H : Profile) (δ : ℝ) (b : Move) (z : Point × ℝ) : Prop :=
  Collar.Tested H δ b (law H b) z ∧ Patch H b z.1 z.2 ∧
    ∀ᶠ y in 𝓝 (b (z.1,-z.2),H z.1), 0 ≤ y.1.2 → ∀ V, InBall H δ V → V (b y) = V y.1

theorem ready_near (hh : Admissible H) (ho : o ∈ unitSection) (hz : H o = 0)
    (hb : Fiber H δ o b) : ∀ᶠ z in 𝓝 (o,(0:ℝ)), Ready H δ b z := by
  have hn := Collar.section_ne ho
  have hp := patch_near hh hn hz hb
  have h : Patch H b o 0 := hp.self_of_nhds
  have hn' : Tendsto (fun z : Point × ℝ => (z.1,-z.2)) (𝓝 (o,0)) (𝓝 (o,0)) := by
    simpa only [Pi.neg_apply,neg_zero] using
      (continuous_fst.prodMk continuous_snd.neg).tendsto (o,(0:ℝ))
  have he : b (o,0) = o := by simpa only [hz] using h.start
  have hc := hb.smooth.self_of_nhds.continuousAt.tendsto.comp hn'
  have hd := h.base.continuousAt.tendsto.comp (continuous_fst.tendsto (o,(0:ℝ)))
  have ht := hc.prodMk_nhds hd
  rw [he,hz] at ht
  exact (Collar.tested_near hh ho hz hb (represents hh hn hz hb)).and
    (hp.and (ht.eventually hb.trace.eventually_nhds))

theorem load_eq (h : Ready H δ b (p,w p)) (hp : 0 ≤ p.2) (hw : Collar.Traced H δ w)
    (l r : ℝ) : load f H b (arg p l r w) = force f (H+w) (b (p,-w p)) := by
  let q := b (p,-w p)
  let Y : Point → Point := fun y => b (y,H p)
  have h₁ : Patch H b p (w p) := h.2.1
  have hq : q ∈ half := hp.trans (ge_of_eq h₁.height)
  have hYq : Y q = p := h₁.finish
  have heq : w ∘ Y =ᶠ[𝓝[half] q] w := by
    have hc : ContinuousAt (fun y : Point => (y,H p)) q := by fun_prop
    filter_upwards [(hc.eventually h.2.2).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with y hy hys using hw.2 _ _ (hy hys)
  have hY : ContDiffAt ℝ ∞ Y q := back_smooth (show At H b (arg p l r w) from h₁)
  have hdY := hY.differentiableAt (by simp)
  have hwY : DifferentiableAt ℝ w (Y q) := by
    rw [hYq]
    exact (CliffordJacobi.regular_near hw.1 h₁.base_ne).self_of_nhds.differentiableAt (by simp)
  have hwq : DifferentiableAt ℝ w q :=
    (CliffordJacobi.regular_near hw.1 h₁.end_ne).self_of_nhds.differentiableAt (by simp)
  have hd := Collar.half_fderiv hq (hwY.comp q hdY) hwq heq
  rw [fderiv_comp q hwY hdY,hYq] at hd
  have hg : spatial H b (arg p l r w) = gx (H+w) q := by
    funext i
    change fderiv ℝ H q (axis i,0) + fderiv ℝ w p (fderiv ℝ Y q (axis i,0)) =
      fderiv ℝ (H+w) q (axis i,0)
    rw [fderiv_add (h₁.at_end.differentiableAt (by simp)) hwq,←hd]
    rfl
  change drive f (q,spatial H b (arg p l r w)) = _
  rw [hg]
  rfl

theorem transfer (h : Ready H δ b (p,w p)) (hp : 0 ≤ p.2) (hw : Collar.Traced H δ w)
    (l u r : ℝ) :
    0 ≤ (b (p,-w p)).2 ∧ b (p,-w p) ≠ 0 ∧ (H+w) (b (p,-w p)) = 0 ∧
    eval (adjusted f t H b) (load f H b) l u r w p =
      residual f t H l u r (H+w) (b (p,-w p)) := by
  obtain ⟨hq,hn,hz,hl⟩ := h.1.2 hp w hw rfl
  refine ⟨hq,hn,hz,?_⟩
  have ha : (adjusted f t H b).entry = (law H b).entry := by
    funext z i j
    cases i <;> cases j <;> rfl
  have he : eval (adjusted f t H b) (load f H b) l u r w p =
      (law H b).eval l r w p - t * load f H b (arg p l r w) + u * load f H b (arg p l r w) := by
    unfold eval Law.eval
    rw [ha,add_sub_assoc]
    rfl
  rw [he,hl,load_eq h hp hw,CliffordPrescribedPath.residual,
      show force f = CliffordPrescribedPath.force f from rfl]
  ring


open Metric Submission.Lib.CliffordJets
open Submission.Obl.Clifford__collarJetBounds.Collar
  (section_radius cont_radius project_mem project_value traced_smul)

-- As in o020, Collar/Transport.lean, the bound on V on the unit section
-- produces a single neighborhood for all scaled displacements.
theorem ready_scales (ho : o ∈ unitSection) (ht : ∀ᶠ z in 𝓝 (o,(0:ℝ)), Ready H δ b z) :
    ∀ᶠ z in 𝓝 (o,(0:ℝ)), 0 ≤ z.1.2 → ∀ V, InBall H δ V →
      ∀ᶠ y in 𝓝 (z.1,(z.2 • V) z.1), Ready H δ b y := by
  obtain ⟨d,hd,hm⟩ := nhds_basis_closedBall.eventually_iff.mp ht.eventually_nhds
  have hr : 0 < radius o := by rw [section_radius ho]; norm_num
  have hc : Continuous (fun z : Point × ℝ => (z.1,|z.2| * radius z.1)) :=
    continuous_fst.prodMk (continuous_snd.abs.mul (cont_radius.comp continuous_fst))
  have ht' := hc.tendsto (o,0)
  simp only [abs_zero,zero_mul] at ht'
  filter_upwards [ht'.eventually (closedBall_mem_nhds _ hd),
    (cont_radius.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hr)]
    with z hz hr' hp V hv
  change 0 < radius z.1 at hr'
  have hl : |V z.1| ≤ radius z.1 := by
    have hs := hv.2.2.2 0 (by simp) _ (project_mem hp hr')
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hs
    rw [← project_value hv.1.2.1 hp hr',abs_mul,abs_of_pos hr']
    exact mul_le_of_le_one_right (le_of_lt hr') hs
  apply hm
  rw [mem_closedBall]
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero] at hz ⊢
  refine ⟨hz.1,?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans ((le_abs_self _).trans hz.2)


theorem at_solution {e : ℝ} (hp : 0 ≤ p.2) (hv : InBall H δ V)
    (ht : ∀ᶠ y in 𝓝 (p,(e • V) p), Ready H δ b y)
    (hu : OnPath f t H l u r (H + e • V)) :
    eval (adjusted f t H b) (load f H b) l u r (e • V) p = 0 ∧
      ∀ W : Profile, InBall H δ W → ¬ Detected f t H l u r (H + e • V) W →
        deriv (fun a : ℝ => eval (adjusted f t H b) (load f H b)
          (l + a^2) u r (e • V + a • W) p) 0 = 0 := by
  have hb := ht.self_of_nhds.1.1
  have hw := traced_smul hv e
  obtain ⟨hs,hne,hz,hl⟩ := transfer (f := f) (t := t) ht.self_of_nhds hp hw l u r
  refine ⟨hl.trans (hu _ hs hne hz),?_⟩
  intro W hW hD
  let w : ℝ → Profile := fun r => e • V + r • W
  let q : ℝ → Point := fun r => b (p,-w r p)
  have h₀ : w 0 = e • V := by simp [w]
  have ht' : Tendsto (fun r => (p,w r p)) (𝓝 0) (𝓝 (p,(e • V) p)) := by
    have hc : Continuous (fun r => (p,w r p)) := by
      simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    simpa only [h₀] using hc.tendsto 0
  have hq : ContDiffAt ℝ 1 q 0 := by
    have hg : ContDiffAt ℝ 1 (fun r => (p,-w r p)) 0 := by
      simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    have hb' : ContDiffAt ℝ ∞ b (p,-w 0 p) := by rw [h₀]; exact hb
    exact (hb'.of_le (show (1 : WithTop ENat) ≤ ∞ by simp)).comp 0 hg
  have he : ∀ᶠ a in 𝓝 (0:ℝ), 0 ≤ (q a).2 ∧ q a ≠ 0 ∧
      (H + e • V + a • W) (q a) = 0 ∧
      eval (adjusted f t H b) (load f H b) (l+a^2) u r (w a) p =
        residual f t H (l+a^2) u r (H + e • V + a • W) (q a) := by
    filter_upwards [ht'.eventually ht] with a h
    rw [add_assoc]
    exact transfer h hp (hw.add (traced_smul hW a)) _ _ _
  have heq : (fun a => eval (adjusted f t H b) (load f H b) (l+a^2) u r (w a) p)
      =ᶠ[𝓝 (0:ℝ)] fun a => residual f t H (l+a^2) u r (H + e • V + a • W) (q a) :=
    he.mono fun _ h => h.2.2.2
  by_contra hn
  exact hD ⟨q,hq,he.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩),fun h => hn (heq.deriv_eq.trans h)⟩

theorem rimLaws (hf : SmoothOdd f) (hh : Admissible H) (he : Forced f t H) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), RimLaws f t H δ := by
  filter_upwards [self_mem_nhdsWithin] with δ hd o ho hs hz
  obtain ⟨b,hb⟩ := Collar.fiber hh hd ⟨ho,hs⟩ hz
  refine ⟨_,_,regular hf hh he ho hz hb,fun r _ => load_near hf hh ho hz hb r,?_⟩
  filter_upwards [ready_scales ho (ready_near hh ho hz hb)] with z ht hp _ l _ u _ r _ V hv hu
  exact at_solution hp hv (ht hp V hv) hu

end Submission.Obl.Clifford__prescribedLocalStep.ForcedRim
