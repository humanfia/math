import Submission.Obl.Clifford__triangleKernelEnergy.Box

/-! # Interchanging the variation parameter and a spatial derivative -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy hiding weight
open Submission.Lib.CliffordTriangle.Triangle
open MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleKernelEnergy.Euler

variable {p : Point}

theorem swap {f : ℝ × Point → ℝ} {g : ℝ × ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f (0,p))
    (hg : ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => f (s,q)) (g q) 0)
    (e : Point) :
    HasDerivAt (fun s => fderiv ℝ (fun q => f (s,q)) p e) (fderiv ℝ g p e) 0 := by
  let v : ℝ × Point := (1,0)
  let w : ℝ × Point := (0,e)
  let H := fun u x => fderiv ℝ f x u
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have d (u) : DifferentiableAt ℝ (H u) (0,p) := hd.clm_apply (differentiableAt_const _)
  have comm : fderiv ℝ (H w) (0,p) v = fderiv ℝ (H v) (0,p) w := by
    unfold H
    rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using (hf.isSymmSndFDerivAt (by simp)).eq v w
  have hn : ∀ᶠ x in 𝓝 (0,p), DifferentiableAt ℝ f x := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have hr (q : Point) : HasDerivAt (fun t : ℝ => (t,q)) v 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 q)
  have hz (s : ℝ) := (hasFDerivAt_const (𝕜 := ℝ) s p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p)
  have eg : g =ᶠ[𝓝 p] fun q => H v (0,q) := by
    filter_upwards [hg,(hz 0).continuousAt hn] with q hq hy
    exact hq.unique (hy.hasFDerivAt.comp_hasDerivAt 0 (hr q))
  have eg' : fderiv ℝ g p e = fderiv ℝ (H v) (0,p) w := by
    rw [eg.fderiv_eq]
    have hh := ((d v).hasFDerivAt.comp p (hz 0)).fderiv
    simp only [Function.comp_def] at hh
    rw [hh]
    rfl
  rw [eg',← comm]
  refine ((d w).hasFDerivAt.comp_hasDerivAt 0 (hr p)).congr_of_eventuallyEq ?_
  filter_upwards [(hr p).continuousAt hn] with s hs
  have hh := (hs.hasFDerivAt.comp p (hz s)).fderiv
  simp only [Function.comp_def] at hh
  rw [hh]
  rfl

def bend (A F : Function2) (s : ℝ) := shape A + s • variation F
def line (A F : Function2) (x : ℝ × Point) := base A x.2 + x.1 • vel F x.2

variable {A F V : ℝ × ℝ → ℝ}

theorem var_smooth (hf : ContDiff ℝ ∞ F) (hp : p ∈ strip) :
    ContDiffAt ℝ ∞ (variation F) p :=
  (contDiffAt_fst.sqrt hp.1.1.ne').mul hf.contDiffAt

theorem vel_smooth (hf : ContDiff ℝ ∞ F) (hp : p ∈ strip) :
    ContDiffAt ℝ ∞ (vel F) p := by
  have hr : ContDiffAt ℝ ∞ (fun q : Point => √q.1) p := contDiffAt_fst.sqrt hp.1.1.ne'
  have ha := dr_smooth hf
  have hb := dt_smooth hf
  unfold vel
  fun_prop

theorem base_smooth (ha : Data A) (hp : p ∈ strip) :
    ContDiffAt ℝ ∞ (base A) p :=
  contDiffAt_snd.prodMk ((vel_smooth (amp_smooth ha) hp).snd)

theorem frame_bend (ha : Data A) (hf : ContDiff ℝ ∞ F) (hp : p ∈ strip) (s : ℝ) :
    frame (bend A F s) p = line A F (s,p) := by
  have hb : DifferentiableAt ℝ (shape A) p :=
    (shape_smooth ha p.1 p.2 hp.1.1).differentiableAt (by simp)
  have hy := (var_smooth hf hp).differentiableAt (by simp)
  dsimp only [line,base]
  rw [vel_eq (amp_smooth ha) hp.1.1,vel_eq hf hp.1.1]
  dsimp only [frame,bend,dr,dt,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  rw [fderiv_add hb (hy.const_smul s),fderiv_const_smul hy]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,mul_zero,add_zero]
  change (p.2,shape A p + s * variation F p,_,_) = (p.2,shape A p + s * variation F p,_,_)
  dsimp only [speedR,shape,variation,amp]
  rw [show variation (amp A) = shape A from rfl]
  congr 3
  ring

theorem line_smooth (ha : Data A) (hf : ContDiff ℝ ∞ F) (hp : p ∈ strip) :
    ContDiffAt ℝ ∞ (line A F) (0,p) :=
  ((base_smooth ha hp).comp (0,p) contDiffAt_snd).add
    (contDiffAt_fst.smul ((vel_smooth hf hp).comp (0,p) contDiffAt_snd))

theorem line_d (A F : Function2) (p : Point) :
    HasDerivAt (fun s => line A F (s,p)) (vel F p) 0 := by
  unfold line
  simpa only [one_smul] using
    ((hasDerivAt_id' (0:ℝ)).smul_const (vel F p)).const_add (base A p)

@[simp] theorem line_zero (A F : Function2) (p : Point) :
    line A F (0,p) = base A p := by simp [line]

theorem line_pos (ha : Data A) (hf : ContDiff ℝ ∞ F) (hp : p ∈ strip) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < M (bend A F s) p := by
  have hc : Continuous mass := by
    unfold mass Submission.Lib.CliffordTriangle.Cylinder.area
    fun_prop
  have ht : 0 < mass (line A F (0,p)) := by rw [line_zero]; exact mass_pos ha (strip_subset hp)
  filter_upwards [(hc.continuousAt.comp (line_d A F p).continuousAt).eventually
    (lt_mem_nhds ht)] with s hs
  rw [← mass_eq,frame_bend ha hf hp]
  exact hs

theorem weight_smooth (hp : p ∈ strip) :
    ContDiffAt ℝ ∞ (fun q : Point => weight q.1) p := by
  have hn : 2*(1-p.1) ≠ 0 := by linarith [hp.1.2]
  have ht := pow_ne_zero 3 hn
  unfold weight rho
  fun_prop

def impulse (P : Space → ℝ) (A F V : Function2) (p : Point) :=
  weight p.1 * fderiv ℝ P (base A p) (vel F p) * variation V p

theorem impulse_smooth (ha : Data A) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V)
    (hp : p ∈ strip) {P : Space → ℝ} (h : ContDiffAt ℝ ∞ P (base A p)) :
    ContDiffAt ℝ ∞ (impulse P A F V) p :=
  ((weight_smooth hp).mul
    (((h.fderiv_right (by simp)).comp p (base_smooth ha hp)).clm_apply
      (vel_smooth hf hp))).mul (var_smooth hv hp)

theorem impulse_cont (ha : Data A) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V)
    {P : Space → ℝ} (h : ∀ x, 0 < mass x → ContDiffAt ℝ ∞ P x) :
    ContinuousOn (impulse P A F V) closedStrip := by
  have hw : ContinuousOn (fun p : Point => weight p.1) closedStrip := by
    refine (continuous_fst.mul (weight_cont.comp continuous_fst)).continuousOn.congr ?_
    intro q hq
    change weight q.1 = q.1 * Submission.Lib.CliffordEnergy.weight q.1
    rcases hq.1.2.eq_or_lt with e|e
    · simp [weight,rho,Submission.Lib.CliffordEnergy.weight,e]
    · rw [weight_eq e]; rfl
  intro q hq
  have hc := ((h _ (mass_pos ha hq)).fderiv_right (m := ∞) (by simp)).continuousAt
  have hy : Continuous (variation V) := continuous_fst.sqrt.mul hv.continuous
  exact ((hw q hq).mul
    (((hc.comp (base_cont ha).continuousAt).clm_apply
      (vel_cont hf).continuousAt).continuousWithinAt)).mul hy.continuousWithinAt


theorem component (ha : Data A) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V)
    (hp : p ∈ strip) {P : Space → ℝ} (h : ∀ x, 0 < mass x → ContDiffAt ℝ ∞ P x)
    {ψ : ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ) (e : Point) :
    HasDerivAt (fun s => fderiv ℝ (fun q => ψ q *
      (weight q.1 * P (line A F (s,q)) * variation V q)) p e)
      (fderiv ℝ (fun q => ψ q * impulse P A F V q) p e) 0 := by
  let f : ℝ × Point → ℝ := fun x => ψ x.2 *
    (weight x.2.1 * P (line A F x) * variation V x.2)
  have hl : 0 < mass (line A F (0,p)) := by rw [line_zero]; exact mass_pos ha (strip_subset hp)
  have hw : ContDiffAt ℝ ∞ (fun x : ℝ × Point => weight x.2.1) (0,p) :=
    (weight_smooth hp).comp (0,p) (f := Prod.snd) contDiffAt_snd
  have hv' : ContDiffAt ℝ ∞ (fun x : ℝ × Point => variation V x.2) (0,p) :=
    (var_smooth hv hp).comp (0,p) (f := Prod.snd) contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ f (0,p) :=
    (hs.contDiffAt.comp (0,p) contDiffAt_snd).mul
      ((hw.mul
        ((h _ hl).comp (0,p) (line_smooth ha hf hp))).mul
        hv')
  apply swap hd _ e
  filter_upwards [region.openSet.eventually_mem hp] with q hq
  have hx : 0 < mass (line A F (0,q)) := by rw [line_zero]; exact mass_pos ha (strip_subset hq)
  have he := ((h _ hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (line_d A F q)
  rw [line_zero] at he
  exact ((he.const_mul (weight q.1)).mul_const (variation V q)).const_mul (ψ q)

theorem flux_variation (ha : Data A) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V)
    (hp : p ∈ strip) :
    HasDerivAt (fun s => dr (fluxR (bend A F s) * variation V) p +
      dt (fluxZ (bend A F s) * variation V) p)
      (dr (radialFlux (impulse posR A F V)) p + dt (angularFlux (impulse posZ A F V)) p) 0 := by
  have hr := component ha hf hv hp (P := posR) (fun _ h => (regularity h).1)
    (ψ := fun q => speedR q.1) (by unfold speedR; fun_prop) (1,0)
  have hz := component ha hf hv hp (P := posZ) (fun _ h => (regularity h).2)
    (ψ := fun q => 1-q.2^2) (by fun_prop) (0,1)
  apply (hr.fun_add hz).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro s
  have h1 : fluxR (bend A F s) * variation V =ᶠ[𝓝 p] fun q =>
      speedR q.1 * (weight q.1 * posR (line A F (s,q)) * variation V q) := by
    filter_upwards [region.openSet.eventually_mem hp] with q hq
    rw [Pi.mul_apply,(flux_eq _ _).1,frame_bend ha hf hq,mul_assoc]
  have h2 : fluxZ (bend A F s) * variation V =ᶠ[𝓝 p] fun q =>
      (1-q.2^2) * (weight q.1 * posZ (line A F (s,q)) * variation V q) := by
    filter_upwards [region.openSet.eventually_mem hp] with q hq
    rw [Pi.mul_apply,(flux_eq _ _).2,frame_bend ha hf hq,mul_assoc]
  dsimp only [dr,dt]
  rw [h1.fderiv_eq,h2.fderiv_eq]

theorem gradient_eq (ha : Data A) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V)
    (hp : p ∈ strip) :
    (fun s => first (bend A F s) (variation V) p) =ᶠ[𝓝 (0:ℝ)]
    fun s => weight p.1 * fderiv ℝ lag (line A F (s,p)) (vel V p) := by
  have he : vector (variation V) p = vel V p := (vel_eq hv hp.1.1).symm
  filter_upwards [line_pos ha hf hp] with s hs
  rw [first_eq _ _ hs,frame_bend ha hf hp,he]

set_option maxHeartbeats 550000 in
theorem first_variation (ha : Data A) (hf : ContDiff ℝ ∞ F) (hv : ContDiff ℝ ∞ V)
    (hp : p ∈ strip) :
    HasDerivAt (fun s => first (bend A F s) (variation V) p) (pair A F V p) 0 := by
  have hx : 0 < mass (line A F (0,p)) := by rw [line_zero]; exact mass_pos ha (strip_subset hp)
  have hs := (lag_smooth hx).fderiv_right (m := ∞) (by simp)
  have hd := ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (line_d A F p)).clm_apply (hasDerivAt_const (0:ℝ) (vel V p))
  rw [line_zero,map_zero,add_zero] at hd
  rw [pair,weight_eq hp.1.2]
  exact (hd.const_mul (weight p.1)).congr_of_eventuallyEq (gradient_eq ha hf hv hp)

end Submission.Obl.Clifford__triangleKernelEnergy.Euler
