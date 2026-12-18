import Submission.Obl.Clifford__triangleFirstBound.Graph
import Submission.Obl.Clifford__triangleKernelEnergy.Swap
import Submission.Lib.CliffordAngularProfile

/-! A variation of parametrized graphs can be tested using only its position
and velocity fields at parameter zero. -/

open Set Filter
open scoped Topology ContDiff
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordTriangle.Triangle (chart time target)
open Submission.Lib.CliffordAngularCenter (defect)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleFirstBound

open CliffordStripModel
open CliffordAngularProfile (smooth_partial)
open Submission.Obl.Clifford__triangleKernelEnergy.Euler (swap)

variable {F : ℝ → Shape} {V : Shape} {p : Pair}

theorem record_smooth (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (fun x : ℝ × Pair => record 0 (jet (F x.1) x.2) x.2.1 x.2.2) := by
  have hr : ContDiff ℝ ∞ (fun x : ℝ × Pair => dr (F x.1) x.2) := smooth_partial hf (1,0)
  have ht : ContDiff ℝ ∞ (fun x : ℝ × Pair => dt (F x.1) x.2) := smooth_partial hf (0,1)
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_snd.fst
  · exact contDiff_snd.snd
  · exact hf
  · exact hr
  · exact ht
  · exact smooth_partial hr (1,0)
  · exact (smooth_partial hr (0,1)).add (smooth_partial ht (1,0))
  · exact smooth_partial ht (0,1)

theorem record_deriv (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (hv : ∀ᶠ z in 𝓝 p, HasDerivAt (fun s => F s z) (V z) 0) :
    HasDerivAt (fun s => record 0 (jet (F s) p) p.1 p.2) (record 0 (jet V p) 0 0) 0 := by
  have hr : ContDiff ℝ ∞ (fun x : ℝ × Pair => dr (F x.1) x.2) := smooth_partial hf (1,0)
  have ht : ContDiff ℝ ∞ (fun x : ℝ × Pair => dt (F x.1) x.2) := smooth_partial hf (0,1)
  have hvr : ∀ᶠ z in 𝓝 p, HasDerivAt (fun s => dr (F s) z) (dr V z) 0 :=
    hv.eventually_nhds.mono fun _ h => swap hf.contDiffAt h (1,0)
  have hvt : ∀ᶠ z in 𝓝 p, HasDerivAt (fun s => dt (F s) z) (dt V z) 0 :=
    hv.eventually_nhds.mono fun _ h => swap hf.contDiffAt h (0,1)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 p.1
  · exact hasDerivAt_const 0 p.2
  · exact hv.self_of_nhds
  · exact hvr.self_of_nhds
  · exact hvt.self_of_nhds
  · exact swap hr.contDiffAt hvr (1,0)
  · exact (swap hr.contDiffAt hvr (0,1)).fun_add (swap ht.contDiffAt hvt (1,0))
  · exact swap ht.contDiffAt hvt (0,1)

set_option maxHeartbeats 3500000 in
theorem graph_smooth (r : ℝ) :
    Differentiable ℝ (fun x : Data × Data => graph 0 r (read x.1) (read x.2)) := by
  simp only [graph,contract,detN,bend,adj,radialForm,zeroth,action,Coeff.shift,
    Coeff.ax,Coeff.pair,Coeff.diff,CliffordAngular.Angular.read]
  fun_prop

def path (A V : Shape) (s : ℝ) := A + s • V

theorem path_smooth {A : Shape} (ha : ContDiff ℝ ∞ A) (hv : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (Function.uncurry (path A V)) :=
  (ha.comp contDiff_snd).add (contDiff_fst.smul (hv.comp contDiff_snd))

theorem path_zero (A V : Shape) : path A V 0 = A := by simp [path]

theorem path_d (A V : Shape) (z : Pair) : HasDerivAt (fun s => path A V s z) (V z) 0 := by
  simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (V z)).const_add (A z))

theorem defect_path {G U : Shape} (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) :
    ContDiff ℝ 1 (fun x : ℝ × Pair => defect 0 (path G U x.1) x.2) := by
  have hf := path_smooth hg hu
  exact contDiff_pi.mp (eval_smooth.comp ((hf.prodMk (record_smooth hf)).of_le (by simp))) 2


def graphFn (r : ℝ) (x : Data × Data) :=
  graph 0 r (CliffordAngular.Angular.read x.1) (CliffordAngular.Angular.read x.2)

def jetPair (p : Pair) (f g : Shape) : Data × Data :=
  (record 0 (jet f p) p.1 p.2, record 0 (jet g p) p.1 p.2)

theorem graph_deriv {Q : ℝ → Shape} {W : Shape}
    (hf : ContDiff ℝ ∞ (Function.uncurry F))
    (hq : ContDiff ℝ ∞ (Function.uncurry Q))
    (hv : ∀ᶠ z in 𝓝 p, HasDerivAt (fun s => F s z) (V z) 0)
    (hw : ∀ᶠ z in 𝓝 p, HasDerivAt (fun s => Q s z) (W z) 0) :
    HasDerivAt (fun s => graph 0 p.1 (jet (F s) p) (jet (Q s) p))
      (fderiv ℝ (graphFn p.1) (jetPair p (F 0) (Q 0))
        (record 0 (jet V p) 0 0, record 0 (jet W p) 0 0)) 0 := by
  have h : Differentiable ℝ (graphFn p.1) := graph_smooth _
  exact (h _).hasFDerivAt.comp_hasDerivAt (f := fun s => jetPair p (F s) (Q s)) 0
    ((record_deriv hf hv).prodMk (record_deriv hq hw))

variable {A G U : Shape}

theorem moved_defect (ha : CliffordTriangle.Triangle.Data A)
    (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U)
    (he : ∀ z ∈ domain, defect 0 G (chart A z) = 0)
    (hp : p ∈ domain)
    (hz : deriv (fun s => defect 0 (path G U s) (chart A p)) 0 = 0) (V : Shape) :
    HasDerivAt (fun s => defect 0 (path G U s) (chart (path A V s) p)) 0 0 := by
  let f : ℝ × Pair → ℝ := fun x => defect 0 (path G U x.1) x.2
  have hf : Differentiable ℝ f := (defect_path hg hu).differentiable one_ne_zero
  let L := fderiv ℝ f (0,chart A p)
  have hd : HasFDerivAt f L (0,chart A p) := (hf _).hasFDerivAt
  have h₁ : L (1,0) = 0 := by
    have h := hd.comp_hasDerivAt (f := fun s => (s,chart A p)) 0
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
    exact h.deriv.symm.trans hz
  let base : Pair → ℝ × Pair := fun z => (0,chart A z)
  have hb : Differentiable ℝ base := (differentiable_const _).prodMk
    ((CliffordTriangle.Triangle.chart_smooth ha).differentiable (by simp))
  have hzero : EqOn (f ∘ base) (fun _ => 0) domain := by
    intro z h
    change defect 0 (path G U 0) (chart A z) = 0
    rw [path_zero,he _ h]
  have hdiff := eq_derivative (hf.comp hb) (differentiable_const _) hzero hp
  rw [fderiv_const_apply,(hd.comp (f := base) p (hb p).hasFDerivAt).fderiv] at hdiff
  have h₂ : L (0,0,dt (time A) p) = 0 := by
    have e : fderiv ℝ base p (0,1) = (0,0,dt (time A) p) := by
      have ht := (((CliffordTriangle.Triangle.time_smooth ha).differentiable (by simp)) p)
      rw [show fderiv ℝ base p = _ from ((hasFDerivAt_const (0 : ℝ) p).prodMk
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk ht.hasFDerivAt)).fderiv]
      rfl
    rw [← e]
    exact DFunLike.congr_fun hdiff (0,1)
  have h₃ : L (1,0,p.2*V p) = 0 := by
    have hne := (ha.slope p).ne'
    have e : ((1,0,p.2*V p) : ℝ × Pair) =
        (1,0) + (p.2*V p/dt (time A) p) • ((0,0,dt (time A) p) : ℝ × Pair) := by
      simp [Prod.smul_mk,div_mul_cancel₀ _ hne]
    rw [e,map_add,map_smul,h₁,h₂,smul_zero,zero_add]
  have hc : HasDerivAt (fun s => (s,chart (path A V s) p)) (1,0,p.2*V p) 0 :=
    (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ p.1).prodMk ((path_d A V p).const_mul p.2))
  have hd' : HasFDerivAt f L (0,chart (path A V 0) p) := by rw [path_zero]; exact hd
  have H := hd'.comp_hasDerivAt (f := fun s => (s,chart (path A V s) p)) 0 hc
  rw [h₃] at H
  exact H


def speedQ (A V : Shape) (z : Pair) := -2 * z.1 * A z * T V z

theorem D_vel (A V : Shape) (z : Pair) :
    HasDerivAt (fun s => D (path A V s) z) (speedQ A V z) 0 := by
  have h := ((((path_d A V z).pow 2).const_mul z.1).const_sub 1).const_mul z.2
  rw [path_zero] at h
  convert! h using 1
  simp only [speedQ,T]
  norm_num
  ring

theorem angular_vel (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) {z : Pair}
    (he : U (chart A z) = -(dt G (chart A z) + 2*z.1*A z) * T V z) :
    HasDerivAt (fun s => path G U s (chart (path A V s) z)) (speedQ A V z) 0 := by
  let t := fun s => T (path A V s) z
  have ht : HasDerivAt t (T V z) 0 := (path_d A V z).const_mul z.2
  have hg' := (CliffordAngularCenter.axis_dt hg z.1 (t 0)).comp 0 ht
  have hu' := (CliffordAngularCenter.axis_dt hu z.1 (t 0)).comp 0 ht
  have h := hg'.fun_add ((hasDerivAt_id' 0).fun_mul hu')
  have eq : (z.1,t 0) = chart A z := by simp [t,path_zero]; rfl
  simp only [Function.comp_apply,eq,one_mul,zero_mul,add_zero,he] at h
  convert! h using 1
  dsimp only [speedQ]
  ring

set_option maxHeartbeats 700000 in
theorem derivative_transfer (ha : CliffordTriangle.Triangle.Data A)
    (hg : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V)
    (hc : ∀ z, G (chart A z) = target A z)
    (he : ∀ z ∈ domain, defect 0 G (chart A z) = 0)
    (hp : p ∈ domain)
    (hz : deriv (fun s => defect 0 (path G U s) (chart A p)) 0 = 0)
    (hm : ∀ᶠ z in 𝓝 p, U (chart A z) = -(dt G (chart A z) + 2*z.1*A z) * T V z) :
    deriv (fun s => scalar 0 (path A V s) p) 0 = 0 := by
  let R := path A V
  let S := path G U
  let f := fun s => T (R s)
  let g := fun s => D (R s)
  let h := fun s => S s ∘ chart (R s)
  have hs := path_smooth ha.smooth hv
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := contDiff_snd.snd.mul hs
  have hg' : ContDiff ℝ ∞ (Function.uncurry g) :=
    contDiff_snd.snd.mul (contDiff_const.sub (contDiff_snd.fst.mul (hs.pow 2)))
  have hh : ContDiff ℝ ∞ (Function.uncurry h) := (path_smooth hg hu).comp
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk hf))
  have h0 : h 0 = g 0 := by
    dsimp only [g,h,R,S]
    rw [path_zero,path_zero]
    exact funext hc
  have hf' : ∀ᶠ z in 𝓝 p, HasDerivAt (fun s => f s z) (T V z) 0 :=
    .of_forall fun z => (path_d A V z).const_mul z.2
  have gd := graph_deriv hf hg' hf' (.of_forall (D_vel A V))
  have hd := graph_deriv hf hh hf' (hm.mono fun _ hx => angular_vel hg hu hx)
  rw [h0] at hd
  have hr (s) : ContDiff ℝ ∞ (R s) := ha.smooth.add (contDiff_const.smul hv)
  have ht (s) : ContDiff ℝ ∞ (S s) := hg.add (contDiff_const.smul hu)
  have hg0 : HasDerivAt (fun s => graph 0 p.1 (jet (f s) p) (jet (h s) p)) 0 0 := by
    have ht' : DifferentiableAt ℝ (fun s => dt (f s) p ^ 3) 0 :=
      (((smooth_partial hf (0,1)).comp (contDiff_id.prodMk contDiff_const)).pow 3).differentiable
        (by simp) 0
    have H := ht'.hasDerivAt.fun_mul (moved_defect ha hg hu he hp hz V)
    rw [path_zero,path_zero,he _ hp,mul_zero,mul_zero,add_zero] at H
    apply H.congr_of_eventuallyEq
    exact .of_forall fun s => graph_pullback 0 (hr s) (ht s) p
  have ne : 1+p.1*A p^2 ≠ 0 := by
    have h := (abs_nonneg _).trans hp.1
    positivity
  rw [hd.unique hg0] at gd
  have gz : graph 0 p.1 (jet (f 0) p) (jet (g 0) p) = 0 := by
    rw [← h0,show graph 0 p.1 (jet (f 0) p) (jet (h 0) p) = _ from graph_pullback 0 (hr 0) (ht 0) p]
    dsimp only [R,S]
    rw [path_zero,path_zero,he _ hp,mul_zero]
  have hm' := ((((path_d A V p).pow 2).const_mul p.1).const_add 1).pow 3
  have hd' := gd.div hm' (by simp only [Pi.pow_apply,path_zero]; exact pow_ne_zero _ ne)
  rw [gz,zero_mul,zero_mul,sub_zero,zero_div] at hd'
  apply HasDerivAt.deriv
  apply hd'.congr_of_eventuallyEq
  refine .of_forall fun s => ?_
  change scalar 0 (R s) p = graph 0 p.1 (jet (T (R s)) p) (jet (D (R s)) p) /
    (1+p.1*R s p^2)^3
  rw [closed_graph_scalar 0 (hr s) hp,mul_div_cancel_left₀]
  have hnn := (abs_nonneg _).trans hp.1
  positivity

end Submission.Obl.Clifford__triangleFirstBound
