import Submission.Obl.Clifford__triangleKernelEnergy.Weak

/-! # First order contact of variations in both coordinates of a strip

Contact on an open set persists after spatial differentiation. Consequently
the strip residual has the same derivative along two such variations. -/

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordTriangle.Cylinder hiding strip
open Submission.Lib.CliffordEnergy (Point)
open Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleKernelEnergy.Motion

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
abbrev Path (X : Type) := ℝ → Point → X
def Smooth (f : Path E) := ∀ p ∈ strip, ContDiffAt ℝ ∞ (Function.uncurry f) (0,p)

structure Contact (f g : Path E) : Prop where
  fst : Smooth f
  snd : Smooth g
  val : ∀ p ∈ strip, f 0 p = g 0 p
  speed : ∀ p ∈ strip, ∃ v, HasDerivAt (fun t => f t p) v 0 ∧ HasDerivAt (fun t => g t p) v 0

variable {f g : Path E} {a b : Path G} {p : Point}

theorem Contact.prod (h : Contact f g) (k : Contact a b) :
    Contact (fun s x => (f s x,a s x)) (fun s x => (g s x,b s x)) := by
  refine ⟨fun x hx => (h.fst x hx).prodMk (k.fst x hx),
    fun x hx => (h.snd x hx).prodMk (k.snd x hx),fun x hx => ?_,fun x hx => ?_⟩
  · rw [h.val x hx,k.val x hx]
  obtain ⟨v,hv,hv'⟩ := h.speed x hx
  obtain ⟨w,hw,hw'⟩ := k.speed x hx
  exact ⟨(v,w),hv.prodMk hw,hv'.prodMk hw'⟩

theorem Contact.map (h : Contact f g) {u : E → G} (hu : ContDiff ℝ ∞ u) :
    Contact (fun s x => u (f s x)) (fun s x => u (g s x)) := by
  refine ⟨fun x hx => hu.contDiffAt.comp (0,x) (h.fst x hx),
    fun x hx => hu.contDiffAt.comp (0,x) (h.snd x hx),fun x hx => congrArg u (h.val x hx),
    fun x hx => ?_⟩
  obtain ⟨v,hv,hv'⟩ := h.speed x hx
  have hl := (hu.differentiable (by simp) (f 0 x)).hasFDerivAt.comp_hasDerivAt 0 hv
  have hr := (hu.differentiable (by simp) (g 0 x)).hasFDerivAt.comp_hasDerivAt 0 hv'
  rw [h.val x hx] at hl
  exact ⟨_,hl,hr⟩

theorem Contact.fixed (F : Point → E) (hF : ContDiff ℝ ∞ F) :
    Contact (fun _ => F) (fun _ => F) := by
  have h : Smooth (fun _ => F) := fun _ _ => (hF.comp contDiff_snd).contDiffAt
  exact ⟨h,h,fun _ _ => rfl,fun _ _ => ⟨0,hasDerivAt_const _ _,hasDerivAt_const _ _⟩⟩

variable {u v : Path ℝ}

def spatial (e : Point) (u : Path ℝ) : Path ℝ := fun s x => fderiv ℝ (u s) x e

theorem spatial_smooth (h : Smooth u) (e : Point) : Smooth (spatial e u) := by
  intro x hx
  have hd : ContDiffAt ℝ ∞ (fun y : ℝ × Point => fderiv ℝ (u y.1) y.2) (0,x) :=
    ContDiffAt.fderiv (n := ∞) (f := fun y : ℝ × Point => u y.1) (g := Prod.snd)
      ((h x hx).comp (g := Function.uncurry u) (f := fun a : (ℝ × Point) × Point =>
        (a.1.1,a.2)) _ (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)
  exact hd.clm_apply contDiffAt_const

theorem Contact.spatial (h : Contact u v) (e : Point) :
    Contact (spatial e u) (spatial e v) := by
  refine ⟨spatial_smooth h.fst e,spatial_smooth h.snd e,fun x hx => ?_,fun x hx => ?_⟩
  · have hv : u 0 =ᶠ[𝓝 x] v 0 := by
      filter_upwards [Euler.region.openSet.eventually_mem hx] with q hq using h.val q hq
    exact DFunLike.congr_fun hv.fderiv_eq e
  let w := fun q => deriv (fun t => u t q) 0
  have hh : ∀ᶠ q in 𝓝 x, HasDerivAt (fun t => u t q) (w q) 0 ∧
      HasDerivAt (fun t => v t q) (w q) 0 := by
    filter_upwards [Euler.region.openSet.eventually_mem hx] with q hq
    obtain ⟨a,ha,hb⟩ := h.speed q hq
    dsimp only [w]
    rw [ha.deriv]
    exact ⟨ha,hb⟩
  exact ⟨_,Euler.swap (h.fst x hx) (hh.mono fun _ hh' => hh'.1) e,
    Euler.swap (h.snd x hx) (hh.mono fun _ hh' => hh'.2) e⟩

abbrev Six := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def entries (j : Jet) : Six := (j.y,j.a,j.b,j.c,j.d,j.e)
def asJet (x : Six) : Jet := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩

theorem Contact.jets (h : Contact u v) :
    Contact (fun s x => entries (jet (u s) x)) (fun s x => entries (jet (v s) x)) := by
  have hr := h.spatial (1,0)
  have hz := h.spatial (0,1)
  have hm := ((hr.spatial (0,1)).prod (hz.spatial (1,0))).map
    (u := fun t : ℝ × ℝ => t.1 + t.2) (by fun_prop)
  exact h.prod (hr.prod (hz.prod ((hr.spatial (1,0)).prod (hm.prod (hz.spatial (0,1))))))

open Submission.Lib.CliffordTriangle

def residual (u v : Path ℝ) : Path ℝ := fun s x =>
  Cylinder.strip (radial 0 x.1) (driftR 0 x.1) (halfDeriv 0 x.1) (rAxis x.1)
    (jet (u s) x) (jet (v s) x)

def evaluate (x : Point × Six × Six) :=
  Cylinder.strip (radial 0 x.1.1) (driftR 0 x.1.1) (halfDeriv 0 x.1.1) (rAxis x.1.1)
    (asJet x.2.1) (asJet x.2.2)

theorem evaluate_smooth : ContDiff ℝ ∞ evaluate := by
  unfold evaluate
  dsimp only [Cylinder.strip,asJet,rAxis,Cylinder.pair,lower,lengthSq,radial,driftR,halfDeriv]
  fun_prop

theorem Contact.residuals {U V : Path ℝ} (h : Contact u v) (k : Contact U V) :
    Contact (residual u U) (residual v V) :=
  ((Contact.fixed id contDiff_id).prod (h.jets.prod k.jets)).map evaluate_smooth

end Submission.Obl.Clifford__triangleKernelEnergy.Motion
