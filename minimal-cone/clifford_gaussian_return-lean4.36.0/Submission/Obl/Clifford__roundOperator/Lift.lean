import Submission.Obl.Clifford__roundOperator.Tube
import Submission.Obl.Clifford__roundOperator.Operator

/-! Lift the section and tube inverse through the squared radius map, with no
division by the length of the axial vector. -/
open CliffordGaussianReturn hiding disk
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordRound
  Submission.Lib.CliffordSobolev
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Submission.Obl.Clifford__roundOperator

open Submission.Obl.Clifford__interiorJetBounds
open Submission.Lib.CliffordJacobi (regular_near)
variable {H V U B : Profile} {δ e t a r s : ℝ} {J : Y → X} {k : ℕ}
  {q : Point} {y : Y} {p : Pt k} {x : W k}


section EqSmooth
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {w : A}
  {F : A → Profile} {l : A → ℝ} {z : A → Point}

theorem smooth_partial (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (w,q)) :
    ContDiffAt ℝ ∞ (fun p : A × Point => fderiv ℝ (F p.1) p.2) (w,q) :=
  ContDiffAt.fderiv (n := ∞) (f := fun p : A × Point => F p.1) (g := Prod.snd)
    (hf.comp (g := Function.uncurry F) (f := fun p : (A × Point) × Point => (p.1.1,p.2)) _
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)

theorem smooth_equation (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (w,z w))
    (hz : ContDiffAt ℝ ∞ z w) (hl : ContDiffAt ℝ ∞ l w) :
    ContDiffAt ℝ ∞ (fun u => equation (l u) (F u) (z u)) w := by
  have h := smooth_partial hf
  have hg : ContDiffAt ℝ ∞ (Function.uncurry fun u => gx (F u)) (w,z w) :=
    contDiffAt_pi.mpr fun _ => h.clm_apply contDiffAt_const
  have hd : ContDiffAt ℝ ∞ (Function.uncurry fun u => ds (F u)) (w,z w) :=
    h.clm_apply contDiffAt_const
  have hg' : ContDiffAt ℝ ∞ (fun u => gx (F u) (z u)) w :=
    hg.comp (g := Function.uncurry fun u => gx (F u)) w (contDiffAt_id.prodMk hz)
  have hd' : ContDiffAt ℝ ∞ (fun u => ds (F u) (z u)) w :=
    hd.comp (g := Function.uncurry fun u => ds (F u)) w (contDiffAt_id.prodMk hz)
  have h₁ := hg.fderiv hz (by simp)
  have h₂ := hd.fderiv hz (by simp)
  have hv : ContDiffAt ℝ ∞ (fun u => velocity (l u) (F u) (z u)) w := by
    unfold velocity
    fun_prop
  unfold equation normalSq traceTerm normalTerm dot
  fun_prop

theorem fixed_smooth (hf : ContDiffAt ℝ ∞ H q) (r : ℝ) :
    ContDiffAt ℝ ∞ (equation r H) q :=
  smooth_equation (F := fun _ => H) (l := fun _ => r) (z := id)
    (hf.comp _ contDiffAt_snd) contDiffAt_id contDiffAt_const
end EqSmooth

def liftAt (C : Geo H δ J k e) (p : Pt k) (s : ℝ) : W k :=
  Sum.elim (C.atHeight (foot p) s).1 (e⁻¹ • axial p)

def heightV (J : Y → X) (e : ℝ) (V : Profile) (y : Y) (c : ℝ) :=
  -(e * (V (base J y) + c))

namespace Geo
variable (C : Geo H δ J k e)

def coords (x : W k) := C.G (orbit (scale k) x)

def project (x : W k) : Pt k :=
  Sum.elim (C.coords x).1 ((e / (C.coords x).2.2) • partZ x)

def gamma (V : Profile) (w : Pt k × ℝ) : W k :=
  liftAt C w.1 (heightV J e V (foot w.1) w.2)

def model (V : Profile) (t : ℝ) : Model k where
  F := coneFn k (H + e • V)
  R x := e * (C.coords x).2.2
  P := C.project
  γ := C.gamma V
  D x := equation (scale k) H (orbit (scale k) x) - equation 0 H (orbit (scale k) x)
  t := t

def Valid (x : W k) := frame H J (C.coords x) = orbit (scale k) x ∧
  ContDiffAt ℝ ∞ C.G (orbit (scale k) x) ∧ |(C.coords x).2.1| < δ/2 ∧
  0 < (C.coords x).2.2 ∧ orbit (scale k) x ≠ 0

theorem orbit_lift (hp : p ∈ shell k) (s : ℝ) :
    orbit (scale k) (liftAt C p s) = C.atHeight (foot p) s := by
  refine Prod.ext rfl ?_
  change scale k * dot (e⁻¹ • axial p) (e⁻¹ • axial p) = 1 - dot (foot p) (foot p)
  rw [dot_left,dot_right,← foot_height hp,← C.sq]
  have := C.he
  field_simp

theorem coords_lift (hp : p ∈ shell k) (hs : |s| < 2*e) :
    C.coords (liftAt C p s) = (foot p, C.g (base J (foot p),s),1) := by
  unfold coords
  rw [C.orbit_lift hp]
  simpa only [Frame.dilate_one] using C.g_at (foot_disk hp) hs zero_lt_one

theorem project_lift (hp : p ∈ shell k) (hs : |s| < 2*e) :
    C.project (liftAt C p s) = p := by
  unfold project
  rw [C.coords_lift hp hs]
  change Sum.elim (foot p) ((e / 1) • e⁻¹ • axial p) = p
  rw [div_one,smul_inv_smul₀ C.he.ne']
  funext i
  cases i <;> rfl

theorem near_lift (hp : p ∈ shell k) (hs : |s| < 2*e) :
    ∀ᶠ x in 𝓝 (liftAt C p s), C.Valid x := by
  have h := C.g_near (foot_disk hp) hs zero_lt_one
  rw [Frame.dilate_one,← C.orbit_lift hp] at h
  exact ((orbit_smooth k (scale k)).continuous.tendsto _).eventually h

variable {C}

theorem Valid.shell (hx : C.Valid x) : C.project x ∈ shell k := by
  have h : (C.coords x).2.2 ^ 2 * (1 - dot (C.coords x).1 (C.coords x).1) =
      scale k * dot (partZ x) (partZ x) := congrArg Prod.snd hx.1
  change dot (C.project x) (C.project x) = 1
  rw [dot_def,Fintype.sum_sum_type]
  change dot (C.coords x).1 (C.coords x).1 +
    dot ((e / (C.coords x).2.2) • partZ x) ((e / (C.coords x).2.2) • partZ x) = 1
  rw [dot_left,dot_right,← mul_assoc,← _root_.sq,div_pow,C.sq,div_mul_eq_mul_div,← h,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hx.2.2.2.1.ne')]
  ring

theorem Valid.disk (hx : C.Valid x) : (C.coords x).1 ∈ disk := foot_disk hx.shell

theorem Valid.trace (hx : C.Valid x) (hv : InBall H δ V) :
    V (orbit (scale k) x) = (C.coords x).2.2 * V (base J (foot (C.project x))) := by
  let z := C.coords x
  have h := C.on_base hx.disk
  have h₀ : 0 ≤ (tube H (base J z.1) z.2.1).2 := h.1.1
  rw [← hx.1]
  exact (hv.1.2.1 _ _ h₀ z.2.2 hx.2.2.2.1).trans
    (congrArg (z.2.2 * ·) (inner_trace hv h hx.2.2.1))

theorem Valid.reg (hx : C.Valid x) (hv : InBall H δ V) (t : ℝ) :
    (C.model V t).reg x := by
  have ho := (orbit_smooth k (scale k)).contDiffAt (x := x)
  have hc : ContDiffAt ℝ ∞ C.coords x := hx.2.1.comp x ho
  have hz : ContDiffAt ℝ ∞ (fun x : W k => (e / (C.coords x).2.2) • partZ x) x :=
    (contDiffAt_const.div hc.snd.snd hx.2.2.2.1.ne').smul (pz k).contDiff.contDiffAt
  have hp : ContDiffAt ℝ ∞ C.project x := by
    apply contDiffAt_pi.mpr
    rintro (i|i)
    · exact contDiffAt_pi.mp hc.fst i
    · exact contDiffAt_pi.mp hz i
  have hh := (regular_near C.hh.smooth hx.2.2.2.2).self_of_nhds
  exact ⟨(hh.add (((regular_near hv.1.1 hx.2.2.2.2).self_of_nhds).const_smul e)).comp x ho,
    contDiffAt_const.mul hc.snd.snd,hp,((fixed_smooth hh _).sub (fixed_smooth hh _)).comp x ho⟩


variable (C)

include C in
theorem height_sm (hv : InBall H δ V) (hy : y ∈ disk) (c : ℝ) :
    ∀ᶠ z in 𝓝 (y,c), ContDiffAt ℝ ∞ (fun w : Y × ℝ => heightV J e V w.1 w.2) z := by
  have hb := C.base_sm hy
  have hm := hb.self_of_nhds.continuousAt.eventually
    (regular_near hv.1.1 (Frame.section_ne (C.on_base hy).1))
  filter_upwards [continuousAt_fst.eventually (hb.and hm)] with z hz
  exact (contDiffAt_const.mul (((hz.2.comp _ hz.1).comp z contDiffAt_fst).add contDiffAt_snd)).neg

theorem gamma_sm (hv : InBall H δ V) (hp : p ∈ shell k) :
    ∀ᶠ z in 𝓝 (p,(0:ℝ)), ContDiffAt ℝ ∞ (C.gamma V) z := by
  have hf : ContDiff ℝ ∞ (fun z : Pt k × ℝ => (foot z.1,z.2)) := by
    unfold foot; fun_prop
  let f (z : Pt k × ℝ) := (foot z.1,heightV J e V (foot z.1) z.2)
  have ht : ∀ᶠ z in 𝓝 (p,(0:ℝ)), ContDiffAt ℝ ∞ f z := by
    filter_upwards [(hf.continuous.tendsto (p,0)).eventually
      (C.height_sm hv (foot_disk hp) 0)] with z hz
    exact hf.fst.contDiffAt.prodMk (hz.comp (g := fun w : Y × ℝ => heightV J e V w.1 w.2) z hf.contDiffAt)
  have h₁ := C.ht_sm (foot_disk hp) (C.bound (foot_disk hp) hv (s := 0) (by simp))
  filter_upwards [ht,ht.self_of_nhds.continuousAt.eventually h₁] with w hw hw'
  have hx := (hw'.comp w hw).fst
  have hz : ContDiffAt ℝ ∞ (fun z : Pt k × ℝ => e⁻¹ • axial z.1) w := by
    unfold axial; fun_prop
  apply contDiffAt_pi.mpr
  rintro (i|i)
  · exact contDiffAt_pi.mp hx i
  · exact contDiffAt_pi.mp hz i

theorem chart (hv : InBall H δ V) (t : ℝ) : (C.model V t).Chart e := by
  refine ⟨C.he,fun _ hp => C.gamma_sm hv hp,?_,?_,?_,?_⟩
  · intro p hp c hc
    filter_upwards [C.near_lift hp (C.bound (foot_disk hp) hv hc)] with x hx
    exact ⟨hx.reg hv t,hx.shell⟩
  · intro p hp c hc
    exact C.project_lift hp (C.bound (foot_disk hp) hv hc)
  · intro p hp
    change e * (C.coords (liftAt C p (heightV J e V (foot p) 0))).2.2 = e
    rw [C.coords_lift hp (s := heightV J e V (foot p) 0) (C.bound (foot_disk hp) hv (by simp))]
    exact mul_one _
  · intro p hp c hc
    have hs : |heightV J e V (foot p) c| < 2*e := C.bound (foot_disk hp) hv hc
    change (H + e • V) (orbit (scale k) (liftAt C p (heightV J e V (foot p) c))) = _
    rw [C.orbit_lift hp, Pi.add_apply,Pi.smul_apply,smul_eq_mul,C.val (foot_disk hp) hs,
      C.trace (foot_disk hp) hs hv]
    unfold heightV
    ring

omit C in
theorem curvature_congr {f g : W k → ℝ} (h : f =ᶠ[𝓝 x] g) :
    curvature f x = curvature g x := by
  have hg : grad f =ᶠ[𝓝 x] grad g := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz using congrArg vec hz
  simp only [curvature,hg.self_of_nhds,hg.fderiv_eq (𝕜 := ℝ)]

theorem transfer {u : Fn k} (hv : InBall H δ V) (hp : p ∈ shell k)
    (hu : Smooth u) (hc : |u p| < 1) (hU : Variation U)
    (htr : ∀ x : W k, C.Valid x → U (orbit (scale k) x) =
      (H + e • V) (orbit (scale k) x) + e * (C.coords x).2.2 * u (C.project x)) (r t : ℝ) :
    applyOp (C.model V t).op r u p =
      residual H (e^2) (t+r) U (C.atHeight (foot p) (heightV J e V (foot p) (u p))) := by
  let s := heightV J e V (foot p) (u p)
  have hs : |s| < 2*e := C.bound (foot_disk hp) hv hc
  have hn := C.near_lift hp hs
  have hg : (C.model V t).field u =ᶠ[𝓝 (liftAt C p s)] coneFn k U :=
    hn.mono fun x hx => (htr x hx).symm
  have hd := (regular_near hU.1 hn.self_of_nhds.2.2.2.2).self_of_nhds
  rw [(C.chart hv t).eval hp hu hc]
  change curvature _ (liftAt C p s) - (t+r) * (equation (scale k) H
    (orbit (scale k) (liftAt C p s)) - equation 0 H (orbit (scale k) (liftAt C p s))) = _
  rw [curvature_congr hg,cone_curvature C.hk hd,C.orbit_lift hp,Submission.Lib.CliffordGauge.residual,C.sq]

theorem zero (hv : InBall H δ V) (ho : OnPath H (e^2) t (H + e • V)) (hp : p ∈ shell k) :
    applyOp (C.model V t).op 0 0 p = 0 := by
  have hy := foot_disk hp
  have hs : |heightV J e V (foot p) 0| < 2*e := C.bound hy hv (by simp)
  rw [C.transfer (u := 0) hv hp (fun _ _ => contDiffAt_const) (by simp)
    (var_add (varH C.hh) hv.1 e) (by intros; simp),add_zero]
  rw [Pi.zero_apply]
  apply ho (C.atHeight (foot p) (heightV J e V (foot p) 0)) (C.on_base hy).1.1 (C.ne hy hs)
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,C.val hy hs,C.trace hy hs hv]
  simp [heightV]

