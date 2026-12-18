import Submission.Obl.Clifford__gaussianFirstBarrier.Collar
import Submission.Obl.Clifford__gaussianFirstBarrier.Angular

/-! ## The angular derivative estimate on the exterior rectangle -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordTriangle.Cylinder (radial driftR halfDeriv)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordStripPrincipal (form P)
open Submission.Lib.CliffordStripCommute (shape_near)
open Submission.Lib.CliffordStripDrive (Reference Solves Amplitude)
open Submission.Lib.CliffordStripTrials (Margins)
open Submission.Lib.CliffordStripVariation (strip_mem)
open Submission.Lib.CliffordStripModel.Scalar (shape_regular)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle
open Drive.Outer (sub jet_sub)

structure Regular (z : ℝ) (p q : Jet) : Prop where
  height : 0.93 ≤ p.y ∧ p.y ≤ 0.991 + 0.16*(1-z^2)
  a : |p.a| ≤ 0.5
  v : ∃ w ∈ Icc (-0.32:ℝ) (-0.04), p.b = z*w
  c : |p.c| ≤ 500
  d : |p.d| ≤ 40
  e : |p.e| ≤ 14
  az : |q.a| ≤ 20
  cz : |q.c| ≤ 2500
  dz : |q.d| ≤ 600
  ez : |q.e| ≤ 400

def Ready (a : Function2) : Prop :=
  ∀ r ∈ Ioc (0.93:ℝ) 1, ∀ z ∈ Ioc (0:ℝ) 1,
    Regular z (jet (shape a) (r,z)) (jet (dt (shape a)) (r,z))

variable {r z σ : ℝ} {p q w u : Jet}

theorem parameters (hr : r ∈ Ioc (0.93:ℝ) 1) :
    radial 0 r ∈ Icc (0:ℝ) 0.018 ∧ driftR 0 r ∈ Icc (-2:ℝ) (-1.3) ∧
      halfDeriv 0 r ∈ Icc (-0.31:ℝ) 0 := by
  have h := hr.1
  have hh := hr.2
  have hr₀ : 0 ≤ r := by linarith
  have hq : 0 ≤ 1-r := by linarith
  have hq' : 1-r ≤ 0.07 := by linarith
  have hr' : r*(1-r) ≤ 0.066 := by nlinarith
  have hs : r^2 ≤ 1 := by nlinarith
  simp only [radial,driftR,halfDeriv,zero_mul,add_zero,sub_zero,mul_one,mem_Icc]
  have hm : r*(1-r)*(1-r) ≤ 0.066*0.07 := by gcongr
  have h' : r^2*(1-r) ≤ 1*0.07 := by gcongr
  have h'' : r*(1-r)*(1-r) ≤ r^2*(1-r) := by gcongr; nlinarith
  refine ⟨⟨by positivity,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith [mul_nonneg hr₀ hq]
  · linarith [mul_nonneg hr₀ hq,mul_nonneg (mul_nonneg hr₀ hq) hq]
  · nlinarith
  · linarith [mul_nonneg (mul_nonneg hr₀ hq) hq]
  · linarith

def data (r z σ : ℝ) (p q w : Jet) : Inputs ℝ :=
  let k := price σ w.y
  ⟨radial 0 r,driftR 0 r,halfDeriv 0 r,z,p.y,p.a,p.b,p.c,p.d,p.e,q.a,q.c,q.d,q.e,
    σ,k,σ*w.y,σ*w.a,σ*w.b,σ*w.b-k*(σ*w.y),10^16*(σ*w.a)^2⟩

theorem frame (hs : σ^2 = 1) : Frame r (data r z σ p q w) := ⟨rfl,rfl,rfl,hs,rfl⟩

theorem limits (hr : r ∈ Ioc (0.93:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) (hs : |σ| = 1)
    (ht : Regular z p q) (hy : |w.y| ≤ 1/10^16) (ha : |w.a| ≤ 1.2/10^6)
    (hb : |w.b| ≤ 1/10^6) (hl : 2.8/10^8 ≤ σ*w.b) :
    Limits (data r z σ p q w) := by
  have he : |σ*w.y| ≤ 1/10^16 := by rw [abs_mul,hs,one_mul]; exact hy
  have hk : price σ w.y ∈ Icc (8*10^7:ℝ) (12*10^7) := by
    unfold price penalty
    constructor <;> linarith only [abs_le.mp he]
  obtain ⟨hB,hD,hH⟩ := parameters hr
  have hv : |σ*w.b| ≤ 1/10^6 := by rw [abs_mul,hs,one_mul]; exact hb
  refine ⟨hB,hD,hH,⟨hz.1.le,hz.2⟩,ht.height,ht.a,ht.v,ht.c,ht.d,ht.e,ht.az,ht.cz,ht.dz,ht.ez,
    hs.le,hk,he.trans (by norm_num),?_,⟨hl,(le_abs_self _).trans hv⟩,?_,rfl⟩
  · change |σ*w.a| ≤ _
    rwa [abs_mul,hs,one_mul]
  · change |σ*w.b-price σ w.y*(σ*w.y)| ≤ _
    apply (abs_sub ..).trans
    rw [abs_mul (price _ _),abs_of_nonneg (le_trans (by norm_num) hk.1)]
    exact (add_le_add hv (mul_le_mul hk.2 he (abs_nonneg _) (by norm_num))).trans (by norm_num)

def first (u w : Jet) (k : ℝ) := u.a-k*w.a
def second (u w : Jet) (k : ℝ) := u.b-k*w.b

theorem represent {P Q : Jet} (hs : σ^2 = 1) (hc : Consistent P Q) (hd : Consistent p q)
    (hw : w = sub P p) (hu : u = sub Q q) (r z : ℝ) :
    let x := data r z σ p q w
    let i := first u w x.k
    let j := second u w x.k
    x.before = p ∧ x.initial = q ∧
    shift x.after w.c (2*i) j = P ∧
    raise (increase x.later x.k w.c i j (lifted w u x.k)) i j = Q := by
  subst w u
  cases p; cases q; cases P; cases Q
  dsimp only

  unfold data
  generalize price σ _ = k
  simp only [Inputs.before,Inputs.initial,Inputs.after,Inputs.later,shift,increase,raise,
    sub,first,second,lifted,Jet.mk.injEq]
  obtain ⟨hr,hb,ha⟩ := hd
  obtain ⟨hr',hb',ha'⟩ := hc
  dsimp only at hr hb ha hr' hb' ha'
  simp only [hr,hr',hb,hb',ha,ha',true_and,and_true]
  repeat' first | constructor | ring1 | (ring_nf; rw [hs]; ring1)

variable {t : ℝ} {a f : Function2}

theorem oppose {P₀ Q : Jet} (hf : Reference 1 a f) (ht : t ∈ Icc (0:ℝ) 1)
    (hc : Consistent P₀ Q) (hd : Consistent p q)
    (hw : w = sub P₀ p) (hu : u = sub Q q)
    (hp : Critical f 1 r z p q) (hP : Critical f t r z P₀ Q)
    (hb : 0 < P z p) (hg : 0 < P z P₀)
    (hs : |σ| = 1) (h : Regular z p q) (hy : |w.y| ≤ 1/10^16)
    (ha : |w.a| ≤ 1.2/10^6) (hv : |w.b| ≤ 1/10^6) (hl : 2.8/10^8 ≤ σ*w.b)
    (hm : Peak r z (trial σ w u)) : False := by
  have hsq : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  let x := data r z σ p q w
  let i := first u w x.k
  let j := second u w x.k
  have hi : (trial σ w u).a = σ*i := rfl
  have hj : (trial σ w u).b = σ*j := rfl
  have hn : σ ≠ 0 := abs_pos.mp (hs.symm ▸ zero_lt_one)
  have hri : r = 1 ∨ i = 0 :=
    hm.dr.imp_right fun h₀ => (mul_eq_zero.mp (hi.symm.trans h₀)).resolve_left hn
  have hzj : z = 1 ∨ j = 0 :=
    hm.dt.imp_right fun h₀ => (mul_eq_zero.mp (hj.symm.trans h₀)).resolve_left hn
  have hp' := limits hm.radius hm.angle hs h hy ha hv hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := represent hsq hc hd hw hu r z
  have hx : 0 < P z x.after := by rw [← h₃] at hg; exact hg
  refine exclude ⟨lt_trans (by norm_num) hm.radius.1,hm.radius.2⟩ ht hf (frame hsq)
    hp' hm.angle.1 hb hx ?_ (c := w.c) (L := lifted w u x.k) ?_
    hri hzj hm.positive_r hm.positive_z ?_
  · rw [h₁,h₂]; exact hp
  · rw [h₃,h₄]; exact hP
  · have ha' : form (radial 0 r) z x.after x.α x.β = form (radial 0 r) z x.after w.a w.b := by
      change form _ _ _ (σ*w.a) (σ*w.b) = _
      unfold form
      ring_nf
      rw [hsq]
      ring
    change σ*action r z x.after (lifted w u x.k) ≤ -penalty*form _ z x.after x.α x.β
    rw [ha']
    exact peak_action hm hx.le

variable {A : Function2} {y : ℝ × ℝ}

theorem gap (m : Margins (1/100) A) (hr : r ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    0 < P z (jet (shape A) (r,z)) := by
  have hz' : |z| ≤ 1 := (abs_of_pos hz.1).trans_le hz.2
  refine lt_of_lt_of_le (by norm_num : (0:ℝ) < 199/10000)
    (Submission.Lib.CliffordStripPrincipal.margin ?_)
  change |z| * (√r * A (r,r*z))^2 ≤ _
  rw [mul_pow,Real.sq_sqrt hr.1.le,← mul_assoc,mul_comm _ r,← abs_of_pos hr.1,← abs_mul]
  simpa [abs_of_pos hr.1,abs_mul] using m.upper _ (strip_mem hr.1 hr.2 hz')

def Controlled (W : Function2) : Prop :=
  (∀ p ∈ Zone, |W p| ≤ 1/10^16 ∧ |dr W p| ≤ 1.2/10^6 ∧ |dt W p| ≤ 1/10^6) ∧
  ∀ z ∈ Icc (0:ℝ) 1, |dt W (0.93,z)| ≤ 2.7/10^8

theorem angular (hf : Reference 1 a f) (hh : Ready a)
    (ht : t ∈ Icc (0:ℝ) 1) (hA : Amplitude A)
    (hm : Margins (1/100) A) (hs : Solves 1 f t A)
    (hc : Controlled (shape A - shape a)) (hy : y ∈ Zone) :
    |dt (shape A - shape a) y| < 5/10^8 := by
  let W := shape A - shape a
  have ha := hf.amplitude
  have ha' := (hf.room a ha fun j _ x _ => by
    simp only [sub_self,norm_zero,Submission.Lib.CliffordStripDrive.allowance]; positivity).1
  have hw (p : ℝ × ℝ) (hp : p ∈ Zone) : ContDiffAt ℝ ∞ W p := by
    have h : 0 < p.1 := lt_of_lt_of_le (by norm_num) hp.1.1
    exact (shape_regular hA.1 h p.2).sub (shape_regular ha.1 h p.2)
  have hz₀ (r : ℝ) (hr : r ∈ Icc (0.93:ℝ) 1) : dt W (r,0) = 0 := by
    apply Drive.Outer.axis_deriv (hw _ ⟨hr,le_rfl,zero_le_one⟩)
    intro z
    simp [W,shape,mul_neg,hA.2,ha.2]
  by_contra! h
  obtain ⟨r,z,σ,hσ,hp,hb,hm'⟩ :=
    choose_peak hw (fun _ h => (hc.1 _ h).1) hz₀ hc.2 hy h
  have hr := hm'.radius
  have hz := hm'.angle
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨lt_trans (by norm_num) hr.1,hr.2⟩
  have hd := hf.smooth.differentiable (by simp)
  have hs' : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  rw [probe_jet (hw _ hp) hs'] at hm'
  obtain ⟨hw₀,hw₁,hw₂⟩ := hc.1 _ hp
  have h₀ := shape_near ha.1 hr'.1 z
  have h₁ := shape_near hA.1 hr'.1 z
  exact oppose hf ht (consistent h₁.self_of_nhds) (consistent h₀.self_of_nhds)
    (jet_sub h₁.self_of_nhds h₀.self_of_nhds) (jet_dt_sub h₁ h₀)
    (critical hd ha ha' hf.start hr' hz) (critical hd hA hm hs hr' hz)
    (gap ha' hr' hz) (gap hm hr' hz) hσ (hh r hr z hz) hw₀ hw₁ hw₂ hb hm'

end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
