import Submission.Obl.Clifford__gaussianFirstBarrier.Exclude
import Submission.Obl.Clifford__gaussianFirstBarrier.Trial
import Submission.Obl.Clifford__gaussianFirstBarrier.Maximum
import Submission.Obl.Clifford__gaussianFirstBarrier.Blend

/-! ## Apply the radial maximum principle on the outer rectangle -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordTriangle.Cylinder (radial jet_congr driftR halfDeriv)
open Submission.Lib.CliffordTriangle.Triangle (shape)
open Submission.Lib.CliffordStripPrincipal (P form rr)
open Submission.Lib.CliffordStripCommute (dr_at shape_near)
open Submission.Lib.CliffordSquare (along_r)
open Submission.Lib.CliffordStripDrive (Reference)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
open Angle (Zone Peak action lifted shift raise increase)
open Drive.Outer (sub jet_sub)

variable {r z σ w v t : ℝ} {p q W V : Jet} {a f A : Function2}

def data (r z w v σ : ℝ) (p q W : Jet) : Input ℝ :=
  let k := price σ W.y
  ⟨r,1-r,driftR 0 r,halfDeriv 0 r,slopeD r,slopeH r,z,p.y,p.a,w,p.c,q.b,p.e,
   q.c,q.d,q.e,v,σ,k,σ*W.y,σ*W.a,σ*W.b,σ*W.a-k*(σ*W.y),push r,1e-12⟩

theorem limits (hr : r ∈ Ioc (0.93:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) (hs : |σ| = 1)
    (h : Regular z w v p q) (hy : |W.y| ≤ 5e-18) (ha : |W.a| ≤ 5.1e-7)
    (hb : |W.b| ≤ 5e-8) (hl : 2e-7 ≤ σ*W.a) :
    Limits (data r z w v σ p q W) := by
  obtain ⟨_,hD,hH⟩ := Angle.parameters hr
  have h₁ := hr.1
  have h₂ := hr.2
  have he : |σ*W.y| ≤ 5e-18 := by rw [abs_mul,hs,one_mul]; exact hy
  have hk : |price σ W.y| ≤ 10^9 := by
    unfold price μ
    rw [abs_mul,abs_mul,abs_neg,hs,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2*10^26)]
    linarith
  have hu : |σ*W.a| ≤ 5.1e-7 := by rw [abs_mul,hs,one_mul]; exact ha
  have hx := bounds (show r ∈ Icc (0.93:ℝ) 1 from ⟨h₁.le,h₂⟩)
  refine ⟨⟨h₁.le,h₂⟩,⟨sub_nonneg.mpr h₂,by change 1-r ≤ _; linarith⟩,hD,hH,?_,?_,
    ⟨hz.1.le,hz.2⟩,h.height,h.a,h.slope,h.c,h.u,h.e,h.cr,h.dr,h.er,h.diff,hs.le,hk,
    he.trans (by norm_num),⟨hl,(le_abs_self _).trans hu⟩,?_,?_,hx.2.1,hx.2.2,rfl⟩
  · change slopeD r ∈ _
    unfold slopeD
    constructor <;> nlinarith
  · change |slopeH r| ≤ _
    unfold slopeH
    rw [abs_le]
    constructor <;> nlinarith
  · change |σ*W.b| ≤ _
    rwa [abs_mul,hs,one_mul]
  · change |σ*W.a-price σ W.y*(σ*W.y)| ≤ _
    apply (abs_sub ..).trans
    rw [abs_mul (price _ _)]
    exact (add_le_add hu (mul_le_mul hk he (abs_nonneg _) (by norm_num))).trans (by norm_num)

def i (W V : Jet) (σ k r : ℝ) := V.a-k*W.a-σ*push r
def j (W V : Jet) (σ k : ℝ) := V.b-k*W.b+σ*1e-12

theorem represent {P Q : Jet} (hs : σ^2 = 1) (hc : Consistent P Q) (hd : Consistent p q)
    (hw : W = sub P p) (hu : V = sub Q q) (hb : p.b = z*w) (r v : ℝ) :
    let x := data r z w v σ p q W
    let u := i W V σ x.k r
    let s := j W V σ x.k
    x.before = p ∧ x.initial = q ∧
    shift x.after u (2*s) W.e = P ∧
    raise (increase x.later x.k u s W.e (lifted W V x.k)) u s = Q := by
  subst W V
  cases p; cases q; cases P; cases Q
  dsimp only
  unfold data
  generalize price σ _ = k
  simp only [Input.before,Input.initial,Input.after,Input.later,shift,increase,raise,
    sub,i,j,lifted,Jet.mk.injEq]
  obtain ⟨hr,ha,hb₀⟩ := hd
  obtain ⟨hr',ha',hb'⟩ := hc
  dsimp only at hr hb₀ ha hr' hb' ha' hb
  simp only [hr,hr',hb₀,hb',hb,ha,ha',true_and,and_true]
  repeat' first | constructor | ring1 | (ring_nf; rw [hs]; ring1)

theorem oppose {P₀ Q : Jet} (hf : Reference 1 a f) (hζ : ∀ p, |f p| ≤ 1/10^37)
    (ht : t ∈ Icc (0:ℝ) 1)
    (hc : Consistent P₀ Q) (hd : Consistent p q)
    (hw : W = sub P₀ p) (hu : V = sub Q q)
    (hp : Critical f 1 r z p q) (hP : Critical f t r z P₀ Q)
    (hb : 0 < P z p) (hg : 0 < P z P₀)
    (hs : |σ| = 1) (h : Regular z w v p q) (hy : |W.y| ≤ 5e-18)
    (ha : |W.a| ≤ 5.1e-7) (hv : |W.b| ≤ 5e-8) (hl : 2e-7 ≤ σ*W.a)
    (hm : Peak r z (test σ r z W V)) : False := by
  have hsq : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  let x := data r z w v σ p q W
  let u := i W V σ x.k r
  let s := j W V σ x.k
  have hi : (test σ r z W V).a = σ*u := by
    change σ*(V.a-x.k*W.a)-push r = σ*(V.a-x.k*W.a-σ*push r)
    linear_combination push r * hsq
  have hj : (test σ r z W V).b = σ*s := by
    change σ*(V.b-x.k*W.b)+1e-12 = σ*(V.b-x.k*W.b+σ*1e-12)
    linear_combination -1e-12 * hsq
  have hn : σ ≠ 0 := abs_pos.mp (hs.symm ▸ zero_lt_one)
  have hri : r = 1 ∨ u = 0 :=
    hm.dr.imp_right fun h₀ => (mul_eq_zero.mp (hi.symm.trans h₀)).resolve_left hn
  have hzj : z = 1 ∨ s = 0 :=
    hm.dt.imp_right fun h₀ => (mul_eq_zero.mp (hj.symm.trans h₀)).resolve_left hn
  have hp' := limits hm.radius hm.angle hs h hy ha hv hl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := represent hsq hc hd hw hu h.b r v
  have hx : 0 < P z x.after := by rw [← h₃] at hg; exact hg
  have he : Frame x := ⟨rfl,rfl,rfl,rfl,rfl,hsq,h.mixed⟩
  refine exclude hm.radius ht hf hζ he hp' hm.angle.1 ?_ hx ?_
    (e := W.e) (L := lifted W V x.k) ?_ hri hzj (hi ▸ hm.positive_r) (hj ▸ hm.positive_z) ?_
  · rw [h₁]; exact hb
  · rw [h₁,h₂]; exact hp
  · rw [h₃,h₄]; exact hP
  · have ha' : form (radial 0 r) z x.after x.α x.β = form (radial 0 r) z x.after W.a W.b := by
      change form _ _ _ (σ*W.a) (σ*W.b) = _
      unfold form
      ring_nf
      rw [hsq]
      ring
    change σ*action r z x.after (lifted W V x.k) ≤ -μ*form (radial 0 r) z x.after x.α x.β + _
    rw [ha']
    exact peak_action hm hx.le

theorem jet_dr_sub {U V : Function2} {y : ℝ × ℝ} (hu : ∀ᶠ p in 𝓝 y, ContDiffAt ℝ ∞ U p)
    (hv : ∀ᶠ p in 𝓝 y, ContDiffAt ℝ ∞ V p) :
    jet (dr (U-V)) y = sub (jet (dr U) y) (jet (dr V) y) := by
  have he : dr (U-V) =ᶠ[𝓝 y] dr U - dr V := by
    filter_upwards [hu,hv] with p hp hq
    rw [Pi.sub_apply]
    exact congrArg Jet.a (jet_sub hp hq)
  rw [jet_congr he,jet_sub (dr_at hu.self_of_nhds) (dr_at hv.self_of_nhds)]

open Drive

theorem radial_strict (h : Prepared a f A t) (hζ : ∀ p, |f p| ≤ 1/10^37) (hc : Central (A-a)) :
    Radial (shape A-shape a) := by
  intro y hy
  let W := shape A - shape a
  have hf := reference h.seed
  have ha := hf.amplitude
  have ha' := (hf.room a ha fun j _ x _ => by
    simp only [sub_self,norm_zero,Submission.Lib.CliffordStripDrive.allowance]; positivity).1
  have hw (p : ℝ × ℝ) (hp : p ∈ Zone) : ContDiffAt ℝ ∞ W p := by
    have hr : 0 < p.1 := lt_of_lt_of_le (by norm_num) hp.1.1
    exact ((shape_near h.amp.1 hr p.2).self_of_nhds).sub ((shape_near ha.1 hr p.2).self_of_nhds)
  have hz₀ (r : ℝ) (hr : r ∈ Icc (0.93:ℝ) 1) :
      dt W (r,0) = 0 ∧ dt (dr W) (r,0) = 0 := by
    have hu := hw (r,0) ⟨hr,le_rfl,zero_le_one⟩
    have he (s z : ℝ) : W (s,-z) = W (s,z) := by simp [W,shape,mul_neg,h.amp.2,ha.2]
    refine ⟨Outer.axis_deriv hu (he _),Outer.axis_deriv (dr_at hu) ?_⟩
    intro z
    have hl (z : ℝ) : ContDiffAt ℝ ∞ W (r,z) :=
      ((shape_near h.amp.1 (lt_of_lt_of_le (by norm_num) hr.1) z).self_of_nhds).sub
        ((shape_near ha.1 (lt_of_lt_of_le (by norm_num) hr.1) z).self_of_nhds)
    have hd := along_r (hl (-z))
    simp_rw [he] at hd
    exact hd.unique (along_r (hl z))
  have hb (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : |dr W (0.93,z)| ≤ 3e-8 := by
    have hq : ((0.93,z) : ℝ × ℝ) ∈ Zone := ⟨⟨le_rfl,by norm_num⟩,hz⟩
    exact (slopes h hq (hc _ (coordinates hq).2.1 le_rfl)).1.trans (by norm_num)
  have ht (q : ℝ × ℝ) (hq : q ∈ Zone) : |W q| ≤ 5e-18 :=
    h.shape_error _ ⟨le_trans (by norm_num) hq.1.1,hq.1.2⟩ _
      ⟨le_trans (by norm_num) hq.2.1,hq.2.2⟩
  by_contra! hh
  obtain ⟨r,z,σ,hσ,hp,hl,hm⟩ := choose_peak hw ht hz₀ hb hy hh
  have hr := hm.radius
  have hz := hm.angle
  have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨lt_trans (by norm_num) hr.1,hr.2⟩
  have hd := hf.smooth.differentiable (by simp)
  have h₀ := shape_near ha.1 hr'.1 z
  have h₁ := shape_near h.amp.1 hr'.1 z
  have hu := (slopes h hp (Drive.narrow h.fits (coordinates hp).2.1)).1
  obtain ⟨w,v,hrg⟩ := regular_data h.sharp h.model hr hz
  exact oppose hf hζ ⟨h.param.1.le,h.param.2⟩ (consistent h₁.self_of_nhds)
    (consistent h₀.self_of_nhds) (jet_sub h₁.self_of_nhds h₀.self_of_nhds) (jet_dr_sub h₁ h₀)
    (critical hd ha ha' hf.start hr' hz) (critical hd h.amp h.margin h.eqn hr' hz)
    (Angle.gap ha' hr' hz) (Angle.gap h.margin hr' hz) hσ hrg (ht _ hp)
    (hu.trans (by norm_num)) (transverse h hc hp).le hl hm

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
