import Submission.Lib.CliffordStripCommute
import Submission.Obl.Clifford__gaussianFirstBarrier.Replace

/-! ## Differentiate up to the radial endpoint and account for one-sided slopes -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordTriangle.Cylinder (radial area)
open Submission.Lib.CliffordTriangle.Triangle (shape op)
open Submission.Lib.CliffordStripPrincipal hiding split
open Submission.Lib.CliffordStripVariation (line strip_mem)
open Submission.Lib.CliffordStripDrive (Solves Amplitude)
open Submission.Lib.CliffordStripTrials (Margins)
open Submission.Lib.CliffordStripCommute
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
open Angle (raise increase shift action C radial_eq lower lower_at)

def path (f : Function2) (t r z : ℝ) (p q : Jet) (u : ℝ) :=
  res 0 f t (r+u) z (line p q u)

variable {f A : Function2} {t r z : ℝ} {p q : Jet}

structure Critical (f : Function2) (t r z : ℝ) (p q : Jet) : Prop where
  at_zero : res 0 f t r z p = 0
  diff : DifferentiableAt ℝ (total 0 f t) (r,z,ofJet p)
  vanish : fderiv ℝ (total 0 f t) (r,z,ofJet p) (1,0,ofJet q) = 0

theorem critical (hf : Differentiable ℝ f) (ha : Amplitude A) (hm : Margins (1/100) A)
    (hs : Solves 1 f t A) (hr : r ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    Critical f t r z (jet (shape A) (r,z)) (jet (dr (shape A)) (r,z)) := by
  have ha' : |z| ≤ 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have hu := (hm.upper _ (strip_mem hr.1 hr.2 ha')).trans_lt (show (1:ℝ)-1/100 < 1 by norm_num)
  have h0 : Submission.Lib.CliffordProfile.scale 1 = 0 := by simp [Submission.Lib.CliffordProfile.scale]
  have ha₀ := area_ne (k := 1) h0.ge hr.1 hr.2 ha' hu
  rw [h0] at ha₀
  have hd := total_diff 0 hf t (P := jet (shape A) (r,z)) (z := z) hr.1 ha₀
  refine ⟨h0 ▸ res_zero ha.1 hs hr.1 hr.2 ha',hd,?_⟩
  let c := fun u : ℝ => ((r+u,z,ofJet (jet (shape A) (r+u,z))) : ℝ × ℝ × Slots)
  have hh : HasDerivAt c (1,0,ofJet (jet (dr (shape A)) (r,z))) 0 :=
    jet_shift_r (shape_near ha.1 hr.1 z)
  have hc : c 0 = (r,z,ofJet (jet (shape A) (r,z))) := by simp [c]
  rw [← hc] at hd ⊢
  have hp : HasDerivWithinAt (fun u => total 0 f t (c u)) 0 (Icc (-r/2:ℝ) 0) 0 := by
    apply (hasDerivWithinAt_const (s := Icc (-r/2:ℝ) 0) 0 (0:ℝ)).congr
    · intro u hu'
      exact h0 ▸ res_zero ha.1 hs (show 0 < r+u by linarith [hr.1,hu'.1])
        (by linarith [hr.2,hu'.2]) ha'
    · rw [hc]
      exact h0 ▸ res_zero ha.1 hs hr.1 hr.2 ha'
  have hU := uniqueDiffOn_Icc (by linarith [hr.1] : -r/2<0) 0 ⟨by linarith [hr.1],le_rfl⟩
  exact ((hd.hasFDerivAt.comp_hasDerivAt 0 hh).hasDerivWithinAt.derivWithin hU).symm.trans
    (hp.derivWithin hU)

def direction (q : Jet) : ℝ × ℝ × Slots := (1,0,ofJet q)

theorem along (hd : DifferentiableAt ℝ (total 0 f t) (r,z,ofJet p)) (q : Jet) :
    HasDerivAt (path f t r z p q) (fderiv ℝ (total 0 f t) (r,z,ofJet p) (direction q)) 0 := by
  have he : path f t r z p q =
      fun s : ℝ => total 0 f t ((r,z,ofJet p) + s • direction q) := by
    ext s
    simp [path,total,line,direction,ofJet,toJet]
  rw [he]
  exact along_line hd _

theorem Critical.stationary (h : Critical f t r z p q) :
    HasDerivAt (path f t r z p q) 0 0 := (along h.diff q).congr_deriv h.vanish

theorem Critical.trim {u v : ℝ} (hu : r = 1 ∨ u = 0) (hv : z = 1 ∨ v = 0)
    (h : Critical f t r z p (raise q u v)) :
    HasDerivAt (path f t r z p q) (-(2*z*C z p*u + 8*M (radial 0 r) z p*v)) 0 := by
  apply (along h.diff q).congr_deriv
  have hv' := h.vanish
  rw [show ((1,0,ofJet (raise q u v)) : ℝ × ℝ × Slots) = direction q + lower u v by
    simp [direction,lower,raise,ofJet],map_add,lower_at h.diff hu hv] at hv'
  exact eq_neg_of_add_eq_zero_left hv'

def Y (B z : ℝ) (p : Jet) := 4*h p*(P z p+B*z^2*h p*p.a*p.a)

theorem path_eq (p q L : Jet) (f : Function2) (t k r z u v e s : ℝ)
    (hv : z = 1 ∨ v = 0) :
    let j := line p q s
    let d := 1+s*k
    path f t r z (shift p u (2*v) e) (increase q k u v e L) s =
      path f t r z p q s - s*(z*h j*action (r+s) z j L) -
      z*C z j*d*(radial 0 (r+s)*u) -
      z*(1-z^2)*e*(Y (radial 0 (r+s)) z j*d) := by
  intro j d
  have hr : rz (radial 0 (r+s)) z j * v = 0 := by
    rcases hv with rfl|rfl <;> simp [rz]
  have he : line (shift p u (2*v) e) (increase q k u v e L) s =
      shift j (d*u+s*L.c) (d*2*v+s*L.d) (d*e+s*L.e) := by
    simp only [shift,increase,line,d,j,Jet.mk.injEq]
    refine ⟨trivial,trivial,trivial,?_,?_,?_⟩ <;> ring
  rw [path,path,he,res,res,Submission.Lib.CliffordStripPrincipal.split,
    Submission.Lib.CliffordStripPrincipal.split 0 (r+s) z j]
  change op 0 (r+s) z ⟨j.y,j.a,j.b,0,0,0⟩ - z*h j *
    (rr (radial 0 (r+s)) z j * (j.c+(d*u+s*L.c)) +
    rz (radial 0 (r+s)) z j * (j.d+(d*2*v+s*L.d)) +
    zz (radial 0 (r+s)) z j * (j.e+(d*e+s*L.e))) - _ = _
  have hc := radial_eq (radial 0 (r+s)) z j
  unfold action zz Y
  dsimp only [j] at hr hc ⊢
  simp only [shift]
  linear_combination -z*d*u*hc - 2*z*h (line p q s)*d*hr

variable {u v e k J d : ℝ} {L : Jet}

theorem vanishing (hu : r = 1 ∨ u = 0) :
    radial 0 r * u = 0 ∧ HasDerivAt (fun s => radial 0 (r+s)*u) 0 0 := by
  rcases hu with rfl|rfl
  · refine ⟨by simp [radial],?_⟩
    simp only [radial,zero_mul,add_zero]
    have h₀ := (hasDerivAt_id' (0:ℝ)).const_add 1
    have h₁ := h₀.const_sub 1
    simpa using ((((h₀.fun_pow 2).const_mul 4).fun_mul h₁).fun_mul h₁).mul_const u
  · simp; exact hasDerivAt_const _ _

theorem shifted_derivative (hd : HasDerivAt (path f t r z p q) d 0)
    (hc : HasDerivAt (fun s => Y (radial 0 (r+s)) z (line p q s)) J 0)
    (hu : r = 1 ∨ u = 0) (hv : z = 1 ∨ v = 0) :
    HasDerivAt (path f t r z (shift p u (2*v) e) (increase q k u v e L))
      (d-z*h p*action r z p L - z*(1-z^2)*e*(k*Y (radial 0 r) z p+J)) 0 := by
  let j := line p q
  let b := fun s : ℝ => z*h (j s)*action (r+s) z (j s) L
  let c := fun s : ℝ => z*C z (j s)*(1+s*k)
  have hb : DifferentiableAt ℝ b 0 := by
    simp only [b,j,action,rr,rz,zz,h,P,Submission.Lib.CliffordStripPrincipal.J,line,radial]
    fun_prop
  have hC : DifferentiableAt ℝ c 0 := by
    simp only [c,C,j,area_split,h,P,line,Submission.Lib.CliffordStripPrincipal.J]
    fun_prop
  have H0 := hasDerivAt_id' (0:ℝ)
  have H1 := (H0.mul_const k).const_add 1
  have H2 := hC.hasDerivAt.fun_mul (vanishing hu).2
  have H3 := (hc.fun_mul H1).const_mul (z*(1-z^2)*e)
  have H := ((hd.fun_sub (H0.fun_mul hb.hasDerivAt)).fun_sub H2).fun_sub H3
  have hq : line p q 0 = p := by simp [line]
  simp only [b,c,j,hq,zero_mul,add_zero,one_mul,mul_one,mul_zero,sub_zero,(vanishing hu).1] at H
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun s => path_eq p q L f t k r z u v e s hv))
  ring

theorem shifted (hX : Critical f t r z (shift p u (2*v) e)
    (raise (increase q k u v e L) u v))
    (hd : HasDerivAt (path f t r z p q) d 0)
    (hc : HasDerivAt (fun s => Y (radial 0 (r+s)) z (line p q s)) J 0)
    (hu : r = 1 ∨ u = 0) (hv : z = 1 ∨ v = 0) :
    res 0 f t r z p = z*(1-z^2)*e*Y (radial 0 r) z p ∧
    d-z*(1-z^2)*e*(k*Y (radial 0 r) z p+J) =
    z*h p*action r z p L - 2*z*C z p*u - 8*M (radial 0 r) z p*v := by
  have he := path_eq p q L f t k r z u v e 0 hv
  have hq (p q : Jet) : line p q 0 = p := by simp [line]
  simp only [path,hq,zero_mul,add_zero,mul_one,sub_zero,(vanishing hu).1,mul_zero,hX.at_zero] at he
  have hh := (shifted_derivative (e := e) (L := L) (k := k) hd hc hu hv).unique
    (hX.trim hu hv)
  change _ = -(2*z*C z p*u + 8*M (radial 0 r) z p*v) at hh
  constructor <;> linarith only [he,hh]

def μ : ℝ := 2*10^26

theorem discard (hX : Critical f t r z (shift p u (2*v) e)
    (raise (increase q k u v e L) u v))
    (hd : HasDerivAt (path f t r z p q) d 0)
    (hc : HasDerivAt (fun s => Y (radial 0 (r+s)) z (line p q s)) J 0)
    (hu : r = 1 ∨ u = 0) (hv : z = 1 ∨ v = 0)
    {σ α β : ℝ} (hu' : 0 ≤ σ*u) (hv' : 0 ≤ σ*v)
    (hL : σ*action r z p L ≤ -μ*form (radial 0 r) z p α β + 10^6*rr (radial 0 r) z p)
    (hp : 0 ≤ P z p) (hz : z ∈ Ioc (0:ℝ) 1) (hY : 0 < Y (radial 0 r) z p) :
    let y := Y (radial 0 r) z p
    σ*(y*d - (k*y+J)*res 0 f t r z p) +
      z*y*(radial 0 r*(μ*h p*h p*P z p*α^2-10^6*C z p)) ≤ 0 := by
  intro y
  obtain ⟨h₁,h₂⟩ := shifted hX hd hc hu hv
  have hz0 := hz.1
  have hh : 0 < h p := by unfold h; positivity
  have hB := Drive.Outer.radial_nn r
  have ha : |z| ≤ 1 := by rw [abs_of_pos hz0]; exact hz.2
  have hM := le_trans (mul_nonneg hh.le hp) (area_ge (p := p) hB ha)
  have hC : 0 ≤ C z p := mul_nonneg hh.le
    ((mul_nonneg hh.le hp).trans (area_ge (p := p) le_rfl ha))
  have hg : P z p * (radial 0 r*h p*α^2) ≤ form (radial 0 r) z p α β := by
    apply le_trans _ (bounds hB ha p α β).1
    have hl : 0 ≤ 1-z^2 := by nlinarith [hz.2]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have hm : σ*(d - z*(1-z^2)*e*(k*Y (radial 0 r) z p+J)) ≤
      -z*(radial 0 r*(μ*h p*h p*P z p*α^2-10^6*C z p)) := by
    rw [h₂]
    have hk : 0 < μ := by unfold μ; positivity
    have hle := hL.trans (add_le_add_left (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr hk.le)) _)
    linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ z*h p by positivity),
      mul_nonneg (show 0 ≤ 2*z*C z p by positivity) hu',
      mul_nonneg (show 0 ≤ 8*M (radial 0 r) z p by positivity) hv',
      congrArg (fun s => z*(10:ℝ)^6*s) (radial_eq (radial 0 r) z p)]
  rw [h₁]
  unfold y
  linarith only [mul_le_mul_of_nonneg_left hm hY.le]

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
