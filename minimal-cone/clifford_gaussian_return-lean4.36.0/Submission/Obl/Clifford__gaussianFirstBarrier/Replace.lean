import Submission.Lib.CliffordStripCommute
import Submission.Obl.Clifford__gaussianFirstBarrier.Splice

/-! ## Differentiate up to the angular endpoint and account for one-sided slopes -/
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
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Angle

def path (f : Function2) (t r z : ℝ) (p q : Jet) (u : ℝ) :=
  res 0 f t r (z+u) (line p q u)

variable {f A : Function2} {t r z : ℝ} {p q : Jet}

structure Critical (f : Function2) (t r z : ℝ) (p q : Jet) : Prop where
  at_zero : res 0 f t r z p = 0
  diff : DifferentiableAt ℝ (total 0 f t) (r,z,ofJet p)
  vanish : fderiv ℝ (total 0 f t) (r,z,ofJet p) (0,1,ofJet q) = 0

theorem critical (hf : Differentiable ℝ f) (ha : Amplitude A) (hm : Margins (1/100) A)
    (hs : Solves 1 f t A) (hr : r ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    Critical f t r z (jet (shape A) (r,z)) (jet (dt (shape A)) (r,z)) := by
  have ha' : |z| ≤ 1 := by rw [abs_of_pos hz.1]; exact hz.2
  have hu := (hm.upper _ (strip_mem hr.1 hr.2 ha')).trans_lt (show (1:ℝ)-1/100 < 1 by norm_num)
  have h0 : Submission.Lib.CliffordProfile.scale 1 = 0 := by simp [Submission.Lib.CliffordProfile.scale]
  have ha₀ := area_ne (k := 1) h0.ge hr.1 hr.2 ha' hu
  rw [h0] at ha₀
  have hd := total_diff 0 hf t (P := jet (shape A) (r,z)) (z := z) hr.1 ha₀
  refine ⟨h0 ▸ res_zero ha.1 hs hr.1 hr.2 ha',hd,?_⟩
  let c := fun u : ℝ => ((r,z+u,ofJet (jet (shape A) (r,z+u))) : ℝ × ℝ × Slots)
  have hh : HasDerivAt c (0,1,ofJet (jet (dt (shape A)) (r,z))) 0 :=
    jet_shift_z (shape_near ha.1 hr.1 z)
  have hc : c 0 = (r,z,ofJet (jet (shape A) (r,z))) := by simp [c]
  rw [← hc] at hd ⊢
  have hp : HasDerivWithinAt (fun u => total 0 f t (c u)) 0 (Icc (-1:ℝ) 0) 0 := by
    apply (hasDerivWithinAt_const (s := Icc (-1:ℝ) 0) 0 (0:ℝ)).congr
    · intro u hu'
      exact h0 ▸ res_zero ha.1 hs hr.1 hr.2 (abs_le.mpr
        ⟨by linarith [hz.1,hu'.1],by linarith [hz.2,hu'.2]⟩ : |z+u| ≤ 1)
    · rw [hc]
      exact h0 ▸ res_zero ha.1 hs hr.1 hr.2 ha'
  have hU := uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<0) 0 ⟨by norm_num,le_rfl⟩
  exact ((hd.hasFDerivAt.comp_hasDerivAt 0 hh).hasDerivWithinAt.derivWithin hU).symm.trans
    (hp.derivWithin hU)

def direction (q : Jet) : ℝ × ℝ × Slots := (0,1,ofJet q)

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

def lower (u v : ℝ) : ℝ × ℝ × Slots := (0,0,0,u,v,0,0,0)

theorem lower_at (hd : DifferentiableAt ℝ (total 0 f t) (r,z,ofJet p))
    {u v : ℝ} (hu : r = 1 ∨ u = 0) (hv : z = 1 ∨ v = 0) :
    fderiv ℝ (total 0 f t) (r,z,ofJet p) (lower u v) =
      2*z*C z p*u + 8*M (radial 0 r) z p*v := by
  have hx (x : ℝ) : total 0 f t ((r,z,ofJet p) + x • lower u v) =
      res 0 f t r z ⟨p.y,p.a+x*u,p.b+x*v,p.c,p.d,p.e⟩ := by
    simp [total,ofJet,toJet,lower]
  have hr (x : ℝ) :
      res 0 f t r z ⟨p.y,p.a+x*u,p.b,p.c,p.d,p.e⟩ =
        res 0 f t r z p + x*(2*z*C z p*u) := by
    rcases hu with rfl|rfl
    · have hr₀ : radial 0 1 = 0 := by norm_num [radial]
      rw [res,res,hr₀,rim,rim 0 z p]
      have ha : M 0 z ⟨p.y,p.a+x*u,p.b,p.c,p.d,p.e⟩ = M 0 z p := by
        rw [area_rim,area_rim z p]
      rw [ha]
      have hh : area 0 z p.y (p.a+x*u) p.b = area 0 z p.y p.a p.b := ha
      rw [hh]
      simp only [C,h]
      ring
    · simp
  have he (x : ℝ) :
      total 0 f t ((r,z,ofJet p) + x • lower u v) =
        res 0 f t r z p + x*(2*z*C z p*u + 8*M (radial 0 r) z p*v) := by
    rw [hx,mul_add,← add_assoc,← hr x]
    rcases hv with rfl|rfl
    · have hm : M (radial 0 r) 1 ⟨p.y,p.a+x*u,p.b+x*v,p.c,p.d,p.e⟩ =
          M (radial 0 r) 1 ⟨p.y,p.a+x*u,p.b,p.c,p.d,p.e⟩ := by
        rw [area_side (by norm_num : (1:ℝ)^2=1),area_side (by norm_num : (1:ℝ)^2=1)
          _ ⟨p.y,p.a+x*u,p.b,p.c,p.d,p.e⟩]
      have hn : M (radial 0 r) 1 ⟨p.y,p.a+x*u,p.b,p.c,p.d,p.e⟩ = M (radial 0 r) 1 p := by
        rcases hu with rfl|rfl
        · rw [show radial 0 1 = 0 by norm_num [radial],area_rim,area_rim _ p]
        · simp
      have ham : area (radial 0 r) 1 p.y (p.a+x*u) (p.b+x*v) =
        area (radial 0 r) 1 p.y (p.a+x*u) p.b := hm
      rw [res,res,ham,side (by norm_num : (1:ℝ)^2=1),
        side (by norm_num : (1:ℝ)^2=1) _ _ ⟨p.y,p.a+x*u,p.b,p.c,p.d,p.e⟩,hm,hn]
      ring
    · simp
  have hd' := along_line hd (lower u v)
  simp_rw [he] at hd'
  exact hd'.unique (by simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const
      (2*z*C z p*u + 8*M (radial 0 r) z p*v)).const_add (res 0 f t r z p))

def raise (p : Jet) (u v : ℝ) : Jet := ⟨p.y,p.a+u,p.b+v,p.c,p.d,p.e⟩

theorem Critical.trim {u v : ℝ} (hu : r = 1 ∨ u = 0) (hv : z = 1 ∨ v = 0)
    (h : Critical f t r z p (raise q u v)) :
    HasDerivAt (path f t r z p q) (-(2*z*C z p*u + 8*M (radial 0 r) z p*v)) 0 := by
  apply (along h.diff q).congr_deriv
  have hv' := h.vanish
  rw [show ((0,1,ofJet (raise q u v)) : ℝ × ℝ × Slots) = direction q + lower u v by
    simp [direction,lower,raise,ofJet],map_add,lower_at h.diff hu hv] at hv'
  exact eq_neg_of_add_eq_zero_left hv'

def shift (p : Jet) (c d e : ℝ) : Jet := ⟨p.y,p.a,p.b,p.c+c,p.d+d,p.e+e⟩

def action (r z : ℝ) (p T : Jet) :=
  rr (radial 0 r) z p*T.c + rz (radial 0 r) z p*T.d + zz (radial 0 r) z p*T.e

theorem radial_eq (B z : ℝ) (p : Jet) : h p * rr B z p = B * C z p := by
  rw [rr,C,area_split]
  ring

def increase (q : Jet) (k c u v : ℝ) (L : Jet) : Jet :=
  shift q (k*c+L.c) (2*k*u+L.d) (k*v+L.e)

theorem path_eq (p q L : Jet) (f : Function2) (t k r z c u v s : ℝ)
    (hu : r = 1 ∨ u = 0) :
    let a := z+s
    let j := line p q s
    let d := 1+s*k
    path f t r z (shift p c (2*u) v) (increase q k c u v L) s =
      path f t r z p q s - s*(a*h j*action r a j L) -
      a*radial 0 r*C a j*(d*c) -
      (1-a^2)*v*(4*a*h j*(P a j+radial 0 r*h j*a^2*j.a^2)*d) := by
  intro a j d
  have hr : rz (radial 0 r) a j * u = 0 := by
    rcases hu with rfl|rfl <;> simp [rz,radial]
  have he : line (shift p c (2*u) v) (increase q k c u v L) s =
      shift j (d*c+s*L.c) (d*2*u+s*L.d) (d*v+s*L.e) := by
    simp only [shift,increase,line,d,j,Jet.mk.injEq]
    refine ⟨trivial,trivial,trivial,?_,?_,?_⟩ <;> ring
  rw [path,path,he,res,res,Submission.Lib.CliffordStripPrincipal.split,
    Submission.Lib.CliffordStripPrincipal.split 0 r a j]
  change op 0 r a ⟨j.y,j.a,j.b,0,0,0⟩ - a*h j *
    (rr (radial 0 r) a j * (j.c+(d*c+s*L.c)) +
    rz (radial 0 r) a j * (j.d+(d*2*u+s*L.d)) +
    zz (radial 0 r) a j * (j.e+(d*v+s*L.e))) - _ = _
  have hc := radial_eq (radial 0 r) a j
  unfold action zz
  dsimp only [j,a] at hr hc ⊢
  simp only [shift]
  linear_combination -(z+s)*d*c*hc - 2*(z+s)*h (line p q s)*d*hr

def coeff (z k b d : ℝ) := b + z*(k*b+d)

variable {u v c k J d : ℝ} {L : Jet}

theorem shifted_derivative (hd : HasDerivAt (path f t r z p q) d 0)
    (hc : HasDerivAt (fun s => C (z+s) (line p q s)) J 0)
    (hu : r = 1 ∨ u = 0) (hv : z = 1 ∨ v = 0) :
    HasDerivAt (path f t r z (shift p c (2*u) v) (increase q k c u v L))
      (d-z*h p*action r z p L - radial 0 r*coeff z k (C z p) J*c +
        8*z^2*v*h p*(P z p+radial 0 r*h p*z^2*p.a^2)) 0 := by
  let a := fun s : ℝ => z+s
  let j := line p q
  let b := fun s : ℝ => a s*h (j s)*action r (a s) (j s) L
  let e := fun s : ℝ => 4*a s*h (j s)*
    (P (a s) (j s)+radial 0 r*h (j s)*a s^2*(j s).a^2)*(1+s*k)
  have hb : DifferentiableAt ℝ b 0 := by
    simp only [b,a,j,action,rr,rz,zz,h,P,Submission.Lib.CliffordStripPrincipal.J,line]
    fun_prop
  have he : DifferentiableAt ℝ e 0 := by
    simp only [e,a,j,h,P,line]
    fun_prop
  have H0 := hasDerivAt_id' (0:ℝ)
  have H1 := H0.const_add z
  have H2 := (H0.mul_const k).const_add 1
  have H3 := ((H1.mul_const (radial 0 r)).fun_mul hc).fun_mul (H2.mul_const c)
  have H4 := (((H1.fun_pow 2).const_sub 1).mul_const v).fun_mul he.hasDerivAt
  have H := ((hd.fun_sub (H0.fun_mul hb.hasDerivAt)).fun_sub H3).fun_sub H4
  have hv' : (1-z^2)*v = 0 := by rcases hv with rfl|rfl <;> simp
  simp only [zero_mul,add_zero,one_mul,mul_one,Nat.cast_ofNat,
    Nat.reduceSub,pow_one,hv'] at H
  have hq : line p q 0 = p := by simp [line]
  simp only [b,e,j,a,hq,zero_mul,add_zero,mul_one] at H
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall
    (fun s => path_eq p q L f t k r z c u v s hu))
  unfold coeff
  ring

theorem shifted (hX : Critical f t r z (shift p c (2*u) v)
    (raise (increase q k c u v L) u v))
    (hd : HasDerivAt (path f t r z p q) d 0)
    (hc : HasDerivAt (fun s => C (z+s) (line p q s)) J 0)
    (hu : r = 1 ∨ u = 0) (hv : z = 1 ∨ v = 0) :
    res 0 f t r z p = z*radial 0 r*C z p*c ∧
    d-radial 0 r*coeff z k (C z p) J*c =
    z*h p*action r z p L - 2*z*C z p*u - 8*M (radial 0 r) z p*v -
      8*z^2*v*h p*(P z p+radial 0 r*h p*z^2*p.a^2) := by
  have he := path_eq p q L f t k r z c u v 0 hu
  have hv' : (1-z^2)*v = 0 := by rcases hv with rfl|rfl <;> simp
  have hq (p q : Jet) : line p q 0 = p := by simp [line]
  simp only [path,hq,zero_mul,add_zero,one_mul,sub_zero,hv',hX.at_zero] at he
  have hh := (shifted_derivative (c := c) (L := L) (k := k) hd hc hu hv).unique
    (hX.trim hu hv)
  change _ = -(2*z*C z p*u + 8*M (radial 0 r) z p*v) at hh
  constructor <;> linarith only [he,hh]

def penalty : ℝ := 2*10^23

theorem discard (hX : Critical f t r z (shift p c (2*u) v)
    (raise (increase q k c u v L) u v))
    (hd : HasDerivAt (path f t r z p q) d 0)
    (hc : HasDerivAt (fun s => C (z+s) (line p q s)) J 0)
    (hu : r = 1 ∨ u = 0) (hv : z = 1 ∨ v = 0)
    {σ α β : ℝ} (hu' : 0 ≤ σ*u) (hv' : 0 ≤ σ*v)
    (hL : σ*action r z p L ≤ -penalty*form (radial 0 r) z p α β)
    (hp : 0 ≤ P z p) (hz : z ∈ Ioc (0:ℝ) 1) (hC : 0 < C z p) :
    σ*(z*C z p*d - coeff z k (C z p) J*res 0 f t r z p) +
    z^2*C z p*h p*penalty*P z p*(radial 0 r*h p*α^2 + 4*(1-z^2)*β^2) ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := shifted hX hd hc hu hv
  have hz0 := hz.1
  have hh : 0 < h p := by unfold h; positivity
  have hB := Drive.Outer.radial_nn r
  have hM := le_trans (mul_nonneg hh.le hp)
    (area_ge (p := p) hB (by rw [abs_of_pos hz0]; exact hz.2 : |z| ≤ 1))
  have hg := (bounds hB (by rw [abs_of_pos hz0]; exact hz.2 : |z| ≤ 1) p α β).1
  have hm : σ*(d - radial 0 r*coeff z k (C z p) J*c) ≤
      z*h p*(-penalty*(P z p*(radial 0 r*h p*α^2 + 4*(1-z^2)*β^2))) := by
    rw [h₂]
    have hk : 0 < penalty := by unfold penalty; positivity
    have ha := hL.trans (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr hk.le))
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ z*h p by positivity),
      mul_nonneg (show 0 ≤ 2*z*C z p by positivity) hu',
      mul_nonneg (show 0 ≤ 8*M (radial 0 r) z p by positivity) hv',
      mul_nonneg (show 0 ≤ 8*z^2*h p*(P z p+radial 0 r*h p*z^2*p.a^2) by positivity) hv']
  rw [h₁]
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ z*C z p by positivity)]

end Submission.Obl.Clifford__gaussianFirstBarrier.Angle
