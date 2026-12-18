import Submission.Obl.Clifford__gaussianFirstBarrier.First
import Submission.Lib.CliffordStripMaximum

/-! # Comparison of nonlinear prescribed equations at a contact

The gradient of a comparison function need not agree with the gradient
of the solution on a face. The cofactor area is independent of the free
gradient there and the drift has the needed sign, including at a corner. -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (Function2 Jet dr dt jet)
open Submission.Lib.CliffordTriangle.Cylinder
open Submission.Lib.CliffordTriangle.Triangle (shape op)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordStripPrincipal
open Submission.Lib.CliffordStripMaximum (region drift diffusion)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Drive.Outer

variable {a A U V f : Function2} {r z t ρ : ℝ} {x : Pair} {p q : Jet}

def sub (p q : Jet) : Jet :=
  ⟨p.y-q.y,p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d,p.e-q.e⟩

theorem jet_sub (hu : ContDiffAt ℝ ∞ U x) (hv : ContDiffAt ℝ ∞ V x) :
    jet (U-V) x = sub (jet U x) (jet V x) := by
  have hd (w : Pair) : D (U-V) w =ᶠ[𝓝 x] D U w - D V w := by
    filter_upwards [nearby hu,nearby hv] with y hy hy'
    rw [D,fderiv_sub hy hy']
    rfl
  refine jet_ext rfl ?_ ?_
  · intro w
    rw [← D_lin,(hd w).self_of_nhds,Pi.sub_apply,D_lin,D_lin]
    unfold lin sub
    ring
  · intro w
    rw [← D_quad (f := U-V) (hu.sub hv)]
    have he : D (D (U-V) w) w x = D (D U w) w x - D (D V w) w x := by
      rw [D,(hd w).fderiv_eq,fderiv_sub (diff_D hu _) (diff_D hv _)]
      rfl
    rw [he,D_quad hu,D_quad hv]
    unfold quad sub
    ring

def prescribed (f : Function2) (t r z : ℝ) (p : Jet) :=
  op 0 r z p - √r * (t * f (r,√r*z*p.y)) * (√(M (radial 0 r) z p))^3

theorem solved (hA : Amplitude A) (hs : Solves 1 f t A) (hr : 0 < r)
    (hu : r ≤ 1) (hz : |z| ≤ 1) :
    prescribed f t r z (jet (shape A) (r,z)) = 0 := by
  have hd : (r,r*z) ∈ domain :=
    ⟨by simpa only [abs_mul,abs_of_pos hr] using mul_le_of_le_one_right hr.le hz,hu⟩
  have he := hs _ hd
  rw [defect,CliffordProfile.scale] at he
  norm_num at he
  have hm : M (radial 0 r) z (jet (shape A) (r,z)) =
      (1+r*A (r,r*z)^2)^2 * speedSq 0 A (r,r*z) := by
    have hb := (CliffordStripSpeed.area_normal 0 z r hr hA.1).symm
    rw [show shape A (r,z)^2 = r*A (r,r*z)^2 by rw [shape,mul_pow,Real.sq_sqrt hr.le]] at hb
    exact hb
  have hy : √r*z*(jet (shape A) (r,z)).y = CliffordSupport.Quadratic.T A (r,r*z) := by
    simp only [jet,shape,CliffordSupport.Quadratic.T]
    rw [show √r * z * (√r * A (r,r*z)) = (√r)^2*z*A (r,r*z) by ring,Real.sq_sqrt hr.le]
  rw [prescribed,CliffordStripModel.Scalar.formula 0 hr hA.1,hy,hm,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity),sub_eq_zero.mp he]
  ring

theorem drop_hessian (hz : 0 ≤ z) (he : p.y = q.y) (ha : p.a = q.a) (hb : p.b = q.b)
    (hd : rr (radial 0 r) z p * (p.c-q.c) + rz (radial 0 r) z p * (p.d-q.d) +
      zz (radial 0 r) z p * (p.e-q.e) ≤ 0) :
    prescribed f t r z q ≤ prescribed f t r z p := by
  obtain ⟨y,u,v,C,D,E⟩ := p
  obtain ⟨y',u',v',C',D',E'⟩ := q
  dsimp only at he ha hb
  subst y' u' v'
  rw [prescribed,prescribed,CliffordStripPrincipal.split,CliffordStripPrincipal.split 0 r z ⟨y,u,v,C,D,E⟩]
  simp only [M,rr,rz,zz,h,P,J] at hd ⊢
  linarith only [mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ z*(1+y^2) by positivity) hd]

theorem rim_le (hz : 0 ≤ z) (hu : |z| ≤ 1) (hp : 0 ≤ P z p)
    (w : ℝ) (hw : w ≤ p.a) :
    prescribed f t 1 z ⟨p.y,w,p.b,p.c,p.d,p.e⟩ ≤ prescribed f t 1 z p := by
  have hh : 0 ≤ h p := by unfold h; positivity
  have hM := (mul_nonneg hh hp).trans (area_ge (B := 0) le_rfl hu p)
  have h₀ : radial 0 1 = 0 := by norm_num [radial]
  let q : Jet := ⟨p.y,w,p.b,p.c,p.d,p.e⟩
  have he : M 0 z q = M 0 z p := by rw [area_rim,area_rim z p]
  rw [prescribed,prescribed,h₀,CliffordStripPrincipal.rim 0 z p,CliffordStripPrincipal.rim 0 z q,he]
  exact sub_le_sub_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*(1+0)*z*h p*M 0 z p)) _) _

theorem side_le (hr : r ≤ 1) (hp : 0 ≤ P 1 p)
    (w : ℝ) (hw : w ≤ p.b) :
    prescribed f t r 1 ⟨p.y,p.a,w,p.c,p.d,p.e⟩ ≤ prescribed f t r 1 p := by
  have hh : 0 ≤ h p := by unfold h; positivity
  have h₀ : 0 ≤ radial 0 r := by simp only [radial,zero_mul,add_zero]; have := sub_nonneg.mpr hr; positivity
  have hM := (mul_nonneg hh hp).trans (area_ge h₀ (by norm_num) p)
  let q : Jet := ⟨p.y,p.a,w,p.c,p.d,p.e⟩
  have he : M (radial 0 r) 1 q = M (radial 0 r) 1 p := by
    rw [area_side (by norm_num : (1:ℝ)^2=1) _ q,area_side (by norm_num : (1:ℝ)^2=1) _ p]
  have ho := side (by norm_num : (1:ℝ)^2=1) 0 r
  rw [prescribed,prescribed,ho p,ho q,he]
  exact sub_le_sub_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 8*M (radial 0 r) 1 p)) _) _

theorem face (hz : 0 < z) (hu : |z| ≤ 1) (hr : r ≤ 1) (hp : 0 ≤ P z p)
    (w v : ℝ)
    (hd : ∀ d e : ℝ, (r = 1 → d ≤ 0) → (z = 1 → e ≤ 0) →
      d * (p.a-w) + e * (p.b-v) ≤ 0) :
    prescribed f t r z ⟨p.y,w,v,p.c,p.d,p.e⟩ ≤ prescribed f t r z p := by
  let q : Jet := ⟨p.y,w,p.b,p.c,p.d,p.e⟩
  have hq : prescribed f t r z q ≤ prescribed f t r z p := by
    by_cases h : r = 1
    · subst r
      exact rim_le hz.le hu hp w (by linarith only [hd (-1) 0 (by simp) (by simp)])
    have hw : w = p.a := by
      linarith only [hd (-1) 0 (by simp) (by simp), hd 1 0 (by simp [h]) (by simp)]
    dsimp only [q]
    rw [hw]
  apply le_trans _ hq
  by_cases h : z = 1
  · subst z
    exact side_le (p := q) hr hp v (by
      change v ≤ p.b
      linarith only [hd 0 (-1) (by simp) (by simp)])
  have hv : v = p.b := by
    linarith only [hd 0 (-1) (by simp) (by simp), hd 0 1 (by simp) (by simp [h])]
  rw [hv]

theorem order (hz : 0 < z) (hx : (r,z) ∈ region ρ) (hr : ρ < r)
    (hU : ContDiffAt ℝ ∞ U (r,z)) (hV : ContDiffAt ℝ ∞ V (r,z))
    (he : U (r,z) = V (r,z)) (hm : IsMaxOn (U-V) (region ρ) (r,z))
    (hP : 0 ≤ P z (jet U (r,z))) :
    prescribed f t r z (jet V (r,z)) ≤ prescribed f t r z (jet U (r,z)) := by
  let p := jet U (r,z)
  let q := jet V (r,z)
  let y : Jet := ⟨p.y,p.a,p.b,q.c,q.d,q.e⟩
  have h₀ : 0 ≤ radial 0 r := by
    have hh : 0 ≤ 1-r := sub_nonneg.mpr hx.1.2
    simp only [radial,zero_mul,add_zero]
    positivity
  have hh : ContDiffAt ℝ ∞ (U-V) (r,z) := hU.sub hV
  have hs := jet_sub hU hV
  have hl := diffusion hh hx hr hm h₀ (by intro h; rw [h]; norm_num [radial]) hP
  dsimp only at hl
  rw [hs] at hl
  refine le_trans (b := prescribed f t r z y) ?_
    (drop_hessian (p := p) (q := y) hz.le rfl rfl rfl hl)
  have hq : q = ⟨y.y,q.a,q.b,y.c,y.d,y.e⟩ := by
    have he' : y.y = q.y := he
    rw [he']
  change prescribed f t r z q ≤ _
  refine hq.symm ▸ ?_
  apply face (p := y) hz (abs_le.mpr hx.2) hx.1.2 hP
  intro d e hd he'
  have ht := CliffordStripMaximum.drift hh hx hr hm hd (fun h => by linarith) he'
  change d * (jet (U-V) (r,z)).a + e * (jet (U-V) (r,z)).b ≤ 0 at ht
  rw [hs] at ht
  exact ht

end Submission.Obl.Clifford__gaussianFirstBarrier.Drive.Outer
