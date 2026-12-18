import Submission.Obl.Clifford__prescribedLocalStep.Initial

/-! # Moving zeros of the prescribed ambient equation

The prescribed term depends on a point and a spatial gradient, and is
homogeneous of degree three in the latter. This is exactly the degree
needed to cancel the normal part of the curvature variation at contact. -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph Submission.Lib.CliffordJets
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep
variable {H U V W : Profile} {f g k : Scalar} {t : ℝ} {p : Point}

def drive (f : Scalar) (w : Point × X) := f (coord w.1) / rad w.1 * (√(dot w.2 w.2)) ^ 3

def field (f : Scalar) (t : ℝ) (H : Profile) : Profile :=
  fun p => equation 0 H p - t * force f H p

def first (f : Scalar) (t : ℝ) (H V : Profile) (p : Point) : ℝ :=
  linear H V p - t * fderiv ℝ (drive f) (p,gx H p) (0,gx V p)

theorem drive_smooth (hf : SmoothOdd f) (hp : p ≠ 0) {x : X} (hx : 0 < dot x x) :
    ContDiffAt ℝ ∞ (drive f) (p,x) := by
  have h : ContDiffAt ℝ ∞ (fun u : Point => f (coord u) / rad u) p :=
    (hf.1.contDiffAt.comp p (coord_smooth hp)).div (rad_smooth hp) (rad_pos hp).ne'
  have hr : ContDiffAt ℝ ∞ (fun y : X => dot y y) x :=
    ContDiffAt.sum fun i _ => (contDiffAt_apply ℝ (fun _ => ℝ) i x).mul (contDiffAt_apply ℝ (fun _ => ℝ) i x)
  exact (h.comp (f := Prod.fst) (p,x) contDiffAt_fst).mul (((hr.sqrt hx.ne').pow 3).comp (f := Prod.snd) (p,x) contDiffAt_snd)

theorem drive_radial (hf : SmoothOdd f) (hp : p ≠ 0) (hq : 0 < Q H p) :
    fderiv ℝ (drive f) (p,gx H p) (0,gx H p) = 3 * force f H p := by
  let x := gx H p
  have hd : HasDerivAt (fun s : ℝ => (p,s • x)) (0,x) 1 :=
    (hasDerivAt_const 1 p).prodMk (by simpa using (hasDerivAt_id' (1:ℝ)).smul_const x)
  have h := ((drive_smooth hf hp (x := x) hq).differentiableAt (by simp)).hasFDerivAt
  have h' : HasFDerivAt (drive f) (fderiv ℝ (drive f) (p,x)) (p,(1:ℝ) • x) := by
    rw [one_smul]; exact h
  have hd' : HasDerivAt (fun s : ℝ => s^3 * force f H p) (3 * force f H p) 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).fun_pow 3).mul_const (force f H p)
  apply (h'.comp_hasDerivAt 1 hd).unique
  apply hd'.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
  change f (coord p) / rad p * (√(dot (s • x) (s • x)))^3 = _
  rw [dot_left, dot_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hs.le]
  change _ = s^3 * (f (coord p) / rad p * (√(dot x x))^3)
  ring


theorem field_smooth (hf : SmoothOdd f) (hp : p ≠ 0)
    (hh : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ H y) (hq : 0 < Q H p) :
    ContDiffAt ℝ ∞ (field f t H) p := by
  have h : ContDiffAt ℝ ∞ (force f H) p :=
    (drive_smooth hf hp (x := gx H p) hq).comp (f := fun u => (u,gx H u)) p
      (contDiffAt_id.prodMk (gx_smooth hh.self_of_nhds))
  exact (smooth_eqn hh).sub (contDiffAt_const.mul h)

theorem moving_force (hf : SmoothOdd f) (hp : p ≠ 0)
    (hh : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ H y) (hq : 0 < Q H p)
    (hv : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ V y)
    {q : ℝ → Point} {v : Point} (h0 : q 0 = p) (hd : HasDerivAt q v 0) :
    HasDerivAt (fun s : ℝ => force f (H + s • V) (q s))
      (fderiv ℝ (drive f) (p,gx H p) (0,gx V p) + dir v (force f H) p) 0 := by
  subst p
  let P := q 0
  let x := gx H P
  let D := fderiv ℝ (drive f) (P,x)
  have hD : HasFDerivAt (drive f) D (P,x) :=
    ((drive_smooth hf hp (x := x) hq).differentiableAt (by simp)).hasFDerivAt
  have hG := ((gx_smooth hh.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
  have d : dir v (force f H) P = D (v, fderiv ℝ (gx H) P v) :=
    DFunLike.congr_fun (hD.comp (f := fun u => (u,gx H u)) P ((hasFDerivAt_id (𝕜 := ℝ) P).prodMk hG)).fderiv v
  let y (s : ℝ) := gx H (q s) + s • gx V (q s)
  have dy : HasDerivAt y (fderiv ℝ (gx H) P v + gx V P) 0 := by
    have hV := ((gx_smooth hv.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
    simpa only [one_smul,zero_smul,add_zero,zero_add] using!
      (hG.comp_hasDerivAt 0 hd).fun_add ((hasDerivAt_id' (0:ℝ)).fun_smul
        (hV.comp_hasDerivAt 0 hd))
  have hD' : HasFDerivAt (drive f) D (q 0, y 0) := by
    simp only [y,zero_smul,add_zero]
    exact hD
  have hr : D (0,gx V P) + dir v (force f H) P =
      D (v,fderiv ℝ (gx H) P v + gx V P) := by
    rw [d,add_comm,← map_add,Prod.mk_add_mk,add_zero]
  rw [hr]
  apply (hD'.comp_hasDerivAt 0 (hd.prodMk dy)).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (hh.and hv)] with s hs
  have he : gx (H + s • V) (q s) = y s :=
    funext fun i => dir_add_smul (v := space i) (hs.1.differentiableAt (by simp))
      (hs.2.differentiableAt (by simp)) s
  change drive f (q s,gx (H+s • V) (q s)) = drive f (q s,y s)
  rw [he]

theorem moving_field (t : ℝ) (hf : SmoothOdd f) (hp : p ≠ 0)
    (hh : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ H y) (hq : 0 < Q H p)
    (hv : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ V y)
    {q : ℝ → Point} {v : Point} (h0 : q 0 = p) (hd : HasDerivAt q v 0) :
    HasDerivAt (fun s : ℝ => field f t (H + s • V) (q s))
      (first f t H V p + dir v (field f t H) p) 0 := by
  have he := moving_equation hd h0 hh hv
  have ha := moving_force hf hp hh hq hv h0 hd
  have h : DifferentiableAt ℝ (force f H) p :=
    ((drive_smooth hf hp (x := gx H p) hq).comp (f := fun u => (u,gx H u)) p
      (contDiffAt_id.prodMk (gx_smooth hh.self_of_nhds))).differentiableAt (by simp)
  have hm : dir v (field f t H) p = dir v (equation 0 H) p - t * dir v (force f H) p :=
    DFunLike.congr_fun (((smooth_eqn hh).differentiableAt (by simp)).hasFDerivAt.sub
      (h.hasFDerivAt.const_mul t)).fderiv v
  rw [hm, first, show ∀ a b c d : ℝ, a - t*b + (c - t*d) = (a+c) - t*(b+d) by
    intros; ring]
  exact he.fun_sub (ha.const_mul t)


/-- At a contact from below the fixed-point derivative is nonpositive.
The first-order normal derivative may be nonzero, and precisely cancels
the variation of the prescribed term. -/
theorem first_contact (hf : SmoothOdd f) (hp : p ≠ 0)
    (hh : ContDiffAt ℝ ∞ H p) (hq : 0 < Q H p) (hz : H p = 0)
    (he : equation 0 H p = t * force f H p)
    (hv : ContDiffAt ℝ ∞ V p) (hc : ∀ᶠ y in 𝓝 p, H y = 0 → V y ≤ V p) :
    first f t H V p ≤ 0 := by
  have hn : dir ((Q H p)⁻¹ • (gx H p,(0:ℝ))) H p = 1 := by
    rw [dir,map_smul,smul_eq_mul,fderiv_dot]
    exact inv_mul_cancel₀ hq.ne'
  obtain ⟨a,ha,hb⟩ := contact hh hz hn hv hc
  have hx : gx V p = a • gx H p := funext fun i => ha (space i)
  have hT : trilinear H H V p ≤ a * equation 0 H p := by
    rw [equation_eq hh]
    apply le_of_mul_le_mul_left _ (zero_lt_two' ℝ)
    rw [mul_left_comm (2:ℝ) a, trilinear_trace H hv, trilinear_trace H hh, mul_add]
    refine add_le_add ?_ ?_
    · simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        hb _ (tanVec_zero H p i j)
    · rw [show ds V p = a * ds H p from ha timeDir]
      exact le_of_eq (by ring)
  have hx' : ((0:Point),gx V p) = a • ((0:Point),gx H p) := by
    rw [hx, Prod.smul_mk,smul_zero]
  rw [first,linear_normal hx,← equation_eq hh,hx',map_smul,smul_eq_mul,drive_radial hf hp hq]
  rw [he] at hT ⊢
  linarith

theorem first_mono (hf : SmoothOdd f) (hp : p ≠ 0)
    (hh : ContDiffAt ℝ ∞ H p) (hq : 0 < Q H p) (hz : H p = 0)
    (he : equation 0 H p = t * force f H p)
    (hv : ContDiffAt ℝ ∞ V p) (hu : ContDiffAt ℝ ∞ U p)
    (hc : ∀ᶠ y in 𝓝 p, H y = 0 → V y - U y ≤ V p - U p) :
    first f t H V p ≤ first f t H U p := by
  let W := V + (-1:ℝ) • U
  have hm : ∀ᶠ y in 𝓝 p, H y = 0 → W y ≤ W p := by
    simpa only [W,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,sub_eq_add_neg] using hc
  have h := first_contact hf hp hh hq hz he (V := W) (hv.add (hu.const_smul (-1:ℝ))) hm
  have hx : ((0:Point),gx W p) = ((0:Point),gx V p) + (-1:ℝ) • ((0:Point),gx U p) := by
    rw [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
    exact Prod.ext rfl (funext fun i => dir_add_smul (v := space i) (hv.differentiableAt
      (by simp)) (hu.differentiableAt (by simp)) _)
  rw [first,hx,map_add,map_smul,smul_eq_mul] at h
  dsimp only [W] at h
  rw [linear_add_smul H hv hu] at h
  delta first
  linarith


/-- First variation evaluated on the moving zero set. -/
def response (f : Scalar) (t : ℝ) (H V : Profile) (p : Point) : ℝ :=
  first f t H V p - V p * dir ((Q H p)⁻¹ • (gx H p,(0:ℝ))) (field f t H) p

theorem response_eq (hf : SmoothOdd f) (hp : p ≠ 0)
    (hh : ContDiffAt ℝ ∞ H p) (hq : 0 < Q H p) (hz : H p = 0)
    (he : equation 0 H p = t * force f H p)
    (hv : ContDiffAt ℝ ∞ V p) (hu : ContDiffAt ℝ ∞ U p)
    (hc : ∀ᶠ y in 𝓝 p, H y = 0 → V y = U y) :
    response f t H V p = response f t H U p := by
  have hx := hc.self_of_nhds hz
  have hl : first f t H V p = first f t H U p := by
    refine le_antisymm (first_mono hf hp hh hq hz he hv hu ?_)
      (first_mono hf hp hh hq hz he hu hv ?_) <;>
      filter_upwards [hc] with y hy hy' <;> rw [hx,hy hy',sub_self,sub_self]
  rw [response,response,hx,hl]

theorem moving_response (hf : SmoothOdd f) (hs : 0 < p.2)
    (hh : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ H y) (hq : 0 < Q H p)
    (hz : H p = 0) (he : Forced f t H)
    (hv : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ V y)
    {q : ℝ → Point} (h0 : q 0 = p) (hd : DifferentiableAt ℝ q 0)
    (hc : ∀ᶠ s : ℝ in 𝓝 0, (H + s • V) (q s) = 0) :
    deriv (fun s : ℝ => field f t (H + s • V) (q s)) 0 = response f t H V p := by
  let n := (Q H p)⁻¹ • (gx H p,(0:ℝ))
  have hn : dir n H p = 1 := by
    dsimp only [n]
    rw [dir,map_smul,smul_eq_mul,fderiv_dot]
    exact inv_mul_cancel₀ hq.ne'
  have hqv := (moving_value hd.hasDerivAt h0 hh.self_of_nhds hv.self_of_nhds).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hc)
  have ht : dir (deriv q 0 + V p • n) H p = 0 := by
    rw [dir,map_add,map_smul,smul_eq_mul]
    change dir (deriv q 0) H p + V p * dir n H p = 0
    rw [hn,mul_one,add_comm]
    exact hqv
  have hm : ∀ᶠ y in 𝓝 p, H y = 0 → field f t H y ≤ field f t H p := by
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hs)] with y hy hy'
    rw [field,field,he y hy.le (point_ne hy) hy',he p hs.le (point_ne hs) hz,sub_self,sub_self]
  have hd' := tangent_frechet hh.self_of_nhds hz hn
    ((field_smooth hf (point_ne hs) hh hq).differentiableAt (by simp)) hm ht
  rw [dir,map_add,map_smul,smul_eq_mul] at hd'
  rw [(moving_field t hf (point_ne hs) hh hq hv h0 hd.hasDerivAt).deriv, response]
  change _ + _ = _ - V p * dir n (field f t H) p
  delta dir
  linear_combination hd'

end Submission.Obl.Clifford__prescribedLocalStep
