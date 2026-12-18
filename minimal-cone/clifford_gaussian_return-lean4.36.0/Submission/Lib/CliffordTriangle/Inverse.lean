import Submission.Lib.CliffordTriangle.Triangle

/-! # Recovering a global smooth signed graph from triangle coordinates

Use a smooth even function A(r,q) and set t = q A, G = q(1 - r A²).
The assumptions outside |q| ≤ r ≤ 1 are used only to invert the
change of variables globally. The formula prevents unwanted sheets for
|q| > r.
-/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordTriangle.Triangle
open Cylinder

def time (A : Function2) (p : ℝ × ℝ) := p.2 * A p
def chart (A : Function2) (p : ℝ × ℝ) := (p.1,time A p)
def target (A : Function2) (p : ℝ × ℝ) := p.2 * (1-p.1 * A p ^ 2)

structure Data (A : Function2) : Prop where
  smooth : ContDiff ℝ ∞ A
  even : ∀ r q : ℝ, A (r,-q) = A (r,q)
  bound : ∃ c : ℝ, 0 < c ∧ ∀ z, c ≤ A z
  slope : ∀ z, 0 < dt (time A) z
  upper : ∀ r q, |q| ≤ r → r ≤ 1 → |q| * A (r,q)^2 < 1

variable {A G : Function2} (h : Data A)
include h

theorem time_smooth : ContDiff ℝ ∞ (time A) :=
  contDiff_snd.mul h.smooth

theorem target_smooth : ContDiff ℝ ∞ (target A) :=
  contDiff_snd.mul (contDiff_const.sub (contDiff_fst.mul (h.smooth.pow 2)))

theorem time_deriv (r q : ℝ) :
    HasDerivAt (fun t => time A (r,t)) (dt (time A) (r,q)) q := by
  have hc := (hasDerivAt_const q r).prodMk (hasDerivAt_id' q)
  exact (((time_smooth h).differentiable (by simp) (r,q)).hasFDerivAt).comp_hasDerivAt q hc

theorem time_mono (r : ℝ) : StrictMono fun t => time A (r,t) :=
  strictMono_of_deriv_pos fun q => by rw [(time_deriv h r q).deriv]; exact h.slope _

theorem chart_injective : Function.Injective (chart A) := by
  rintro ⟨r,q⟩ ⟨r',q'⟩ he
  have hr : r = r' := congrArg Prod.fst he
  subst r'
  exact Prod.ext rfl ((time_mono h r).injective (congrArg Prod.snd he))

theorem chart_surjective : Function.Surjective (chart A) := by
  rintro ⟨r,t⟩
  obtain ⟨c,hc,ha⟩ := h.bound
  let x := |t|/c
  have hx : 0 ≤ x := by unfold x; positivity
  have he : x*c=|t| := div_mul_cancel₀ _ hc.ne'
  have hl : time A (r,-x) ≤ t := by
    unfold time
    dsimp
    nlinarith [neg_abs_le t,mul_le_mul_of_nonneg_left (ha (r,-x)) hx]
  have hu : t ≤ time A (r,x) := by
    unfold time
    dsimp
    nlinarith [le_abs_self t,mul_le_mul_of_nonneg_left (ha (r,x)) hx]
  have ht : Continuous fun q => time A (r,q) :=
    (time_smooth h).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨q,_,hq⟩ := intermediate_value_Icc (neg_le_self hx) ht.continuousOn
    (show t ∈ Icc _ _ from ⟨hl,hu⟩)
  exact ⟨(r,q),Prod.ext rfl hq⟩

theorem chart_smooth : ContDiff ℝ ∞ (chart A) :=
  contDiff_fst.prodMk (time_smooth h)

theorem chart_regular (z : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (chart A) z) := by
  have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have eq := (hd.prodMk (((time_smooth h).differentiable (by simp) z).hasFDerivAt)).fderiv
  rw [show fderiv ℝ (chart A) z = _ from eq]
  intro v w hv
  have hr := congrArg Prod.fst hv
  change v.1 = w.1 at hr
  have ht : D (time A) v z = D (time A) w z := congrArg Prod.snd hv
  rw [D_split,D_split,hr,add_right_inj] at ht
  exact Prod.ext hr (mul_right_cancel₀ (h.slope z).ne' ht)

theorem inverse_chart :
    ∃ Y : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ Y ∧ ∀ z, Y (chart A z) = z := by
  let Y := Function.invFun (chart A)
  have hl : Function.LeftInverse Y (chart A) := Function.leftInverse_invFun (chart_injective h)
  refine ⟨Y,contDiff_iff_contDiffAt.mpr ?_,hl⟩
  intro z
  obtain ⟨w,rfl⟩ := chart_surjective h z
  let C := (LinearEquiv.ofInjectiveEndo (fderiv ℝ (chart A) w).toLinearMap
    (chart_regular h w)).toContinuousLinearEquiv
  have hf := (chart_smooth h).contDiffAt (x := w)
  have hh : HasFDerivAt (chart A) (C : _ →L[ℝ] _) w :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  apply (hf.to_localInverse hh (by simp)).congr_of_eventuallyEq
  filter_upwards [(hf.hasStrictFDerivAt hh (by simp)).eventually_right_inverse] with y hy
  exact (congrArg Y hy).symm.trans (hl _)

theorem exists_G :
    ∃ G : Function2, ContDiff ℝ ∞ G ∧ ∀ z, G (chart A z) = target A z := by
  obtain ⟨Y,hy,he⟩ := inverse_chart h
  exact ⟨target A ∘ Y,(target_smooth h).comp hy,fun z => by rw [Function.comp_apply,he]⟩


variable (he : ∀ z, G (chart A z) = target A z)
include he

theorem odd (r t : ℝ) : G (r,-t) = -G (r,t) := by
  obtain ⟨⟨s,q⟩,hh⟩ := chart_surjective h (r,t)
  change (s,q*A (s,q)) = (r,t) at hh
  rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
  have hp := he (s,q)
  have hn := he (s,-q)
  simp only [chart,target,time,h.even,neg_mul] at hp hn
  rw [hp,hn]

theorem center_zero (r : ℝ) : G (r,0) = 0 := by
  have ho := odd h he r 0
  rw [neg_zero] at ho
  linarith

theorem domain (r q : ℝ) (hr : r ≤ 1) :
    |G (chart A (r,q))| ≤ r-time A (r,q)^2 ↔ |q| ≤ r := by
  rw [he,abs_le,abs_le]
  simp only [time,target]
  constructor
  · rintro ⟨hl,hu⟩
    constructor
    · by_contra! hq
      have hn : r+q < 0 := by nlinarith [sq_nonneg (q*A (r,q))]
      have hz : q < 0 := by nlinarith [sq_nonneg (q*A (r,q))]
      have hx := mul_neg_of_neg_of_pos hn
        (show 0 < 1-q*A (r,q)^2 by nlinarith [mul_nonpos_of_nonpos_of_nonneg hz.le (sq_nonneg (A (r,q)))])
      nlinarith
    · by_contra! hq
      have hz : 0 < q := by nlinarith [sq_nonneg (q*A (r,q))]
      have hx := mul_neg_of_neg_of_pos (sub_neg.mpr hq)
        (show 0 < 1+q*A (r,q)^2 by positivity)
      nlinarith
  · rintro ⟨hl,hu⟩
    have ht := h.upper r q (abs_le.mpr ⟨hl,hu⟩) hr
    have hp := mul_le_mul_of_nonneg_right (le_abs_self q) (sq_nonneg (A (r,q)))
    have hn := mul_le_mul_of_nonneg_right (neg_le_abs q) (sq_nonneg (A (r,q)))
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ r+q by linarith)
        (show 0 ≤ 1-q*A (r,q)^2 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ 1+q*A (r,q)^2 by linarith)]

variable (hg : ContDiff ℝ ∞ G)
include hg

theorem slope_eq (r q : ℝ) :
    dt G (chart A (r,q)) * dt (time A) (r,q) =
      1+r*A (r,q)^2 - 2*r*A (r,q)*dt (time A) (r,q) := by
  have hA : HasDerivAt (fun x => A (r,x)) (dt A (r,q)) q :=
    ((h.smooth.differentiable (by simp) (r,q)).hasFDerivAt).comp_hasDerivAt q
      ((hasDerivAt_const q r).prodMk (hasDerivAt_id' q))
  have he' : (fun x => G (r,time A (r,x))) = fun x => x * (1-r*A (r,x)^2) :=
    funext fun x => he (r,x)
  have hc : HasDerivAt (fun x => G (r,time A (r,x))) (dt G (chart A (r,q)) *
      dt (time A) (r,q)) q := by
    have hz : HasDerivAt (fun t => G (r,t)) (dt G (chart A (r,q))) (time A (r,q)) :=
      ((hg.differentiable (by simp) (chart A (r,q))).hasFDerivAt).comp_hasDerivAt _
        ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' _))
    exact hz.comp q (time_deriv h _ _)
  rw [he'] at hc
  have hp := hc.unique ((hasDerivAt_id' q).mul
    (((hA.pow 2).const_mul r).const_sub 1))
  rw [hp,(time_deriv h r q).unique ((hasDerivAt_id' q).mul hA)]
  norm_num
  ring

theorem positive_center : 0 < dt G (0,0) := by
  have e := slope_eq h he hg 0 0
  have hc : chart A (0,0) = (0,0) := by simp [chart,time]
  simp only [hc,zero_mul,mul_zero,add_zero,sub_zero] at e
  exact pos_of_mul_pos_left (by rw [e]; exact zero_lt_one) (h.slope (0,0)).le

theorem gram_eq (r q : ℝ) :
    dt (time A) (r,q)^2 *
      gram (dt G (chart A (r,q))) r (time A (r,q)) (G (chart A (r,q))) =
    (1+r*A (r,q)^2)*((r^2-q^2)*(2*dt (time A) (r,q)-A (r,q))^2 +
      r*(1-(q*A (r,q)^2)^2)) := by
  rw [he]
  have e := slope_eq h he hg r q
  generalize dt G (chart A (r,q)) = d at e ⊢
  generalize dt (time A) (r,q) = b at e ⊢
  delta gram
  simp only [time,target]
  linear_combination ((r-(q*A (r,q))^2)*(d*b + (1+r*A (r,q)^2 - 2*r*A (r,q)*b)) +
    4*q*(1-r*A (r,q)^2)*q*A (r,q)*b)*e


theorem regular (r t : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (ht : |G (r,t)| ≤ r-t^2) :
    0 < gram (dt G (r,t)) r t (G (r,t)) := by
  obtain ⟨⟨s,q⟩,hh⟩ := chart_surjective h (r,t)
  change (s,time A (s,q)) = (r,t) at hh
  rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
  have hq := (domain h he s q hr1).mp ht
  have hs := h.upper _ _ hq hr1
  have hp : 0 ≤ s^2-q^2 := by nlinarith [abs_le.mp hq]
  have ht' : 0 < 1-(q*A (s,q)^2)^2 := by
    rw [← sq_abs (q*A (s,q)^2),abs_mul,abs_of_nonneg (sq_nonneg (A (s,q)))]
    nlinarith [mul_nonneg (abs_nonneg q) (sq_nonneg (A (s,q)))]
  have he' := gram_eq h he hg s q
  change 0 < gram (dt G (chart A (s,q))) s _ (G (chart A (s,q)))
  apply pos_of_mul_pos_right _ (sq_nonneg (dt (time A) (s,q)))
  rw [he']
  positivity

end Submission.Lib.CliffordTriangle.Triangle
