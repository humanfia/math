import Submission.Lib.CliffordGradientMass.Taylor
import Submission.Lib.CliffordSlicePositive.Parity

/-! # Two rectangles in the physical triangle

Both use positive q. Evenness supplies the mass of their reflections.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordSupport.Quadratic (Shape Pair)
open Submission.Lib.CliffordEnergy (weight weight_eq weight_cont)
open Submission.Lib.CliffordStripMass (density Peak)
open Submission.Lib.CliffordStripContact
open Submission.Lib.CliffordJacobi (dir)
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordGradientMass

open intervalIntegral
open Submission.Lib.CliffordSlicePositive (integral_even)

variable {U : ℝ × ℝ → ℝ} {r q a s B : ℝ}

def line (U : Shape) (r : ℝ) := ∫ z in (-1:ℝ)..1, density U (r,z)
def actual (U : Shape) (r q : ℝ) := weight r * (q*U (r,q))^2

theorem actual_cont (hu : Continuous U) (r : ℝ) : Continuous (actual U r) :=
  continuous_const.mul ((continuous_id'.mul (hu.comp (continuous_const.prodMk continuous_id'))).pow 2)

theorem line_cont (hu : Continuous U) : Continuous (line U) := by
  apply continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  change Continuous (density U)
  exact (weight_cont.comp continuous_fst).mul
    (((continuous_fst.mul continuous_snd).mul (hu.comp
      (continuous_fst.prodMk (continuous_fst.mul continuous_snd)))).pow 2)

theorem mass_lines (hu : Continuous U) :
    mass U = ∫ r in (0:ℝ)..1, line U r := by
  have he (r : ℝ) : line U r = ∫ z in Ioo (-1:ℝ) 1, density U (r,z) := by
    rw [line,integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo]
  rw [Submission.Lib.CliffordStripMass.mass_eq,integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  have h : IntegrableOn (density U) (Ioo 0 1 ×ˢ Ioo (-1) 1) (volume.prod volume) :=
    Submission.Lib.CliffordStripMass.integrable hu
  change (∫ p in Ioo 0 1 ×ˢ Ioo (-1) 1, density U p ∂volume.prod volume) = _
  rw [setIntegral_prod _ h]
  simp_rw [he]

theorem weight_nonneg (hr : r ∈ Icc (0:ℝ) 1) : 0 ≤ weight r := by
  rcases hr.2.eq_or_lt with e|e
  · rw [e]
    simp [weight]
  rw [weight_eq e]
  delta Submission.Lib.CliffordWindow.rho
  have he := sub_pos.mpr e
  positivity

theorem line_nonneg (U : Shape) (hr : r ∈ Icc (0:ℝ) 1) : 0 ≤ line U r :=
  integral_nonneg (by norm_num) fun _ _ =>
    mul_nonneg (weight_nonneg hr) (sq_nonneg _)

theorem line_actual (hu : Amplitude U) (hr : 0 < r) :
    line U r = 2 * (r⁻¹ * ∫ y in (0:ℝ)..r, actual U r y) := by
  have hc : Continuous (fun z => density U (r,z)) :=
    (actual_cont hu.1.continuous r).comp (continuous_const.mul continuous_id')
  have he (z : ℝ) (_ : z ∈ Icc (-1:ℝ) 1) : density U (r,-z) = density U (r,z) := by
    simp only [density,mul_neg,hu.2,neg_mul,neg_sq]
  rw [line,integral_of_le (by norm_num),integral_Ioc_eq_integral_Ioo,integral_even hc.continuousOn he,
    ← integral_Ioc_eq_integral_Ioo,← integral_of_le zero_le_one]
  change 2 * (∫ z in (0:ℝ)..1, actual U r (r*z)) = _
  rw [integral_comp_mul_left _ hr.ne',mul_zero,mul_one,smul_eq_mul]

/-- B is a lower bound for the density q² weight(r)/r in physical coordinates. -/
theorem one_side (hu : Amplitude U) (hr : 0 < r) (h1 : r ≤ 1) (ha : 0 ≤ a)
    (hq : a ≤ q) (hq' : q+a ≤ r) (hs : s = 1 ∨ s = -1)
    (hw : ∀ y ∈ Icc (q-a) (q+a), B*r ≤ weight r * y^2) :
    2*B * (∫ u in (0:ℝ)..a, U (r,q+s*u)^2) ≤ line U r := by
  have hc := actual_cont hu.1.continuous r
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] actual U r :=
    Eventually.of_forall fun y => mul_nonneg (weight_nonneg ⟨hr.le,h1⟩) (sq_nonneg _)
  have hi : (∫ u in (0:ℝ)..a, actual U r (q+s*u)) ≤ ∫ y in (0:ℝ)..r, actual U r y := by
    rcases hs with rfl|rfl
    · simp only [one_mul]
      rw [integral_comp_add_left,add_zero]
      exact integral_mono_interval (ha.trans hq) (by linarith) hq' hn (hc.intervalIntegrable ..)
    · simp only [neg_one_mul,← sub_eq_add_neg]
      rw [integral_comp_sub_left,sub_zero]
      exact integral_mono_interval (by linarith) (by linarith) (by linarith) hn (hc.intervalIntegrable ..)
  have hu' : Continuous (fun u : ℝ => U (r,q+s*u)^2) :=
    (hu.1.continuous.comp (continuous_const.prodMk
      (continuous_const.add (continuous_const.mul continuous_id')))).pow 2
  have he : (B*r) * (∫ u in (0:ℝ)..a, U (r,q+s*u)^2) ≤ ∫ y in (0:ℝ)..r, actual U r y := by
    rw [← intervalIntegral.integral_const_mul]
    apply le_trans _ hi
    apply integral_mono_on ha ((continuous_const.mul hu').intervalIntegrable ..)
      ((hc.comp (continuous_const.add (continuous_const.mul continuous_id'))).intervalIntegrable ..)
    intro u hu
    have H := hw (q+s*u) (by rcases hs with rfl|rfl <;> constructor <;> linarith [hu.1,hu.2])
    delta actual
    dsimp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply]
    rw [mul_pow,← mul_assoc (weight r)]
    exact mul_le_mul_of_nonneg_right H (sq_nonneg _)
  rw [line_actual hu hr,mul_assoc,inv_mul_eq_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [le_div_iff₀ hr]
  linarith only [he]

theorem paired (hu : Amplitude U) (ha : 0 ≤ a) (hr : 0 ≤ r-a) (hr' : r+a ≤ 1) :
    (∫ t in (0:ℝ)..a, line U (r+t) + line U (r-t)) ≤ mass U := by
  have hc := line_cont hu.1.continuous
  rw [mass_lines hu.1.continuous, intervalIntegral.integral_add (f := fun t => line U (r+t)) (g := fun t => line U (r-t))
    ((hc.comp (continuous_const.add continuous_id')).intervalIntegrable ..)
    ((hc.comp (continuous_const.sub continuous_id')).intervalIntegrable ..),
    integral_comp_add_left,integral_comp_sub_left,add_zero,sub_zero,add_comm,
    integral_add_adjacent_intervals (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]
  apply integral_mono_interval hr (by linarith) hr' _ (hc.intervalIntegrable ..)
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
    line_nonneg U (Ioc_subset_Icc_self hx)


theorem max_cube {t : ℝ} (ht : t ∈ Icc 0 a) :
    (∫ u in (0:ℝ)..a, max t u ^ 3) = 3/4*t^4 + a^4/4 := by
  have hc : Continuous (fun u : ℝ => max t u ^ 3) := by fun_prop
  have hl : (∫ u in (0:ℝ)..t, max t u ^ 3) = ∫ _ in (0:ℝ)..t, t ^ 3 := by
    apply integral_congr
    rw [uIcc_of_le ht.1]
    intro u hu
    simp only [max_eq_left hu.2]
  have hr : (∫ u in t..a, max t u ^ 3) = ∫ u in t..a, u ^ 3 := by
    apply integral_congr
    rw [uIcc_of_le ht.2]
    intro u hu
    simp only [max_eq_right hu.1]
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t a),
    hl,hr,intervalIntegral.integral_const,integral_pow,smul_eq_mul]
  norm_num
  ring

def minor (m X Y t u : ℝ) :=
  4*m*(X*t+Y*u) - 100/3*|m| *max t u^3 - 2*m^2

def part (a m X Y t : ℝ) :=
  4*m*(X*t*a+Y*(a^2/2)) - 100/3*|m| *(3/4*t^4+a^4/4) - 2*m^2*a

theorem inner (m X Y : ℝ) {t : ℝ} (ht : t ∈ Icc 0 a) :
    (∫ u in (0:ℝ)..a, minor m X Y t u) = part a m X Y t := by
  delta minor part
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add,intervalIntegral.integral_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,max_cube ht]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [smul_eq_mul]
  ring

theorem outer (a m X Y : ℝ) :
    (∫ t in (0:ℝ)..a, part a m X Y t) =
      2*a^2*(m*a*(X+Y) - 20/3*|m| *a^3 - m^2) := by
  delta part
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const_mul,integral_pow]
  all_goals try exact Continuous.intervalIntegrable (by fun_prop) _ _
  simp only [smul_eq_mul]
  norm_num
  ring

structure Box (r q a B : ℝ) : Prop where
  size : 0 < a
  axis : a ≤ q
  side : q+2*a ≤ r
  rim : r+a ≤ 1
  nonneg : 0 ≤ B
  lower : ∀ x ∈ Icc (r-a) (r+a), ∀ y ∈ Icc (q-a) (q+a), B*x ≤ weight x * y^2

theorem Box.segment (h : Box r q a B) (hs : s = 1 ∨ s = -1) {t u : ℝ}
    (ht : t ∈ Icc 0 a) (hu : u ∈ Icc 0 a) {z : ℝ} (hz : |z| ≤ 1) :
    (r,q)+z • ((t,s*u) : Pair) ∈ domain := by
  have H : |z*t| ≤ a := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left ht.1 hz).trans ht.2
  have K : |z*(s*u)| ≤ a := by
    rw [abs_mul,abs_mul,abs_of_nonneg hu.1,show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
    exact (mul_le_of_le_one_left hu.1 hz).trans hu.2
  change |q+z*(s*u)| ≤ r+z*t ∧ r+z*t ≤ 1
  rw [abs_le]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith [abs_le.mp H,abs_le.mp K,h.side,h.rim,h.axis,h.size]

theorem Box.minorant (h : Box r q a B) (hu : Amplitude U) (hu' : Slow U)
    (hs : s = 1 ∨ s = -1) {t : ℝ} (ht : t ∈ Icc 0 a) (m : ℝ) :
    let D := fderiv ℝ U (r,q)
    2*B * part a m (D (1,0)) (D (0,s)) t ≤ line U (r+t) + line U (r-t) := by
  intro D
  have hp : r+t ∈ Icc (r-a) (r+a) := by constructor <;> linarith [ht.1,ht.2]
  have hn : r-t ∈ Icc (r-a) (r+a) := by constructor <;> linarith [ht.1,ht.2]
  have hlo : 0 < r-a := by linarith [h.side,h.size,h.axis]
  have hl := one_side hu (hlo.trans_le hp.1) (hp.2.trans h.rim) h.size.le h.axis
    (by linarith [h.side,hp.1]) hs (h.lower _ hp)
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl|rfl <;> norm_num
  have hr := one_side hu (hlo.trans_le hn.1) (hn.2.trans h.rim) h.size.le h.axis
    (by linarith [h.side,hn.1]) hs' (h.lower _ hn)
  refine le_trans ?_ (add_le_add hl hr)
  rw [← mul_add,← intervalIntegral.integral_add,← inner _ _ _ ht]
  case hf => exact Continuous.intervalIntegrable (by have H := hu.1.continuous; fun_prop) _ _
  case hg => exact Continuous.intervalIntegrable (by have H := hu.1.continuous; fun_prop) _ _
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) h.nonneg)
  apply integral_mono_on h.size.le
  · delta minor
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by have H := hu.1.continuous; fun_prop) _ _
  intro u hU
  have he := probe hu.1 hu' (fun z hz => h.segment hs ht hU hz) m
  have hv : D (t,s*u) = D (1,0)*t+D (0,s)*u := by
    have e : ((t,s*u) : Pair) = t • ((1,0) : Pair) + u • ((0,s) : Pair) := by
      ext <;> simp [mul_comm]
    rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm t,mul_comm u]
  have hv' : ‖((t,s*u) : Pair)‖ = max t u := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1,
      abs_of_nonneg hU.1,show |s| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
  dsimp only [D] at hv
  rw [hv,hv'] at he
  rw [neg_mul,← sub_eq_add_neg]
  exact he


theorem Box.integrated (h : Box r q a B) (hu : Amplitude U) (hu' : Slow U)
    (hs : s = 1 ∨ s = -1) (m : ℝ) :
    4*B*a^2*(m*a*fderiv ℝ U (r,q) (1,s) - 20/3*|m| *a^3 - m^2) ≤ mass U := by
  let D := fderiv ℝ U (r,q)
  have hd : D (1,s) = D (1,0) + D (0,s) := by
    rw [← map_add]
    simp
  have hm (t : ℝ) (ht : t ∈ Icc 0 a) := h.minorant hu hu' hs ht m
  have hl : Continuous (fun t => 2*B*part a m (D (1,0)) (D (0,s)) t) := by
    delta part
    fun_prop
  have hr : Continuous (fun t => line U (r+t) + line U (r-t)) :=
    ((line_cont hu.1.continuous).comp (continuous_const.add continuous_id')).add
      ((line_cont hu.1.continuous).comp (continuous_const.sub continuous_id'))
  have H := (integral_mono_on h.size.le (hl.intervalIntegrable ..) (hr.intervalIntegrable ..) hm).trans
    (paired hu h.size.le (by linarith [h.axis,h.side,h.size]) h.rim)
  rw [intervalIntegral.integral_const_mul,outer,← hd] at H
  dsimp only [D] at H
  linarith only [H]

theorem Box.gradient (h : Box r q a B) (hu : Amplitude U) (hs : Slow U)
    {m : ℝ} (hm : 0 ≤ m) :
    4*B*a^2*(m*a*‖fderiv ℝ U (r,q)‖ - 20/3*m*a^3 - m^2) ≤ mass U := by
  let D := fderiv ℝ U (r,q)
  obtain ⟨s,h₁,h₂⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖D‖ = |D (1,s)| := by
    rw [norm_diag,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (le_total |D (1,-1)| |D (1,1)|).elim
      (fun k => ⟨1,Or.inl rfl,max_eq_left k⟩)
      (fun k => ⟨-1,Or.inr rfl,max_eq_right k⟩)
  dsimp only [D] at h₂
  rw [h₂]
  rcases le_total 0 (fderiv ℝ U (r,q) (1,s)) with ht|ht
  · rw [abs_of_nonneg ht]
    simpa only [abs_of_nonneg hm] using h.integrated hu hs h₁ m
  · rw [abs_of_nonpos ht]
    have H := h.integrated hu hs h₁ (-m)
    rw [abs_neg,abs_of_nonneg hm] at H
    linarith only [H]

theorem reflect (h : Amplitude U) (r q : ℝ) :
    ‖fderiv ℝ U (r,|q|)‖ = ‖fderiv ℝ U (r,q)‖ := by
  rcases le_total 0 q with hq|hq
  · rw [abs_of_nonneg hq]
  rw [abs_of_nonpos hq]
  let J : Pair →L[ℝ] Pair :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  have he : U ∘ J = U := funext fun y => h.2 y.1 y.2
  have H := (h.1.differentiable (by simp) (J (r,q))).hasFDerivAt.comp (r,q) J.hasFDerivAt
  rw [he] at H
  have eq (s : ℝ) : fderiv ℝ U (r,q) (1,s) = fderiv ℝ U (r,-q) (1,-s) :=
    DFunLike.congr_fun H.fderiv (1,s)
  rw [norm_diag,norm_diag (fderiv ℝ U (r,q)),eq 1,eq (-1),neg_neg,max_comm]

/-- A necessary mass bound for a gradient of magnitude g on a box with
density at least B. Choose g=5e-7 and a=0.0002 for the peak test. -/
theorem sharp (h : Box r |q| a B) (hu : Amplitude U) (hs : Slow U) :
    B*a^4*(‖fderiv ℝ U (r,q)‖ - 20/3*a^2)^2 ≤ mass U ∨
      ‖fderiv ℝ U (r,q)‖ ≤ 20/3*a^2 := by
  rw [← reflect hu r q]
  rcases le_total ‖fderiv ℝ U (r,|q|)‖ (20/3*a^2) with hl|hl
  · exact Or.inr hl
  left
  have hh := h.gradient hu hs (div_nonneg (mul_nonneg h.size.le (sub_nonneg.mpr hl))
    (show (0:ℝ) ≤ 2 by norm_num))
  linarith only [hh]

theorem density_test {d : ℝ} (h : Box r |q| 0.0002 B)
    (hu : Amplitude U) (hs : Slow U) (hm : mass U ≤ d^2/10^30)
    (hb : 0.0115*d^2 < B) : ¬Peak U 1 (r,q) := by
  intro hp
  have hv : ‖fderiv ℝ U (r,q)‖ = 5e-7 := by
    have he := hp.1
    rw [norm_iteratedFDeriv_one] at he
    exact he.trans (by delta allowance; norm_num)
  have H := sharp h hu hs
  rw [hv] at H
  rcases H with H|H
  · linarith only [H,hm,hb,sq_nonneg d]
  · norm_num at H

end Submission.Lib.CliffordGradientMass
