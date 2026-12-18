import Mathlib
import Submission.Lib.CliffordSlice

/-! # The radial derivative of the slice moment and of the Gaussian weight

For a smooth amplitude `F` the moment of `√r F(r,·)` against `CliffordSlice.kernel`
is continuous on the line and differentiable at positive radius. Its derivative,
multiplied by `2r(1-r)`, is `CliffordSlice.transport`. The weight
`2r(1-r) · r · CliffordEnergy.weight r` has logarithmic derivative `(4 - r/(1-r))/(2r(1-r))`.
-/
open MeasureTheory Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordWindow
open Submission.Lib.CliffordEnergy
open Submission.Lib.CliffordSlice
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordSlicePositive

variable {F : ℝ × ℝ → ℝ}

theorem hasDerivAt_fst (hf : ContDiff ℝ ∞ F) (r z : ℝ) :
    HasDerivAt (fun s => F (s,z)) (dr F (r,z)) r := by
  have hd := (hf.differentiable (by simp) (r,z)).hasFDerivAt
  have ar : HasDerivAt (fun s : ℝ => (s,z)) ((1:ℝ),(0:ℝ)) r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const r z)
  exact hd.comp_hasDerivAt (l := F) (f := fun s => (s,z)) r ar

theorem hasDerivAt_snd (hf : ContDiff ℝ ∞ F) (r z : ℝ) :
    HasDerivAt (fun s => F (r,s)) (dt F (r,z)) z := by
  have hd := (hf.differentiable (by simp) (r,z)).hasFDerivAt
  have az : HasDerivAt (fun s : ℝ => (r,s)) ((0:ℝ),(1:ℝ)) z :=
    (hasDerivAt_const z r).prodMk (hasDerivAt_id' z)
  exact hd.comp_hasDerivAt (l := F) (f := fun s => (r,s)) z az

/-- The angular test function of a slice. -/
def sliceV (F : ℝ × ℝ → ℝ) (r : ℝ) : ℝ → ℝ := fun z => Real.sqrt r * F (r,z)

/-- Its derivative in logarithmic radius. -/
def sliceN (F : ℝ × ℝ → ℝ) (r : ℝ) : ℝ → ℝ :=
  fun z => Real.sqrt r * (1-r) * (F (r,z) + 2*r*dr F (r,z))

theorem sliceV_smooth (hf : ContDiff ℝ ∞ F) (r : ℝ) : ContDiff ℝ ∞ (sliceV F r) :=
  contDiff_const.mul (hf.comp (contDiff_const.prodMk contDiff_id))

theorem sliceN_cont (hf : ContDiff ℝ ∞ F) (r : ℝ) : Continuous (sliceN F r) := by
  have h1 : Continuous fun z : ℝ => F (r,z) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous fun z : ℝ => dr F (r,z) :=
    (dr_smooth hf).continuous.comp (continuous_const.prodMk continuous_id)
  unfold sliceN
  fun_prop

theorem sliceV_deriv (hf : ContDiff ℝ ∞ F) (r z : ℝ) :
    deriv (sliceV F r) z = Real.sqrt r * dt F (r,z) :=
  ((hasDerivAt_snd hf r z).const_mul (Real.sqrt r)).deriv

theorem slice_vel (hf : ContDiff ℝ ∞ F) (r z : ℝ) :
    ((0:ℝ), sliceV F r z, sliceN F r z, deriv (sliceV F r) z) = vel F (r,z) := by
  rw [sliceV_deriv hf]
  rfl

/-- The moment as an interval integral. -/
def Mfun (F : ℝ × ℝ → ℝ) (r : ℝ) : ℝ := ∫ z in (0:ℝ)..1, kernel r z * (Real.sqrt r * F (r,z))

/-- Radial derivative of the integrand of the moment. -/
def Mder (F : ℝ × ℝ → ℝ) (r z : ℝ) : ℝ :=
  2*(1-2*r)*(9*z^8-3*z^2) * (Real.sqrt r * F (r,z)) +
    kernel r z * (1/(2*Real.sqrt r) * F (r,z) + Real.sqrt r * dr F (r,z))

theorem moment_eq (F : ℝ × ℝ → ℝ) (r : ℝ) : moment r (sliceV F r) = Mfun F r := by
  unfold moment Mfun sliceV
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]

theorem kernel_cont : Continuous fun p : ℝ × ℝ => kernel p.1 p.2 := by
  unfold kernel
  fun_prop

theorem Mfun_cont (hf : ContDiff ℝ ∞ F) : Continuous (Mfun F) := by
  have h : Continuous (Function.uncurry fun (r z : ℝ) => kernel r z * (Real.sqrt r * F (r,z))) := by
    have h1 : Continuous fun p : ℝ × ℝ => F (p.1,p.2) := hf.continuous
    have h2 := kernel_cont
    simp only [Function.uncurry_def]
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1

theorem kernel_deriv (r z : ℝ) :
    HasDerivAt (fun s => kernel s z) (2*(1-2*r)*(9*z^8-3*z^2)) r := by
  have hk : HasDerivAt (fun s : ℝ => 1/8 + 2*s*(1-s)) (2*1*(1-r) + 2*r*(-1)) r :=
    (((hasDerivAt_id' r).const_mul 2).fun_mul ((hasDerivAt_id' r).const_sub 1)).const_add (1/8)
  have h : HasDerivAt (fun s : ℝ => 3*(1-(1/8 + 2*s*(1-s)))*z^2 + 9*(1/8 + 2*s*(1-s))*z^8)
      (3 * -(2*1*(1-r) + 2*r*(-1)) * z^2 + 9*(2*1*(1-r) + 2*r*(-1))*z^8) r :=
    (((hk.const_sub 1).const_mul 3).mul_const (z^2)).fun_add ((hk.const_mul 9).mul_const (z^8))
  have e : (fun s => kernel s z) =
      fun s : ℝ => 3*(1-(1/8 + 2*s*(1-s)))*z^2 + 9*(1/8 + 2*s*(1-s))*z^8 := rfl
  rw [e]
  exact h.congr_deriv (by ring)

theorem Mder_cont (hf : ContDiff ℝ ∞ F) :
    ContinuousOn (fun p : ℝ × ℝ => Mder F p.1 p.2) {p | 0 < p.1} := by
  have h1 : Continuous fun p : ℝ × ℝ => F (p.1,p.2) := hf.continuous
  have h2 : Continuous fun p : ℝ × ℝ => dr F (p.1,p.2) := (dr_smooth hf).continuous
  have h3 : Continuous fun p : ℝ × ℝ => kernel p.1 p.2 := kernel_cont
  have e1 : Continuous fun p : ℝ × ℝ =>
      2*(1-2*p.1)*(9*p.2^8-3*p.2^2) * (Real.sqrt p.1 * F (p.1,p.2)) := by fun_prop
  have e2 : ContinuousOn (fun p : ℝ × ℝ => 1/(2*Real.sqrt p.1)) {p | 0 < p.1} := by
    have e2a : Continuous fun p : ℝ × ℝ => 2*Real.sqrt p.1 := by fun_prop
    apply ContinuousOn.div continuousOn_const e2a.continuousOn
    intro p hp
    have h0 : 0 < Real.sqrt p.1 := Real.sqrt_pos.mpr hp
    exact (by positivity : (0:ℝ) < 2 * Real.sqrt p.1).ne'
  have e3 : Continuous fun p : ℝ × ℝ => Real.sqrt p.1 * dr F (p.1,p.2) := by fun_prop
  exact e1.continuousOn.add (h3.continuousOn.mul ((e2.mul h1.continuousOn).add e3.continuousOn))

theorem integrand_deriv (hf : ContDiff ℝ ∞ F) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun s => kernel s t * (Real.sqrt s * F (s,t))) (Mder F x t) x := by
  have h1 := kernel_deriv x t
  have h2 : HasDerivAt (fun s => Real.sqrt s * F (s,t))
      (1/(2*Real.sqrt x) * F (x,t) + Real.sqrt x * dr F (x,t)) x :=
    (Real.hasDerivAt_sqrt hx.ne').fun_mul (hasDerivAt_fst hf x t)
  unfold Mder
  exact h1.fun_mul h2

theorem integrand_cont (hf : ContDiff ℝ ∞ F) (x : ℝ) :
    Continuous fun z : ℝ => kernel x z * (Real.sqrt x * F (x,z)) := by
  have h1 : Continuous fun z : ℝ => F (x,z) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous fun z : ℝ => kernel x z := by
    unfold kernel
    fun_prop
  exact h2.mul (continuous_const.mul h1)

theorem Mder_slice_cont (hf : ContDiff ℝ ∞ F) {r : ℝ} (hr : 0 < r) :
    Continuous fun z : ℝ => Mder F r z := by
  have h1 : ContinuousOn ((fun p : ℝ × ℝ => Mder F p.1 p.2) ∘ fun z : ℝ => (r,z)) univ :=
    (Mder_cont hf).comp (continuous_const.prodMk continuous_id).continuousOn (fun z _ => hr)
  exact continuousOn_univ.mp h1

theorem Mfun_deriv (hf : ContDiff ℝ ∞ F) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (Mfun F) (∫ z in (0:ℝ)..1, Mder F r z) r := by
  have hs : Icc (r/2) (2*r) ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (Icc (r/2) (2*r) ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (r/2) (2*r) ×ˢ Icc (0:ℝ) 1 ⊆ {p : ℝ × ℝ | 0 < p.1} := by
    intro p hp
    have := hp.1.1
    change 0 < p.1
    linarith
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ((Mder_cont hf).mono hsub)
  have hb : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0:ℝ) 1 → ∀ x ∈ Icc (r/2) (2*r),
      ‖Mder F x t‖ ≤ C := by
    refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [uIoc_of_le (by norm_num)] at ht
    exact hC (x,t) ⟨hx,⟨ht.1.le,ht.2⟩⟩
  have hd : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.uIoc (0:ℝ) 1 → ∀ x ∈ Icc (r/2) (2*r),
      HasDerivAt (fun s => kernel s t * (Real.sqrt s * F (s,t))) (Mder F x t) x := by
    refine Filter.Eventually.of_forall fun t _ x hx => ?_
    exact integrand_deriv hf (by linarith [hx.1]) t
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0:ℝ)) (b := 1) (bound := fun _ => C)
    (F := fun x z => kernel x z * (Real.sqrt x * F (x,z))) (F' := fun x z => Mder F x z)
    (x₀ := r) hs
    (Filter.Eventually.of_forall fun x => (integrand_cont hf x).aestronglyMeasurable)
    ((integrand_cont hf r).intervalIntegrable _ _)
    (Mder_slice_cont hf hr).aestronglyMeasurable hb intervalIntegrable_const hd
  exact key.2

/-- `2r(1-r)` times the derivative of the moment is the transport term. -/
theorem transport_eq (F : ℝ × ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    2*r*(1-r) * (∫ z in (0:ℝ)..1, Mder F r z) = transport r (sliceV F r) (sliceN F r) := by
  unfold transport
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z _
  obtain ⟨s,hs,rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s^2 :=
    ⟨Real.sqrt r, Real.sqrt_pos.mpr hr, (Real.sq_sqrt hr.le).symm⟩
  delta rate
  simp only [Mder, sliceV, sliceN, Real.sqrt_sq hs.le]
  field_simp
  ring

/-- The radial weight multiplied by `2r(1-r)`. -/
def Lam (r : ℝ) : ℝ := 2*r*(1-r) * (r * weight r)

theorem Lam_cont : Continuous Lam := by
  have := weight_cont
  unfold Lam
  fun_prop

theorem weight_pos {r : ℝ} (hr : r < 1) : 0 < weight r := by
  rw [weight_eq hr]
  unfold rho
  have : 0 < 2*(1-r) := by linarith
  positivity

theorem Lam_deriv {r : ℝ} (hr : r < 1) :
    HasDerivAt Lam ((4 - r/(1-r)) * (r * weight r)) r := by
  have hq : (0:ℝ) < 2*(1-r) := by linarith
  have e : Lam =ᶠ[𝓝 r] fun s => 2*s*(1-s) * (s * rho s) := by
    filter_upwards [Iio_mem_nhds hr] with s hs
    simp only [Lam, weight_eq hs]
  have h1 : HasDerivAt (fun s : ℝ => 2*(1-s)) (2*(0-1)) r :=
    ((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id' r)).const_mul 2
  have h1i : HasDerivAt (fun s : ℝ => (2*(1-s))⁻¹) (-(2*(0-1)) / (2*(1-r))^2) r :=
    h1.fun_inv hq.ne'
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(2*(1-s))⁻¹))
      (Real.exp (-(2*(1-r))⁻¹) * -(-(2*(0-1)) / (2*(1-r))^2)) r := h1i.neg.exp
  have h3 : HasDerivAt (fun s : ℝ => (2*(1-s))^3) (3*(2*(1-r))^2*(2*(0-1))) r := by
    have := h1.fun_pow 3
    norm_num at this ⊢
    exact this
  have h4 : HasDerivAt rho
      ((Real.exp (-(2*(1-r))⁻¹) * -(-(2*(0-1)) / (2*(1-r))^2) * (2*(1-r))^3 -
        Real.exp (-(2*(1-r))⁻¹) * (3*(2*(1-r))^2*(2*(0-1)))) / ((2*(1-r))^3)^2) r :=
    h2.fun_div h3 (by positivity)
  have h5 : HasDerivAt (fun s : ℝ => 2*s*(1-s)) (2*1*(1-r) + 2*r*(-1)) r :=
    ((hasDerivAt_id' r).const_mul 2).fun_mul ((hasDerivAt_id' r).const_sub 1)
  have h6 : HasDerivAt (fun s : ℝ => 2*s*(1-s) * (s * rho s))
      ((2*1*(1-r) + 2*r*(-1)) * (r * rho r) + 2*r*(1-r) * (1 * rho r + r *
        ((Real.exp (-(2*(1-r))⁻¹) * -(-(2*(0-1)) / (2*(1-r))^2) * (2*(1-r))^3 -
        Real.exp (-(2*(1-r))⁻¹) * (3*(2*(1-r))^2*(2*(0-1)))) / ((2*(1-r))^3)^2))) r :=
    h5.fun_mul ((hasDerivAt_id' r).fun_mul h4)
  refine (h6.congr_of_eventuallyEq e).congr_deriv ?_
  rw [weight_eq hr]
  unfold rho
  have hr1 : (1:ℝ) - r ≠ 0 := by linarith
  generalize Real.exp (-(2*(1-r))⁻¹) = E
  field_simp
  ring

end Submission.Lib.CliffordSlicePositive
