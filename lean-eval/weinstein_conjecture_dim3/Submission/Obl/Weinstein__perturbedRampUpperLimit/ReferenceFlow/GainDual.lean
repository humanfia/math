-- Adapted from this LOT tree, o058/x0146 at fb4a70a, GainDual.lean.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Weak upper semicontinuity of the kinetic ramp gain -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GainDual

open MeasureTheory Filter Set Topology
open scoped Interval RealInnerProductSpace

variable {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The connection part of the gain in physical Hilbert coordinates. -/
def gain (a x k : ℝ → Y) : ℝ :=
  ∫ t in (0:ℝ)..1, -‖k t‖^2+inner ℝ (a t) (x t)

/-- Testing the squared velocity against a prescribed smooth field transfers
all derivatives from the varying connections to that field. -/
def dual (a w dw : ℝ → Y) (adj : ℝ → Z) (x : ℝ → Y) (z : ℝ → Z) : ℝ :=
  (∫ t in (0:ℝ)..1, ‖w t‖^2) + (∫ t in (0:ℝ)..1, inner ℝ ((2:ℝ) • dw t+a t) (x t)) +
    (∫ t in (0:ℝ)..1, inner ℝ ((2:ℝ) • adj t) (z t)) -
    2*(inner ℝ (w 1) (x 1)-inner ℝ (w 0) (x 0))

/-- The error in the dual upper bound is exactly a nonnegative square. The
adjoint pairing accommodates a scalar gauge field in the kinetic velocity. -/
theorem dual_identity (a w dw : ℝ → Y) (adj : ℝ → Z) (x dx k : ℝ → Y) (z : ℝ → Z)
    (ha : Continuous a) (hw : ∀ t, HasDerivAt w (dw t) t) (hdw : Continuous dw) (hadj : Continuous adj)
    (hx : ∀ t, HasDerivAt x (dx t) t) (hdx : Continuous dx) (hk : Continuous k) (hz : Continuous z)
    (pair : ∀ t, inner ℝ (w t) (dx t-k t) = inner ℝ (adj t) (z t)) :
    gain a x k + (∫ t in (0:ℝ)..1, ‖k t-w t‖^2) = dual a w dw adj x z := by
  have cw := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have cx := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have deriv := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => (hw t).inner ℝ (hx t)) (((cw.inner hdx).add (hdw.inner cx)).intervalIntegrable ..)
  have point (t : ℝ) : (-‖k t‖^2+inner ℝ (a t) (x t)) + ‖k t-w t‖^2 =
      ‖w t‖^2+inner ℝ ((2:ℝ) • dw t+a t) (x t)+inner ℝ ((2:ℝ) • adj t) (z t) -
      2*(inner ℝ (w t) (dx t)+inner ℝ (dw t) (x t)) := by
    have h := pair t
    rw [inner_sub_right] at h
    rw [norm_sub_sq_real,real_inner_comm (w t) (k t),inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith only [h]
  unfold gain dual
  rw [← deriv]
  have h := congrArg (fun F : ℝ → ℝ => ∫ t in (0:ℝ)..1, F t) (funext point)
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul] at h ⊢
  exact h

/-- Pointwise weak convergence and a uniform norm bound on the unit interval
suffice for convergence of integrals against a fixed continuous time test. -/
theorem integral_test (w : ℝ → Y) (hw : Continuous w) (x : ℕ → ℝ → Y) (z : ℝ → Y)
    (cx : ∀ n, Continuous (x n)) {M : ℝ} (bound : ∀ n t, t ∈ Icc 0 1 → ‖x n t‖ ≤ M)
    (weak : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Y, Tendsto (fun n => inner ℝ y (x n t)) atTop (𝓝 (inner ℝ y (z t)))) :
    Tendsto (fun n => ∫ t in (0:ℝ)..1, inner ℝ (w t) (x n t)) atTop (𝓝 (∫ t in (0:ℝ)..1, inner ℝ (w t) (z t))) := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hw.continuousOn
  apply tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc (0:ℝ) 1))
    (F := fun n t => inner ℝ (w t) (x n t)) (f := fun t => inner ℝ (w t) (z t)) (fun _ => C*M) (fun n => (hw.inner (cx n)).aestronglyMeasurable)
    (integrable_const _)
  · intro n
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
    have hi := Ioc_subset_Icc_self ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hC t hi) (bound n t hi) (norm_nonneg _) ((norm_nonneg _).trans (hC t hi)))
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
    exact weak t (Ioc_subset_Icc_self ht) (w t)

/-- Upper semicontinuity requires weak convergence of the fields at each
time. No convergence assumption is needed on the velocities of the sequence. -/
theorem upper (a w dw : ℝ → Y) (adj : ℝ → Z) (ha : Continuous a)
    (hw : ∀ t, HasDerivAt w (dw t) t) (hdw : Continuous dw) (hadj : Continuous adj)
    (x : ℕ → ℝ → Y) (z : ℕ → ℝ → Z) (dx k : ℕ → ℝ → Y)
    (hx : ∀ n t, HasDerivAt (x n) (dx n t) t) (hdx : ∀ n, Continuous (dx n)) (hk : ∀ n, Continuous (k n))
    (hz : ∀ n, Continuous (z n)) (pair : ∀ n t, inner ℝ (w t) (dx n t-k n t) = inner ℝ (adj t) (z n t))
    (X dX : ℝ → Y) (Z₀ : ℝ → Z) (hX : ∀ t, HasDerivAt X (dX t) t) (hdX : Continuous dX) (hZ : Continuous Z₀)
    (pair₀ : ∀ t, inner ℝ (w t) (dX t-w t) = inner ℝ (adj t) (Z₀ t))
    {M : ℝ} (bound : ∀ n t, t ∈ Icc (0:ℝ) 1 → ‖x n t‖ ≤ M ∧ ‖z n t‖ ≤ M)
    (wx : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Y, Tendsto (fun n => inner ℝ y (x n t)) atTop (𝓝 (inner ℝ y (X t))))
    (wz : ∀ t ∈ Icc (0:ℝ) 1, ∀ y : Z, Tendsto (fun n => inner ℝ y (z n t)) atTop (𝓝 (inner ℝ y (Z₀ t))))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, gain a (x n) (k n) < gain a X w + ε := by
  have cw := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have cx (n : ℕ) := continuous_iff_continuousAt.mpr fun t => (hx n t).continuousAt
  have du := dual_identity a w dw adj X dX w Z₀ ha hw hdw hadj hX hdX cw hZ pair₀
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    intervalIntegral.integral_zero,add_zero] at du
  have hxlim := integral_test (fun t => (2:ℝ) • dw t+a t) ((continuous_const.smul hdw).add ha)
    x X cx (fun n t ht => (bound n t ht).1) wx
  have hzlim := integral_test (fun t => (2:ℝ) • adj t) (continuous_const.smul hadj)
    z Z₀ hz (fun n t ht => (bound n t ht).2) wz
  have hlim : Tendsto (fun n => dual a w dw adj (x n) (z n)) atTop (𝓝 (dual a w dw adj X Z₀)) := by
    exact ((tendsto_const_nhds.add hxlim).add hzlim).sub (((wx 1 (right_mem_Icc.mpr zero_le_one) (w 1)).sub
      (wx 0 (left_mem_Icc.mpr zero_le_one) (w 0))).const_mul 2)
  have hcut : dual a w dw adj X Z₀ < gain a X w+ε := by rw [← du]; linarith
  filter_upwards [hlim.eventually_lt_const hcut] with n hn
  have h := dual_identity a w dw adj (x n) (dx n) (k n) (z n) ha hw hdw hadj (hx n) (hdx n) (hk n) (hz n) (pair n)
  have pos : 0 ≤ ∫ t in (0:ℝ)..1, ‖k n t-w t‖^2 := intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)
  linarith only [hn,h,pos]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.GainDual
