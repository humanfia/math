-- Adapted from this LOT tree, x0462, commit 0b9c6d4, Submission/Obl/hs304_gleason_gauge/TrialDensity.lean.
import Mathlib

/-!
# A positive trial probability density

For the variational convolution-kernel construction proposed by x0228
(o068, 2026-10-26 05:08 UTC), a normalized indicator of a small set supplies
an admissible trial whose penalized energy is greater than one half.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

noncomputable def trialDensity (O : Set X) : X → ℝ :=
  O.indicator (fun _ => (μ.real O)⁻¹)

lemma trialDensity_nonneg (O : Set X) (x : X) : 0 ≤ trialDensity μ O x := by
  exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) x

lemma trialDensity_memLp (O : Set X) (hO : MeasurableSet O) (hfin : μ O < ∞) :
    MemLp (trialDensity μ O) 2 μ :=
  memLp_indicator_const 2 hO _ (Or.inr hfin.ne)

lemma trialDensity_integral (O : Set X) (hO : MeasurableSet O) (hpos : 0 < μ.real O) :
    (∫ x, trialDensity μ O x ∂μ) = 1 := by
  rw [trialDensity, integral_indicator_const _ hO, smul_eq_mul, mul_inv_cancel₀ hpos.ne']

noncomputable def trialDensityLp (O : Set X) (hO : MeasurableSet O) (hfin : μ O < ∞) :
    Lp ℝ 2 μ :=
  indicatorConstLp 2 hO hfin.ne (μ.real O)⁻¹

lemma trialDensityLp_coeFn (O : Set X) (hO : MeasurableSet O) (hfin : μ O < ∞) :
    ⇑(trialDensityLp μ O hO hfin) =ᵐ[μ] trialDensity μ O :=
  indicatorConstLp_coeFn

lemma trialDensityLp_nonneg (O : Set X) (hO : MeasurableSet O) (hfin : μ O < ∞) :
    ∀ᵐ x ∂μ, 0 ≤ trialDensityLp μ O hO hfin x := by
  filter_upwards [trialDensityLp_coeFn μ O hO hfin] with x hx
  rw [hx]
  exact trialDensity_nonneg μ O x

lemma trialDensityLp_integral (O : Set X) (hO : MeasurableSet O) (hfin : μ O < ∞)
    (hpos : 0 < μ.real O) : (∫ x, trialDensityLp μ O hO hfin x ∂μ) = 1 :=
  (integral_congr_ae (trialDensityLp_coeFn μ O hO hfin)).trans
    (trialDensity_integral μ O hO hpos)

/-- The exact `L²` cost of the trial is the reciprocal measure of its set. -/
lemma trialDensityLp_norm_sq (O : Set X) (hO : MeasurableSet O) (hfin : μ O < ∞)
    (hpos : 0 < μ.real O) : ‖trialDensityLp μ O hO hfin‖ ^ 2 = (μ.real O)⁻¹ := by
  let w := trialDensityLp μ O hO hfin
  calc
    ‖w‖ ^ 2 = inner ℝ w w := by rw [real_inner_self_eq_norm_mul_norm, pow_two]
    _ = ∫ x, O.indicator (fun _ => (μ.real O)⁻¹ * (μ.real O)⁻¹) x ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [trialDensityLp_coeFn μ O hO hfin] with x hx
      change inner ℝ (w x) (w x) = _
      change w x = O.indicator (fun _ => (μ.real O)⁻¹) x at hx
      rw [hx]
      by_cases hxO : x ∈ O <;> simp [hxO, pow_two, abs_of_pos hpos]
    _ = (μ.real O)⁻¹ := by
      rw [integral_indicator_const _ hO, smul_eq_mul]
      field_simp

variable [IsFiniteMeasure μ]

/-- A lower bound on the kernel over `O × O` is inherited by its average
against the normalized indicator of `O`. -/
lemma trialDensity_kernel_lower (O : Set X) (hO : MeasurableSet O) (hfin : μ O < ∞)
    (hpos : 0 < μ.real O) (k : X → X → ℝ) (c : ℝ)
    (hk : ∀ x ∈ O, MemLp (k x) 2 μ)
    (hlower : ∀ x ∈ O, ∀ t ∈ O, c ≤ k x t) :
    ∀ x ∈ O, c ≤ ∫ t, trialDensity μ O t * k x t ∂μ := by
  intro x hx
  have hi := (trialDensity_memLp μ O hO hfin).integrable (by norm_num)
  have hprod := (trialDensity_memLp μ O hO hfin).integrable_mul (hk x hx)
  calc
    c = ∫ t, c * trialDensity μ O t ∂μ := by
      rw [integral_const_mul, trialDensity_integral μ O hO hpos, mul_one]
    _ ≤ ∫ t, trialDensity μ O t * k x t ∂μ := by
      apply integral_mono (hi.const_mul c) hprod
      intro t
      by_cases ht : t ∈ O
      · exact (mul_le_mul_of_nonneg_right (hlower x hx t ht)
          (trialDensity_nonneg μ O t)).trans_eq (mul_comm _ _)
      · simp [trialDensity, ht]

/-- The continuous-kernel realization only needs to provide its evaluation
formula for this one trial. -/
lemma trialDensityLp_energy_lower
    (O : Set X) (hO : MeasurableSet O) (hfin : μ O < ∞) (hpos : 0 < μ.real O)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (k : X → X → ℝ) (c : ℝ)
    (hk : ∀ x ∈ O, MemLp (k x) 2 μ)
    (hlower : ∀ x ∈ O, ∀ t ∈ O, c ≤ k x t)
    (hTeval : ∀ᵐ x ∂μ, (T (trialDensityLp μ O hO hfin)) x =
      ∫ t, trialDensity μ O t * k x t ∂μ) :
    c ≤ inner ℝ (trialDensityLp μ O hO hfin) (T (trialDensityLp μ O hO hfin)) := by
  let w := trialDensityLp μ O hO hfin
  have hi := (trialDensity_memLp μ O hO hfin).integrable (by norm_num)
  have hprod := (trialDensity_memLp μ O hO hfin).integrable_mul (Lp.memLp (T w))
  have hl := trialDensity_kernel_lower μ O hO hfin hpos k c hk hlower
  calc
    c = ∫ x, c * trialDensity μ O x ∂μ := by
      rw [integral_const_mul, trialDensity_integral μ O hO hpos, mul_one]
    _ ≤ ∫ x, trialDensity μ O x * (T w) x ∂μ := by
      apply integral_mono_ae (hi.const_mul c) hprod
      filter_upwards [hTeval] with x hx
      by_cases hxO : x ∈ O
      · exact (mul_le_mul_of_nonneg_right ((hl x hxO).trans_eq hx.symm)
          (trialDensity_nonneg μ O x)).trans_eq (mul_comm _ _)
      · simp [trialDensity, hxO]
    _ = inner ℝ w (T w) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [trialDensityLp_coeFn μ O hO hfin] with x hx
      change trialDensity μ O x * (T w) x = inner ℝ (w x) ((T w) x)
      rw [show w x = trialDensity μ O x from hx]
      simp only [Real.inner_apply]

/-- For a kernel at least `3/4` on the trial set, taking the penalty parameter
to be `μ(O)/8` makes the trial energy at least `5/8`, hence greater than `1/2`. -/
theorem trialDensityLp_positive_energy
    (O : Set X) (hO : MeasurableSet O) (hfin : μ O < ∞) (hpos : 0 < μ.real O)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (k : X → X → ℝ)
    (hk : ∀ x ∈ O, MemLp (k x) 2 μ)
    (hlower : ∀ x ∈ O, ∀ t ∈ O, (3 / 4 : ℝ) ≤ k x t)
    (hTeval : ∀ᵐ x ∂μ, (T (trialDensityLp μ O hO hfin)) x =
      ∫ t, trialDensity μ O t * k x t ∂μ) :
    0 < μ.real O / 8 ∧
      (1 / 2 : ℝ) < inner ℝ (trialDensityLp μ O hO hfin) (T (trialDensityLp μ O hO hfin)) -
        (μ.real O / 8) * ‖trialDensityLp μ O hO hfin‖ ^ 2 := by
  have he := trialDensityLp_energy_lower μ O hO hfin hpos T k (3 / 4) hk hlower hTeval
  rw [trialDensityLp_norm_sq μ O hO hfin hpos]
  have hcost : (μ.real O / 8) * (μ.real O)⁻¹ = (1 / 8 : ℝ) := by
    field_simp
  rw [hcost]
  constructor
  · positivity
  · linarith

end Submission.Obl.hs304_escape_cutoff_decay
