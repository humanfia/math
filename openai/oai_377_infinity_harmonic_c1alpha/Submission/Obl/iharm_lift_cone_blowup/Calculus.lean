import Mathlib

/-! Adapted from this LOT tree, obligation o004, session x0012,
branch x0012, commit b4ab018, Submission/Obl/iharm_c1alpha_of_liouville/Calculus.lean. -/

/-!
# Second derivatives along lines

Tools for the viscosity arguments of o004 (paper §2): the second-order condition at a local
minimum of a one-variable function, the first and second derivatives of a `C²` function along a
line, and the fact that the Hessian along a line is determined by the restriction to that line.
-/

namespace Submission.Obl.iharm_lift_cone_blowup

open Filter Topology Set Metric

/-- One-dimensional second-order condition at a local minimum. -/
theorem second_order_min_1d {f g : ℝ → ℝ} {a : ℝ}
    (hf : ∀ᶠ τ in 𝓝 (0:ℝ), HasDerivAt f (g τ) τ) (hg : HasDerivAt g a 0)
    (hmin : ∀ᶠ τ in 𝓝 (0:ℝ), f 0 ≤ f τ) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  have hg0 : g 0 = 0 := IsLocalMin.hasDerivAt_eq_zero hmin hf.self_of_nhds
  have h1 : ∀ᶠ τ in 𝓝[>] (0:ℝ), g τ < 0 := by
    have ht := hg.tendsto_slope_zero_right
    have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 := ht.eventually (gt_mem_nhds ha)
    filter_upwards [h2, self_mem_nhdsWithin] with t ht2 ht3
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht2
    have ht3' : (0:ℝ) < t := ht3
    by_contra hc
    push Not at hc
    have : 0 ≤ t⁻¹ * g t := mul_nonneg (inv_nonneg.mpr ht3'.le) hc
    linarith
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.mp (hf.and hmin)
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h1)
  set b := min ε δ / 2 with hb
  have hb0 : 0 < b := by positivity
  have hbε : b < ε := by
    have := min_le_left ε δ; linarith
  have hbδ : b < δ := by
    have := min_le_right ε δ; linarith
  have hderiv : ∀ x ∈ Icc (0:ℝ) b, HasDerivAt f (g x) x := by
    intro x hx
    refine (hεP ?_).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact lt_of_le_of_lt hx.2 hbε
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f g hb0
    (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (Ioo_subset_Icc_self hx))
  have hgc : g c < 0 := by
    refine hδP ?_ hc.1
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact lt_trans hc.2 hbδ
  have hfb : f 0 ≤ f b := by
    refine (hεP ?_).2
    rw [Real.dist_eq, sub_zero, abs_of_pos hb0]
    exact hbε
  rw [hcd, sub_zero] at hgc
  have : (f b - f 0) / b ≥ 0 := div_nonneg (by linarith) hb0.le
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first and second derivatives of `φ` along the line `τ ↦ z + τ • v`. -/
theorem line_derivs {φ : E → ℝ} {z : E} (hφ : ContDiffAt ℝ 2 φ z) (v : E) :
    (∀ᶠ τ in 𝓝 (0:ℝ), HasDerivAt (fun s : ℝ => φ (z + s • v)) (fderiv ℝ φ (z + τ • v) v) τ) ∧
    HasDerivAt (fun τ : ℝ => fderiv ℝ φ (z + τ • v) v) (fderiv ℝ (fderiv ℝ φ) z v v) 0 := by
  have hc : Continuous fun τ : ℝ => z + τ • v := by fun_prop
  have hline : ∀ τ : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v τ := by
    intro τ
    simpa using ((hasDerivAt_id τ).smul_const v).const_add z
  constructor
  · have hev : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 φ y := hφ.eventually (by simp)
    have hev' : ∀ᶠ τ in 𝓝 (0:ℝ), ContDiffAt ℝ 2 φ (z + τ • v) := by
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.eventually hev
    filter_upwards [hev'] with τ hτ
    have hd : DifferentiableAt ℝ φ (z + τ • v) := hτ.differentiableAt (by simp)
    exact hd.hasFDerivAt.comp_hasDerivAt τ (hline τ)
  · have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) z := hφ.fderiv_right (m := 1) (by norm_num)
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) z := h1.differentiableAt (by simp)
    have hd' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) (z + (0:ℝ) • v) := by
      simpa using hd.hasFDerivAt
    have h2 := hd'.comp_hasDerivAt (0:ℝ) (hline 0)
    have h3 := h2.clm_apply (hasDerivAt_const (0:ℝ) v)
    simpa using h3

/-- Second-order condition at a local minimum. -/
theorem hessian_nonneg_of_localMin {φ : E → ℝ} {z : E} (hφ : ContDiffAt ℝ 2 φ z)
    (hmin : ∀ᶠ y in 𝓝 z, φ z ≤ φ y) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ φ) z v v := by
  obtain ⟨h1, h2⟩ := line_derivs hφ v
  refine second_order_min_1d h1 h2 ?_
  have hc : Continuous fun τ : ℝ => z + τ • v := by fun_prop
  have := hc.tendsto 0
  simp only [zero_smul, add_zero] at this
  filter_upwards [this.eventually hmin] with τ hτ
  simpa using hτ

/-- The Hessian along a line is determined by any second derivative of the restriction. -/
theorem hessian_eq_of_line {φ : E → ℝ} {z v : E} (hφ : ContDiffAt ℝ 2 φ z) {f g : ℝ → ℝ} {a : ℝ}
    (hfe : ∀ᶠ τ in 𝓝 (0:ℝ), f τ = φ (z + τ • v))
    (hf : ∀ᶠ τ in 𝓝 (0:ℝ), HasDerivAt f (g τ) τ) (hg : HasDerivAt g a 0) :
    fderiv ℝ (fderiv ℝ φ) z v v = a := by
  obtain ⟨h1, h2⟩ := line_derivs hφ v
  have hfe' : ∀ᶠ τ in 𝓝 (0:ℝ), f =ᶠ[𝓝 τ] fun s => φ (z + s • v) :=
    (show f =ᶠ[𝓝 (0:ℝ)] fun s => φ (z + s • v) from hfe).eventuallyEq_nhds
  have hgg : g =ᶠ[𝓝 (0:ℝ)] fun τ => fderiv ℝ φ (z + τ • v) v := by
    filter_upwards [hfe', hf, h1] with τ hτ hτf hτ1
    exact (hτf.congr_of_eventuallyEq hτ.symm).unique hτ1
  exact (h2.congr_of_eventuallyEq hgg).unique hg

end Submission.Obl.iharm_lift_cone_blowup
