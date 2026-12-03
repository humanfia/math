import Mathlib

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Positive finite increment bounds pass to any existing directional derivative. -/
theorem hasFDerivAt_bounds_of_increments {f : X → ℝ} {x v : X}
    {L : X →L[ℝ] ℝ} {M : ℝ} (hf : HasFDerivAt f L x)
    (hinc : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ f (x + t • v) - f x ∧ f (x + t • v) - f x ≤ M * t) :
    0 ≤ L v ∧ L v ≤ M := by
  have hlim := (hf.hasLineDerivAt v).tendsto_slope_zero_right
  constructor
  · apply ge_of_tendsto hlim
    filter_upwards [hinc, self_mem_nhdsWithin] with t ht htpos
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt htpos)) ht.1
  · apply le_of_tendsto hlim
    filter_upwards [hinc, self_mem_nhdsWithin] with t ht htpos
    change t⁻¹ * (f (x + t • v) - f x) ≤ M
    calc
      _ ≤ t⁻¹ * (M * t) :=
        mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr (le_of_lt htpos))
      _ = M := by field_simp [ne_of_gt (show 0 < t from htpos)]

/-- Interior coordinate increment bounds control `fderiv`, including its default value. -/
theorem fderiv_bounds_of_increments {f : X → ℝ} {D : Set X} {x v : X} {M : ℝ}
    (hx : x ∈ interior D) (hM : 0 ≤ M)
    (hinc : ∀ y : X, ∀ t : ℝ, y ∈ D → 0 ≤ t → y + t • v ∈ D →
      0 ≤ f (y + t • v) - f y ∧ f (y + t • v) - f y ≤ M * t) :
    0 ≤ fderiv ℝ f x v ∧ fderiv ℝ f x v ≤ M := by
  by_cases hf : DifferentiableAt ℝ f x
  · apply hasFDerivAt_bounds_of_increments hf.hasFDerivAt
    have htend : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      simpa only [zero_smul, add_zero] using hc.tendsto 0
    have hmem := htend.eventually (mem_interior_iff_mem_nhds.mp hx)
    filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t ht htpos
    exact hinc x t (interior_subset hx) (le_of_lt htpos) ht
  · simp [fderiv_zero_of_not_differentiableAt hf, hM]

/-- Rectangle submodularity makes existing first derivatives decrease in the other direction. -/
theorem first_derivative_antitone_step {f : X → ℝ} {D : Set X} {x v w : X} {s : ℝ}
    (hx : x ∈ interior D) (hxs : x + s • w ∈ interior D) (hs : 0 ≤ s)
    (hf : DifferentiableAt ℝ f x) (hfs : DifferentiableAt ℝ f (x + s • w))
    (hrect : ∀ y : X, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → y ∈ D →
      y + t • v ∈ D → y + s • w ∈ D → y + t • v + s • w ∈ D →
      f (y + t • v + s • w) - f (y + t • v) - f (y + s • w) + f y ≤ 0) :
    fderiv ℝ f (x + s • w) v ≤ fderiv ℝ f x v := by
  have hlim := (hfs.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.sub
    (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  apply sub_nonpos.mp
  apply le_of_tendsto hlim
  have htx : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  have htxs : Tendsto (fun t : ℝ => (x + s • w) + t • v)
      (𝓝 0) (𝓝 (x + s • w)) := by
    have hc : Continuous (fun t : ℝ => (x + s • w) + t • v) := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  have hmem := htx.eventually (mem_interior_iff_mem_nhds.mp hx)
  have hmems := htxs.eventually (mem_interior_iff_mem_nhds.mp hxs)
  filter_upwards [hmem.filter_mono nhdsWithin_le_nhds,
    hmems.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hts htpos
  have h := hrect x t s (le_of_lt htpos) hs (interior_subset hx) ht
    (interior_subset hxs) (by rw [add_right_comm x]; exact hts)
  have hm := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt htpos)) h
  change t⁻¹ * (f ((x + s • w) + t • v) - f (x + s • w)) -
    t⁻¹ * (f (x + t • v) - f x) ≤ 0
  convert hm using 1 <;> simp only [add_right_comm x] <;> ring

/-- The mixed derivative sign follows by taking the two positive increments successively. -/
theorem mixed_fderiv_nonpos_of_rectangles {f : X → ℝ} {D : Set X} {x v w : X}
    (hx : x ∈ interior D) (hf : DifferentiableOn ℝ f (interior D))
    (hfirst : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) x)
    (hrect : ∀ y : X, ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → y ∈ D →
      y + t • v ∈ D → y + s • w ∈ D → y + t • v + s • w ∈ D →
      f (y + t • v + s • w) - f (y + t • v) - f (y + s • w) + f y ≤ 0) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w ≤ 0 := by
  have hlim := (hfirst.hasFDerivAt.hasLineDerivAt w).tendsto_slope_zero_right
  apply le_of_tendsto hlim
  have htend : Tendsto (fun s : ℝ => x + s • w) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ => x + s • w) := by fun_prop
    simpa only [zero_smul, add_zero] using hc.tendsto 0
  have hmem := htend.eventually (isOpen_interior.mem_nhds hx)
  filter_upwards [hmem.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with s hs hspos
  have h := first_derivative_antitone_step hx hs (le_of_lt hspos)
    ((hf x hx).differentiableAt (isOpen_interior.mem_nhds hx))
    ((hf (x + s • w) hs).differentiableAt (isOpen_interior.mem_nhds hs)) hrect
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hspos))
    (sub_nonpos.mpr h)

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
