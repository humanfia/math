import Mathlib

/-!
# Time variation of conformal area and length integrals

On a compact parameter domain the pointwise conformal evolution can be
integrated. The area integrand uses exponent `c = 2`; the length integrand uses
`c = 1`. This is the fixed-domain analytic part of the contact variation data.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X]

/-- Differentiate an integral on a compact parameter space using continuity on
one compact time cylinder. The derivative need only exist at interior times. -/
theorem hasDerivAt_integral_of_compact_cylinder (μ : Measure X) [IsFiniteMeasure μ]
    {a b t : ℝ} (ht : t ∈ Ioo a b) {F D : ℝ → X → ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc a b ×ˢ univ))
    (hD : ContinuousOn (fun p : ℝ × X => D p.1 p.2) (Icc a b ×ˢ univ))
    (hderiv : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r => F r x) (D s x) s) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, D t x ∂μ) t := by
  have hFc (s : ℝ) (hs : s ∈ Icc a b) : Continuous (F s) :=
    hF.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hs, mem_univ x⟩)
  have hDc (s : ℝ) (hs : s ∈ Icc a b) : Continuous (D s) :=
    hD.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hs, mem_univ x⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hD
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hFc s ⟨hs.1.le, hs.2.le⟩).aestronglyMeasurable
  have hFint := (hFc t ⟨ht.1.le, ht.2.le⟩).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hDmeas := (hDc t ⟨ht.1.le, ht.2.le⟩).aestronglyMeasurable (μ := μ)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds ht.1 ht.2)
    hmeas hFint hDmeas (bound := fun _ => C) ?_ (integrable_const C) ?_).2
  · exact Eventually.of_forall fun x s hs => hC (s, x) ⟨⟨hs.1.le, hs.2.le⟩, mem_univ x⟩
  · exact Eventually.of_forall fun x s hs => hderiv s hs x

/-- Derivative of a conformally weighted integral over a fixed compact domain. -/
theorem hasDerivAt_conformal_integral (μ : Measure X) [IsFiniteMeasure μ]
    {a b t c : ℝ} (ht : t ∈ Ioo a b) {u v : ℝ → X → ℝ} {ρ : X → ℝ}
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Icc a b ×ˢ univ))
    (hρ : Continuous ρ)
    (hderiv : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (v s x) s) :
    HasDerivAt (fun s => ∫ x, Real.exp (c * u s x) * ρ x ∂μ)
      (∫ x, c * v t x * Real.exp (c * u t x) * ρ x ∂μ) t := by
  have hexp : ContinuousOn (fun p : ℝ × X => Real.exp (c * u p.1 p.2))
      (Icc a b ×ˢ univ) := Real.continuous_exp.comp_continuousOn (hu.const_mul c)
  have hrho : ContinuousOn (fun p : ℝ × X => ρ p.2) (Icc a b ×ˢ univ) :=
    (hρ.comp continuous_snd).continuousOn
  apply hasDerivAt_integral_of_compact_cylinder μ ht (hexp.mul hrho)
    (((hv.const_mul c).mul hexp).mul hrho)
  intro s hs x
  convert (((hderiv s hs x).const_mul c).exp).mul_const (ρ x) using 1
  ring

omit [TopologicalSpace X] [BorelSpace X] [CompactSpace X] in
/-- A pointwise upper bound on a conformal factor controls a weighted integral.
This gives the usual factors `exp (2 ε)` for area and `exp ε` for length. -/
theorem conformal_integral_le_of_le_add (μ : Measure X)
    {u v ρ : X → ℝ} {c ε : ℝ} (hc : 0 ≤ c)
    (hρ : ∀ x, 0 ≤ ρ x) (huv : ∀ x, u x ≤ v x + ε)
    (hu : Integrable (fun x => Real.exp (c * u x) * ρ x) μ)
    (hv : Integrable (fun x => Real.exp (c * v x) * ρ x) μ) :
    (∫ x, Real.exp (c * u x) * ρ x ∂μ) ≤
      Real.exp (c * ε) * ∫ x, Real.exp (c * v x) * ρ x ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono hu (hv.const_mul _)
  intro x
  have hexp : Real.exp (c * u x) ≤ Real.exp (c * ε) * Real.exp (c * v x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left (huv x) hc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hexp (hρ x)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
