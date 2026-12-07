import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ConformalIntegrals

/-!
# Continuity and time differentiation on compact parameter domains

These set-integral statements apply to the closed disk and the boundary
parameter interval without replacing their measures by subtype measures.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

theorem hasDerivAt_setIntegral_of_compact_cylinder
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {a b t : ℝ} (ht : t ∈ Ioo a b)
    {F D : ℝ → X → ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc a b ×ˢ K))
    (hD : ContinuousOn (fun p : ℝ × X => D p.1 p.2) (Icc a b ×ˢ K))
    (hderiv : ∀ s ∈ Ioo a b, ∀ x ∈ K, HasDerivAt (fun r => F r x) (D s x) s) :
    HasDerivAt (fun s => ∫ x in K, F s x ∂μ) (∫ x in K, D t x ∂μ) t := by
  have hFc (s : ℝ) (hs : s ∈ Icc a b) : ContinuousOn (F s) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hs, hx⟩)
  have hDc (s : ℝ) (hs : s ∈ Icc a b) : ContinuousOn (D s) K :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hs, hx⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hD
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (μ.restrict K) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ((hFc s ⟨hs.1.le, hs.2.le⟩).integrableOn_compact (μ := μ) hK).aestronglyMeasurable
  have hFint := (hFc t ⟨ht.1.le, ht.2.le⟩).integrableOn_compact (μ := μ) hK
  have hDmeas := ((hDc t ⟨ht.1.le, ht.2.le⟩).integrableOn_compact (μ := μ) hK).aestronglyMeasurable
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds ht.1 ht.2)
    hmeas hFint hDmeas (bound := fun _ => C) ?_ (integrable_const C) ?_).2
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    intro s hs
    exact hC (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact fun s hs => hderiv s hs x hx

theorem hasDerivAt_conformal_setIntegral
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {a b t c : ℝ} (ht : t ∈ Ioo a b)
    {u v : ℝ → X → ℝ} {ρ : X → ℝ}
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc a b ×ˢ K))
    (hv : ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Icc a b ×ˢ K))
    (hρ : ContinuousOn ρ K)
    (hderiv : ∀ s ∈ Ioo a b, ∀ x ∈ K, HasDerivAt (fun r => u r x) (v s x) s) :
    HasDerivAt (fun s => ∫ x in K, Real.exp (c * u s x) * ρ x ∂μ)
      (∫ x in K, c * v t x * Real.exp (c * u t x) * ρ x ∂μ) t := by
  have hexp : ContinuousOn (fun p : ℝ × X => Real.exp (c * u p.1 p.2))
      (Icc a b ×ˢ K) := Real.continuous_exp.comp_continuousOn (hu.const_mul c)
  have hrho : ContinuousOn (fun p : ℝ × X => ρ p.2) (Icc a b ×ˢ K) :=
    hρ.comp continuous_snd.continuousOn (fun p hp => hp.2)
  apply hasDerivAt_setIntegral_of_compact_cylinder μ hK ht (hexp.mul hrho)
    (((hv.const_mul c).mul hexp).mul hrho)
  intro s hs x hx
  convert (((hderiv s hs x hx).const_mul c).exp).mul_const (ρ x) using 1
  ring

theorem continuousOn_setIntegral_of_compact_cylinder
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → X → ℝ}
    (hF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (S ×ˢ K)) :
    ContinuousOn (fun s => ∫ x in K, F s x ∂μ) S := by
  have hFc (s : ℝ) (hs : s ∈ S) : ContinuousOn (F s) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hs, hx⟩)
  obtain ⟨C, hC⟩ := (hS.prod hK).exists_bound_of_continuousOn hF
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro s hs
    exact ((hFc s hs).integrableOn_compact (μ := μ) hK).aestronglyMeasurable
  · intro s hs
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC (s, x) ⟨hs, hx⟩
  · exact integrable_const C
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, hx⟩)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
