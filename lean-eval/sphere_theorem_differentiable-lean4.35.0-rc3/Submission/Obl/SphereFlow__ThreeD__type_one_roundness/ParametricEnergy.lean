import Mathlib

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set MeasureTheory Filter
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate an interval integral when the integrand and its parameter
derivative are continuous on a compact rectangle. -/
theorem hasDerivAt_intervalIntegral_on_rectangle
    {f f' : ℝ → ℝ → F} {a b c d u : ℝ} (hab : a ≤ b) (hu : u ∈ Ioo c d)
    (hf : ContinuousOn (Function.uncurry f) (Icc c d ×ˢ Icc a b))
    (hf' : ContinuousOn (Function.uncurry f') (Icc c d ×ˢ Icc a b))
    (hd : ∀ r ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun v => f v t) (f' r t) r) :
    HasDerivAt (fun r => ∫ t in a..b, f r t) (∫ t in a..b, f' u t) u := by
  have hfc : ∀ r ∈ Icc c d, ContinuousOn (f r) (Icc a b) := by
    intro r hr
    exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hr, ht⟩)
  have hf'c : ∀ r ∈ Icc c d, ContinuousOn (f' r) (Icc a b) := by
    intro r hr
    exact hf'.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hr, ht⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf'
  have htm : ∀ t ∈ uIoc a b, t ∈ Icc a b := by
    intro t ht
    simpa only [uIcc_of_le hab] using uIoc_subset_uIcc ht
  have hm : ∀ᶠ r in 𝓝 u, AEStronglyMeasurable (f r) (volume.restrict (uIoc a b)) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr
    rw [uIoc_of_le hab]
    exact ((hfc r (Ioo_subset_Icc_self hr)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hm' : AEStronglyMeasurable (f' u) (volume.restrict (uIoc a b)) := by
    rw [uIoc_of_le hab]
    exact ((hf'c u (Ioo_subset_Icc_self hu)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (Ioo_mem_nhds hu.1 hu.2) hm
    ((hfc u (Ioo_subset_Icc_self hu)).intervalIntegrable_of_Icc hab) hm'
    (Eventually.of_forall (fun t ht r hr => hC (r, t) ⟨Ioo_subset_Icc_self hr, htm t ht⟩))
    intervalIntegrable_const
    (Eventually.of_forall (fun t ht r hr => hd r hr t (htm t ht)))).2

/-- Two differentiations under the interval integral on a compact rectangle. -/
theorem hasDerivAt_deriv_intervalIntegral_on_rectangle
    {f f' f'' : ℝ → ℝ → F} {a b c d u : ℝ} (hab : a ≤ b) (hu : u ∈ Ioo c d)
    (hf : ContinuousOn (Function.uncurry f) (Icc c d ×ˢ Icc a b))
    (hf' : ContinuousOn (Function.uncurry f') (Icc c d ×ˢ Icc a b))
    (hf'' : ContinuousOn (Function.uncurry f'') (Icc c d ×ˢ Icc a b))
    (hd : ∀ r ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun v => f v t) (f' r t) r)
    (hd' : ∀ r ∈ Ioo c d, ∀ t ∈ Icc a b, HasDerivAt (fun v => f' v t) (f'' r t) r) :
    HasDerivAt (deriv (fun r => ∫ t in a..b, f r t)) (∫ t in a..b, f'' u t) u := by
  apply (hasDerivAt_intervalIntegral_on_rectangle hab hu hf' hf'' hd').congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr
  exact (hasDerivAt_intervalIntegral_on_rectangle hab hr hf hf' hd).deriv

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
