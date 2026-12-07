import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Length

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- A scalar function with differential bounded by the Riemannian norm changes by at most
curve length, as long as the curve remains in the function's domain of regularity. -/
theorem norm_scalar_sub_le_length
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U)
    (hdf : ∀ x ∈ U, ∀ v : TangentSpace I x, ‖mvfderiv I f x v‖ ≤ ‖v‖)
    {σ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b)) (himage : MapsTo σ (Icc a b) U) :
    ‖f (σ b) - f (σ a)‖ ≤ ∫ t in a..b, ‖mfderiv 𝓘(ℝ, ℝ) I σ t 1‖ := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (f ∘ σ)
        (mvfderiv I f (σ t) (mfderiv 𝓘(ℝ, ℝ) I σ t 1)) t := by
    have hσt := (hσ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp)
    have hft := (hf.contMDiffAt (hU.mem_nhds (himage (Ioo_subset_Icc_self ht)))).mdifferentiableAt
      (by simp)
    have hcd : DifferentiableAt ℝ (f ∘ σ) t :=
      mdifferentiableAt_iff_differentiableAt.mp (hft.comp t hσt)
    have he := congrArg (fun L => L 1) (mvfderiv_comp t hft hσt)
    rw [mvfderiv_eq_fderiv] at he
    change deriv (f ∘ σ) t = mvfderiv I f (σ t) (mfderiv 𝓘(ℝ, ℝ) I σ t 1) at he
    exact hcd.hasDerivAt.congr_deriv he
  apply norm_sub_le_integral_of_norm_deriv_le_of_le hab
    (hf.continuousOn.comp hσ.continuousOn himage)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
  · exact Filter.Eventually.of_forall (fun t ht => by
      rw [(hd t ht).deriv]
      exact hdf (σ t) (himage (Ioo_subset_Icc_self ht)) _)
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_norm_mfderiv hab hσ)

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
