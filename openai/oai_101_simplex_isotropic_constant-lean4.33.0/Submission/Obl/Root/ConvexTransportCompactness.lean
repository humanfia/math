import Submission.Obl.Root.ConvexGradientLimit
import Submission.Obl.Entropy__affine_limit_density.WeakLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Submission.Obl.Root

/-- A uniformly Lipschitz sequence of convex Gaussian transports with bounded
means has a convex-gradient subsequential limit with the limiting target density. -/
theorem convex_transport_subsequence
    {m : ℕ} {φ : ℕ → EuclideanSpace ℝ (Fin m) → ℝ}
    {fn : ℕ → EuclideanSpace ℝ (Fin m) → ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {K : ℝ≥0} {M : ℝ}
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (hconvex : ∀ n, ConvexOn ℝ Set.univ (φ n))
    (hLip : ∀ n, LipschitzWith K (gradient (φ n)))
    (hmean : ∀ n, ‖∫ x, gradient (φ n) x ∂stdGaussian (EuclideanSpace ℝ (Fin m))‖ ≤ M)
    (hfn0 : ∀ n x, 0 ≤ fn n x) (hfn : ∀ n, Integrable (fn n) volume)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hL1 : Tendsto (fun n => ∫ x, |fn n x - f x|) atTop (𝓝 0))
    (hlaw : ∀ n, Measure.map (gradient (φ n)) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (fn n x))) :
    ∃ ψ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ 1 ψ ∧ ConvexOn ℝ Set.univ ψ ∧ LipschitzWith K (gradient ψ) ∧
      Measure.map (gradient ψ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
        volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoLocallyUniformly (fun n => gradient (φ (σ n))) (gradient ψ) atTop := by
  obtain ⟨G, hG, σ, hσ, hlim⟩ := transport_subsequence_of_bounded_mean hLip hmean
  obtain ⟨ψ, hψ, hψc, hψgrad⟩ := exists_convex_potential_of_locallyUniform_gradients
    (fun n => hφ (σ n)) (fun n => hconvex (σ n)) hG.continuous hlim
  have hmap : Measure.map G (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
    have h := Submission.Obl.Entropy__affine_limit_density.map_eq_of_density_limits
      (μ := stdGaussian (EuclideanSpace ℝ (Fin m)))
      (fun n => hfn0 (σ n)) (fun n => hfn (σ n)) hf0 hf (hL1.comp hσ.tendsto_atTop)
      (Tn := fun _ => id) (T := id) (fun _ => continuous_id) continuous_id
      (fun _ => tendsto_const_nhds)
      (fun n => (hLip (σ n)).continuous.aemeasurable) hG.continuous.aemeasurable
      (Filter.Eventually.of_forall fun x => hlim.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x))
      (fun n => by simpa only [Measure.map_id] using hlaw (σ n))
    simpa only [Measure.map_id] using h
  refine ⟨ψ, hψ, hψc, ?_, ?_, σ, hσ, ?_⟩
  · rwa [hψgrad]
  · rwa [hψgrad]
  · rwa [hψgrad]

end Submission.Obl.Root
