import Submission.Obl.Root.ConvexTransportCompactness
import Submission.Obl.Root.GaussianTransportUnique

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Submission.Obl.Root

/-- Compactness and uniqueness of the limiting convex transport promote
convergence of target densities to local uniform convergence of the maps. -/
theorem locallyUniform_transport_of_unique_target
    {m : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {φ : α → EuclideanSpace ℝ (Fin m) → ℝ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {fn : α → EuclideanSpace ℝ (Fin m) → ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {K : ℝ≥0} {M : ℝ}
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (hconvex : ∀ n, ConvexOn ℝ Set.univ (φ n))
    (hLip : ∀ n, LipschitzWith K (gradient (φ n)))
    (hmean : ∀ n, ‖∫ x, gradient (φ n) x ∂stdGaussian (EuclideanSpace ℝ (Fin m))‖ ≤ M)
    (hfn0 : ∀ n x, 0 ≤ fn n x) (hfn : ∀ n, Integrable (fn n) volume)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hL1 : Tendsto (fun n => ∫ x, |fn n x - f x|) l (𝓝 0))
    (hlaw : ∀ n, Measure.map (gradient (φ n)) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (fn n x)))
    (hF : Continuous F)
    (hunique : ∀ ψ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ 1 ψ → ConvexOn ℝ Set.univ ψ → LipschitzWith K (gradient ψ) →
      Measure.map (gradient ψ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
        volume.withDensity (fun x => ENNReal.ofReal (f x)) → gradient ψ = F) :
    TendstoLocallyUniformly (fun n => gradient (φ n)) F l := by
  let G : C(EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin m)) := ⟨F, hF⟩
  let Gn : α → C(EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin m)) :=
    fun n => ⟨gradient (φ n), (hLip n).continuous⟩
  have hlim : Tendsto Gn l (𝓝 G) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ψ, hψ, hc, hL, hm, σ, _, hs⟩ := convex_transport_subsequence
      (fun n => hφ (ns n)) (fun n => hconvex (ns n)) (fun n => hLip (ns n))
      (fun n => hmean (ns n)) (fun n => hfn0 (ns n)) (fun n => hfn (ns n))
      hf0 hf (hL1.comp hns) (fun n => hlaw (ns n))
    refine ⟨σ, ContinuousMap.tendsto_of_tendstoLocallyUniformly ?_⟩
    change TendstoLocallyUniformly (fun n => gradient (φ (ns (σ n)))) F atTop
    rwa [hunique ψ hψ hc hL hm] at hs
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hlim

/-- Convergence of the target densities in `L¹`, together with uniform
Lipschitz and mean bounds, gives local uniform convergence of convex transports. -/
theorem locallyUniform_convex_transport
    {m : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {φ : α → EuclideanSpace ℝ (Fin m) → ℝ} {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    {fn : α → EuclideanSpace ℝ (Fin m) → ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {K L : ℝ≥0} {M : ℝ}
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (hψ : ContDiff ℝ 1 ψ)
    (hconvex : ∀ n, ConvexOn ℝ Set.univ (φ n)) (hcψ : ConvexOn ℝ Set.univ ψ)
    (hLip : ∀ n, LipschitzWith K (gradient (φ n))) (hLipψ : LipschitzWith L (gradient ψ))
    (hmean : ∀ n, ‖∫ x, gradient (φ n) x ∂stdGaussian (EuclideanSpace ℝ (Fin m))‖ ≤ M)
    (hfn0 : ∀ n x, 0 ≤ fn n x) (hfn : ∀ n, Integrable (fn n) volume)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hL1 : Tendsto (fun n => ∫ x, |fn n x - f x|) l (𝓝 0))
    (hlaw : ∀ n, Measure.map (gradient (φ n)) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (fn n x)))
    (hlawψ : Measure.map (gradient ψ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    TendstoLocallyUniformly (fun n => gradient (φ n)) (gradient ψ) l := by
  apply locallyUniform_transport_of_unique_target hφ hconvex hLip hmean hfn0 hfn hf0 hf hL1
    hlaw hLipψ.continuous
  intro χ hχ hcχ hLipχ hlawχ
  exact gaussian_convex_transport_unique hχ hψ hcχ hcψ hLipχ hLipψ (hlawχ.trans hlawψ.symm)

end Submission.Obl.Root
