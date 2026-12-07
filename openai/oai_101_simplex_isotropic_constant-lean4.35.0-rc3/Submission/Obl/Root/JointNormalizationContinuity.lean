import Submission.Obl.Root.AffineNormalizationContinuity
import Submission.Obl.Root.HomotopyMean

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace Submission.Obl.Root

open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments
open HomotopyPotential DensityLone

/-- Joint continuity of the normalization expectation follows from spectral
bounds on compact parameter sets. Target moments supply the required mean bound. -/
theorem continuous_affine_transport_normalization
    {m : ℕ} {T : Type*} [TopologicalSpace T] [SequentialSpace T]
    {V : EuclideanSpace ℝ (Fin m) → ℝ} (hV : Regular V)
    {θ : T → ℝ} (hθ : Continuous θ) (hθmem : ∀ p, θ p ∈ Icc (0 : ℝ) 1)
    {L : T → EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hL : Continuous (fun p => (L p : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m))))
    {b : T → EuclideanSpace ℝ (Fin m)} (hb : Continuous b)
    {φ : T → EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : ∀ p, ContDiff ℝ ∞ (φ p)) (hcφ : ∀ p, ConvexOn ℝ univ (φ p))
    (hpos : ∀ p x, (coordinateJacobian (gradient (φ p)) x).PosDef)
    (hspec : ∀ K : Set T, IsCompact K → ∃ a : ℝ, ∃ B : ℝ≥0, 0 < a ∧
      ∀ p ∈ K, ∀ x, spectrum ℝ (coordinateJacobian (gradient (φ p)) x) ⊆ Icc a (B : ℝ))
    (hmap : ∀ p, Measure.map (gradient (φ p)) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
      volume.withDensity (fun x => ENNReal.ofReal
        (affineDensity (L p) (b p) (density (normalizedPotential V (θ p))) x))) :
    Continuous (fun p => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
      (coordinateJacobian (gradient (φ p)) x) ∂stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  apply continuous_iff_seqContinuous.2
  intro pn p hpn
  obtain ⟨a, B, ha, hs⟩ := hspec (insert p (range pn)) hpn.isCompact_insert_range
  have hp : p ∈ insert p (range pn) := mem_insert _ _
  have hpnmem (n : ℕ) : pn n ∈ insert p (range pn) := mem_insert_of_mem _ (mem_range_self n)
  have hLn := (hL.tendsto p).comp hpn
  have hbn := (hb.tendsto p).comp hpn
  obtain ⟨C, _, hC⟩ := (Metric.isBounded_range_of_tendsto _ hLn).exists_pos_norm_le
  obtain ⟨D, _, hD⟩ := (Metric.isBounded_range_of_tendsto _ hbn).exists_pos_norm_le
  obtain ⟨M, hM, hmean⟩ := HomotopyMean.uniform_affine_transport_mean_bound hV
  have hgrad (q : T) : Continuous (gradient (φ q)) :=
    (Submission.Obl.Entropy__transport_covariance_completion.contDiff_gradient (hφ q)
      (s := 0) (by simp)).continuous
  have hm (n : ℕ) :
      ‖∫ x, gradient (φ (pn n)) x ∂stdGaussian (EuclideanSpace ℝ (Fin m))‖ ≤ C * M + D :=
    (hmean _ (hθmem (pn n)) (L (pn n)) (b (pn n)) _ (hgrad (pn n)) (hmap (pn n))).trans
      (add_le_add (mul_le_mul_of_nonneg_right (hC _ (mem_range_self n)) hM)
        (hD _ (mem_range_self n)))
  have hlaw (q : T) :
      Measure.map (gradient (φ q)) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
        volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-affinePotential V (θ q) (L q) (b q) x))) := by
    simpa only [affineDensity_eq_exp_potential, affinePotential] using hmap q
  exact normalization_expectation_of_affine_homotopy hV (hθmem p) (fun n => hθmem (pn n))
    ((hθ.tendsto p).comp hpn) hLn hbn (fun n => hφ (pn n)) (hφ p)
    (fun n => hcφ (pn n)) (hcφ p) ha (hpos p) (fun n => hpos (pn n))
    (hs p hp) (fun n => hs (pn n) (hpnmem n)) hm (hlaw p) (fun n => hlaw (pn n))

end Submission.Obl.Root
