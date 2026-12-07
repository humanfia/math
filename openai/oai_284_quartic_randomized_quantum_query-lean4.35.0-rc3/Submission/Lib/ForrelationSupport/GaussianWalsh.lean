/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Submission.Lib.ForrelationSupport.WalshMatrix
import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace Submission.Lib.ForrelationSupport

/-- The normalized Walsh transform as a Euclidean linear isometry. -/
noncomputable def walshEuclideanIsometry (t : ℕ) :
    EuclideanSpace ℝ (Fin (4 ^ t)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (4 ^ t)) :=
  (Matrix.toEuclideanLin (walshMatrix t)).isometryOfInner (fun x y => by
    simpa only [Matrix.toLpLin_apply, EuclideanSpace.inner_toLp_toLp,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      walsh_preserves_dotProduct t y.ofLp x.ofLp)

noncomputable def walshEuclideanEquiv (t : ℕ) :
    EuclideanSpace ℝ (Fin (4 ^ t)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (4 ^ t)) :=
  (walshEuclideanIsometry t).toLinearIsometryEquiv rfl

theorem walshEuclideanEquiv_apply (t : ℕ) (x : EuclideanSpace ℝ (Fin (4 ^ t))) :
    walshEuclideanEquiv t x = WithLp.toLp 2 ((walshMatrix t).mulVec x.ofLp) := rfl

/-- The normalized Walsh transform preserves independent standard Gaussians. -/
theorem walsh_standardGaussian_invariant (t : ℕ) :
    (MeasureTheory.Measure.pi (fun _ : Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1)).map
      (fun x : Fin (4 ^ t) → ℝ => (walshMatrix t).mulVec x) =
      MeasureTheory.Measure.pi (fun _ : Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1) := by
  let γ := MeasureTheory.Measure.pi (fun _ : Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1)
  let e := MeasurableEquiv.toLp 2 (Fin (4 ^ t) → ℝ)
  have hM : Measurable (fun x : Fin (4 ^ t) → ℝ => (walshMatrix t).mulVec x) := by
    fun_prop
  apply e.measurableEmbedding.map_injective
  change (γ.map (fun x : Fin (4 ^ t) → ℝ => (walshMatrix t).mulVec x)).map
    (WithLp.toLp 2) = γ.map (WithLp.toLp 2)
  have he : Measurable (WithLp.toLp 2 : (Fin (4 ^ t) → ℝ) → EuclideanSpace ℝ (Fin (4 ^ t))) :=
    e.measurable
  rw [MeasureTheory.Measure.map_map he hM]
  have heq : (WithLp.toLp 2) ∘ (fun x : Fin (4 ^ t) → ℝ => (walshMatrix t).mulVec x) =
      (walshEuclideanEquiv t) ∘ (WithLp.toLp 2) := rfl
  rw [heq, ← MeasureTheory.Measure.map_map (walshEuclideanEquiv t).continuous.measurable he]
  rw [ProbabilityTheory.map_pi_eq_stdGaussian, ProbabilityTheory.stdGaussian_map]

end Submission.Lib.ForrelationSupport
