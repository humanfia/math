import Submission.Obl.k4_raw_localized_native_systems.Packing.BaseVolume
import Submission.Obl.k4_clean_cover_graph_atlas.CandidateMarginal

/-!
# The actual observation volume of a quadratic class inside a plank

The spatial tube and its volume are the accepted affine tube, including the actual determinant
and old clock length.  The hidden support is the accepted regular quadratic bin support.  Its
fiber count is independent of the polynomial coefficients and of the physical hidden position.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4XInterface
open Submission.Obl.k4_clean_cover_graph_atlas
open Submission.Obl.k4_raw_localized_native_systems.Packing
open scoped ENNReal

noncomputable section

/-- All possible observations of a regular quadratic class in an actual affine base tube. -/
def plankObservationSupport (P : MvPolynomial (Fin 4) ℝ)
    (δ B U l r K : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) : Set (EuclideanSpace ℝ (Fin 3) × ℤ) :=
  (affineBaseTube l r K c u Q ×ˢ univ) ∩
    polynomialBinSupport P (U * δ) (B / U) (δ / B)

theorem measurableSet_plankObservationSupport (P : MvPolynomial (Fin 4) ℝ)
    (δ B U l r K : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    MeasurableSet (plankObservationSupport P δ B U l r K c u Q) :=
  ((measurableSet_affineBaseTube l r K c u Q).prod MeasurableSet.univ).inter
    (measurableSet_polynomialBinSupport P _ _ _)

/-- Every actual source point satisfies this support test from its literal native fit and
quadratic value/derivative bounds. -/
theorem obs_mem_plankObservationSupport (P : MvPolynomial (Fin 4) ℝ)
    {δ B U l r K : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (p : (ℕ × (Fin 6 → ℝ)) × ℝ) (ht : p.2 ∈ Icc l r)
    (hfit : ‖Matrix.toEuclideanLin Q⁻¹ (gy p.1 p.2 - c - p.2 • u)‖ ≤ K)
    (hv : |MvPolynomial.eval (gx p.1 p.2) P| ≤ U * δ)
    (hs : B / U ≤ |MvPolynomial.eval (gx p.1 p.2) (MvPolynomial.pderiv (3 : Fin 4) P)|) :
    gobs B δ p ∈ plankObservationSupport P δ B U l r K c u Q := by
  refine ⟨⟨?_, mem_univ _⟩, original_obs_mem_candidate_support P hδ hB p hv hs⟩
  change (gobs B δ p).1 0 ∈ Icc l r ∧
    ‖Matrix.toEuclideanLin Q⁻¹
      (basePlane (gobs B δ p).1 - c - (gobs B δ p).1 0 • u)‖ ≤ K
  simpa [gobs, basePlane, gy] using And.intro ht hfit

/-- The complete reference volume is the real tube volume times only a quadratic hidden-bin
constant.  No regularity or cell averaging of the eventual analytical source is assumed. -/
theorem volume_plankObservationSupport (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) {δ B U l r K : ℝ}
    (hδ : 0 < δ) (hB : 0 < B) (hU : 0 < U) (hK : 0 ≤ K)
    (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Q.det ≠ 0) :
    (volume.prod (Measure.count : Measure ℤ))
      (plankObservationSupport P δ B U l r K c u Q) ≤
      ENNReal.ofReal (16 * (1 + U ^ 2)) *
        ENNReal.ofReal (Real.pi * K ^ 2 * |Q.det| * (r - l)) := by
  let S := polynomialBinSupport P (U * δ) (B / U) (δ / B)
  have hS : MeasurableSet S := measurableSet_polynomialBinSupport P _ _ _
  have hT := measurableSet_affineBaseTube l r K c u Q
  have hdom : (volume.prod (Measure.count : Measure ℤ)).restrict S ≤
      (1 : ENNReal) • (volume.prod (Measure.count : Measure ℤ)) := by
    simpa only [one_smul] using (Measure.restrict_le_self (μ :=
      volume.prod (Measure.count : Measure ℤ)) (s := S))
  have hzero : ((volume.prod (Measure.count : Measure ℤ)).restrict S) Sᶜ = 0 := by
    rw [Measure.restrict_apply hS.compl]
    simp only [compl_inter_self, measure_empty]
  have h := candidate_base_marginal P hP hδ hB hU
    ((volume.prod (Measure.count : Measure ℤ)).restrict S) 1 hdom hzero
    (affineBaseTube l r K c u Q) hT
  rw [Measure.restrict_apply (hT.prod MeasurableSet.univ), one_mul,
    volume_affineBaseTube hK hQ] at h
  exact h

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
