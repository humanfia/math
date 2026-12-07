import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_rescaled_limit_equation.AffineSpecialization
import Submission.Obl.iharm_rescaled_limit_equation.Domain
import Submission.Obl.iharm_rescaled_limit_equation.Limit
set_option linter.unusedVariables false

/-!
# `Submission.iharm_rescaled_limit_equation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_rescaled_limit_equation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_rescaled_limit_equation/`
belong to this obligation.
-/

open Filter Set Topology
open Submission.Seed.IHarm Submission.Obl.iharm_rescaled_limit_equation

theorem Submission.iharm_rescaled_limit_equation : ∀ (m : ℕ), ∀ (U : ℕ → (EuclideanSpace ℝ (Fin (m + 1))) → ℝ) (z : ℕ → (EuclideanSpace ℝ (Fin (m + 1)))) (r l c : ℕ → ℝ) (Q : (ℕ → ((EuclideanSpace ℝ (Fin m)) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin (m + 1))))) (v : ℕ → (EuclideanSpace ℝ (Fin m)) × ℝ → ℝ), ∀ (s : ℕ → ℕ) (g : (EuclideanSpace ℝ (Fin m)) × ℝ → ℝ), (∀ i : ℕ, IsInfinityHarmonic (Metric.ball 0 1) (U i)) → (∀ i : ℕ, ‖z i‖ < 3 / 4) → (∀ i : ℕ, 0 < r i) → (∀ i : ℕ, 0 < l i) → (∀ i : ℕ, 0 < c i) → Filter.Tendsto (fun i => r i / (3 / 4 - ‖z i‖)) Filter.atTop (nhds 0) → Filter.Tendsto l Filter.atTop (nhds 0) → (∀ (i : ℕ) (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), ‖Q i (x, t)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2) → (∀ (i : ℕ) (x : (EuclideanSpace ℝ (Fin m))) (t : ℝ), U i (z i + r i • Q i (Real.sqrt (l i) • x, t)) = U i (z i) + r i * c i * (t + l i * v i (x, t))) → StrictMono s → TendstoLocallyUniformly (fun i => v (s i)) g Filter.atTop → Continuous g → (∀ (y : (EuclideanSpace ℝ (Fin m)) × ℝ) (φ : (EuclideanSpace ℝ (Fin m)) × ℝ → ℝ), ContDiffAt ℝ 2 φ y → φ y = g y → ((∀ᶠ w in nhds y, g w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) y ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ y).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ y).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ))) ∧ ((∀ᶠ w in nhds y, φ w ≤ g w) → fderiv ℝ (fderiv ℝ φ) y ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ y).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ y).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ≤ 0)) := by
  intro m U z r l c Q v s g hU hz hr hl hc hsmall hl0 hQ hnorm hs hvlim hg
  apply (isSpaceTimeSolution_iff g).mp
  let Ω : ℕ → Set (EuclideanSpace ℝ (Fin m) × ℝ) := fun i =>
    (fun w => z (s i) + r (s i) • Q (s i) (Real.sqrt (l (s i)) • w.1, w.2)) ⁻¹'
      Metric.ball 0 1
  apply limit_on_exhausting_domains Ω (hl0.comp hs.tendsto_atTop) hvlim
  · intro K hK
    have he := hs.tendsto_atTop.eventually
      (eventual_domain z r l Q hz hr hl hsmall hl0 hQ hK)
    filter_upwards [he] with i hi w hw
    exact hi w (le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hw))
  · intro i
    have h := rescaled_subsolutions_via_inner (U := U (s i)) (z := z (s i))
      (r := r (s i)) (l := l (s i)) (c := c (s i)) (Q := Q (s i)) (v := v (s i))
      (hU (s i)) (hr (s i)) (hl (s i)) (hc (s i)) (hQ (s i)) (hnorm (s i))
    exact h
