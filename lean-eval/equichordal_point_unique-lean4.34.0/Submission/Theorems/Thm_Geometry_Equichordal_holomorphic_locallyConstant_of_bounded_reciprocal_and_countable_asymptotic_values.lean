import Submission.P2M.Sol_c210f476af554975be8de2ef053d41df
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.LocallyConstant.Basic

open Topology Filter Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_locallyConstant_of_bounded_reciprocal_and_countable_asymptotic_values {M : Type*}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (g : M → ℂ) (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g)
    (hg0 : ∀ x, g x ≠ 0)
    (hbound : ∃ B : ℝ, ∀ x, ‖(g x)⁻¹‖ ≤ B)
    (A : Set ℂ) (hA : A.Countable)
    (hescape : ∀ F : ℝ → M, Continuous F → ∀ c : ℂ,
      Tendsto (g ∘ F) atTop (𝓝 c) →
      (∀ x : M, ¬ Tendsto F atTop (𝓝 x)) → c ∈ A) :
    IsLocallyConstant g := by
  first
    | (revert M g hg hg0 hbound A hA hescape; exact @_root_.P2M_Sol_c210f476af554975be8de2ef053d41df.solution)
    | (revert M g hg hg0 hbound A hA hescape; exact no_implicit_lambda% _root_.P2M_Sol_c210f476af554975be8de2ef053d41df.solution)
    | (revert M g hg hg0 hbound A hA hescape; exact _root_.P2M_Sol_c210f476af554975be8de2ef053d41df.solution)
    | (apply _root_.P2M_Sol_c210f476af554975be8de2ef053d41df.solution <;> assumption)
    | exact _root_.P2M_Sol_c210f476af554975be8de2ef053d41df.solution
    | (intros; apply _root_.P2M_Sol_c210f476af554975be8de2ef053d41df.solution <;> assumption)
