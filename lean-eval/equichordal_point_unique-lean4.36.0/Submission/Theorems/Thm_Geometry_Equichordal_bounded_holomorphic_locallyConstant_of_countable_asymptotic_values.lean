import Submission.P2M.Sol_91106b5c91754c44b53f693555fa085d
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic
open Topology Filter Set
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.bounded_holomorphic_locallyConstant_of_countable_asymptotic_values
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
    (f : M → ℂ) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hbound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (A : Set ℂ) (hA : A.Countable)
    (hlimits : ∀ F : ℝ → M, Continuous F →
      (∀ x : M, ¬Tendsto F atTop (𝓝 x)) →
      ∀ c : ℂ, Tendsto (fun t => f (F t)) atTop (𝓝 c) → c ∈ A) :
    IsLocallyConstant f := by
  first
    | (revert M f hf hbound A hA hlimits; exact @_root_.P2M_Sol_91106b5c91754c44b53f693555fa085d.solution)
    | (revert M f hf hbound A hA hlimits; exact no_implicit_lambda% _root_.P2M_Sol_91106b5c91754c44b53f693555fa085d.solution)
    | (revert M f hf hbound A hA hlimits; exact _root_.P2M_Sol_91106b5c91754c44b53f693555fa085d.solution)
    | (apply _root_.P2M_Sol_91106b5c91754c44b53f693555fa085d.solution <;> assumption)
    | exact _root_.P2M_Sol_91106b5c91754c44b53f693555fa085d.solution
    | (intros; apply _root_.P2M_Sol_91106b5c91754c44b53f693555fa085d.solution <;> assumption)
