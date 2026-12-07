import Submission.P2M.Sol_34df4373b0a942dea3468c4eae3e2301
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.LocallyConstant.Basic
open Geometry.Equichordal Filter Topology Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_specified_reciprocal_product_locallyConstant (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type*} [TopologicalSpace X] [Nonempty X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [AddAction ℤ X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hfiber : ∀ v : Fin 2 → ℂ, IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (J : CP2 → CP2) (hJ : ∀ w : ℂ × ℂ, J (affineToCP2 w) = affineToCP2 (-w))
    (hmatch : ∀ x, T.phase (P x 1) = J (T.phase (P x 0)))
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hu : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 1)))
    (hact : ∀ n : ℤ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : X => n +ᵥ x))
    (hscale : ∀ (n : ℤ) x,
      T.parameter (P (n +ᵥ x) 0) = (D.B.μ : ℂ)^n * T.parameter (P x 0) ∧
      T.parameter (P (n +ᵥ x) 1) = (D.B.μ : ℂ)^(-n) * T.parameter (P x 1))
    (hbound : ∃ η : ℝ, 0 < η ∧ ∀ x, η ≤ ‖T.parameter (P x 0) * T.parameter (P x 1)‖) :
    IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)) := by
  first
    | (revert cfg D T X P hP hfiber J hJ hmatch hs hu hact hscale hbound; exact @_root_.P2M_Sol_34df4373b0a942dea3468c4eae3e2301.solution)
    | (revert cfg D T X P hP hfiber J hJ hmatch hs hu hact hscale hbound; exact no_implicit_lambda% _root_.P2M_Sol_34df4373b0a942dea3468c4eae3e2301.solution)
    | (revert cfg D T X P hP hfiber J hJ hmatch hs hu hact hscale hbound; exact _root_.P2M_Sol_34df4373b0a942dea3468c4eae3e2301.solution)
    | (apply _root_.P2M_Sol_34df4373b0a942dea3468c4eae3e2301.solution <;> assumption)
    | exact _root_.P2M_Sol_34df4373b0a942dea3468c4eae3e2301.solution
    | (intros; apply _root_.P2M_Sol_34df4373b0a942dea3468c4eae3e2301.solution <;> assumption)
