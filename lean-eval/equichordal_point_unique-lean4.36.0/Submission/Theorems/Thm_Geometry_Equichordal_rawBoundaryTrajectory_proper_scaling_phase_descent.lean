import Submission.P2M.Sol_bc1b217680d941e2a02e9ce52c639c24
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Geometry.Equichordal Set Topology Filter Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_scaling_phase_descent (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (p : M → DirectLimit (BoundaryAnchoredHistory D) T.transition) (hp : Continuous p)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ p))
    (hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ p))
    (hs0 : ∀ x, T.parameter (p x) ≠ 0)
    (hsn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (p y) = T.parameter (p x))
    (hsproper : IsProperMap (fun x =>
      (⟨T.parameter (p x), hs0 x⟩ : {z : ℂ // z ≠ 0})))
    (S : M ≃ₜ M) (hshift : ∀ x, p (S x) = T.shift (p x)) :
    ∃ f : ℂ → CP2, HasLocalHolomorphicProjectiveLifts 2 f ∧
      (∀ x, f (T.parameter (p x)) = T.phase (p x)) ∧
      (f =ᶠ[𝓝 0] fun z => affineToCP2 (D.B.Φs z)) ∧
      (∀ z ≠ 0, CartesianProjectiveRelation (cfg.b : ℂ)
        (f z) (f ((D.B.μ : ℂ) * z))) ∧
      ∀ g : ℂ → CP2, ContinuousAt g 0 →
        (∀ x, g (T.parameter (p x)) = T.phase (p x)) → g = f := by
  first
    | (revert cfg D T M p hp hphase hsa hs0 hsn hsproper S hshift; exact @_root_.P2M_Sol_bc1b217680d941e2a02e9ce52c639c24.solution)
    | (revert cfg D T M p hp hphase hsa hs0 hsn hsproper S hshift; exact no_implicit_lambda% _root_.P2M_Sol_bc1b217680d941e2a02e9ce52c639c24.solution)
    | (revert cfg D T M p hp hphase hsa hs0 hsn hsproper S hshift; exact _root_.P2M_Sol_bc1b217680d941e2a02e9ce52c639c24.solution)
    | (apply _root_.P2M_Sol_bc1b217680d941e2a02e9ce52c639c24.solution <;> assumption)
    | exact _root_.P2M_Sol_bc1b217680d941e2a02e9ce52c639c24.solution
    | (intros; apply _root_.P2M_Sol_bc1b217680d941e2a02e9ce52c639c24.solution <;> assumption)
