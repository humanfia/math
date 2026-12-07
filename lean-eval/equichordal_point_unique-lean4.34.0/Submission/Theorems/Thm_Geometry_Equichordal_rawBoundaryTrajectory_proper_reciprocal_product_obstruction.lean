import Submission.P2M.Sol_b269dfa160674385a0234f11f7c23529
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Geometry.Equichordal Set Topology Filter Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_reciprocal_product_obstruction (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (p r : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hp : Continuous p) (hr : Continuous r)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ p))
    (hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ p))
    (hs0 : ∀ x, T.parameter (p x) ≠ 0)
    (hsn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (p y) = T.parameter (p x))
    (hsproper : IsProperMap (fun x =>
      (⟨T.parameter (p x), hs0 x⟩ : {z : ℂ // z ≠ 0})))
    (S : M ≃ₜ M) (hshift : ∀ x, p (S x) = T.shift (p x))
    (J : CP2 → CP2) (hJ : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (hmatch : ∀ x, T.phase (p x) = J (T.phase (r x)))
    (A : ℂ) (hA : A ≠ 0)
    (hproduct : ∀ x, T.parameter (p x) * T.parameter (r x) = A) : False := by
  first
    | (revert cfg D T M p r hp hr hphase hsa hs0 hsn hsproper S hshift J hJ hmatch A hA hproduct; exact @_root_.P2M_Sol_b269dfa160674385a0234f11f7c23529.solution)
    | (revert cfg D T M p r hp hr hphase hsa hs0 hsn hsproper S hshift J hJ hmatch A hA hproduct; exact no_implicit_lambda% _root_.P2M_Sol_b269dfa160674385a0234f11f7c23529.solution)
    | (revert cfg D T M p r hp hr hphase hsa hs0 hsn hsproper S hshift J hJ hmatch A hA hproduct; exact _root_.P2M_Sol_b269dfa160674385a0234f11f7c23529.solution)
    | (apply _root_.P2M_Sol_b269dfa160674385a0234f11f7c23529.solution <;> assumption)
    | exact _root_.P2M_Sol_b269dfa160674385a0234f11f7c23529.solution
    | (intros; apply _root_.P2M_Sol_b269dfa160674385a0234f11f7c23529.solution <;> assumption)
