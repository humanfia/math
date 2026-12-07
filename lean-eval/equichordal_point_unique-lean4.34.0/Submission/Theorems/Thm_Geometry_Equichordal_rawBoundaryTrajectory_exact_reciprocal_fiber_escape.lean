import Submission.P2M.Sol_f2137ef8b46344dca0e022627b55dc43
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.DiscreteSubset
open Geometry.Equichordal Set Topology Filter Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_exact_reciprocal_fiber_escape (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (P : X → (Fin 2 → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (fun x => T.phase (P x 0)))
    (hs : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => T.parameter (P x 0)))
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (P y 0) = T.parameter (P x 0))
    (hprod : IsLocallyConstant (fun x => T.parameter (P x 0) * T.parameter (P x 1)))
    (S : X ≃ₜ X) (hshift : ∀ x, P (S x) 0 = T.shift (P x 0))
    (hinv : ∀ x, T.parameter (P (S x) 0) * T.parameter (P (S x) 1) =
      T.parameter (P x 0) * T.parameter (P x 1))
    (J : CP2 → CP2)
    (hJ : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (hmatch : ∀ x, T.phase (P x 0) = J (T.phase (P x 1)))
    (A z : ℂ) (hA : A ≠ 0) (hz : z ≠ 0)
    (hmem : A ∈ range (fun x => T.parameter (P x 0) * T.parameter (P x 1))) :
    {x | T.parameter (P x 0) * T.parameter (P x 1) = A ∧
      T.parameter (P x 0) = z}.Infinite ∧
      ∃ x : ℕ → X, Injective x ∧
        (∀ n, T.parameter (P (x n) 0) = z ∧ T.parameter (P (x n) 1) = A / z) ∧
        Tendsto x atTop (cocompact X) ∧
        Tendsto (P ∘ x) atTop (cocompact (Fin 2 →
          DirectLimit (BoundaryAnchoredHistory D) T.transition)) := by
  first
    | (revert cfg D T X P hP hphase hs hn hprod S hshift hinv J hJ hmatch A z hA hz hmem; exact @_root_.P2M_Sol_f2137ef8b46344dca0e022627b55dc43.solution)
    | (revert cfg D T X P hP hphase hs hn hprod S hshift hinv J hJ hmatch A z hA hz hmem; exact no_implicit_lambda% _root_.P2M_Sol_f2137ef8b46344dca0e022627b55dc43.solution)
    | (revert cfg D T X P hP hphase hs hn hprod S hshift hinv J hJ hmatch A z hA hz hmem; exact _root_.P2M_Sol_f2137ef8b46344dca0e022627b55dc43.solution)
    | (apply _root_.P2M_Sol_f2137ef8b46344dca0e022627b55dc43.solution <;> assumption)
    | exact _root_.P2M_Sol_f2137ef8b46344dca0e022627b55dc43.solution
    | (intros; apply _root_.P2M_Sol_f2137ef8b46344dca0e022627b55dc43.solution <;> assumption)
