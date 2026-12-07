import Submission.P2M.Sol_e63304a43a7141d79743a5ceba851a6e
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Sets.Opens
open Geometry.Equichordal Set Topology Filter Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_open_product_fiber_band_noncompact (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (p r : X → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hp : Continuous p) (hr : Continuous r)
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ p))
    (hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ p))
    (hsn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.parameter (p y) = T.parameter (p x))
    (S : X ≃ₜ X) (hshift : ∀ x, p (S x) = T.shift (p x))
    (hinv : ∀ x, T.parameter (p (S x)) * T.parameter (r (S x)) =
      T.parameter (p x) * T.parameter (r x))
    (J : CP2 → CP2)
    (hJ : ∀ v : ℂ × ℂ, J (affineToCP2 v) = affineToCP2 (-v))
    (hmatch : ∀ x, T.phase (p x) = J (T.phase (r x)))
    (A : ℂ) (hA : A ≠ 0)
    (hmem : A ∈ range (fun x => T.parameter (p x) * T.parameter (r x)))
    (hopen : IsOpen {x | T.parameter (p x) * T.parameter (r x) = A})
    (a : ℝ) (ha : 0 < a) :
    ¬ IsCompact {x | T.parameter (p x) * T.parameter (r x) = A ∧
      a ≤ ‖T.parameter (p x)‖ ∧ ‖T.parameter (p x)‖ ≤ a / D.B.μ} := by
  first
    | (revert cfg D T X p r hp hr hphase hsa hsn S hshift hinv J hJ hmatch A hA hmem hopen a ha; exact @_root_.P2M_Sol_e63304a43a7141d79743a5ceba851a6e.solution)
    | (revert cfg D T X p r hp hr hphase hsa hsn S hshift hinv J hJ hmatch A hA hmem hopen a ha; exact no_implicit_lambda% _root_.P2M_Sol_e63304a43a7141d79743a5ceba851a6e.solution)
    | (revert cfg D T X p r hp hr hphase hsa hsn S hshift hinv J hJ hmatch A hA hmem hopen a ha; exact _root_.P2M_Sol_e63304a43a7141d79743a5ceba851a6e.solution)
    | (apply _root_.P2M_Sol_e63304a43a7141d79743a5ceba851a6e.solution <;> assumption)
    | exact _root_.P2M_Sol_e63304a43a7141d79743a5ceba851a6e.solution
    | (intros; apply _root_.P2M_Sol_e63304a43a7141d79743a5ceba851a6e.solution <;> assumption)
