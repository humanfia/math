import Submission.P2M.Sol_12b398d4b33d45bc95e3fbfa9f6616dc
import Submission.Definitions.Def_Geometry_Equichordal_HorizontalEndpointMatches
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.DerivedSet

open Geometry.Equichordal Set Metric Filter Topology IsManifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryHorizontalEndpointMatches_proper_model (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ) :
    ∃ (X : Type) (tX : TopologicalSpace X), letI := tX;
      T2Space X ∧ SecondCountableTopology X ∧
      ∃ cX : ChartedSpace ℂ X, letI := cX;
        IsManifold 𝓘(ℂ, ℂ) ω X ∧
        ∃ q : X → ball (0 : ℂ) D.r × ball (0 : ℂ) D.r,
          IsProperMap q ∧ (∀ w, (q ⁻¹' {w}).Finite) ∧
          range q = derivedSet (boundaryHorizontalEndpointMatches D n) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (q x).1.val) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (q x).2.val) ∧
          IsOpenMap (fun x => (q x).1) ∧ IsOpenMap (fun x => (q x).2) ∧
          ∀ x,
            (¬ ∀ᶠ y in 𝓝 x, (q y).1 = (q x).1) ∧
            (¬ ∀ᶠ y in 𝓝 x, (q y).2 = (q x).2) := by
  first
    | (revert cfg D n; exact @_root_.P2M_Sol_12b398d4b33d45bc95e3fbfa9f6616dc.solution)
    | (revert cfg D n; exact no_implicit_lambda% _root_.P2M_Sol_12b398d4b33d45bc95e3fbfa9f6616dc.solution)
    | (revert cfg D n; exact _root_.P2M_Sol_12b398d4b33d45bc95e3fbfa9f6616dc.solution)
    | (apply _root_.P2M_Sol_12b398d4b33d45bc95e3fbfa9f6616dc.solution <;> assumption)
    | exact _root_.P2M_Sol_12b398d4b33d45bc95e3fbfa9f6616dc.solution
    | (intros; apply _root_.P2M_Sol_12b398d4b33d45bc95e3fbfa9f6616dc.solution <;> assumption)
