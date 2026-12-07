import Submission.P2M.Sol_5124ef1c521141bc805d47b5b680d77f
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.IsLocalHomeomorph

open Geometry.Equichordal Set Filter Topology Function Metric
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_horizontal_primitive_model (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ (M : Type) (t : TopologicalSpace M), letI := t;
      T2Space M ∧ SecondCountableTopology M ∧
      ∃ c : ChartedSpace ℂ M, letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω M ∧
        ∃ P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition,
          IsProperMap P ∧ (∀ y, (P ⁻¹' {y}).Finite) ∧
          range P = closure T.regularAffineLocus ∧
          Injective (pointedImageGerm P) ∧
          (∀ x, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ InjOn P U) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P) ∧
          Surjective (T.parameter ∘ P) ∧ IsOpenMap (T.parameter ∘ P) ∧
          HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P) ∧
          (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) ∧
          (∃ e : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus,
            ∀ x, (e x).val = P x.val) ∧
          IsLocalHomeomorphOn P (P ⁻¹' T.regularAffineLocus) ∧
          IsLocalHomeomorphOn (T.parameter ∘ P) (P ⁻¹' T.regularAffineLocus) ∧
          ∃ σ : M → M, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧
            IsProperMap σ ∧ (∀ x, (σ ⁻¹' {x}).Finite) ∧ Surjective σ ∧
            P ∘ σ = T.shift ∘ P ∧
            (∀ x, T.parameter (P (σ x)) = (D.B.μ : ℂ) * T.parameter (P x)) ∧
            ∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
              (T.phase (P x)) (T.phase (P (σ x))) := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_5124ef1c521141bc805d47b5b680d77f.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_5124ef1c521141bc805d47b5b680d77f.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_5124ef1c521141bc805d47b5b680d77f.solution)
    | (apply _root_.P2M_Sol_5124ef1c521141bc805d47b5b680d77f.solution <;> assumption)
    | exact _root_.P2M_Sol_5124ef1c521141bc805d47b5b680d77f.solution
    | (intros; apply _root_.P2M_Sol_5124ef1c521141bc805d47b5b680d77f.solution <;> assumption)
