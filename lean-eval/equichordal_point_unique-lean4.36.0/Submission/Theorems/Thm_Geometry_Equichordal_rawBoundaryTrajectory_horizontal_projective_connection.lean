import Submission.P2M.Sol_9c8625c202034c5a957fb27bc20f5f3f
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_horizontal_projective_connection (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ (M : Type) (tM : TopologicalSpace M), letI := tM;
      T2Space M ∧ SecondCountableTopology M ∧
      ∃ cM : ChartedSpace ℂ M, letI := cM;
        IsManifold 𝓘(ℂ, ℂ) ω M ∧
        ∃ P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition,
          IsProperMap P ∧ (∀ y, (P ⁻¹' {y}).Finite) ∧
          range P = closure T.regularAffineLocus ∧
          Injective (pointedImageGerm P) ∧
          (∀ x, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ InjOn P U) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P) ∧
          IsOpenMap (T.parameter ∘ P) ∧ Surjective (T.parameter ∘ P) ∧
          HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P) ∧
          (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) ∧
          (∃ e : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus,
            ∀ x, (e x).val = P x.val) ∧
          IsLocalHomeomorphOn P (P ⁻¹' T.regularAffineLocus) ∧
          IsLocalHomeomorphOn (T.parameter ∘ P) (P ⁻¹' T.regularAffineLocus) ∧
          (∃ σ : M → M, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ ∧
            IsProperMap σ ∧ (∀ x, (σ ⁻¹' {x}).Finite) ∧ Surjective σ ∧
            P ∘ σ = T.shift ∘ P ∧
            (∀ x, T.parameter (P (σ x)) = (D.B.μ : ℂ) * T.parameter (P x)) ∧
            ∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
              (T.phase (P x)) (T.phase (P (σ x)))) ∧
    ∃ J : CP2 ≃ₜ CP2,
      Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      ∃ (X : Type) (t : TopologicalSpace X), letI := t;
        Nonempty X ∧ T2Space X ∧ SecondCountableTopology X ∧
        ∃ c : ChartedSpace ℂ X, letI := c;
          IsManifold 𝓘(ℂ, ℂ) ω X ∧ ∃ π : X → M × M,
            ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π ∧
            range π = {p : M × M | T.phase (P p.1) = J (T.phase (P p.2)) ∧
              Filter.map (T.phase ∘ P) (𝓝 p.1) =
                Filter.map (J ∘ T.phase ∘ P) (𝓝 p.2)} ∧
            range π = derivedSet {p : M × M | T.phase (P p.1) = J (T.phase (P p.2))} ∧
            IsProperMap π ∧ (∀ y, (π ⁻¹' {y}).Finite) ∧
            (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn π U) ∧
            Injective (pointedImageGerm π) ∧
            IsProperMap (fun x => (P (π x).1, P (π x).2)) ∧
            (∀ y, ((fun x => (P (π x).1, P (π x).2)) ⁻¹' {y}).Finite) ∧
            (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
              InjOn (fun x => (P (π x).1, P (π x).2)) U) ∧
            Injective (pointedImageGerm (fun x => (P (π x).1, P (π x).2))) ∧
            range (fun x => (P (π x).1, P (π x).2)) =
              derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧ y.2 ∈ closure T.regularAffineLocus ∧
                T.phase y.1 = J (T.phase y.2)} ∧
            (IsOpenMap (fun x => (π x).1) ∧
              ∀ y, IsDiscrete ((fun x => (π x).1) ⁻¹' {y})) ∧
            (IsOpenMap (fun x => (π x).2) ∧
              ∀ y, IsDiscrete ((fun x => (π x).2) ⁻¹' {y})) ∧
            HasLocalHolomorphicProjectiveLifts 2 (fun x => T.phase (P (π x).1)) ∧
            (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P (π y).1) = T.phase (P (π x).1)) ∧
            let s : X → ℂ := fun x => T.parameter (P (π x).1)
            let u : X → ℂ := fun x => T.parameter (P (π x).2)
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s ∧ IsOpenMap s ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u ∧ IsOpenMap u ∧
            (∀ x, (¬ ∀ᶠ y in 𝓝 x, s y = s x) ∧
              (¬ ∀ᶠ y in 𝓝 x, u y = u x)) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (s x * u x)⁻¹) ∧
            (∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
              ∀ x, s x ≠ 0 ∧ u x ≠ 0 ∧ D.B.μ * δ^2 ≤ ‖s x * u x‖ ∧
                (s x * u x)⁻¹ ≠ 0 ∧ ‖(s x * u x)⁻¹‖ ≤ (D.B.μ * δ^2)⁻¹) ∧
            let G : Set X := {x | P (π x).1 ∈ T.regularAffineLocus ∧
              P (π x).2 ∈ T.regularAffineLocus}
            (IsOpen G ∧ Dense G ∧ IsDiscrete Gᶜ ∧
              (∀ K : Set X, IsCompact K → (K \ G).Finite) ∧
              range (fun x => (P (π x).1, P (π x).2)) =
                closure ((fun x => (P (π x).1, P (π x).2)) '' G)) ∧
            ∃ V : X ≃ₜ X,
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω V ∧
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω V.symm ∧
              Involutive V ∧ (∀ x, π (V x) = (π x).swap) ∧
              (∀ x, s (V x) = u x ∧ u (V x) = s x ∧
                T.phase (P (π (V x)).1) = J (T.phase (P (π x).1))) ∧
              ∀ k : X → X, Continuous k →
                (∀ x, π (k x) = (π x).swap) → k = V := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_9c8625c202034c5a957fb27bc20f5f3f.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_9c8625c202034c5a957fb27bc20f5f3f.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_9c8625c202034c5a957fb27bc20f5f3f.solution)
    | (apply _root_.P2M_Sol_9c8625c202034c5a957fb27bc20f5f3f.solution <;> assumption)
    | exact _root_.P2M_Sol_9c8625c202034c5a957fb27bc20f5f3f.solution
    | (intros; apply _root_.P2M_Sol_9c8625c202034c5a957fb27bc20f5f3f.solution <;> assumption)
