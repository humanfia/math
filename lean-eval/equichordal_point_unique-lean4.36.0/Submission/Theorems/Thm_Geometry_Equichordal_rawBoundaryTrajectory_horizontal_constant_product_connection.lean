import Submission.P2M.Sol_c2d0af019ed84023a81fbc14dce9d041
import Submission.Definitions.Def_Geometry_Equichordal_RegularAffineTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Homeomorph.Lemmas
open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_horizontal_constant_product_connection (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    ∃ J : CP2 ≃ₜ CP2,
      Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      ∃ (X : Type) (t : TopologicalSpace X), letI := t;
        Nonempty X ∧ T2Space X ∧ SecondCountableTopology X ∧
        ∃ c : ChartedSpace ℂ X, letI := c;
          IsManifold 𝓘(ℂ, ℂ) ω X ∧
          ∃ R : X → (DirectLimit (BoundaryAnchoredHistory D) T.transition) ×
              (DirectLimit (BoundaryAnchoredHistory D) T.transition),
            IsProperMap R ∧ (∀ y, (R ⁻¹' {y}).Finite) ∧
            (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn R U) ∧
            Injective (pointedImageGerm R) ∧
            range R = derivedSet {y | y.1 ∈ closure T.regularAffineLocus ∧
              y.2 ∈ closure T.regularAffineLocus ∧ T.phase y.1 = J (T.phase y.2)} ∧
            (∀ x, T.phase (R x).1 = J (T.phase (R x).2)) ∧
            HasLocalHolomorphicProjectiveLifts 2 (fun x => T.phase (R x).1) ∧
            (∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (R y).1 = T.phase (R x).1) ∧
            let s : X → ℂ := fun x => T.parameter (R x).1
            let u : X → ℂ := fun x => T.parameter (R x).2
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s ∧ IsOpenMap s ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u ∧ IsOpenMap u ∧
            (∀ x, (¬ ∀ᶠ y in 𝓝 x, s y = s x) ∧
              (¬ ∀ᶠ y in 𝓝 x, u y = u x)) ∧
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (s x * u x)⁻¹) ∧
            IsLocallyConstant (fun x => s x * u x) ∧
            (∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
              ∀ x, s x ≠ 0 ∧ u x ≠ 0 ∧ D.B.μ * δ^2 ≤ ‖s x * u x‖ ∧
                (s x * u x)⁻¹ ≠ 0 ∧ ‖(s x * u x)⁻¹‖ ≤ (D.B.μ * δ^2)⁻¹) ∧
            let G : Set X := {x | (R x).1 ∈ T.regularAffineLocus ∧
              (R x).2 ∈ T.regularAffineLocus}
            (IsOpen G ∧ Dense G ∧ IsDiscrete Gᶜ ∧
              (∀ K : Set X, IsCompact K → (K \ G).Finite) ∧ range R = closure (R '' G)) ∧
            ∃ S : X ≃ₜ X,
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω S ∧
              ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω S.symm ∧
              S '' G = G ∧ S '' Gᶜ = Gᶜ ∧
              (∀ x, (R (S x)).1 = T.shift (R x).1 ∧
                T.shift (R (S x)).2 = (R x).2) ∧
              (∀ x, T.shift (R (S.symm x)).1 = (R x).1 ∧
                (R (S.symm x)).2 = T.shift (R x).2) ∧
              (∀ (n : ℤ) x, s ((S ^ n) x) = (D.B.μ : ℂ)^n * s x ∧
                u ((S ^ n) x) = (D.B.μ : ℂ)^(-n) * u x) ∧
              (∀ (n : ℤ) x, s ((S ^ n) x) * u ((S ^ n) x) = s x * u x) ∧
              (∀ x, CartesianProjectiveRelation (cfg.b : ℂ)
                (T.phase (R x).1) (T.phase (R (S x)).1)) ∧
              ∃ V : X ≃ₜ X,
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω V ∧
                ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω V.symm ∧
                Involutive V ∧ (∀ x, R (V x) = (R x).swap) := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_c2d0af019ed84023a81fbc14dce9d041.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_c2d0af019ed84023a81fbc14dce9d041.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_c2d0af019ed84023a81fbc14dce9d041.solution)
    | (apply _root_.P2M_Sol_c2d0af019ed84023a81fbc14dce9d041.solution <;> assumption)
    | exact _root_.P2M_Sol_c2d0af019ed84023a81fbc14dce9d041.solution
    | (intros; apply _root_.P2M_Sol_c2d0af019ed84023a81fbc14dce9d041.solution <;> assumption)
