import Submission.P2M.Sol_c86c02998c0e483ebb6aed30e5b37b85
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.DerivedSet

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_proper_projective_matching (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (P : M → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : IsProperMap P) (hPf : ∀ y, (P ⁻¹' {y}).Finite)
    (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.parameter ∘ P))
    (hqo : IsOpenMap (T.parameter ∘ P))
    (hphase : HasLocalHolomorphicProjectiveLifts 2 (T.phase ∘ P))
    (hphaseN : ∀ x, ¬ ∀ᶠ y in 𝓝 x, T.phase (P y) = T.phase (P x)) :
    ∃ J : CP2 ≃ₜ CP2,
      Involutive J ∧
      (∀ p : ℂ × ℂ, J (affineToCP2 p) = affineToCP2 (-p)) ∧
      (∀ (b : ℂ) (p q : CP2), CartesianProjectiveRelation b p q ↔
        CartesianProjectiveRelation b (J q) (J p)) ∧
      ∃ (X : Type) (t : TopologicalSpace X), letI := t;
        T2Space X ∧ SecondCountableTopology X ∧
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
            range (fun x => (P (π x).1, P (π x).2)) =
              derivedSet {y | y.1 ∈ range P ∧ y.2 ∈ range P ∧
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
            ∃ δ : ℝ, 0 < δ ∧ δ < D.r ∧
              ∀ x, s x ≠ 0 ∧ u x ≠ 0 ∧ D.B.μ * δ^2 ≤ ‖s x * u x‖ ∧
                (s x * u x)⁻¹ ≠ 0 ∧ ‖(s x * u x)⁻¹‖ ≤ (D.B.μ * δ^2)⁻¹ := by
  first
    | (revert cfg D T M P hP hPf hq hqo hphase hphaseN; exact @_root_.P2M_Sol_c86c02998c0e483ebb6aed30e5b37b85.solution)
    | (revert cfg D T M P hP hPf hq hqo hphase hphaseN; exact no_implicit_lambda% _root_.P2M_Sol_c86c02998c0e483ebb6aed30e5b37b85.solution)
    | (revert cfg D T M P hP hPf hq hqo hphase hphaseN; exact _root_.P2M_Sol_c86c02998c0e483ebb6aed30e5b37b85.solution)
    | (apply _root_.P2M_Sol_c86c02998c0e483ebb6aed30e5b37b85.solution <;> assumption)
    | exact _root_.P2M_Sol_c86c02998c0e483ebb6aed30e5b37b85.solution
    | (intros; apply _root_.P2M_Sol_c86c02998c0e483ebb6aed30e5b37b85.solution <;> assumption)
