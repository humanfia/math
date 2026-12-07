import Submission.P2M.Sol_598afc564e704a4a964d8c7c39673efb
import Submission.Definitions.Def_Geometry_Equichordal_ComplexScaling
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Topology Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.reciprocal_scaling_quotient_coordinates {X Q : Type*} [TopologicalSpace X] [TopologicalSpace Q]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] [AddAction ℤ X]
    (q : X → Q) (hq : IsAddQuotientCoveringMap q ℤ)
    (hact : ∀ n : ℤ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : X => n +ᵥ x))
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (s u : X → ℂˣ)
    (hsa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω s)
    (hua : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u)
    (hscale : ∀ (n : ℤ) x,
      (s (n +ᵥ x) : ℂ) = (μ : ℂ)^n * (s x : ℂ) ∧
      (u (n +ᵥ x) : ℂ) = (μ : ℂ)^(-n) * (u x : ℂ)) :
    letI : ChartedSpace ℂ Q :=
      hq.isCoveringMap.isLocalHomeomorph.chartedSpace hq.surjective
    letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ0.ne'
    let T := ComplexScalingQuotient μ hμ0.ne'
    let ρ : ℂˣ → T := complexScalingProjection μ hμ0.ne'
    ∃ hρ : IsAddQuotientCoveringMap ρ ℤ,
      T2Space T ∧ CompactSpace T ∧ ConnectedSpace T ∧ SecondCountableTopology T ∧
      letI : ChartedSpace ℂ T :=
        hρ.isCoveringMap.isLocalHomeomorph.chartedSpace hρ.surjective
      IsManifold 𝓘(ℂ, ℂ) ω Q ∧ IsManifold 𝓘(ℂ, ℂ) ω T ∧
      ∃ (J : T ≃ₜ T) (τs τu : Q → T),
        Involutive J ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω J ∧
        (∀ z : ℂˣ, J (ρ z) = ρ z⁻¹) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τs ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τu ∧
        (∀ x, τs (q x) = ρ (s x) ∧ τu (q x) = ρ (u x)) ∧
        (IsLocalHomeomorph τs ↔ IsLocalHomeomorph s) ∧
        (IsLocalHomeomorph τu ↔ IsLocalHomeomorph u) ∧
        (IsProperMap τs ↔ CompactSpace Q) ∧
        (IsProperMap τu ↔ CompactSpace Q) ∧
        (∃ e : X ≃ₜ {v : Q × ℂˣ // τs v.1 = ρ v.2},
          ∀ x, (e x).val = (q x, s x)) ∧
        (∃ e : X ≃ₜ {v : Q × ℂˣ // J (τu v.1) = ρ v.2},
          ∀ x, (e x).val = (q x, (u x)⁻¹)) ∧
        (∀ (R : X → X) (r : Q → Q),
          (∀ x, r (q x) = q (R x)) →
          (∀ x, s (R x) = u x ∧ u (R x) = s x) →
          ∀ y, τs (r y) = τu y ∧ τu (r y) = τs y) ∧
        ∀ f g : Q → T,
          (∀ x, f (q x) = ρ (s x) ∧ g (q x) = ρ (u x)) →
          f = τs ∧ g = τu := by
  first
    | (revert X Q q hq hact μ hμ0 hμ1 s u hsa hua hscale; exact @_root_.P2M_Sol_598afc564e704a4a964d8c7c39673efb.solution)
    | (revert X Q q hq hact μ hμ0 hμ1 s u hsa hua hscale; exact no_implicit_lambda% _root_.P2M_Sol_598afc564e704a4a964d8c7c39673efb.solution)
    | (revert X Q q hq hact μ hμ0 hμ1 s u hsa hua hscale; exact _root_.P2M_Sol_598afc564e704a4a964d8c7c39673efb.solution)
    | (apply _root_.P2M_Sol_598afc564e704a4a964d8c7c39673efb.solution <;> assumption)
    | exact _root_.P2M_Sol_598afc564e704a4a964d8c7c39673efb.solution
    | (intros; apply _root_.P2M_Sol_598afc564e704a4a964d8c7c39673efb.solution <;> assumption)
