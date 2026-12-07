import Submission.P2M.Sol_a81d331b054046bda83fa5fdd72eccc9
import Submission.Definitions.Def_Geometry_Equichordal_ComplexScaling
import Mathlib.Geometry.Manifold.Instances.Quotient

open Geometry.Equichordal Topology Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_scaling_quotient_analytic_inversion (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ0.ne'
    let T := ComplexScalingQuotient μ hμ0.ne'
    let ρ : ℂˣ → T := complexScalingProjection μ hμ0.ne'
    ∃ hρ : IsAddQuotientCoveringMap ρ ℤ,
      T2Space T ∧ CompactSpace T ∧ ConnectedSpace T ∧ SecondCountableTopology T ∧
      letI : ChartedSpace ℂ T :=
        hρ.isCoveringMap.isLocalHomeomorph.chartedSpace hρ.surjective
      IsManifold 𝓘(ℂ, ℂ) ω T ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ρ ∧
      (∀ e : OpenPartialHomeomorph T ℂˣ, (e.symm : ℂˣ → T) = ρ →
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source) ∧
      ∃! J : T ≃ₜ T, Involutive J ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω J ∧
        ∀ z : ℂˣ, J (ρ z) = ρ z⁻¹ := by
  first
    | (revert μ hμ0 hμ1; exact @_root_.P2M_Sol_a81d331b054046bda83fa5fdd72eccc9.solution)
    | (revert μ hμ0 hμ1; exact no_implicit_lambda% _root_.P2M_Sol_a81d331b054046bda83fa5fdd72eccc9.solution)
    | (revert μ hμ0 hμ1; exact _root_.P2M_Sol_a81d331b054046bda83fa5fdd72eccc9.solution)
    | (apply _root_.P2M_Sol_a81d331b054046bda83fa5fdd72eccc9.solution <;> assumption)
    | exact _root_.P2M_Sol_a81d331b054046bda83fa5fdd72eccc9.solution
    | (intros; apply _root_.P2M_Sol_a81d331b054046bda83fa5fdd72eccc9.solution <;> assumption)
