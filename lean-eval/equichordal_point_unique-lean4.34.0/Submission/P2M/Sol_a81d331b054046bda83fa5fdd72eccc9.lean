import Submission.P2M.Context_396f66bea029408a97c4d098959b1d56
import Submission.Theorems.Thm_Geometry_Equichordal_complex_scaling_quotient_geometry
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_cyclic_quotient_reversal
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_manifold_quotient_of_analytic_action
                                                                          
                                                                          
                                                                                      

open Geometry.Equichordal Topology Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_a81d331b054046bda83fa5fdd72eccc9.solution (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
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
  letI : AddAction ℤ ℂˣ := complexScalingAction μ hμ0.ne'
  let T := ComplexScalingQuotient μ hμ0.ne'
  let ρ : ℂˣ → T := complexScalingProjection μ hμ0.ne'
  obtain ⟨hact, hρ, hT2, hcomp, hconn, _⟩ := complex_scaling_quotient_geometry μ hμ0 hμ1
  letI : SecondCountableTopology ℂˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have hcount : SecondCountableTopology T :=
    hρ.toIsQuotientMap.secondCountableTopology hρ.isCoveringMap.isOpenMap
  letI : ChartedSpace ℂ T :=
    hρ.isCoveringMap.isLocalHomeomorph.chartedSpace hρ.surjective
  obtain ⟨hman, hρa, hρinv⟩ := analytic_manifold_quotient_of_analytic_action ρ hρ hact
  let R : ℂˣ ≃ₜ ℂˣ := Homeomorph.inv ℂˣ
  have hRa : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω R := contMDiff_inv 𝓘(ℂ, ℂ) ω
  have hrev (z : ℂˣ) : R ((1 : ℤ) +ᵥ z) = (-1 : ℤ) +ᵥ R z := by
    change ((Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ0.ne')) ^ (1 : ℤ) * z)⁻¹ =
      (Units.mk0 (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ0.ne')) ^ (-1 : ℤ) * z⁻¹
    simp [mul_comm]
  obtain ⟨_, J, ⟨hJi, hJa, _hJia, hJρ⟩, _⟩ :=
    analytic_cyclic_quotient_reversal ρ hρ hact R inv_inv hRa hrev
  refine ⟨hρ, hT2, hcomp, hconn, hcount, hman, hρa, hρinv,
    J, ⟨hJi, hJa, hJρ⟩, ?_⟩
  intro J' hJ'
  apply Homeomorph.ext
  intro t
  obtain ⟨z, rfl⟩ := hρ.surjective t
  exact (hJ'.2.2 z).trans (hJρ z).symm

