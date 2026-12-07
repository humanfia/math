import Submission.P2M.Context_133337fcf97c4044963fed50b991c460
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryKoenigsPair
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Submission.Theorems.Thm_Geometry_Equichordal_complexCenteredEndpointMap_fixed_points_multipliers
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_isOpen_analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic
                                                               
                                                    
                                                                                            
                                                                            
                                              
                                           
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Filter Topology Metric Set

theorem _root_.P2M_Sol_f6309c6a6b7245c8b66f03e863b201dc.solution (C : Set Plane) (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (B : BoundaryKoenigsPair C b) :
    let ψ := fun z : ℂ ↦ ((B.Φs z).1, (B.Φs z).2 / ((B.Φs z).1 - (b : ℂ)))
    AnalyticAt ℂ ψ 0 ∧ ψ 0 = (fanHalfCenter 0, 0) ∧ deriv ψ 0 = (0, 1) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), semiProjectivePoint (b : ℂ) (ψ z).1 (ψ z).2 = B.Φs z := by
  dsimp only
  let ψ := fun z : ℂ ↦ ((B.Φs z).1, (B.Φs z).2 / ((B.Φs z).1 - (b : ℂ)))
  have ha : AnalyticAt ℂ B.Φs 0 := B.Φs_analytic 0 (by simpa using B.ε_pos)
  have hcenter : B.Φs 0 = ((-1 / 2 : ℂ), 0) := by
    simpa [complexifyPoint, axisPoint] using B.Φs_center
  have hfst : AnalyticAt ℂ (fun z ↦ (B.Φs z).1) 0 := analyticAt_fst.comp ha
  have hsnd : AnalyticAt ℂ (fun z ↦ (B.Φs z).2) 0 := analyticAt_snd.comp ha
  have hden : (B.Φs 0).1 - (b : ℂ) ≠ 0 := by
    rw [hcenter]
    change (-1 / 2 : ℂ) - (b : ℂ) ≠ 0
    exact_mod_cast (ne_of_lt (show (-1 / 2 : ℝ) - b < 0 by linarith))
  have hψa : AnalyticAt ℂ ψ 0 := hfst.prod (hsnd.div (hfst.sub analyticAt_const) hden)
  obtain ⟨_, hA₁, _, _, _, hDf, _⟩ := complexCenteredEndpointMap_fixed_points_multipliers hb hb1
  let U := complexCenteredEndpointMap (axisPoint b)
  have hUa : AnalyticAt ℂ U (B.Φs 0) := by
    have hmem : B.Φs 0 ∈ complexEndpointFlipDomain (axisPoint b) := by
      rw [B.Φs_center]
      exact hA₁
    exact ((complexEndpointFlip_isOpen_analytic (axisPoint b)).2 _ hmem).neg
  have hDf' : fderiv ℂ U (B.Φs 0) (deriv B.Φs 0) =
      (-(deriv B.Φs 0).1, (B.μ : ℂ) * (deriv B.Φs 0).2) := by
    rw [B.Φs_center]
    simpa [B.μ_eq] using hDf (deriv B.Φs 0)
  have hL : HasDerivAt (fun z ↦ U (B.Φs z))
      (-(deriv B.Φs 0).1, (B.μ : ℂ) * (deriv B.Φs 0).2) 0 := by
    have H := hUa.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ha.differentiableAt.hasDerivAt
    rwa [hDf'] at H
  have hR : HasDerivAt (fun z : ℂ ↦ B.Φs ((B.μ : ℂ) * z))
      ((B.μ : ℂ) • deriv B.Φs 0) 0 := by
    have H : HasDerivAt B.Φs (deriv B.Φs 0) ((B.μ : ℂ) * 0) := by
      simpa using ha.differentiableAt.hasDerivAt
    simpa only [mul_one, Function.comp_def] using
      H.scomp 0 ((hasDerivAt_id (0 : ℂ)).const_mul (B.μ : ℂ))
  have heq : (fun z ↦ U (B.Φs z)) =ᶠ[𝓝 (0 : ℂ)]
      (fun z ↦ B.Φs ((B.μ : ℂ) * z)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) B.ε_pos] with z hz
    exact B.stable_equation z hz
  have hderivs := heq.deriv_eq
  rw [hL.deriv, hR.deriv] at hderivs
  have hx := congrArg Prod.fst hderivs
  change -(deriv B.Φs 0).1 = (B.μ : ℂ) * (deriv B.Φs 0).1 at hx
  have hne : (B.μ : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < B.μ + 1 by linarith [B.μ_mem.1]))
  have hxzero : (deriv B.Φs 0).1 = 0 := by
    have H : ((B.μ : ℂ) + 1) * (deriv B.Φs 0).1 = 0 := by linear_combination -hx
    exact (mul_eq_zero.mp H).resolve_left hne
  refine ⟨hψa, ?_, ?_, ?_⟩
  · simp [ψ, hcenter, fanHalfCenter]
  · apply Prod.ext
    · have H₁ : HasDerivAt (fun z ↦ (ψ z).1) (deriv ψ 0).1 0 :=
        hψa.differentiableAt.hasFDerivAt.fst.hasDerivAt
      have H₂ : HasDerivAt (fun z ↦ (B.Φs z).1) (deriv B.Φs 0).1 0 :=
        ha.differentiableAt.hasFDerivAt.fst.hasDerivAt
      exact (H₁.deriv.symm.trans H₂.deriv).trans hxzero
    · have H : HasDerivAt (fun z ↦ (ψ z).2) (deriv ψ 0).2 0 :=
        hψa.differentiableAt.hasFDerivAt.snd.hasDerivAt
      exact H.deriv.symm.trans B.Φs_normalized_jet
  · have hnevent : ∀ᶠ z in 𝓝 (0 : ℂ), (B.Φs z).1 - (b : ℂ) ≠ 0 :=
      (hfst.sub analyticAt_const).continuousAt.eventually (eventually_ne_nhds hden)
    filter_upwards [hnevent] with z hz
    apply Prod.ext
    · rfl
    · dsimp [semiProjectivePoint, ψ]
      field_simp

