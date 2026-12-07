import Submission.P2M.Context_4546dbedeb5f40c1a3b46947b1900a02
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryKoenigsPair_fan_seed
import Submission.Theorems.Thm_Geometry_Equichordal_complexCenteredEndpointMap_analytic_signed_lift
import Submission.Theorems.Thm_Geometry_Equichordal_affine_parameter_inverse
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_slope_recurrence
import Submission.Theorems.Thm_Geometry_Equichordal_fanDirectionFunction_analytic_identities
import Mathlib.Tactic
                                                           
                                                                     
                                                                                        
                                                                 
                                                                              
                                                                                 
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_5152b55779b84b7ebe32a6c3e9d24dd6.solution (C : Set Plane) (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (B : BoundaryKoenigsPair C b) :
    ∃ r : ℝ, 0 < r ∧ r < B.ε ∧
      ∀ z ∈ ball (0 : ℂ) r,
        fanPredecessor (b : ℂ) false (boundaryFanSeed B ((B.μ : ℂ) * z)) =
          boundaryFanSeed B z := by
  let ψ := boundaryFanSeed B
  obtain ⟨hψ, hψ0, _, hphase⟩ := boundaryKoenigsPair_fan_seed C b hb hb1 B
  change AnalyticAt ℂ ψ 0 at hψ
  change ψ 0 = (fanHalfCenter 0, 0) at hψ0
  change ∀ᶠ z in 𝓝 (0 : ℂ), semiProjectivePoint (b : ℂ) (ψ z).1 (ψ z).2 = B.Φs z at hphase
  have hscale : Tendsto (fun z : ℂ => (B.μ : ℂ) * z) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun z : ℂ => (B.μ : ℂ) * z) 0 := by fun_prop
    simpa using h.tendsto
  have hc := hψ.continuousAt
  have hcs : ContinuousAt (fun z : ℂ => ψ ((B.μ : ℂ) * z)) 0 := by
    change Tendsto _ (𝓝 0) (𝓝 (ψ ((B.μ : ℂ) * 0)))
    simpa [Function.comp_def] using hc.tendsto.comp hscale
  have hx0 : (ψ 0).1 - (b : ℂ) ≠ 0 := by
    rw [hψ0]
    simp only [Prod.fst, fanHalfCenter, Int.cast_zero, add_zero]
    exact_mod_cast (show (-1 / 2 : ℝ) - b ≠ 0 by linarith)
  have hx'0 : (ψ ((B.μ : ℂ) * 0)).1 + (b : ℂ) ≠ 0 := by
    simp only [mul_zero, hψ0, Prod.fst, fanHalfCenter, Int.cast_zero, add_zero]
    exact_mod_cast (show (-1 / 2 : ℝ) + b ≠ 0 by linarith)
  have hx : ∀ᶠ z in 𝓝 (0 : ℂ), (ψ z).1 - (b : ℂ) ≠ 0 :=
    (hc.fst.sub_const _).eventually_ne hx0
  have hx' : ∀ᶠ z in 𝓝 (0 : ℂ), (ψ ((B.μ : ℂ) * z)).1 + (b : ℂ) ≠ 0 :=
    (hcs.fst.add_const _).eventually_ne hx'0
  have hw : ∀ᶠ z in 𝓝 (0 : ℂ), ‖(ψ z).2‖ < 1 :=
    hc.snd.norm.eventually (gt_mem_nhds (by simp [hψ0]))
  have hdir : ContinuousAt (fun z : ℂ => fanDirectionFunction (ψ z).2) 0 := by
    have ha := (fanDirectionFunction_analytic_identities.1 0 (by simp)).continuousAt
    have ha' : ContinuousAt fanDirectionFunction (ψ 0).2 := by simpa [hψ0] using ha
    exact ha'.comp (f := fun z : ℂ => (ψ z).2) hc.snd
  have hsign0 : (ψ 0).1 + (ψ ((B.μ : ℂ) * 0)).1 - fanDirectionFunction (ψ 0).2 ≠ 0 := by
    norm_num [hψ0, fanHalfCenter, fanDirectionFunction_analytic_identities.2.1]
  have hsign : ∀ᶠ z in 𝓝 (0 : ℂ),
      (ψ z).1 + (ψ ((B.μ : ℂ) * z)).1 - fanDirectionFunction (ψ z).2 ≠ 0 :=
    ((hc.fst.add hcs.fst).sub hdir).eventually_ne hsign0
  have hrel : ∀ z ∈ ball (0 : ℂ) B.ε,
      CartesianAffineRelation (b : ℂ) (B.Φs z) (B.Φs ((B.μ : ℂ) * z)) := by
    intro z hz
    obtain ⟨hp, _, _, _, he⟩ :=
      (complexCenteredEndpointMap_analytic_signed_lift (axisPoint b) (by simp [axisPoint])).2
        (B.Φs z) (B.Φs_maps_source hz)
    have hh := ((affine_parameter_inverse ((axisPoint b) 0 : ℂ)).1 _ hp).1
    rw [he] at hh
    change CartesianAffineRelation (((axisPoint b) 0 : ℝ) : ℂ) (B.Φs z)
      (complexCenteredEndpointMap (axisPoint b) (B.Φs z)) at hh
    rw [B.stable_equation z hz] at hh
    simpa [axisPoint] using hh
  have hfixed : ∀ᶠ z in 𝓝 (0 : ℂ),
      fanPredecessor (b : ℂ) false (ψ ((B.μ : ℂ) * z)) = ψ z := by
    filter_upwards [hphase, hscale.eventually hphase, hx, hx', hw, hsign,
      ball_mem_nhds (0 : ℂ) B.ε_pos] with z hp hq hx hx' hw hsign hz
    have hr := hrel z hz
    rw [← hp, ← hq] at hr
    obtain ⟨hwrec, s, hs⟩ :=
      (cartesian_affine_iff_slope_recurrence (b : ℂ) (ψ z).1 (ψ z).2
        (ψ ((B.μ : ℂ) * z)).1 (ψ ((B.μ : ℂ) * z)).2 hx hx' hw).1 hr
    cases s with
    | false =>
      apply Prod.ext
      · simpa [fanPredecessor, ← hwrec] using hs.symm
      · simpa [fanPredecessor] using hwrec.symm
    | true =>
      exfalso
      apply hsign
      simp only [Bool.true_eq, ite_true, one_mul] at hs
      linear_combination hs
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.1 hfixed
  refine ⟨min s (B.ε / 2), lt_min hs (by linarith [B.ε_pos]),
    lt_of_le_of_lt (min_le_right _ _) (by linarith [B.ε_pos]), ?_⟩
  intro z hz
  exact hsball (ball_subset_ball (min_le_left _ _) hz)

