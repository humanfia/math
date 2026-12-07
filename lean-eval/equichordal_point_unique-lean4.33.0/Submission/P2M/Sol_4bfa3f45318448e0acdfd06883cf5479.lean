import Submission.P2M.Context_69ccac042a074005b9ebfd841bce9b4f
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Submission.Definitions.Def_Geometry_Equichordal_VerticalReflection
import Submission.Theorems.Thm_Geometry_Equichordal_convex_frontier_arc_charts
import Submission.Theorems.Thm_Geometry_Equichordal_circleArcCharts_param_injOn
import Submission.Theorems.Thm_Geometry_Equichordal_upperCrosscut_intersects_reflection
                                                         
                                                              
                                                                   
                                                                    
                                                                            

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_4bfa3f45318448e0acdfd06883cf5479.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg)
    (hcenter : E.center ≠ 0) :
    ∃ p q : frontier cfg.K,
      0 < p.1 1 ∧ 0 < q.1 1 ∧ p.1 = reflectVertical q.1 := by
  have hleft : E.left ∈ frontier cfg.K := by
    have hm : E.left ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at hm
    exact hm.1
  have hright : E.right ∈ frontier cfg.K := by
    have hm : E.right ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at hm
    exact hm.1
  let p : frontier cfg.K := ⟨E.left, hleft⟩
  let q : frontier cfg.K := ⟨E.right, hright⟩
  have hc := abs_lt.mp E.center_bound
  have hcoord (x : ℝ) : (axisPoint x) 0 = x := by simp [axisPoint]
  have hp : p.1 0 < cfg.b := by
    change E.left 0 < cfg.b
    rw [E.left_eq, hcoord]
    linarith [cfg.b_pos]
  have hq : cfg.b < q.1 0 := by
    change cfg.b < E.right 0
    rw [E.right_eq, hcoord]
    linarith [cfg.b_pos]
  have haxis : ∀ x : frontier cfg.K, x.1 1 = 0 ↔ x = p ∨ x = q := by
    intro x
    constructor
    · intro hx
      have hm : x.1 ∈ frontier cfg.K ∩ {z | z 1 = 0} := ⟨x.2, hx⟩
      rw [E.frontier_axis] at hm
      rcases hm with hm | hm
      · exact Or.inl (Subtype.ext hm)
      · exact Or.inr (Subtype.ext hm)
    · rintro (rfl | rfl)
      · change E.left 1 = 0
        rw [E.left_eq]
        simp [axisPoint]
      · change E.right 1 = 0
        rw [E.right_eq]
        simp [axisPoint]
  obtain ⟨A, hA⟩ := convex_frontier_arc_charts cfg.K cfg.compact_K cfg.convex_K
    cfg.b cfg.chord_right.1 p q hp hq haxis
  have hpos (t : Ioo (0 : ℝ) 1) : 0 < (A.param false t.1).1 1 := by
    have hm : A.param false t.1 ∈ A.arc false := by
      rw [A.param_eq false t]
      exact (A.arcEquiv false t).2
    simpa using (hA false (A.param false t.1)).mp hm
  have him (X : Plane) : (planeComplexIso X).im = X 1 := by
    simp [planeComplexIso]
  let α : UpperCrosscut := {
    path := ⟨fun t => planeComplexIso (A.param false t.1).1,
      planeComplexIso.continuous.comp (continuous_subtype_val.comp
        ((A.continuous_param false).comp continuous_subtype_val))⟩
    injective := by
      intro s t hst
      apply Subtype.ext
      apply circleArcCharts_param_injOn A false s.2 t.2
      apply Subtype.ext
      exact planeComplexIso.injective hst
    left := E.center - 1 / 2
    right := E.center + 1 / 2
    left_lt_right := by linarith
    endpoint_zero := by
      change planeComplexIso (A.param false 0).1 = (E.center - 1 / 2 : ℝ)
      rw [A.param_zero]
      change planeComplexIso E.left = (E.center - 1 / 2 : ℝ)
      rw [E.left_eq]
      apply Complex.ext <;> simp [planeComplexIso, axisPoint]
    endpoint_one := by
      change planeComplexIso (A.param false 1).1 = (E.center + 1 / 2 : ℝ)
      rw [A.param_one]
      change planeComplexIso E.right = (E.center + 1 / 2 : ℝ)
      rw [E.right_eq]
      apply Complex.ext <;> simp [planeComplexIso, axisPoint]
    interior_upper := by
      intro t
      change 0 < (planeComplexIso (A.param false t.1).1).im
      rw [him]
      exact hpos t }
  have hl : α.left < 0 := by dsimp [α]; linarith [cfg.b_pos]
  have hr : 0 < α.right := by dsimp [α]; linarith [cfg.b_pos]
  have hsum : α.left + α.right ≠ 0 := by
    dsimp [α]
    intro hz
    apply hcenter
    linarith
  obtain ⟨s, t, hst⟩ := upperCrosscut_intersects_reflection α hl hr hsum
  refine ⟨A.param false s.1, A.param false t.1, hpos s, hpos t, ?_⟩
  have href (X : Plane) : planeComplexIso (reflectVertical X) =
      -star (planeComplexIso X) := by
    apply Complex.ext <;>
      simp [planeComplexIso, reflectVertical, verticalReflection,
        LinearIsometryEquiv.piLpCongrRight_apply, Complex.star_def]
  apply planeComplexIso.injective
  rw [href]
  exact hst

