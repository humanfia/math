import Submission.P2M.Context_f0be2284cace45a3a7907e5d94a75d13
import Submission.Definitions.Def_Geometry_Equichordal_CenteredBoundaryOrbits
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_global_analytic_dynamics
import Submission.Theorems.Thm_Geometry_Equichordal_centeredEndpointMap_homeomorph_of_invariant
import Submission.Theorems.Thm_Geometry_Equichordal_iterate_tendsto_of_square
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_axis_formulas
import Mathlib.Tactic
                                                                  
                                                                                     
                                                                                    
                                                                  
                                                              
                                                                   
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

private theorem neg_axis (x : ℝ) : -(axisPoint x) = axisPoint (-x) := by
  ext i
  fin_cases i <;> simp [axisPoint]

 theorem _root_.P2M_Sol_c6ae6af88f614f94b7561011685e1465.solution (cfg : GeneralizedConfig) (E : AxisEndpointData cfg)
    (hcenter : E.center = 0)
    (hneg : MapsTo (fun p : Plane ↦ -p) (frontier cfg.K) (frontier cfg.K)) :
    Nonempty (CenteredBoundaryOrbitData cfg) := by
  have hL : E.left = axisPoint (-1/2) := by
    rw [E.left_eq, hcenter]
    congr 1
    norm_num
  have hR : E.right = axisPoint (1/2) := by simpa [hcenter] using E.right_eq
  have hLmem : E.left ∈ frontier cfg.K := by
    have h : E.left ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  have hRmem : E.right ∈ frontier cfg.K := by
    have h : E.right ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  have hbf {p : Plane} (hp : p ∈ frontier cfg.K) :=
    endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right hp
  obtain ⟨U, hU, hUi, hU2⟩ := centeredEndpointMap_homeomorph_of_invariant
    (fun _ hp ↦ (hbf hp).1) (fun _ hp ↦ (hbf hp).2) hneg
  obtain ⟨T, hT, hTfix, hTfwd, hTback, _hcharts⟩ :=
    normalized_boundary_global_analytic_dynamics cfg E
  have hsquare (p : frontier cfg.K) : U (U p) = T p := by
    apply Subtype.ext
    rw [hU2, hT, neg_axis]
    rfl
  have hsquareInv (p : frontier cfg.K) : U.symm (U.symm p) = T.symm p := by
    apply T.injective
    rw [T.apply_symm_apply, ← hsquare, U.apply_symm_apply, U.apply_symm_apply]
  let l : frontier cfg.K := ⟨E.left, hLmem⟩
  let r : frontier cfg.K := ⟨E.right, hRmem⟩
  have hfixL : U l = l := by
    apply Subtype.ext
    rw [hU]
    change centeredEndpointMap (axisPoint cfg.b) E.left = E.left
    rw [hL, centeredEndpointMap,
      (endpointFlip_axis_formulas (-1/2) cfg.b).2.1 (by linarith [cfg.b_pos]), neg_axis]
    congr 1
    ring
  have hfixR : U r = r := by
    apply Subtype.ext
    rw [hU]
    change centeredEndpointMap (axisPoint cfg.b) E.right = E.right
    rw [hR, centeredEndpointMap,
      (endpointFlip_axis_formulas (1/2) cfg.b).2.2 cfg.b_lt_half, neg_axis]
    congr 1
    ring
  have hfixRi : U.symm r = r := by
    apply U.injective
    rw [U.apply_symm_apply, hfixR]
  refine ⟨{
    U := U
    forward_formula := hU
    inverse_formula := hUi
    square_formula := ?_
    left_mem := hL ▸ hLmem
    right_mem := hR ▸ hRmem
    fixed_iff := ?_
    forward_limit := ?_
    backward_limit := ?_ }⟩
  · intro p
    rw [hU2, neg_axis]
    rfl
  · intro p
    constructor
    · intro hp
      have hpT : T p = p := by rw [← hsquare, hp, hp]
      simpa only [hL, hR] using (hTfix p).mp hpT
    · intro hp
      rcases hp with hp | hp
      · have heq : p = l := Subtype.ext (hp.trans hL.symm)
        rw [heq]
        exact hfixL
      · have heq : p = r := Subtype.ext (hp.trans hR.symm)
        rw [heq]
        exact hfixR
  · intro p hp
    have ht : Tendsto (fun n : ℕ ↦ (T^[n]) p) atTop (𝓝 l) := by
      apply tendsto_subtype_rng.mpr
      exact hTfwd p (by simpa only [hR] using hp)
    have hu := iterate_tendsto_of_square U T p l U.continuous.continuousAt hsquare hfixL ht
    have hu' := continuous_subtype_val.continuousAt.tendsto.comp hu
    simpa only [l, hL, Function.comp_def] using hu'
  · intro p hp
    have ht : Tendsto (fun n : ℕ ↦ (T.symm^[n]) p) atTop (𝓝 r) := by
      apply tendsto_subtype_rng.mpr
      exact hTback p (by simpa only [hL] using hp)
    have hu := iterate_tendsto_of_square U.symm T.symm p r
      U.symm.continuous.continuousAt hsquareInv hfixRi ht
    have hu' := continuous_subtype_val.continuousAt.tendsto.comp hu
    simpa only [r, hR, Function.comp_def] using hu'

