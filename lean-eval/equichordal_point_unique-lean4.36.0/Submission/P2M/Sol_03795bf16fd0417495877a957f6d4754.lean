import Submission.P2M.Context_aab9c421dd6e4786b666feffc4388e65
import Submission.Theorems.Thm_Geometry_Equichordal_endpointStrongPlaques_exists
import Submission.Theorems.Thm_Geometry_Equichordal_axisEndpointData_exists
import Submission.Theorems.Thm_Geometry_Equichordal_normalized_boundary_global_dynamics_of_strong_germ
import Submission.Theorems.Thm_Geometry_Equichordal_mapsTo_of_local_symmetry_and_attracting_dynamics
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_involution_geometry
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_isometry_equivariance
import Mathlib.Tactic
                                                                     
                                                                
                                                                                           
                                                                                         
                                                              
                                                                         
                                                                           
                     

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

private noncomputable def horizontalIsometry : Plane →ₗᵢ[ℝ] Plane where
  toFun := reflectHorizontal
  map_add' p q := by
    ext i
    fin_cases i <;> simp [reflectHorizontal, add_comm]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [reflectHorizontal]
  norm_map' p := by
    simp [reflectHorizontal, EuclideanSpace.norm_eq, Fin.sum_univ_two]

private theorem horizontal_axis (a : ℝ) :
    reflectHorizontal (axisPoint a) = axisPoint a := by
  ext i
  fin_cases i <;> simp [reflectHorizontal, axisPoint]

private theorem horizontal_involution (p : Plane) :
    reflectHorizontal (reflectHorizontal p) = p := by
  ext i
  fin_cases i <;> simp [reflectHorizontal]

private theorem horizontal_flip (a : ℝ) (p : Plane) :
    reflectHorizontal (endpointFlip (axisPoint a) p) =
      endpointFlip (axisPoint a) (reflectHorizontal p) := by
  have h := (endpointFlip_isometry_equivariance horizontalIsometry (axisPoint a) p).2
  change endpointFlip (reflectHorizontal (axisPoint a)) (reflectHorizontal p) =
    reflectHorizontal (endpointFlip (axisPoint a) p) at h
  rw [horizontal_axis] at h
  exact h.symm

 theorem _root_.P2M_Sol_03795bf16fd0417495877a957f6d4754.solution (cfg : GeneralizedConfig) :
    reflectHorizontal '' frontier cfg.K = frontier cfg.K := by
  obtain ⟨E⟩ := axisEndpointData_exists cfg
  obtain ⟨P⟩ := endpointStrongPlaques_exists cfg E
  obtain ⟨T, hT, _hfixed, hforward, _hbackward⟩ :=
    normalized_boundary_global_dynamics_of_strong_germ cfg E
      P.stableData P.stableRetraction P.leftCoordinate
      P.stableBoundaryGerm P.stable_real_equation
  have hL : E.left ∈ frontier cfg.K := by
    have h : E.left ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  have hR : E.right ∈ frontier cfg.K := by
    have h : E.right ∈ ({E.left, E.right} : Set Plane) := by simp
    rw [← E.frontier_axis] at h
    exact h.1
  have hbf {p : Plane} (hp : p ∈ frontier cfg.K) :=
    endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right hp
  have hbl {p : Plane} (hp : p ∈ frontier cfg.K) :=
    endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_left hp
  have hinv : ∀ q : frontier cfg.K, (T.symm q : Plane) = tdynFormula (-cfg.b) q := by
    intro q
    have hq := hT (T.symm q)
    rw [T.apply_symm_apply] at hq
    have hfirst := (endpointFlip_involution_geometry (hbf (T.symm q).2).1).2.2
    have hsecond := (endpointFlip_involution_geometry (hbl (hbf (T.symm q).2).2).1).2.2
    rw [hq]
    simpa only [tdynFormula, neg_neg, hsecond, hfirst]
  have hcomm : Function.Commute reflectHorizontal (tdynFormula (-cfg.b)) := by
    intro p
    simp only [tdynFormula, neg_neg, horizontal_flip]
  have hlocal : ∀ᶠ q in 𝓝[frontier cfg.K] E.left,
      reflectHorizontal q ∈ frontier cfg.K := by
    rcases P.stableBoundaryGerm with
      ⟨_ε, _hε, _γ, _Γ, _hγAnalytic, _hγ0, _hΓAnalytic,
        _hΓ0, _hγmap, _hreal, _hΓmap, hreflection⟩
    exact hreflection
  have hmap : MapsTo reflectHorizontal (frontier cfg.K) (frontier cfg.K) := by
    apply mapsTo_of_local_symmetry_and_attracting_dynamics (frontier cfg.K)
      T (tdynFormula (-cfg.b)) reflectHorizontal hinv hcomm
      ⟨E.left, hL⟩ ⟨E.right, hR⟩ ?_ hlocal ?_
    · intro q hq
      apply tendsto_subtype_rng.mpr
      exact hforward q (fun heq ↦ hq (Subtype.ext heq))
    · change reflectHorizontal E.right ∈ frontier cfg.K
      rw [E.right_eq, horizontal_axis, ← E.right_eq]
      exact hR
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact hmap hp
  · intro p hp
    exact ⟨reflectHorizontal p, hmap hp, horizontal_involution p⟩

