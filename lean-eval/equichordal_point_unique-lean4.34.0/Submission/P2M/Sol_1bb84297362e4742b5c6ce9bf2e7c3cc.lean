import Submission.P2M.Context_45d0ae14578a474aaae2fc0fddbc7ae6
import Submission.Definitions.Def_Geometry_Equichordal_Radial
import Submission.Theorems.Thm_Geometry_Equichordal_witness_eq_radial_exit
                                                  
                                                               

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

theorem _root_.P2M_Sol_1bb84297362e4742b5c6ce9bf2e7c3cc.solution {K : Set Plane} {P u : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) (hu : u ∈ sphere (0 : Plane) 1) :
    radialExit K P u = (gauge (-P +ᵥ K) u)⁻¹ := by
  let S : Set Plane := -P +ᵥ K
  have hSconv : Convex ℝ S := by simpa only [S] using hconv.vadd (-P)
  have hSnhds : S ∈ 𝓝 0 := by
    rw [← mem_interior_iff_mem_nhds]
    dsimp [S]
    rw [interior_vadd]
    simp [mem_vadd_set_iff_neg_vadd_mem]
    exact hP
  have hScompact : IsCompact S := by
    dsimp [S]
    change IsCompact ((fun x : Plane => -P + x) '' K)
    exact hK.image (by fun_prop)
  have hSbounded : IsVonNBounded ℝ S :=
    NormedSpace.isVonNBounded_of_isBounded ℝ hScompact.isBounded
  have hSabsorbent : Absorbent ℝ S := absorbent_nhds_zero hSnhds
  have hu0 : u ≠ 0 := by
    intro hzero
    subst u
    simp at hu
  have hgaugePos : 0 < gauge S u :=
    (gauge_pos hSabsorbent hSbounded).2 hu0
  let r : ℝ := (gauge S u)⁻¹
  have hr : 0 < r := inv_pos.mpr hgaugePos
  have hgaugeScaled : gauge S (r • u) = 1 := by
    rw [gauge_smul_of_nonneg hr.le, smul_eq_mul]
    dsimp [r]
    exact inv_mul_cancel₀ hgaugePos.ne'
  have hfrontS : r • u ∈ frontier S :=
    (gauge_eq_one_iff_mem_frontier hSconv hSnhds).mp hgaugeScaled
  have hfrontK : P + r • u ∈ frontier K := by
    dsimp [S] at hfrontS
    rw [frontier, closure_vadd, interior_vadd] at hfrontS
    change P + r • u ∈ closure K ∧ P + r • u ∉ interior K
    simpa [mem_vadd_set_iff_neg_vadd_mem] using hfrontS
  have hradial := witness_eq_radial_exit hK hconv hP hu hr hfrontK
  exact hradial.symm

