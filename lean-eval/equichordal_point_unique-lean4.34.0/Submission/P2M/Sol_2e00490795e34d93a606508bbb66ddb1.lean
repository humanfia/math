import Submission.P2M.Context_9edc7a5eeb1f47d9bb2d9c3313aabe44
import Submission.Definitions.Def_Geometry_Equichordal_Radial
import Submission.Theorems.Thm_Geometry_Equichordal_radialExit_eq_inv_gauge
                                                  
                                                                

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

theorem _root_.P2M_Sol_2e00490795e34d93a606508bbb66ddb1.solution {K : Set Plane} {P : Plane}
    
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hP : P ∈ interior K) :
    ContinuousOn (radialExit K P) (sphere (0 : Plane) 1) := by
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
  have hgauge : Continuous (gauge S) := continuous_gauge hSconv hSnhds
  have hinv : ContinuousOn (fun u : Plane => (gauge S u)⁻¹)
      (sphere (0 : Plane) 1) := by
    apply hgauge.continuousOn.inv₀
    intro u hu
    have hu0 : u ≠ 0 := by
      intro hzero
      subst u
      simp at hu
    exact ((gauge_pos hSabsorbent hSbounded).2 hu0).ne'
  apply hinv.congr
  intro u hu
  exact radialExit_eq_inv_gauge hK hconv hP hu

