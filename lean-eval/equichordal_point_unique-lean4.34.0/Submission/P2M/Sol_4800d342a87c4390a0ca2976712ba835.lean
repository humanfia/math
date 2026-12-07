import Submission.P2M.Context_9b9612e0f49c4f7b934ce84a246de6a0
import Submission.Definitions.Def_Geometry_Equichordal_Radial
                                                  

open LeanEval.Geometry.Equichordal Metric Set Topology Filter Bornology
open scoped Pointwise
open Geometry.Equichordal

theorem _root_.P2M_Sol_4800d342a87c4390a0ca2976712ba835.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P u : E} {a b : ℝ}
    
    (hu : u ∈ sphere (0 : E) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (P + a • u) (P - b • u) = a + b := by
  rw [dist_eq_norm]
  have hnorm : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  have hab : 0 ≤ a + b := add_nonneg ha hb
  convert norm_smul (a + b) u using 1
  · congr 1
    exact (by module)
  · rw [Real.norm_eq_abs, abs_of_nonneg hab, hnorm, mul_one]

