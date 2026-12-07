import Submission.P2M.Context_a849f7b6f0934739bc04a388ca90d589
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Tactic
                                                              
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_39990f8e26ec46adae10ce777f4b98bd.solution (b : ℝ) (u v : List Bool) (hv : fanWordIndex 0 v = 0) :
    fanWordIndex 0 (u ++ v) = fanWordIndex 0 u ∧
    fanWordTrace (u ++ v) = fanWordTrace u ++ fanWordTrace v ∧
    fanWordCharacteristic b (u ++ v) =
      fanWordCharacteristic b u * fanWordCharacteristic b v := by
  have hindex : ∀ u : List Bool, fanWordIndex 0 (u ++ v) = fanWordIndex 0 u := by
    intro u
    induction u with
    | nil => simpa [fanWordIndex] using hv
    | cons s u ih => simp only [List.cons_append, fanWordIndex, ih]
  have htrace : fanWordTrace (u ++ v) = fanWordTrace u ++ fanWordTrace v := by
    induction u with
    | nil => simp [fanWordTrace]
    | cons s u ih => simp [fanWordTrace, hindex, ih]
  refine ⟨hindex u, htrace, ?_⟩
  simp [fanWordCharacteristic, htrace, List.prod_append]

