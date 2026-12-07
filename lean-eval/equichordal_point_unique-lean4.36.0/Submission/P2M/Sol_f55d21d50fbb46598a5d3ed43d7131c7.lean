import Submission.P2M.Context_bd834fa819e54ac884bd91b875c358c6
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Mathlib.Tactic.LinearCombination
                                                      
                                       

open Geometry.Equichordal

theorem _root_.P2M_Sol_f55d21d50fbb46598a5d3ed43d7131c7.solution (b : ℂ) (p q : Fin 3 → ℂ) :
    CartesianHomogeneousEquationsOn b p q ↔
      CartesianHomogeneousEquationsOn (-b) q p := by
  unfold CartesianHomogeneousEquationsOn cartesianCircleForm cartesianCrossForm
  constructor <;> rintro ⟨hc, hx⟩ <;> constructor
  · linear_combination hc
  · linear_combination -hx
  · linear_combination hc
  · linear_combination -hx

