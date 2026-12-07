import Submission.P2M.Context_f5c6dc35ccf840dcaef58d357d028a29
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
                                                      
                                                           
                               
                                       

open Geometry.Equichordal

theorem _root_.P2M_Sol_5c9ba211cae6402586bdc6e5b83b0552.solution (b : ℂ) (p q : Fin 3 → ℂ) (hp : p 2 ≠ 0) (hq : q 2 ≠ 0) :
    CartesianHomogeneousEquationsOn b p q ↔
      CartesianAffineRelation b (p 0 / p 2, p 1 / p 2)
        (q 0 / q 2, q 1 / q 2) := by
  change (_ = 0 ∧ _ = 0) ↔ (_ = 1 ∧ _ = _)
  dsimp [cartesianCircleForm, cartesianCrossForm]
  constructor
  · rintro ⟨hc, hx⟩
    constructor
    · field_simp [hp, hq]
      linear_combination hc
    · field_simp [hp, hq]
      linear_combination hx
  · rintro ⟨hc, hx⟩
    field_simp [hp, hq] at hc hx
    constructor
    · linear_combination hc
    · linear_combination hx

