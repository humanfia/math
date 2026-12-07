import Submission.P2M.Context_9bd833d8492f4374b9c7a569f24f5733
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
                                                      
                               
                                       
                              
                               

open Geometry.Equichordal

theorem _root_.P2M_Sol_35eb284246ae464889a47aed585b7050.solution (b : ℂ) (p q : Fin 3 → ℂ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hp2 : p 2 = 0) (hq2 : q 2 = 0) :
    CartesianHomogeneousEquationsOn b p q ↔
      ∃ c : ℂ, c ≠ 0 ∧ q = c • p := by
  constructor
  · rintro ⟨_, hx⟩
    dsimp [cartesianCrossForm] at hx
    rw [hp2, hq2] at hx
    have hdet : p 0 * q 1 = p 1 * q 0 := by linear_combination hx
    by_cases hp0 : p 0 = 0
    · have hp1 : p 1 ≠ 0 := by
        intro hy
        apply hp
        funext i
        fin_cases i <;> simp [hp0, hy, hp2]
      have hq0 : q 0 = 0 := by simpa [hp0, hp1] using hdet.symm
      have hq1 : q 1 ≠ 0 := by
        intro hy
        apply hq
        funext i
        fin_cases i <;> simp [hq0, hy, hq2]
      refine ⟨q 1 / p 1, div_ne_zero hq1 hp1, ?_⟩
      funext i
      fin_cases i <;> simp [hp0, hq0, hp2, hq2, hp1]
    · have hq0 : q 0 ≠ 0 := by
        intro hz
        have hy : q 1 = 0 := by simpa [hz, hp0] using hdet
        apply hq
        funext i
        fin_cases i <;> simp [hz, hy, hq2]
      refine ⟨q 0 / p 0, div_ne_zero hq0 hp0, ?_⟩
      funext i
      fin_cases i
      · simp [hp0]
      · change q 1 = q 0 / p 0 * p 1
        field_simp [hp0]
        linear_combination hdet
      · simp [hp2, hq2]
  · rintro ⟨c, _, rfl⟩
    constructor
    · simp [cartesianCircleForm, hp2]
    · simp [cartesianCrossForm, hp2]
      ring

