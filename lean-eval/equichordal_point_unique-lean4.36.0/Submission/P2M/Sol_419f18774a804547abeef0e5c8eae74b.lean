import Submission.P2M.Context_b9d1eb15f7494dd4a373b781d45f591c
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_iff_affine
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_infinite_target_iff
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_isotropic_fiber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
                                                                         
                                                                                  
                                                                         
                               
                                       
                              
                               

open Geometry.Equichordal

theorem _root_.P2M_Sol_419f18774a804547abeef0e5c8eae74b.solution (b : ℂ) (p q : Fin 3 → ℂ) (hp2 : p 2 ≠ 0) (hq : q ≠ 0)
    (hD : (p 0 - b * p 2) ^ 2 + p 1 ^ 2 = 0)
    (hcenter : ¬ (p 0 = b * p 2 ∧ p 1 = 0)) :
    CartesianHomogeneousEquationsOn b p q ↔
      ∃ c : ℂ, c ≠ 0 ∧ q = c • ![p 0 - b * p 2, p 1, 0] := by
  have hx : p 0 - b * p 2 ≠ 0 := by
    intro hz
    have hy : p 1 = 0 := sq_eq_zero_iff.mp (by simpa [hz] using hD)
    exact hcenter ⟨sub_eq_zero.mp hz, hy⟩
  constructor
  · intro hrel
    have hq2 : q 2 = 0 := by
      by_contra hn
      have hd : (p 0 / p 2 - b) ^ 2 + (p 1 / p 2) ^ 2 = 0 := by
        field_simp [hp2]
        linear_combination hD
      have hc := ((cartesian_affine_isotropic_fiber b
        (p 0 / p 2, p 1 / p 2) (q 0 / q 2, q 1 / q 2) hd).mp
        ((cartesian_homogeneous_iff_affine b p q hp2 hn).mp hrel)).1
      apply hx
      have he := congrArg Prod.fst hc
      dsimp at he
      exact sub_eq_zero.mpr ((div_eq_iff hp2).mp he)
    obtain ⟨s, hq0, hq1, hp1⟩ :=
      (cartesian_homogeneous_infinite_target_iff b p q hp2 hq hq2).mp hrel
    refine ⟨q 0 / (p 0 - b * p 2), div_ne_zero hq0 hx, ?_⟩
    funext i
    fin_cases i
    · simp [hx]
    · change q 1 = q 0 / (p 0 - b * p 2) * p 1
      rw [hp1, hq1]
      field_simp [hx]
    · simp [hq2]
  · rintro ⟨c, _, rfl⟩
    constructor
    · dsimp [cartesianCircleForm]
      linear_combination c ^ 2 * p 2 ^ 2 * hD
    · dsimp [cartesianCrossForm]
      ring

