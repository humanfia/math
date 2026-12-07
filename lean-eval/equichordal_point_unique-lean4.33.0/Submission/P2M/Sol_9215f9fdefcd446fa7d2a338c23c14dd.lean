import Submission.P2M.Context_36e099d48ff14c0c80ef63999b07a8d6
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
                                                           
                               
                                       

open Geometry.Equichordal

theorem _root_.P2M_Sol_9215f9fdefcd446fa7d2a338c23c14dd.solution (b : ℂ) (p q : ℂ × ℂ)
    (hp : p.1 ≠ b) (hq : q.1 ≠ b) :
    CartesianAffineRelation b p q ↔
      (p.1 + q.1) ^ 2 * (1 + (p.2 / (p.1 - b)) ^ 2) = 1 ∧
      (q.1 - b) * (q.2 / (q.1 - b)) =
        (q.1 + b) * (p.2 / (p.1 - b)) := by
  have hp0 : p.1 - b ≠ 0 := sub_ne_zero.mpr hp
  have hq0 : q.1 - b ≠ 0 := sub_ne_zero.mpr hq
  have hcancel : (q.1 - b) * (q.2 / (q.1 - b)) = q.2 := by
    field_simp
  rw [hcancel]
  constructor
  · rintro ⟨hunit, hcross⟩
    have hqeq : q.2 = (q.1 + b) * (p.2 / (p.1 - b)) := by
      field_simp
      linear_combination hcross
    refine ⟨?_, hqeq⟩
    have hsum : p.2 + q.2 = (p.1 + q.1) * (p.2 / (p.1 - b)) := by
      rw [hqeq]
      field_simp
      ring
    rw [hsum] at hunit
    linear_combination hunit
  · rintro ⟨hunit, hqeq⟩
    have hsum : p.2 + q.2 = (p.1 + q.1) * (p.2 / (p.1 - b)) := by
      rw [hqeq]
      field_simp
      ring
    constructor
    · rw [hsum]
      linear_combination hunit
    · have hqmul : q.2 * (p.1 - b) = (q.1 + b) * p.2 := by
        rw [hqeq]
        field_simp
      linear_combination hqmul

