import Submission.P2M.Context_56c57a88a18044718ef95249ee1556f9
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Submission.Theorems.Thm_Geometry_Equichordal_fanDirectionFunction_analytic_identities
import Mathlib.Tactic
                                                           
                                                                                 
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_fae69f87ce21479b82180f117a9e615d.solution (b x w x' w' : ℂ) (hx : x - b ≠ 0)
    (hx' : x' + b ≠ 0) (hw : ‖w‖ < 1) :
    CartesianAffineRelation b (semiProjectivePoint b x w)
      (semiProjectivePoint b x' w') ↔
      w = fanSlopeTransfer b x' * w' ∧
        ∃ s : Bool,
          x = -x' + (if s then 1 else -1) * fanDirectionFunction w := by
  have hA := fanDirectionFunction_analytic_identities.2.2.2.2 w hw
  have hbase : 1 + w ^ 2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hA
    exact zero_ne_one hA
  constructor
  · rintro ⟨hunit, hdet⟩
    change (x + x') ^ 2 + ((x - b) * w + (x' - b) * w') ^ 2 = 1 at hunit
    change x * ((x' - b) * w') - ((x - b) * w) * x' =
      b * ((x - b) * w + (x' - b) * w') at hdet
    have hwrel : (x' - b) * w' = (x' + b) * w := by
      apply mul_left_cancel₀ hx
      linear_combination hdet
    have hslope : w = fanSlopeTransfer b x' * w' := by
      apply mul_left_cancel₀ hx'
      calc
        (x' + b) * w = (x' - b) * w' := hwrel.symm
        _ = (x' + b) * (fanSlopeTransfer b x' * w') := by
          unfold fanSlopeTransfer
          field_simp
    have hsum : (x - b) * w + (x' - b) * w' = (x + x') * w := by
      linear_combination hwrel
    rw [hsum] at hunit
    have hnorm : (x + x') ^ 2 * (1 + w ^ 2) = 1 := by
      linear_combination hunit
    have hsq : (x + x') ^ 2 = fanDirectionFunction w ^ 2 :=
      mul_right_cancel₀ hbase (hnorm.trans hA.symm)
    refine ⟨hslope, ?_⟩
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
    · refine ⟨true, ?_⟩
      simp only [ite_true, one_mul]
      linear_combination h
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ite_false, neg_one_mul]
      linear_combination h
  · rintro ⟨hslope, s, hsign⟩
    have hwrel : (x' - b) * w' = (x' + b) * w := by
      rw [hslope]
      unfold fanSlopeTransfer
      field_simp
    have hsum : (x - b) * w + (x' - b) * w' = (x + x') * w := by
      linear_combination hwrel
    constructor
    · change (x + x') ^ 2 + ((x - b) * w + (x' - b) * w') ^ 2 = 1
      rw [hsum]
      calc
        _ = (x + x') ^ 2 * (1 + w ^ 2) := by ring
        _ = 1 := by
          rw [hsign]
          cases s <;> simpa using hA
    · change x * ((x' - b) * w') - ((x - b) * w) * x' =
        b * ((x - b) * w + (x' - b) * w')
      linear_combination (x - b) * hwrel

