import Submission.P2M.Context_1253fa3e561649fa81f2977c69d65920
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic
                                                    
                                     
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_7ad9ea06d3504150a860af952d3c03b4.solution (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (w : List Bool) (n : ℕ) :
    (∀ z : ℂ, fanWordCurve b μ φ (List.replicate n false ++ w) z =
      (fanPredecessor b false)^[n] (fanWordCurve b μ φ w ((μ : ℂ) ^ n * z))) ∧
    (fanWordIndex 0 w = 0 → fanWordIndex 0 (List.replicate n false ++ w) = 0) := by
  induction n with
  | zero => simp [fanWordCurve]
  | succ n ih =>
    constructor
    · intro z
      simp only [List.replicate_succ, List.cons_append, fanWordCurve]
      rw [ih.1, Function.iterate_succ_apply']
      congr 2
      rw [pow_succ, mul_assoc]
    · intro hw
      simp [List.replicate_succ, fanWordIndex, fanNextIndex, ih.2 hw]

