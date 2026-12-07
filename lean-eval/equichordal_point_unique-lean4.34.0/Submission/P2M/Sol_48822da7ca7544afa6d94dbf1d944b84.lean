import Submission.P2M.Context_31cfa437d581414293abbf27e2d78a9b
import Submission.Definitions.Def_Geometry_Equichordal_FanComposition
import Mathlib.Tactic
                                                          
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_48822da7ca7544afa6d94dbf1d944b84.solution (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (u v : List Bool) :
    (∀ p, fanWordMap b (u ++ v) p = fanWordMap b u (fanWordMap b v p)) ∧
    (∀ z, fanWordCurve b μ φ u z =
      fanWordMap b u (φ ((μ : ℂ) ^ u.length * z))) ∧
    (∀ z, fanWordCurve b μ φ (u ++ v) z =
      fanWordMap b u (fanWordCurve b μ φ v ((μ : ℂ) ^ u.length * z))) ∧
    (∀ c z : ℂ, fanWordCurve b μ (fun t => φ (c * t)) u z =
      fanWordCurve b μ φ u (c * z)) := by
  have hmap : ∀ u : List Bool, ∀ p,
      fanWordMap b (u ++ v) p = fanWordMap b u (fanWordMap b v p) := by
    intro u
    induction u with
    | nil => simp [fanWordMap]
    | cons s u ih => simpa [fanWordMap] using fun p => congrArg (fanPredecessor b s) (ih p)
  have hfactor : ∀ (φ : ℂ → ℂ × ℂ) (u : List Bool) (z : ℂ),
      fanWordCurve b μ φ u z = fanWordMap b u (φ ((μ : ℂ) ^ u.length * z)) := by
    intro φ u
    induction u with
    | nil => simp [fanWordMap, fanWordCurve]
    | cons s u ih =>
      intro z
      simp only [fanWordCurve, ih, fanWordMap, Function.comp_apply, List.length_cons]
      rw [pow_succ, mul_assoc]
  refine ⟨hmap u, hfactor φ u, ?_, ?_⟩
  · intro z
    rw [hfactor, hmap, hfactor, List.length_append, pow_add, mul_assoc]
    rw [mul_left_comm ((μ : ℂ) ^ u.length)]
  · intro c z
    rw [hfactor, hfactor]
    congr 2
    ring

