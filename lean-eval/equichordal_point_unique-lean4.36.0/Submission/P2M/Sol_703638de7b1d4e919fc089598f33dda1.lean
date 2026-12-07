import Submission.P2M.Context_01a1b84be47547e4bd9f7572a6b66f28
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Mathlib.Tactic
                                                    
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_703638de7b1d4e919fc089598f33dda1.solution :
    (∀ w : List Bool, Even (fanWordIndex 0 w)) ∧
    ∀ u v : List Bool,
      1 ≤ ‖fanHalfCenter (fanWordIndex 0 u) + fanHalfCenter (fanWordIndex 0 v)‖ := by
  have heven : ∀ w : List Bool, Even (fanWordIndex 0 w) := by
    intro w
    induction w with
    | nil => simp [fanWordIndex]
    | cons s w ih =>
      cases s
      · simpa [fanWordIndex, fanNextIndex] using ih.neg
      · simpa [fanWordIndex, fanNextIndex] using (even_two.sub ih)
  refine ⟨heven, ?_⟩
  intro u v
  obtain ⟨m, hm⟩ := heven u
  obtain ⟨n, hn⟩ := heven v
  have hsum : fanHalfCenter (fanWordIndex 0 u) + fanHalfCenter (fanWordIndex 0 v) =
      ((-1 + 2 * (m + n) : ℤ) : ℂ) := by
    simp [fanHalfCenter, hm, hn]
    push_cast
    ring
  rw [hsum, Complex.norm_intCast, ← Int.cast_abs]
  have hodd : (1 : ℤ) ≤ |(-1 + 2 * (m + n) : ℤ)| := by
    have hp := le_abs_self (-1 + 2 * (m + n))
    have hn := neg_le_abs (-1 + 2 * (m + n))
    omega
  exact_mod_cast hodd

