import Submission.P2M.Context_9911081f365249b094390904dbbe61eb
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Mathlib.Tactic
                                                                             
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_213bedd75c2d4a2a94714c7986bd67f1.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) (w : List Bool) :
    (fanWordIndex 0 w = 0 ∧ fanWordCharacteristic b w = 1) ↔
      w = List.replicate w.length false := by
  have hforward : ∀ w : List Bool,
      fanWordIndex 0 w = 0 → fanWordActiveTrace w = [] →
      w = List.replicate w.length false := by
    intro w
    induction w with
    | nil => simp
    | cons s w ih =>
      intro hi ht
      have hw0 : fanWordIndex 0 w = 0 := by
        by_contra hn
        simp [fanWordActiveTrace, fanWordTrace, hn] at ht
      have hwt : fanWordActiveTrace w = [] := by
        simpa [fanWordActiveTrace, fanWordTrace, hw0] using ht
      have hs : s = false := by
        cases s
        · rfl
        · simp [fanWordIndex, fanNextIndex, hw0] at hi
      subst s
      simp only [List.length_cons, List.replicate_succ]
      rw [← ih hw0 hwt]
  have hreplicate : ∀ n : ℕ,
      fanWordIndex 0 (List.replicate n false) = 0 ∧
      fanWordActiveTrace (List.replicate n false) = [] := by
    intro n
    induction n with
    | zero => simp [fanWordIndex, fanWordActiveTrace, fanWordTrace]
    | succ n ih =>
      constructor
      · simp [List.replicate_succ, fanWordIndex, fanNextIndex, ih.1]
      · simpa [List.replicate_succ, fanWordActiveTrace, fanWordTrace, ih.1] using ih.2
  have hchar := (fanWordCharacteristic_product_bounds b hb hb1).2.2 w |>.2.2.2
  constructor
  · rintro ⟨hi, hc⟩
    exact hforward w hi (hchar.mp hc)
  · intro hw
    have ht := hreplicate w.length
    rw [← hw] at ht
    exact ⟨ht.1, hchar.mpr ht.2⟩

