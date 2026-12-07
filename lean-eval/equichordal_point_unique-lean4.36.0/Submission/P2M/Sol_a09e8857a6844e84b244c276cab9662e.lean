import Submission.P2M.Context_8a4c2c35c6d64112b69dc4c3ba03edaa
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Tactic
                                                              
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_a09e8857a6844e84b244c276cab9662e.solution :
    (∀ w : List Bool, w.count true ≤ 2 * (fanWordActiveTrace w).length + 1 ∧
      (fanWordIndex 0 w = 0 → w.count true ≤ 2 * (fanWordActiveTrace w).length)) ∧
    (∀ u v : List Bool, (fanWordActiveTrace v).length ≤ (fanWordActiveTrace (u ++ v)).length) ∧
    (∀ (u v : List Bool) (N : ℕ), fanWordIndex 0 v ≠ 0 →
      N ≤ (fanWordActiveTrace (u ++ List.replicate N false ++ v)).length) := by
  have hstep : ∀ (s : Bool) (w : List Bool),
      (fanWordActiveTrace w).length ≤ (fanWordActiveTrace (s :: w)).length := by
    intro s w
    by_cases hz : fanWordIndex 0 w = 0 <;>
      simp [fanWordActiveTrace, fanWordTrace, hz]
  have happend : ∀ u v : List Bool,
      (fanWordActiveTrace v).length ≤ (fanWordActiveTrace (u ++ v)).length := by
    intro u v
    induction u with
    | nil => exact le_rfl
    | cons s u ih => exact ih.trans (hstep s (u ++ v))
  have hcount : ∀ w : List Bool, w.count true ≤ 2 * (fanWordActiveTrace w).length + 1 ∧
      (fanWordIndex 0 w = 0 → w.count true ≤ 2 * (fanWordActiveTrace w).length) := by
    intro w
    induction w with
    | nil => simp [fanWordIndex, fanWordActiveTrace, fanWordTrace]
    | cons s w ih =>
      by_cases hz : fanWordIndex 0 w = 0
      · have ht : fanWordActiveTrace (s :: w) = fanWordActiveTrace w := by
          simp [fanWordActiveTrace, fanWordTrace, hz]
        have hi := ih.2 hz
        cases s <;> simp [fanWordIndex, fanNextIndex, hz, ht] <;> omega
      · have ht : fanWordActiveTrace (s :: w) = fanWordIndex 0 w :: fanWordActiveTrace w := by
          simp [fanWordActiveTrace, fanWordTrace, hz]
        cases s <;> simp [ht] <;> omega
  have hrun : ∀ (v : List Bool) (N : ℕ), fanWordIndex 0 v ≠ 0 →
      fanWordIndex 0 (List.replicate N false ++ v) ≠ 0 ∧
      N ≤ (fanWordActiveTrace (List.replicate N false ++ v)).length := by
    intro v N hv
    induction N with
    | zero => exact ⟨hv, Nat.zero_le _⟩
    | succ N ih =>
      constructor
      · simpa [List.replicate_succ, fanWordIndex, fanNextIndex] using ih.1
      · have ht : fanWordActiveTrace (List.replicate (N + 1) false ++ v) =
            fanWordIndex 0 (List.replicate N false ++ v) ::
              fanWordActiveTrace (List.replicate N false ++ v) := by
          simp [List.replicate_succ, fanWordActiveTrace, fanWordTrace, ih.1]
        rw [ht, List.length_cons]
        omega
  refine ⟨hcount, happend, ?_⟩
  intro u v N hv
  simpa only [List.append_assoc] using (hrun v N hv).2.trans
    (happend u (List.replicate N false ++ v))

