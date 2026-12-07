import Submission.P2M.Context_deff1da435394729ae4d333beb20312b
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Mathlib.Tactic
                                                              
                     

open Geometry.Equichordal

/- Each nonzero target pays for an index change of at most two. -/
theorem _root_.P2M_Sol_362733852748493797c69df0869d3d75.solution (w : List Bool) :
    (fanWordIndex 0 w).natAbs ≤ 2 * ((fanWordActiveTrace w).length + 1) ∧
    ∀ k ∈ fanWordActiveTrace w,
      k.natAbs ≤ 2 * (fanWordActiveTrace w).length ∧ k ≠ 0 := by
  induction w with
  | nil => simp [fanWordIndex, fanWordActiveTrace, fanWordTrace]
  | cons s w ih =>
    have hstep : (fanWordIndex 0 (s :: w)).natAbs ≤
        2 + (fanWordIndex 0 w).natAbs := by
      cases s
      · simp [fanWordIndex, fanNextIndex]
      · simpa [fanWordIndex, fanNextIndex] using
          Int.natAbs_sub_le 2 (fanWordIndex 0 w)
    by_cases hzero : fanWordIndex 0 w = 0
    · have htrace : fanWordActiveTrace (s :: w) = fanWordActiveTrace w := by
        simp [fanWordActiveTrace, fanWordTrace, hzero]
      rw [htrace]
      constructor
      · rw [hzero] at hstep
        simp only [Int.natAbs_zero, add_zero] at hstep
        omega
      · exact ih.2
    · have htrace : fanWordActiveTrace (s :: w) =
          fanWordIndex 0 w :: fanWordActiveTrace w := by
        simp [fanWordActiveTrace, fanWordTrace, hzero]
      rw [htrace]
      simp only [List.length_cons, List.mem_cons]
      constructor
      · omega
      · intro k hk
        rcases hk with rfl | hk
        · exact ⟨ih.1, hzero⟩
        · obtain ⟨hkbound, hkzero⟩ := ih.2 k hk
          exact ⟨by omega, hkzero⟩

