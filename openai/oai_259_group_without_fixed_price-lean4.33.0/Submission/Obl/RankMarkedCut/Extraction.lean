import Submission.Obl.RankMarkedCut.Complement
import Submission.Obl.RankLinearSegment.Defs

namespace Submission.Obl.RankMarkedCut

open Submission.Obl.RankMinimalGraph Submission.Obl.RankLinearSegment

variable {n : ℕ} {G : Type} [Group G]

/-- A coefficient-sensitive match with a cyclic original row interval gives
exactly the original-alphabet shortening conclusion for its outer spelling. -/
theorem segment_of_row_match (x : Fin n → G) (A : Finset (Fin n))
    (Q R T : List (Fin n × Bool))
    (hcount : 88 ≤ (Q.filter (fun u => decide (u.1 ∉ A))).length)
    (hhead : ∀ u, Q.head? = some u → u.1 ∉ A)
    (hlast : ∀ u, Q.getLast? = some u → u.1 ∉ A)
    (hR : wordValue x R = 1) (hRlen : R.length ≤ 100)
    (hRnodup : (R.map Prod.fst).Nodup)
    (hT : ∃ j, T <:+: R.rotate j)
    (hletters : (Q.filter (fun u => decide (u.1 ∉ A))) =
      (T.filter (fun u => decide (u.1 ∉ A))))
    (hvalue : wordValue x Q = wordValue x T) : Segment x A Q := by
  have hTlen : 88 ≤ T.length := by
    rw [hletters] at hcount
    exact hcount.trans (List.length_filter_le _ _)
  obtain ⟨z, hzpos, hzlen, hzval⟩ := short_complement x hR hRlen hTlen hT
  have hnd : ((Q.filter (fun u => decide (u.1 ∉ A))).map Prod.fst).Nodup := by
    rw [hletters]
    obtain ⟨j, hj⟩ := hT
    have hn : ((R.rotate j).map Prod.fst).Nodup := by
      rw [List.map_rotate]
      exact List.nodup_rotate.mpr hRnodup
    have hf : List.Sublist (T.filter (fun u => decide (u.1 ∉ A))) T := List.filter_sublist
    exact (hf.map Prod.fst).nodup ((hj.map Prod.fst).nodup hn)
  refine ⟨[], Q, [], z, by simp, hcount, hnd, hhead, hlast, hzpos, hzlen, ?_⟩
  exact hzval.trans hvalue.symm

end Submission.Obl.RankMarkedCut
