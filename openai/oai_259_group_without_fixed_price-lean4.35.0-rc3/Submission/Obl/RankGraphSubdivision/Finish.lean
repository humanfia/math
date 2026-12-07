import Submission.Obl.RankGraphSubdivision.Reindex

namespace Submission.Obl.RankGraphSubdivision

open Submission.Obl.RankMinimalGraph

noncomputable section

variable {α G : Type} [Group G]

/-- Relate the raw finite-graph fields to the accepted marked-graph interface. -/
theorem ofFin_admissible {v m k : ℕ} (x : α → G)
    (s t : Fin m → Fin v) (w : Fin m → List (α × Bool)) (p : Fin v)
    (hc : ∀ a b : Fin v,
      Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b)
    (hr : m + 1 ≤ v + k)
    (hv : ∀ g : G, ∃ P : List (Fin m × Bool),
      List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1)
        ([(p, p)] ++ P.map (fun d =>
          if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(p, p)]) ∧
      wordValue x ((P.map (fun d => if d.2 then w d.1 else inverseWord (w d.1))).flatten) = g) :
    (Graph.ofFin s t w p).Admissible x k := by
  rw [Graph.admissible_iff]
  refine ⟨hc, by simpa using hr, ?_⟩
  intro g
  obtain ⟨P, hP, hg⟩ := hv g
  refine ⟨P, ?_, hg⟩
  exact (Graph.trace_iff (Graph.ofFin s t w p) p p P).mpr hP

end
end Submission.Obl.RankGraphSubdivision
