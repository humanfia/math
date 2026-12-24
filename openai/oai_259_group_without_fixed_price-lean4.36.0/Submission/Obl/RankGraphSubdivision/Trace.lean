import Submission.Obl.RankMinimalGraph.Encoding

namespace Submission.Obl.RankGraphSubdivision

open Submission.Obl.RankMinimalGraph

noncomputable section

variable {α : Type}

theorem trace_ofFn (H : Graph α) {N : ℕ} (d : Fin N → H.E × Bool)
    (a : ℕ → H.V)
    (hs : ∀ i, H.dartStart (d i) = a i.val)
    (ht : ∀ i, H.dartEnd (d i) = a (i.val + 1)) :
    H.Trace (a 0) (List.ofFn d) (a N) := by
  induction N generalizing a with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, Graph.trace_cons]
    refine ⟨(hs 0).symm, ?_⟩
    rw [ht 0]
    exact ih (fun i => d i.succ) (fun j => a (j + 1))
      (fun i => hs i.succ) (fun i => by simpa [Nat.add_assoc] using ht i.succ)

theorem trace_map {H K : Graph α} (f : H.V → K.V) (g : H.E → K.E)
    (hs : ∀ e, K.s (g e) = f (H.s e))
    (ht : ∀ e, K.t (g e) = f (H.t e))
    {a b : H.V} {P : List (H.E × Bool)} (h : H.Trace a P b) :
    K.Trace (f a) (P.map (fun d => (g d.1, d.2))) (f b) := by
  have hstart (d : H.E × Bool) :
      K.dartStart (g d.1, d.2) = f (H.dartStart d) := by
    rcases d with ⟨e,b⟩
    cases b <;> simp [Graph.dartStart, hs, ht]
  have hend (d : H.E × Bool) :
      K.dartEnd (g d.1, d.2) = f (H.dartEnd d) := by
    rcases d with ⟨e,b⟩
    cases b <;> simp [Graph.dartEnd, hs, ht]
  induction P generalizing a with
  | nil => simpa using congrArg f ((Graph.trace_nil ..).mp h)
  | cons d P ih =>
    obtain ⟨ha,hP⟩ := (Graph.trace_cons ..).mp h
    simp only [List.map_cons, Graph.trace_cons, hstart, hend]
    exact ⟨congrArg f ha, ih hP⟩

end
end Submission.Obl.RankGraphSubdivision
