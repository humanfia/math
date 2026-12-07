import Submission.Lib.KirbyIsotopy

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open LeanEval.KnotTheory Set
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles
open Submission.Lib.KirbyIsotopy (isotopy_relative_loops)

theorem valid_swap {r b g : Loop} (h : Diagram.Valid ⟨r, b, g⟩) :
    Diagram.Valid ⟨r, g, b⟩ := by
  obtain ⟨hr, hb, hg, rb, rg, bg⟩ := h
  exact ⟨hr, hg, hb, rg, rb, bg.symm⟩

theorem isotopy_along_tail {A : Set R3} {p q : Loop}
    (hp : Set.UnorientedTopAmbIsotopic A (loopImage p))
    (tail : Relation.ReflTransGen (fun x y : Loop => IsotopyStep x y ∅ ∧ Simple y) p q) :
    Set.UnorientedTopAmbIsotopic A (loopImage q) := by
  induction tail with
  | refl => exact hp
  | tail _ step ih =>
      have empty : locus ([] : Loop) ∪ locus [] = ∅ := by
        simp [locus, carrier, edges]
      obtain ⟨Φ, moved, _⟩ := isotopy_relative_loops _ _ [] [] (empty ▸ step.1)
      obtain ⟨Ψ, previous⟩ := ih
      refine ⟨compIsotopy Φ Ψ, ?_⟩
      change (Φ.H 1 ∘ Ψ.H 1) '' A = _
      rw [image_comp, previous, moved]

end Submission.Obl.Piccirillo__traceOfKirbyReductions
