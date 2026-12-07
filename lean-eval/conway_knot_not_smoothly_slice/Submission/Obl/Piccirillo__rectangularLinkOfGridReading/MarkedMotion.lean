import Submission.Lib.GridReturnMarks
import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.VertexTransport
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.Presentations

namespace Submission.Obl.Piccirillo__rectangularLinkOfGridReading

open LeanEval.KnotTheory Set
open Submission.Lib.GridReturnMarks Submission.Lib.PolygonalMoves Submission.Lib.OrientedPolygonMoves
open Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap (loop_range)
open scoped unitInterval

variable {ι : Type} {A B : MarkedCarrier ι}

/-- The endpoint extension acts with the same clock on every loop, including the
particular times selected for the return marks. -/
theorem realize_vertex_motion (motion : VertexMotion A B) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ Matches g A B := by
  obtain ⟨n, P, len, cont, simple, disj, source, target, marks⟩ := motion
  let m (i : Fin n) := (P 0 i).vertices.length
  let (i : Fin n) : NeZero (m i) :=
    ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) (P 0 i).three_le)⟩
  have edges := edgeTransport_of_vertex_motion (m := m) P len simple disj
    (fun k => cont k.1 k.2) 0 1
  obtain ⟨g, hpl, hg⟩ := edges.loop (len 0) (len 1)
  refine ⟨g, hpl, ?_, ?_⟩
  · rw [← source, ← target, image_iUnion]
    apply iUnion_congr
    intro i
    rw [← loop_range (P 0 i), ← loop_range (P 1 i), ← range_comp]
    exact congrArg range (funext (hg i))
  · intro k
    obtain ⟨i, s, start, finish⟩ := marks k
    rw [← start, hg i s, finish]

/-- Subdivisions may change between stages. Match their common carrier and
labelled points when composing the ambient maps. -/
theorem realize_motion_chain (chain : Relation.EqvGen VertexMotion A B) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ Matches g A B := by
  induction chain with
  | rel _ _ motion => exact realize_vertex_motion motion
  | refl A => exact ⟨Homeomorph.refl R3, finitePL_refl, image_id A.carrier, fun _ => rfl⟩
  | symm A B _ ih =>
    obtain ⟨g, hpl, carrier, marks⟩ := ih
    refine ⟨g.symm, finitePL_symm hpl, ?_, fun k => g.symm_apply_eq.mpr (marks k).symm⟩
    rw [← carrier, ← image_comp]
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using image_id' A.carrier
  | trans A B C _ _ ih₁ ih₂ =>
    obtain ⟨f, hf, carrier₁, marks₁⟩ := ih₁
    obtain ⟨g, hg, carrier₂, marks₂⟩ := ih₂
    refine ⟨f.trans g, finitePL_trans hf hg, ?_, fun k => (congrArg g (marks₁ k)).trans (marks₂ k)⟩
    change (g ∘ f) '' A.carrier = C.carrier
    rw [image_comp, carrier₁, carrier₂]

end Submission.Obl.Piccirillo__rectangularLinkOfGridReading
