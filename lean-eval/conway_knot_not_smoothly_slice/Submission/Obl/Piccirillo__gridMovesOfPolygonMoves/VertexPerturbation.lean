import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightChambers
import Submission.Lib.RelativeGraphBraiding.GraphPerturbation

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame

open LeanEval.KnotTheory Set AffineMap Function
open Submission.Lib.RelativeGraphBraiding.GraphPerturbation

variable {V : Type*} (A : SliceFrame V)

theorem injective_pos : Injective A.pos := by
  let z : Ico (0:ℝ) 1 := ⟨0,by norm_num⟩
  intro v w eq
  have same := A.embedded (a₁ := (v,z)) (a₂ := (w,z)) (by simp [z,eq])
  exact congrArg Prod.fst same

private theorem shared_endpoint {v w : V} (ne : v ≠ w) {p : R3}
    (hp : p ∈ segment ℝ (A.pos v) (A.pos (A.cycle.next v)) ∩
      segment ℝ (A.pos w) (A.pos (A.cycle.next w))) :
    (A.cycle.next v = w ∧ p = A.pos w) ∨ (A.cycle.next w = v ∧ p = A.pos v) := by
  simp only [Set.mem_inter_iff, segment_eq_image_lineMap] at hp
  obtain ⟨⟨s,hs,sp⟩,⟨t,ht,tp⟩⟩ := hp
  let z : Ico (0:ℝ) 1 := ⟨0,by norm_num⟩
  rcases hs.2.lt_or_eq with shy|rfl
  · let a : Ico (0:ℝ) 1 := ⟨s,hs.1,shy⟩
    rcases ht.2.lt_or_eq with thy|rfl
    · let b : Ico (0:ℝ) 1 := ⟨t,ht.1,thy⟩
      exact (ne (congrArg Prod.fst (A.embedded (a₁ := (v,a)) (a₂ := (w,b)) (sp.trans tp.symm)))).elim
    · rw [lineMap_apply_one] at tp
      have hit := A.embedded (a₁ := (v,a)) (a₂ := (A.cycle.next w,z))
        (by simpa [a,z] using sp.trans tp.symm)
      have e : A.cycle.next w = v := (congrArg Prod.fst hit).symm
      exact .inr ⟨e,e ▸ tp.symm⟩
  · rw [lineMap_apply_one] at sp
    rcases ht.2.lt_or_eq with thy|rfl
    · let b : Ico (0:ℝ) 1 := ⟨t,ht.1,thy⟩
      have hit := A.embedded (a₁ := (A.cycle.next v,z)) (a₂ := (w,b))
        (by simpa [b,z] using sp.trans tp.symm)
      have e : A.cycle.next v = w := congrArg Prod.fst hit
      exact .inl ⟨e,e ▸ sp.symm⟩
    · rw [lineMap_apply_one] at tp
      exact (ne (A.cycle.next.injective (A.injective_pos (sp.trans tp.symm)))).elim

theorem embeddedEdges : EmbeddedEdges A.pos (A.pos ∘ A.cycle.next) where
  nondegenerate v := fun eq => A.cycle.sloped v (congrArg A.cycle.level (A.injective_pos eq).symm)
  distinct v w ne p hp q hq := by
    rcases A.shared_endpoint ne hp with ⟨e,ep⟩|⟨e,ep⟩ <;>
      rcases A.shared_endpoint ne hq with ⟨f,fp⟩|⟨f,fp⟩
    · exact ep.trans fp.symm
    · exact (A.cycle.long v ((congrArg A.cycle.next e).trans f)).elim
    · exact (A.cycle.long w ((congrArg A.cycle.next e).trans f)).elim
    · exact ep.trans fp.symm
  endpoints v w ne p hp := by
    rcases A.shared_endpoint ne hp with ⟨e,ep⟩|⟨e,ep⟩
    · exact ⟨.inr (by simpa [e] using ep),.inl ep⟩
    · exact ⟨.inl ep,.inr (by simpa [e] using ep)⟩

/-- A whole small straight-line perturbation of the labeled vertices stays
embedded, including at vertices with collinear incoming and outgoing edges. -/
theorem perturbation_radius [Finite V] :
    ∃ ε > (0:ℝ), ∀ (d : V → R3), (∀ v, ‖d v‖ ≤ ε) → ∀ t : unitInterval,
      Injective (fun z : V × Ico (0:ℝ) 1 => lineMap (A.pos z.1 + t.val • d z.1)
        (A.pos (A.cycle.next z.1) + t.val • d (A.cycle.next z.1)) z.2.val) := by
  obtain ⟨ε,ep,good⟩ := ambient_graph_perturbation A.embeddedEdges
  refine ⟨ε,ep,fun d small => ?_⟩
  let D := extend A.pos d 0
  have atP (v : V) : D (A.pos v) = d v := A.injective_pos.extend_apply _ _ _
  obtain ⟨Φ,edge⟩ := good D (by intro v; simp only [comp_apply,atP]; exact ⟨small v,small _⟩)
  intro t z w eq
  apply A.embedded
  apply (show LeftInverse (Φ.Hinv t) (Φ.H t) from Φ.inv_left t).injective
  have formula (p : V × Ico (0:ℝ) 1) : Φ.H t (lineMap (A.pos p.1) (A.pos (A.cycle.next p.1)) p.2.val)
      = lineMap (A.pos p.1 + t.val • d p.1) (A.pos (A.cycle.next p.1) + t.val • d (A.cycle.next p.1)) p.2.val := by
    simpa only [comp_apply,atP] using edge t p.1 _ (Ico_subset_Icc_self p.2.property)
  exact (formula z).trans (eq.trans (formula w).symm)

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame
