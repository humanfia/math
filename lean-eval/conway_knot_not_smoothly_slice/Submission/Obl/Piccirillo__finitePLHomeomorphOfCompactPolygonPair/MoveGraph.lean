import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianTriangleMove

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves Submission.Lib.RelativeDiskApproximation
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep

def edgeSet (E : Finset (R3 × R3)) : Set R3 := ⋃ p ∈ E, side p.1 p.2

theorem edgeSet_union (E F : Finset (R3 × R3)) : edgeSet (E ∪ F) = edgeSet E ∪ edgeSet F := by
  classical
  ext x
  simp [edgeSet,or_and_right,exists_or]

theorem edgeSet_singleton (a b : R3) : edgeSet {(a,b)} = side a b := by
  classical
  simp [edgeSet]

private theorem compact_side (a b : R3) : IsCompact (side a b) := by
  change IsCompact (segment ℝ a b)
  rw [← convexHull_pair]
  exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)

theorem compact_edges (E : Finset (R3 × R3)) : IsCompact (edgeSet E) :=
  E.finite_toSet.isCompact_biUnion (fun p _ => compact_side ..)

theorem edges_of_arc {a b C} (p : PolyArc a b C) : ∃ E, edgeSet E = C := by
  classical
  induction p with
  | @edge a b _ => exact ⟨{(a,b)},edgeSet_singleton ..⟩
  | join _ _ _ left right =>
    obtain ⟨E,rfl⟩ := left
    obtain ⟨F,rfl⟩ := right
    exact ⟨E ∪ F,edgeSet_union ..⟩

theorem map_arc_of_germs (h : R3 ≃ₜ R3) {a b C} (p : PolyArc a b C)
    (localForm : ∀ x ∈ C, Germ h x) : PolyArc (h a) (h b) (h '' C) := by
  induction p with
  | edge ne =>
    obtain ⟨F,sel⟩ := formulas_of_compact_germs (compact_side ..) localForm
    exact arc_of_formula_selection h.continuous.continuousOn h.injective.injOn F sel ne Subset.rfl
  | join _ _ atVertex left right =>
    rw [image_union]
    apply (left fun x hx => localForm x (Or.inl hx)).join (right fun x hx => localForm x (Or.inr hx))
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact congrArg h (atVertex x hx (h.injective e ▸ hy))

/-- A finite chain of moves determines finitely many source edges. A meridian
filling transports the chain through any map with affine germs on those edges. -/
theorem chain_edges {S T : Set R3} (chain : Relation.EqvGen TriangleMove S T) :
    ∃ E, ∀ (h : R3 ≃ₜ R3), MeridianFilling →
      (∀ x ∈ edgeSet E, Germ h x) → Relation.EqvGen TriangleMove (h '' S) (h '' T) := by
  classical
  induction chain with
  | rel S T move =>
    rcases move_data move with rfl | ⟨a,b,c,C,hi,arc,attach,rfl,rfl⟩
    · exact ⟨∅,fun _ _ _ => .refl _⟩
    obtain ⟨E,hE⟩ := edges_of_arc arc
    let R : Finset (R3 × R3) := ({(a,b)} ∪ {(a,c)}) ∪ {(c,b)}
    have rim : edgeSet R = DiskModel.triangleRim a b c := by
      simp only [R,edgeSet_union,edgeSet_singleton]
    refine ⟨R ∪ E,fun h fill good => ?_⟩
    rw [edgeSet_union,rim,hE] at good
    exact move_of_meridian fill h hi arc attach (fun x hx => good x (Or.inl hx))
      (map_arc_of_germs h arc (fun x hx => good x (Or.inr hx)))
  | refl _ => exact ⟨∅,fun _ _ _ => .refl _⟩
  | symm _ _ _ ih =>
    obtain ⟨E,use⟩ := ih
    exact ⟨E,fun h fill good => .symm _ _ (use h fill good)⟩
  | trans _ _ _ _ _ left right =>
    obtain ⟨E,first⟩ := left
    obtain ⟨F,last⟩ := right
    refine ⟨E ∪ F,fun h fill good => ?_⟩
    rw [edgeSet_union] at good
    exact .trans _ _ _ (first h fill fun x hx => good x (Or.inl hx))
      (last h fill fun x hx => good x (Or.inr hx))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
