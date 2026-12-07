-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/GraphAssembly.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.GraphEdges

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

def segmentUnion (E : Finset (R3 × R3)) : Set R3 := ⋃ e ∈ E, side e.1 e.2

theorem segmentUnion_mono {E F : Finset (R3 × R3)} (h : E ⊆ F) : segmentUnion E ⊆ segmentUnion F := by
  intro x hx
  obtain ⟨e,he,hm⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨e,h he,hm⟩

/-- A finite graph can be drawn relative to a prescribed embedded part and
to every vertex. Each new edge can be assigned a separate open convex target
neighborhood containing its two prescribed endpoints. -/
theorem draw_graph_edges {f : R3 → R3} {S : Set R3} (hd : SegmentDrawing f S) (hi : InjOn f S)
    (E : Finset (R3 × R3))
    (ends : ∀ e ∈ E, e.1 ≠ e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S)
    (old : ∀ e ∈ E, S ∩ side e.1 e.2 ⊆ {e.1,e.2})
    (cross : ∀ e ∈ E, ∀ d ∈ E, d ≠ e → side d.1 d.2 ∩ side e.1 e.2 ⊆ {e.1,e.2})
    (V : R3 × R3 → Set R3)
    (targets : ∀ e ∈ E, IsOpen (V e) ∧ Convex ℝ (V e) ∧ f e.1 ∈ V e ∧ f e.2 ∈ V e) :
    ∃ g : R3 → R3, EqOn g f S ∧ InjOn g (S ∪ segmentUnion E) ∧ SegmentDrawing g (S ∪ segmentUnion E) ∧
      ∀ e ∈ E, MapsTo g (side e.1 e.2) (V e) := by
  classical
  let K (T : Finset (R3 × R3)) := S ∪ segmentUnion T
  let Good (T : Finset (R3 × R3)) := ∃ g : R3 → R3, EqOn g f S ∧ InjOn g (K T) ∧
    SegmentDrawing g (K T) ∧ ∀ e ∈ T, MapsTo g (side e.1 e.2) (V e)
  have build (T : Finset (R3 × R3)) : T ⊆ E → Good T := by
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa [Good,K,segmentUnion] using (show ∃ d : R3 → R3, EqOn d f S ∧ InjOn d S ∧ SegmentDrawing d S from
        ⟨f,fun _ _ => rfl,hi,hd⟩)
    | insert e T he ih =>
      intro sub
      obtain ⟨heE,hT⟩ := Finset.insert_subset_iff.mp sub
      obtain ⟨d,hdf,hdi,hdd,hc⟩ := ih hT
      obtain ⟨hn,ha,hb⟩ := ends e heE
      obtain ⟨ho,hcv,hta,htb⟩ := targets e heE
      have meet : K T ∩ side e.1 e.2 ⊆ {e.1,e.2} := by
        rintro x ⟨hx,he'⟩
        rcases hx with hx|hx
        · exact old e heE ⟨hx,he'⟩
        · obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
          exact cross e heE j (hT hj) (fun h => he (h ▸ hj)) ⟨hx,he'⟩
      obtain ⟨g,hg,hgi,hgd,hmid,him⟩ := attach_graph_edge hdd hdi hn (Or.inl ha) (Or.inl hb)
        meet ho ⟨_,hta⟩
      have unionK : K (insert e T) = K T ∪ side e.1 e.2 := by
        simp [K,segmentUnion,union_comm,union_left_comm]
      refine ⟨g,(hg.mono subset_union_left).trans hdf,unionK ▸ hgi,unionK ▸ hgd,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [mapsTo_iff_image_subset,him,hdf ha,hdf hb]
        exact union_subset (hcv.segment_subset hta hmid) (hcv.segment_subset htb hmid)
      · intro x hx
        rw [hg (show x ∈ K T from Or.inr (mem_iUnion₂.mpr ⟨j,hj,hx⟩))]
        exact hc j hj hx
  exact build E Finset.Subset.rfl

/-- Finite vertex sets already form valid drawings with arbitrary positions. -/
theorem segmentDrawing_of_finite (f : R3 → R3) {V : Set R3} (hV : V.Finite) : SegmentDrawing f V := by
  classical
  let p (x : R3) := (x,x)
  let E := hV.toFinset.image p
  refine ⟨E,?_,?_⟩
  · ext x
    simp [E,p,side,eq_comm]
  · intro e he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨AffineMap.const ℝ R3 (f x),by simp [p,side,EqOn]⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
