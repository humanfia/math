import Submission.Obl.Piccirillo__pantsOfLongitudeSplice.SpliceLink
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Edit

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (half simple_edges)
open Submission.Obl.Piccirillo__pantsOfLongitudeSplice
  (edges_circuit pathEdges pathEdges_reverse carrier_pathEdges)

/-- Reordering directed edges preserves half-open simplicity. -/
theorem simple_of_edge_perm {p q : Loop} (hp : Simple p) (perm : (edges p).Perm (edges q)) :
    Simple q := by
  obtain ⟨len,reg,pairs⟩ := simple_edges.mp hp
  have hlen : p.length = q.length := by simpa [edges] using perm.length_eq
  exact simple_edges.mpr ⟨hlen ▸ len, fun e he => reg e (perm.mem_iff.mpr he),
    perm.pairwise pairs (fun h => h.symm)⟩

/-- The two circuits with the common chord provide disjoint half-open edges
within each complementary arc. At a contact of the arcs, one of the two
incoming edges omits the endpoint. -/
theorem simple_spliced_circuit {x y : Point} {l t : Loop}
    (old : Simple (circuit x y [] t)) (rim : Simple (circuit x y l []))
    (meet : arc x y l ∩ arc x y t ⊆ {x,y}) : Simple (circuit x y l t) := by
  let A := pathEdges x l y
  let B := pathEdges y t.reverse x
  obtain ⟨olen,oreg,opairs⟩ := simple_edges.mp old
  obtain ⟨_,rreg,rpairs⟩ := simple_edges.mp rim
  rw [edges_circuit] at oreg opairs rreg rpairs
  change ∀ e ∈ (x,y) :: B, e.1 ≠ e.2 at oreg
  change ∀ e ∈ A ++ [(y,x)], e.1 ≠ e.2 at rreg
  change ((x,y) :: B).Pairwise _ at opairs
  change (A ++ [(y,x)]).Pairwise _ at rpairs
  apply simple_edges.mpr
  rw [edges_circuit]
  refine ⟨?_, ?_, List.pairwise_append.mpr ⟨(List.pairwise_append.mp rpairs).1,
    (List.pairwise_cons.mp opairs).2, ?_⟩⟩
  · simp only [circuit, List.length_append, List.length_cons, List.length_nil, List.length_reverse] at olen ⊢
    omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact rreg e (List.mem_append_left _ he)
    · exact oreg e (List.mem_cons_of_mem _ he)
  · intro e he f hf
    apply Set.disjoint_left.mpr
    intro z ze zf
    have hs (g : Edge) : half g ⊆ segment ℚ g.1 g.2 := by
      rw [segment_eq_image_lineMap]
      exact image_mono Ico_subset_Icc_self
    have za : z ∈ arc x y l := by
      rw [← carrier_pathEdges]
      exact ⟨e,he,hs _ ze⟩
    have zb : z ∈ arc x y t := by
      rw [pathEdges_reverse] at hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      rw [← carrier_pathEdges]
      exact ⟨g,List.mem_reverse.mp hg,segment_symm (𝕜 := ℚ) g.1 g.2 ▸ hs _ zf⟩
    have first (u v : Point) : u ∈ half (u,v) := ⟨0,by simp,by simp⟩
    rcases Set.mem_insert_iff.mp (meet ⟨za,zb⟩) with hx | hy
    · subst z
      exact Set.disjoint_left.mp ((List.pairwise_cons.mp opairs).1 f hf) (first x y) zf
    · have hzy : z = y := Set.mem_singleton_iff.mp hy
      subst z
      exact Set.disjoint_left.mp ((List.pairwise_append.mp rpairs).2.2 e he (y,x) (by simp))
        ze (first y x)

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
