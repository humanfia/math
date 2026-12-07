import Submission.Lib.KirbyIsotopy.RationalTriangle
import Submission.Lib.KirbyIsotopy.RealEdges

namespace Submission.Lib.KirbyPants

open Set Function LeanEval.KnotTheory Submission.Lib.KirbyBands
open Submission.Lib.MarkedHandles (loopImage)

noncomputable section

def signedEdge (a b : R3) : (R3 × R3) →₀ ℤ :=
  Finsupp.single (a,b) 1 - Finsupp.single (b,a) 1

def faceBoundary (v : Fin 3 → R3) : (R3 × R3) →₀ ℤ :=
  signedEdge (v 0) (v 1) + signedEdge (v 1) (v 2) + signedEdge (v 2) (v 0)

def polygonChain (v : List R3) : (R3 × R3) →₀ ℤ :=
  ((v.zip (v.rotate 1)).map fun e => signedEdge e.1 e.2).sum

/-- An integral polyhedral chain in the complement with exactly the polygon as boundary. -/
def BoundsInComplement (v : List R3) (avoid : Set R3) : Prop :=
  ∃ ts : List (Fin 3 → R3), (ts.map faceBoundary).sum = polygonChain v ∧
    ∀ t ∈ ts, Disjoint (convexHull ℝ (range t)) avoid

theorem boundsInComplement_of_zeroLink {p q : Loop} (h : ZeroLink p q) :
    BoundsInComplement (p.map realPoint) (loopImage q) := by
  obtain ⟨ts, hsum, hsep⟩ := h
  let castEdges : (Edge →₀ ℤ) →+ ((R3 × R3) →₀ ℤ) :=
    Finsupp.mapDomain.addMonoidHom (Prod.map realPoint realPoint)
  have castEdge (a b : Point) : castEdges (orientedEdge a b) = signedEdge (realPoint a) (realPoint b) := by
    delta orientedEdge signedEdge
    rw [map_sub]
    simp only [castEdges, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, Prod.map_apply]
  have castFace (t : Triangle) : castEdges (triangleBoundary t) = faceBoundary (realPoint ∘ t) := by
    delta triangleBoundary faceBoundary
    simp only [map_add, castEdge, comp_apply]
  refine ⟨ts.map (realPoint ∘ ·), ?_, ?_⟩
  · have he := congrArg castEdges hsum
    simp only [map_list_sum, List.map_map, comp_def, castFace, castEdge] at he
    delta polygonChain
    rw [← List.map_rotate, List.zip_map]
    simpa only [List.map_map, edges, comp_def, Prod.map_fst, Prod.map_snd] using he
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    rw [Submission.Lib.KirbyIsotopy.loopImage_carrier, range_comp]
    apply disjoint_left.mpr
    rintro x hx ⟨e, he, hx'⟩
    obtain ⟨y,hy,hy',_⟩ := Submission.Lib.KirbyIsotopy.rational_intersection
      (S := ∅) hx' hx (by simp)
    exact disjoint_left.mp (hsep s hs) hy' ⟨e,he,hy⟩

end
end Submission.Lib.KirbyPants
