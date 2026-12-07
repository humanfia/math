-- The midpoint slide is adapted from same-tree o014, x0043, commit 09e2928, TriangleMoves.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolygonMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TriangleMoves

open LeanEval.KnotTheory Set
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion Submission.Lib.PolygonalMoves

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep

theorem vertexMoves_of_triangleExpansion {P Q : PLKnot} (hp : P.IsSimple) (hq : Q.IsSimple)
    (h : TriangleExpansion P Q) : Relation.EqvGen VertexStep P Q :=
  Compression.vertexMoves_of_triangleExpansion hp hq h

/-- A chain of triangle moves between any two spatial sets has an ambient
realization affine on finitely many tetrahedra. -/
theorem ambient_of_sweep {C D : Set R3} (h : Relation.EqvGen TriangleMove C D) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ g '' C = D := by
  induction h with
  | rel U V one =>
    obtain ⟨P,Q,hp,hq,rfl,rfl,expansion⟩ := one
    exact finitePL_of_vertexSteps (vertexMoves_of_triangleExpansion hp hq expansion)
  | refl U => exact ⟨Homeomorph.refl _,finitePL_id,image_id _⟩
  | symm U V _ ih =>
    obtain ⟨g,pl,carry⟩ := ih
    refine ⟨g.symm,finitePL_symm pl,?_⟩
    rw [← carry,← image_comp]
    simp
  | trans U V W _ _ ih₁ ih₂ =>
    obtain ⟨g,pg,cg⟩ := ih₁
    obtain ⟨k,pk,ck⟩ := ih₂
    exact ⟨g.trans k,finitePL_trans pg pk,(image_comp k g U).trans ((congrArg (k '' ·) cg).trans ck)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskSweep
