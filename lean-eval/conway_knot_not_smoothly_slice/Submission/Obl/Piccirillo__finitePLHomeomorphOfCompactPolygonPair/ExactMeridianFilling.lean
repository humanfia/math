import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ProperMeridianDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TopologicalDiskTriangulation

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.PolyhedralPairs (solid)

/-- Every homeomorphic image of the tetrahedral meridian that is PL near
the rim has a finite PL replacement with exactly those boundary values and
interior strictly in the image solid. -/
theorem exact_meridian_filling (t : Fin 4 → R3) (D : Set R3) (h : R3 ≃ₜ R3)
    (ind : AffineIndependent ℝ t) (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1), t 2,t 3} : Set R3))
    (localMaps : ∀ x ∈ D ∩ frontier (solid t), ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y) :
    ∃ (Q : Set R3) (f : D ≃ₜ Q), Submission.Lib.PolyhedralTorus.HasAffineFormulas f D ∧
      (∀ x : D, x.val ∈ frontier (solid t) → (f x).val = h x.val) ∧
      ∀ x : D, x.val ∉ frontier (solid t) → (f x).val ∈ h '' interior (solid t) :=
  proper_meridian_of_open_triangulation open_polygon_disk_triangulation t D h ind mid localMaps

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
