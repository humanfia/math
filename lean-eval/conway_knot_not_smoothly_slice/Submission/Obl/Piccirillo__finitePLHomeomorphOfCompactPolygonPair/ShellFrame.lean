import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SpatialMeridian
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TetrahedronCap

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.RelativeDiskApproximation Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskModel.Meridian

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ShellDisk
noncomputable section

private theorem basis_inverses (b c : AffineBasis (Fin 4) ℝ R3) :
    (interpolateVertices c b).comp (interpolateVertices b c) = AffineMap.id ℝ R3 := by
  apply AffineMap.ext_on b.tot
  rintro _ ⟨i,rfl⟩
  simp only [AffineMap.comp_apply,interpolate_vertex,AffineMap.id_apply]

/-- The unique affine change of frame sends the standard model tetrahedron
and its faces onto the corresponding sets for any ordered tetrahedron. -/
def changeFrame (b c : AffineBasis (Fin 4) ℝ R3) : R3 ≃ᵃ[ℝ] R3 :=
  AffineEquiv.ofBijective (φ := interpolateVertices b c)
    ⟨(show LeftInverse (interpolateVertices c b) (interpolateVertices b c) from
        fun x => DFunLike.congr_fun (basis_inverses b c) x).injective,
      (show RightInverse (interpolateVertices c b) (interpolateVertices b c) from
        fun x => DFunLike.congr_fun (basis_inverses c b) x).surjective⟩

theorem changeFrame_vertex (b c : AffineBasis (Fin 4) ℝ R3) (i : Fin 4) :
    changeFrame b c (b i) = c i := interpolate_vertex b c i

theorem changeFrame_solid (b c : AffineBasis (Fin 4) ℝ R3) :
    changeFrame b c '' solid b = solid c := by
  change (changeFrame b c).toAffineMap '' convexHull ℝ (range b) = _
  rw [AffineMap.image_convexHull,← range_comp]
  exact congrArg (fun f : Fin 4 → R3 => convexHull ℝ (range f)) (funext (changeFrame_vertex b c))

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ShellDisk
