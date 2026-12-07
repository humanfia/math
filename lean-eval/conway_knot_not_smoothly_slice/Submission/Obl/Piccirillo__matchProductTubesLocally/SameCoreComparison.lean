import Submission.Lib.LocalTorusComparison
import Submission.Lib.LocalizedTubeMatch
import Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct

namespace Submission.Obl.Piccirillo__matchProductTubesLocally

open Set LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralPairs Submission.Lib.TorusRegions
open Submission.Lib.SquareTubeGeometry Submission.Lib.LocalTorusComparison

/-- A boundary product for every tube with the exact marked core yields
the support-controlled comparison of any two marked polygonal tubes. -/
theorem local_match_of_marked_products
    (recognize : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube) :
    LocalTubeMatching := by
  apply local_match_of_model
  intro p q hp hq
  obtain ⟨g,L,_,inside,off,image⟩ := Submission.Lib.LocalizedTubeMatch.match_in_open
    recognize Submission.Piccirillo.slideAcrossTubeBoundaryProduct p q (hp.trans hq.symm)
    isOpen_interior p.inside q.inside
  obtain ⟨v,bd,act⟩ := restrict_interior_support (D := tube) g
    (off.mono (compl_subset_compl.mpr inside))
  refine ⟨v,bd,fun x => ?_⟩
  rw [act,←image,g.injective.mem_set_image]

end Submission.Obl.Piccirillo__matchProductTubesLocally
