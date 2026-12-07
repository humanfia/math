import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Lib.TorusRegions
import Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct.Slide

open LeanEval.KnotTheory Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralPairs
  Submission.Lib.TorusRegions

theorem Submission.Piccirillo.slideAcrossTubeBoundaryProduct :
    ∀ (D : Set R3) (n : Chart D) (p : Chart tube), HasBoundaryProduct p.carrier tube →
    ∃ g : D ≃ₜ D, FixesBoundary g ∧ Carries g n.carrier (n.coord '' p.carrier) :=
  Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct.slide_across_product
