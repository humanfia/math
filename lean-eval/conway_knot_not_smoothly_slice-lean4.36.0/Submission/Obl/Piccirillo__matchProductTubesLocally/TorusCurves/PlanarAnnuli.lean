-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/PlanarAnnuli.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment.JordanAnnuli
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.AnnularProduct
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.EssentialLongitude

/-! Recognize the product between two nested disks with arbitrary topological boundaries. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Function Topology Submission.Lib.SquareTubeGeometry Submission.Lib.TorusRegions

theorem product_of_nested_meridian_disks (p n : Plane ≃ₜ Plane)
    (h : p '' closedBall 0 1 ⊆ interior (n '' closedBall 0 1)) :
    HasBoundaryProduct (p '' closedBall 0 1) (n '' closedBall 0 1) :=
  product_of_nested_planar_disks (fun hj hk hsub =>
    Annular.RelativeAlignment.nested_jordan_annulus hj hk hsub) p n h

/-- The longitude product of any essential simple interior meridian loop is
ambiently equivalent to a level torus, with both ends preserved. -/
theorem straighten_essential_longitude (w : C(Square,MeridianAnnulus)) (wi : Injective w)
    (wn : ¬ w.Nullhomotopic) (wh : ∀ z, (w z).1.val ∈ Ioo (0 : ℝ) 1) :
    ∃ (g : Cylinder ≃ₜ Cylinder) (c : unitInterval), 0 < c ∧ c < 1 ∧
      g '' face 0 = face 0 ∧ g '' face 1 = face 1 ∧
      g '' face c = longitudeSurface (range (fun z => meridianPoint (w z))) :=
  straighten_essential_longitude_of_products product_of_nested_meridian_disks w wi wn wh

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
