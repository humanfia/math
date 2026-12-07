-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/JordanDisks.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanSchoenflies
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.JordanPartner
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.IntersectionDisks

/-! Jordan disks on both surfaces at any innermost meridian circle. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Function Topology Submission.Lib.SquareTubeGeometry

/-- Every simple closed curve in the covering plane bounds an ambiently parametrized disk. -/
theorem planar_jordan (g : C(Square,Plane)) (hg : Injective g) :
    ∃ e : Plane ≃ₜ Plane, e '' sphere 0 1 = range g :=
  straighten_from_relative_jordan
    (fun hA hB e => Planar.Schoenflies.jordan_schoenflies_of_homeomorph hA hB e) g hg

/-- Each nullhomotopic embedded circle on a torus bounds a marked disk with connected exterior. -/
theorem torus_partner_disk {X : Type*} [TopologicalSpace X] (S : Set X) (k : S ≃ₜ Torus)
    (f : C(Square,S)) (hf : Injective f) (hn : f.Nullhomotopic) :
    ∃ d : C(CellDisk Plane,S), Injective d ∧
      (∀ z : Square, d ⟨z.val,sphere_subset_closedBall z.2⟩ = f z) ∧
      IsPreconnected (S \ range (fun z => (d z).val)) :=
  surface_disk_of_planar_jordan S k planar_jordan f hf hn

/-- Among finitely many disjoint meridian circles, the existence of a nullhomotopic
one gives two embedded disks with the same marked boundary. The meridian disk avoids
the torus off their common rim and the torus partner has connected exterior. -/
theorem innermost_intersection_disks {ι : Type*} [Finite ι] {a : Square} {S : Set Cylinder}
    (m : MeridianCircles ι a S) (k : S ≃ₜ Torus)
    (hπ : ∀ x : S, Injective (FundamentalGroup.map (ContinuousMap.subtypeVal S) x))
    (hn : ∃ i, (m.annulusLoop i).Nullhomotopic) :
    ∃ i, ∃ D : MeridianDisk (m.annulusLoop i), ∃ E : C(CellDisk Plane,S), Injective E ∧
      (∀ z : Square, E ⟨z.val,sphere_subset_closedBall z.2⟩ = m.torusLoop i z) ∧
      range ((meridianInclusion a).comp D.disk) ∩ S = range ((meridianInclusion a).comp (m.annulusLoop i)) ∧
      IsPreconnected (S \ range (fun z => (E z).val)) :=
  intersection_disks_of_planar_jordan planar_jordan m k hπ hn

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
