-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/IntersectionDisks.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Innermost
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CircleHomotopy

/-! The pair of disks used to remove an innermost torus–annulus intersection circle. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Function Topology Submission.Lib.SquareTubeGeometry

/-- The marked circle components cut from a torus by one meridian annulus. -/
structure MeridianCircles (ι : Type*) (a : Square) (S : Set Cylinder) where
  torusLoop : ι → C(Square,S)
  annulusLoop : ι → C(Square,unitInterval × Square)
  inj : ∀ i, Injective (torusLoop i)
  same : ∀ i z, (torusLoop i z).val = meridianInclusion a (annulusLoop i z)
  apart : Pairwise (fun i j => Disjoint (range (annulusLoop i)) (range (annulusLoop j)))
  height : ∀ i z, (annulusLoop i z).1.val ∈ Ioo (0 : ℝ) 1
  cover : ∀ x ∈ S ∩ range (meridianInclusion a), ∃ i z, (torusLoop i z).val = x

private theorem meridian_inj (a : Square) : Injective (meridianInclusion a) := by
  rintro ⟨t,u⟩ ⟨s,v⟩ h
  exact Prod.ext (congrArg (fun p : Cylinder => p.1) h) (congrArg (fun p : Cylinder => p.2.2) h)

/-- An incompressible torus supplies the partner of the innermost annulus disk.
The cutter disk meets the torus exactly in the common rim, and the remainder
of the torus is connected. -/
theorem intersection_disks_of_planar_jordan
    (jordan : ∀ g : C(Square,Plane), Injective g → ∃ e : Plane ≃ₜ Plane, e '' sphere 0 1 = range g)
    {ι : Type*} [Finite ι] {a : Square} {S : Set Cylinder} (m : MeridianCircles ι a S)
    (k : S ≃ₜ Torus) (hπ : ∀ x : S, Injective (FundamentalGroup.map (ContinuousMap.subtypeVal S) x))
    (hn : ∃ i, (m.annulusLoop i).Nullhomotopic) :
    ∃ i, ∃ D : MeridianDisk (m.annulusLoop i), ∃ E : C(CellDisk Plane,S), Injective E ∧
      (∀ z : Square, E ⟨z.val,sphere_subset_closedBall z.2⟩ = m.torusLoop i z) ∧
      range ((meridianInclusion a).comp D.disk) ∩ S = range ((meridianInclusion a).comp (m.annulusLoop i)) ∧
      IsPreconnected (S \ range (fun z => (E z).val)) := by
  have mi (i : ι) : Injective (m.annulusLoop i) := fun x y h => m.inj i
    (Subtype.ext ((m.same i x).trans ((congrArg (meridianInclusion a) h).trans (m.same i y).symm)))
  obtain ⟨i,D,avoid⟩ := MeridianDisk.exists_innermost m.annulusLoop m.apart
    (fun j hj => meridian_disk_of_planar_jordan jordan _ (mi j) hj (m.height j)) hn
  have wn : (m.annulusLoop i).Nullhomotopic := D.null_of_subset (by
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z.val,sphere_subset_closedBall z.2⟩,congrArg includeMeridian (D.rim z)⟩)
  have fn := (intersection_circle_null_iff a S hπ _ _ (m.same i)).mpr wn
  obtain ⟨E,Ei,Er,Ec⟩ := surface_disk_of_planar_jordan S k jordan _ (m.inj i) fn
  refine ⟨i,D,E,Ei,Er,Subset.antisymm ?_ ?_,Ec⟩
  · rintro x ⟨⟨u,rfl⟩,hs⟩
    obtain ⟨j,z,hz⟩ := m.cover _ ⟨hs,mem_range_self (D.disk u)⟩
    have eq : m.annulusLoop j z = D.disk u := meridian_inj a ((m.same j z).symm.trans hz)
    by_cases hji : j = i
    · subst j
      exact ⟨z,congrArg (meridianInclusion a) eq⟩
    exact (disjoint_left.mp (avoid j hji) (mem_range_self z) ⟨u,eq.symm⟩).elim
  · rintro _ ⟨z,rfl⟩
    exact ⟨⟨⟨z.val,sphere_subset_closedBall z.2⟩,congrArg (meridianInclusion a) (D.rim z)⟩,
      m.same i z ▸ (m.torusLoop i z).property⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
