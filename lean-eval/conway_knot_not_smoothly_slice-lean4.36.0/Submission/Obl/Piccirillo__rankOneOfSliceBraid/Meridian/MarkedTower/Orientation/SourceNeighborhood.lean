-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/SourceNeighborhood.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/SourceNeighborhood.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/SourceNeighborhood.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.SourcePaths

/-! An embedded compact mark in the interior of the parameter disk has a
whole open source neighborhood on which the lower map is one-to-one. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.PlanarCoordinates

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets hiding Plane

open Set Function Geometry LeanEval.KnotTheory Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)

noncomputable section
variable {K : SimplicialComplex ℝ R3} (c : PlanarCoordinates K)

theorem in_domain {x : Plane} (hx : x ∈ c.project '' K.space) :
    c.lift x ∈ K.space ∧ c.project (c.lift x) = x := by
  obtain ⟨t,ht,rfl⟩ := hx
  rw [c.left ht]
  exact ⟨ht,rfl⟩

theorem embedded_neighborhood {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : R3 → Y} {q : Y → R3}
    (H : ImmersedFaces K (q ∘ f)) (cf : ContinuousOn f K.space) {J : Set Plane} (compact : IsCompact J)
    (inside : J ⊆ interior (c.project '' K.space)) (inject : InjOn (f ∘ c.lift) J) :
    ∃ W : Set Plane, IsOpen W ∧ J ⊆ W ∧ W ⊆ interior (c.project '' K.space) ∧
      InjOn (f ∘ c.lift) W ∧ ContinuousOn (f ∘ c.lift) W := by
  let D := interior (c.project '' K.space)
  have openD : IsOpen D := isOpen_interior
  let m (x : D) : K.space := ⟨c.lift x.val,(c.in_domain (interior_subset x.property)).1⟩
  have cm : Continuous m := (c.lift.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  have cm' : ContinuousOn (f ∘ c.lift) D := cf.comp c.lift.continuous_of_finiteDimensional.continuousOn
    (fun _ hx => (c.in_domain (interior_subset hx)).1)
  have loc (x : Plane) (hx : x ∈ J) : ∃ U ∈ 𝓝 x, InjOn (f ∘ c.lift) U := by
    let z : D := ⟨x,inside hx⟩
    obtain ⟨V,oV,zV,injV⟩ := H.locally (m z)
    let U : Set Plane := Subtype.val '' (m ⁻¹' V)
    have op : IsOpen U := openD.isOpenEmbedding_subtypeVal.isOpenMap _ (oV.preimage cm)
    refine ⟨U,op.mem_nhds ⟨z,zV,rfl⟩,?_⟩
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ eq
    have eqm : m a = m b := injV ha hb (congrArg q eq)
    exact (c.in_domain (interior_subset a.property)).2.symm.trans
      ((congrArg (fun t : K.space => c.project t.val) eqm).trans (c.in_domain (interior_subset b.property)).2)
  obtain ⟨U,oU,jU,iU⟩ := inject.exists_isOpen_superset compact
    (fun x hx => cm'.continuousAt (openD.mem_nhds (inside hx))) loc
  exact ⟨U ∩ D,oU.inter openD,subset_inter jU inside,inter_subset_right,iU.mono inter_subset_left,cm'.mono inter_subset_right⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.PlanarCoordinates
