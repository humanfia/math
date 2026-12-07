-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/GermResolution.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/GermResolution.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/GermResolution.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PrepareComponent

/-! An embedded PL disk with the original boundary from the unsigned sheet germs
of the finitely many paired double circles of an immersed disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open LeanEval.KnotTheory (R3)
open CapAttachments (PhysicalFormulas)

noncomputable section

variable {I E Y : Type*} [Finite I] [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Y → E} {J : NestedPolygons (I × Bool)} {f : Plane → Y}

/-- Resolve all the paired curves inside an arbitrary prescribed open neighborhood
of their physical traces. The outer marking is preserved pointwise. -/
theorem resolve_germs (P : PairedCaps J f) {position : Y → R3} (loc : IsLocalHomeomorph position)
    (cf : ContinuousOn f (J.cap none)) (fml : PhysicalFormulas q ((J.cap none).domRestrict f))
    (germs : ∀ c, ComponentGerm q P c) {U : Set Y} (op : IsOpen U) (around : ∀ c, P.physicalCore c ⊆ U) :
    ∃ g : J.cap none → Y, Continuous g ∧ Injective g ∧ PhysicalFormulas q g ∧
      (∀ x : J.cap none, x.val ∈ J.rim none → g x = f x.val) ∧ range g ⊆ f '' J.cap none ∪ U := by
  classical
  obtain ⟨N⟩ := J.has_parents
  obtain ⟨V,neighborhood,apart⟩ := P.open_core_neighborhoods cf
  choose Z inside misses using fun c => (germs c).prepare loc cf N (op.inter (neighborhood c).1)
    (subset_inter (around c) (neighborhood c).2)
  let T : DisjointTubes I Y E q := {
    core := P.physicalCore
    support c := (Z c).support
    width c := (Z c).width
    radius c := (Z c).width
    small _ := le_rfl
    positive c := (Z c).positive
    chart c := (Z c).tube
    closed c := (Z c).closed
    disjoint := fun i j h => (apart h).mono ((inside i).trans inter_subset_right) ((inside j).trans inter_subset_right)
    wall c := (Z c).wall }
  let label v c := (Z c).label v
  have onRim (i : I × Bool) (x : Plane) (hx : x ∈ J.rim (some i)) : f x ∈ T.support i.1 :=
    (Z i.1).contains ((P.image_of_rim i) ▸ mem_image_of_mem f hx)
  obtain ⟨g,cg,inj,pl,fixed,within⟩ := resolve_diagram P N T label cf fml onRim
    (fun v i => (Z i.1).marked v i.2) (fun v c => (Z c).pieces v) (fun v c => (Z c).rays v)
  refine ⟨g,cg,inj,pl,fun x hx => fixed x hx (fun i hit => disjoint_left.mp (misses i) hit (mem_image_of_mem f hx)),?_⟩
  apply within.trans
  exact union_subset_union_right _ (iUnion_subset (fun i => (inside i).trans inter_subset_left))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
