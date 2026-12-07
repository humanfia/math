-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/AnnulusCap.lean.
-- Adapted from o150/x0392 at 715ed45, AnnulusCap.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.MarkedFrontier
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.CutBallGluing

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (glue_compact_charts)
open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Replace the inner part of a disk by a marked cap on the frontier,
retaining the entire portion of its original annulus outside the cut. -/
theorem attach_marked_polygon_cap {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {A D : Set Plane} (ac : IsCompact A) (a : C(A,Y)) (ai : Injective a)
    {N : Set Y} (J : PolygonalCircle)
    (core : D ⊆ J.interiorRegion) (within : J.closedRegion ⊆ D ∪ A)
    (cut : Subtype.val '' (a ⁻¹' frontier N) = J.carrier)
    (b : C(Plane,Y)) (bi : Injective b) (cap : MapsTo b J.closedRegion (frontier N))
    (mark : ∀ x : A, x.val ∈ J.carrier → b x.val = a x) :
    ∃ f : C((D ∪ A : Set Plane),Y), Injective f ∧
      (∀ x, x.val ∈ J.closedRegion → f x = b x.val) ∧
      (∀ z : A, z.val ∉ J.interiorRegion → f ⟨z.val,Or.inr z.property⟩ = a z) ∧
      range f = b '' J.closedRegion ∪ a '' (Subtype.val ⁻¹' J.interiorRegionᶜ) := by
  classical
  let B := A \ J.interiorRegion
  have bc : IsCompact B := ac.inter_right J.isOpen_interiorRegion.isClosed_compl
  have cover : J.closedRegion ∪ B = D ∪ A := by
    apply Subset.antisymm (union_subset within (sdiff_subset.trans subset_union_right))
    intro z hz
    by_cases hi : z ∈ J.interiorRegion
    · exact Or.inl (J.closedRegion_eq_union ▸ Or.inl hi)
    · exact Or.inr ⟨hz.resolve_left (fun hd => hi (core hd)),hi⟩
  let _ : CompactSpace J.closedRegion := isCompact_iff_compactSpace.mp J.isCompact_closedRegion
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp bc
  let u := b.comp (ContinuousMap.subtypeVal J.closedRegion)
  let v := a.comp (ContinuousMap.inclusion (show B ⊆ A from sdiff_subset))
  have ui : Injective u := bi.comp Subtype.val_injective
  have vi : Injective v := ai.comp (inclusion_injective (show B ⊆ A from sdiff_subset))
  let e := (u.continuous.isClosedEmbedding ui).isEmbedding.toHomeomorph
  let d := (v.continuous.isClosedEmbedding vi).isEmbedding.toHomeomorph
  have common (x : J.closedRegion) (y : B) : (e x).val = (d y).val ↔ x.val = y.val := by
    let z : A := ⟨y.val,y.property.1⟩
    change b x.val = a z ↔ _
    constructor
    · intro eq
      have az : a z ∈ frontier N := eq ▸ cap x.property
      have hit : z.val ∈ J.carrier := cut ▸ ⟨z,az,rfl⟩
      exact bi (eq.trans (mark z hit).symm)
    · intro same
      have inD := same ▸ x.property
      rw [J.closedRegion_eq_union] at inD
      exact same ▸ mark z (inD.resolve_left y.property.2)
  obtain ⟨h,hc,ha⟩ := glue_compact_charts J.isCompact_closedRegion bc e d common
  let k := (Homeomorph.setCongr cover.symm).trans h
  let f := (ContinuousMap.subtypeVal (range u ∪ range v)).comp (k : C((D ∪ A : Set Plane), (range u ∪ range v : Set Y)))
  refine ⟨f,Subtype.val_injective.comp k.injective,fun x hx => hc _ hx,
    fun z hz => ha _ ⟨z.property,hz⟩,?_⟩
  have hf : range f = range u ∪ range v := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (k x).property
    · intro hy
      obtain ⟨x,hx⟩ := k.surjective ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val hx⟩
  rw [hf]
  congr 1
  · exact J.closedRegion.range_domRestrict b
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.val,x.property.1⟩,x.property.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x.val,x.property,hx⟩,rfl⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
