-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/ComponentGerm.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/ComponentGerm.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/ComponentGerm.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PairedTraces
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.SheetPatch

/-! Isolating one product neighborhood of an actual pair of sheet germs. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology Filter
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open SpatialPrism (square)

noncomputable section

variable {I E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    {q : Y → E} {J : NestedPolygons (I × Bool)} {f : Plane → Y}

theorem zero_mem_square {ε : ℝ} (h : 0 ≤ ε) : (0:ℝ × ℝ) ∈ square ε :=
  ⟨⟨neg_nonpos.mpr h,h⟩,neg_nonpos.mpr h,h⟩

/-- A marked product chart for this one geometric component, before its
support is narrowed to separate it from all the other components. -/
structure SheetTube (q : Y → E) (f : Plane → Y)
    (a b : Piccirillo__collarTriangulatedRegion.Moise.PolygonalCircle) where
  support : Set Y
  width : ℝ
  positive : 0 < width
  tube : ProjectedTube q (f '' a.carrier) support width
  centered : ∀ y : f '' a.carrier, (tube.chart ⟨(y.val,0),y.property,zero_mem_square positive.le⟩).val = y.val
  arcs : HasCoreArcs (f '' a.carrier)
  first : SheetPatch tube f a true
  second : SheetPatch tube f b false

/-- The two source sheets at one component of a paired diagram. -/
structure ComponentGerm (q : Y → E) (P : PairedCaps J f) (c : I) extends
    SheetTube q f (J.polygon (some (c,true))) (J.polygon (some (c,false)))

namespace ComponentGerm

variable {P : PairedCaps J f} {c : I} (G : ComponentGerm q P c)

/-- A smaller constant square keeps the whole central trace in its interior.
All source parameters hitting that square belong to one of the two selected
open collars. -/
theorem confine [T2Space Y] (cf : ContinuousOn f (J.cap none)) (U S : Set Y) (openU : IsOpen U)
    (contained : P.physicalCore c ⊆ U) (W Z : Set Plane) (ow : IsOpen W) (oz : IsOpen Z)
    (first : J.rim (some (c,true)) ⊆ W) (second : J.rim (some (c,false)) ⊆ Z)
    (avoid : IsClosed S) (miss : Disjoint (P.physicalCore c) S) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ G.width ∧ P.physicalCore c ⊆ G.tube.innerTube δ ∧
      G.tube.innerTube δ ⊆ U \ S ∧ ∀ x ∈ J.cap none, f x ∈ G.tube.innerTube δ → x ∈ W ∪ Z := by
  let bad := f '' (J.cap none \ (W ∪ Z))
  have closed : IsClosed bad := ((J.polygon none).isCompact_closedRegion.diff (ow.union oz)).image_of_continuousOn
    (cf.mono sdiff_subset) |>.isClosed
  have clean : P.physicalCore c ⊆ (U \ S) ∩ badᶜ := by
    intro y hy
    refine ⟨⟨contained hy,fun hs => disjoint_left.mp miss hy hs⟩,?_⟩
    rintro ⟨x,⟨xd,out⟩,eq⟩
    exact out (((P.over_core c x xd).mp (eq ▸ hy)).imp (fun hx => first hx) (fun hx => second hx))
  let V := (U \ S) ∩ badᶜ
  have event := G.tube.eventually_inner_subset (P.compact_core cf c) G.positive.le
    ((openU.sdiff avoid).inter closed.isOpen_compl) (fun y => by rw [G.centered y]; exact clean y.property)
  have small : ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), δ < G.width := Iio_mem_nhds G.positive
  have yes : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ G.width ∧ G.tube.innerTube δ ⊆ V := by
    filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds,
      event.filter_mono nhdsWithin_le_nhds] with δ pos sm sub
    exact ⟨pos,le_of_lt sm,sub⟩
  obtain ⟨δ,pos,sm,sub⟩ := yes.exists
  refine ⟨δ,pos,sm,?_,sub.trans inter_subset_left,fun x hx hit => ?_⟩
  · intro y hy
    let core : P.physicalCore c := ⟨y,hy⟩
    let m : P.physicalCore c ×ˢ square G.width := ⟨(y,0),hy,zero_mem_square G.positive.le⟩
    refine ⟨G.tube.chart m,?_,G.centered core⟩
    change (G.tube.chart.symm (G.tube.chart m)).val.2 ∈ square δ
    rw [G.tube.chart.symm_apply_apply]
    exact zero_mem_square pos.le
  · by_contra out
    exact (sub hit).2 ⟨x,⟨hx,out⟩,rfl⟩

end ComponentGerm

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
