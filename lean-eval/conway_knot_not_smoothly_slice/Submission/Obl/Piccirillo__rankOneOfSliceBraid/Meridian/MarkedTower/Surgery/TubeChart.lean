-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/TubeChart.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/TubeChart.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/TubeChart.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TubeFibers
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pasting
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineInverse
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts

/-! A marked PL chart for the whole tubular neighborhood of the double curve. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism

open Set Function Filter Topology
open Piccirillo__collarTriangulatedRegion (Formulas)
open Piccirillo__plBallOfPolyhedralBoundaryImage (homeomorph_of_fibers compactImageChart
  ChartFormulas inverse_formulas_of_regular_source)

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]

theorem continuous_core (C : SpatialPrism E) : Continuous C.core :=
  C.place.continuous_of_finiteDimensional.comp (continuous_const.prodMk continuous_id)

theorem continuous_at_width (C : SpatialPrism E) (ε : ℝ) : Continuous (C.cell ε) :=
  Continuous.comp (g := fun z : ℝ × PrismCoordinates => C.cell z.1 z.2)
    (f := fun p : PrismCoordinates => (ε,p)) C.continuous_cell (continuous_const.prodMk continuous_id)

theorem compact_tube (C : I → SpatialPrism E) (ε : ℝ) : IsCompact (tubeSet C ε) :=
  isCompact_iUnion (fun i => (compact_brick ε).image ((C i).continuous_at_width ε))

theorem compact_core (C : I → SpatialPrism E) : IsCompact (coreSet C) :=
  isCompact_iUnion (fun i => isCompact_Icc.image (C i).continuous_core)

/-- The full tube fits into any prescribed open neighborhood of the
core for all sufficiently small positive widths. -/
theorem small_tube_subset (C : I → SpatialPrism E) {U : Set E} (op : IsOpen U)
    (contains : coreSet C ⊆ U) : ∀ᶠ ε in 𝓝[>] (0:ℝ), tubeSet C ε ⊆ U := by
  have one (i : I) : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ a : UnitCell, (C i).cell ε (expand ε a) ∈ U := by
    let bad : Set (ℝ × UnitCell) := (fun z => (C i).cell z.1 (expand z.1 z.2)) ⁻¹' Uᶜ
    have closed : IsClosed (Prod.fst '' bad) :=
      isClosedMap_fst_of_compactSpace _ (op.isClosed_compl.preimage (C i).continuous_expanded)
    have good : (0 : ℝ) ∉ Prod.fst '' bad := by
      rintro ⟨⟨t,a⟩,ha,rfl⟩
      change (C i).cell 0 (expand 0 a) ∉ U at ha
      exact ha ((C i).zero_cell a ▸ contains (mem_iUnion_of_mem i (mem_image_of_mem _ a.2.property)))
    filter_upwards [closed.isOpen_compl.mem_nhds good] with ε h a
    by_contra outside
    exact h ⟨(ε,a),outside,rfl⟩
  filter_upwards [(eventually_all.mpr one).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with ε small pos y hy
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨a,rfl⟩ := expand_surjective pos (mem_brick.mp hx)
  exact small i a

/-- The marking records the physical core point and both labelled
transverse coordinates at every cell of the cycle. -/
structure TubeChart (C : I → SpatialPrism E) (ε : ℝ) where
  chart : (coreSet C ×ˢ square ε) ≃ₜ tubeSet C ε
  value : ∀ (i : I) (x : brick ε), (chart ⟨((C i).core x.val.2,x.val.1),
    mem_iUnion_of_mem i (mem_image_of_mem _ x.property.2),x.property.1⟩).val = (C i).cell ε x.val

/-- Assemble the physical chart from its parametrizations on compact
rectangular cells. The fibers coincide along all common faces. -/
theorem real_tube_chart {next : I → I} {C : I → SpatialPrism E} {ε : ℝ}
    (G : GluedAt next C ε) (width : 0 ≤ ε) : Nonempty (TubeChart C ε) := by
  let K := (i : I) × brick ε
  let : CompactSpace (brick ε) := isCompact_iff_compactSpace.mp (compact_brick ε)
  let p : C(K,coreSet C ×ˢ square ε) := ⟨fun z =>
    ⟨((C z.1).core z.2.val.2,z.2.val.1),
      mem_iUnion_of_mem z.1 (mem_image_of_mem _ z.2.property.2),z.2.property.1⟩,
    continuous_sigma fun i => ((continuous_core (C i)).comp (continuous_snd.comp continuous_subtype_val) |>.prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _⟩
  let q : C(K,tubeSet C ε) := ⟨fun z =>
    ⟨(C z.1).cell ε z.2.val,mem_iUnion_of_mem z.1 (mem_image_of_mem _ z.2.property)⟩,
    continuous_sigma fun i => (((C i).continuous_at_width ε).comp continuous_subtype_val).subtype_mk _⟩
  have sp : Surjective p := by
    rintro ⟨⟨v,w⟩,hv,hw⟩
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hv
    exact ⟨⟨i,⟨(w,t),hw,ht⟩⟩,rfl⟩
  have sq : Surjective q := by
    rintro ⟨y,hy⟩
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    exact ⟨⟨i,⟨x,hx⟩⟩,rfl⟩
  obtain ⟨chart,value⟩ := homeomorph_of_fibers p q (.of_surjective_continuous sp p.continuous)
    (.of_surjective_continuous sq q.continuous) (by
      rintro ⟨i,x⟩ ⟨j,y⟩
      rw [Subtype.ext_iff,Subtype.ext_iff,Prod.ext_iff]
      exact (G.fibers width i j x.val y.val x.property y.property).symm)
  exact ⟨⟨chart,fun i x => congrArg Subtype.val (value ⟨i,x⟩)⟩⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism
