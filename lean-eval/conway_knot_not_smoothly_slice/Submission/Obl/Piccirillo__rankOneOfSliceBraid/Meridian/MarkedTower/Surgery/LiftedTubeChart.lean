-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/LiftedTubeChart.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/LiftedTubeChart.lean.
-- Adapted from LOT o011, branch x0254, d94b553, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/LiftedTubeChart.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.LiftedCycle
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.TubeFormulas

/-! A tubular chart in the actual covering space, marked by its physical projection. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism

open Set Function Filter Topology
open Piccirillo__plBallOfPolyhedralBoundaryImage (homeomorph_of_fibers)

noncomputable section

variable {I E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
  {q : Y → E} {C : I → SpatialPrism E} {L : (i : I) → LiftedArc q (C i)}

def liftedCore (L : (i : I) → LiftedArc q (C i)) : Set Y := ⋃ i, range (L i).path

def liftedTube (A : (i : I) → ArcChart (L i)) (ε : ℝ) : Set Y :=
  ⋃ i, (A i).liftCell ε '' brick ε

def liftedMark (L : (i : I) → LiftedArc q (C i)) {ε : ℝ} (i : I) (x : brick ε) :
    liftedCore L ×ˢ square ε := ⟨((L i).path ⟨x.val.2,x.property.2⟩,x.val.1),
      mem_iUnion_of_mem i (mem_range_self _),x.property.1⟩

theorem LiftedGluing.fibers {next : I → I} {A : (i : I) → ArcChart (L i)} {ε : ℝ}
    (G : LiftedGluing next A ε) (width : 0 ≤ ε) (i j : I) (x y : brick ε) :
    (A i).liftCell ε x.val = (A j).liftCell ε y.val ↔ liftedMark L i x = liftedMark L j y := by
  have h := fibers_from_faces width (F := fun i => (A i).liftCell ε)
    (next := next) (fun k _ hw => G.faces k hw) G.overlaps i j x.val y.val x.property y.property
  rw [(A i).lift_axis width ⟨x.val.2,x.property.2⟩,(A j).lift_axis width ⟨y.val.2,y.property.2⟩] at h
  exact h.trans ⟨fun hp => Subtype.ext (Prod.ext hp.1 hp.2),fun eq =>
    ⟨congrArg (fun z : liftedCore L ×ˢ square ε => z.val.1) eq,
     congrArg (fun z : liftedCore L ×ˢ square ε => z.val.2) eq⟩⟩

structure LiftedTubeChart (A : (i : I) → ArcChart (L i)) (ε : ℝ) where
  chart : (liftedCore L ×ˢ square ε) ≃ₜ liftedTube A ε
  value : ∀ (i : I) (x : brick ε), (chart (liftedMark L i x)).val = (A i).liftCell ε x.val

theorem chart_of_lifted_gluing [Finite I] [T2Space Y] {next : I → I} {A : (i : I) → ArcChart (L i)}
    {ε : ℝ} (G : LiftedGluing next A ε) (width : 0 ≤ ε) : Nonempty (LiftedTubeChart A ε) := by
  let K := (i : I) × brick ε
  let : CompactSpace (brick ε) := isCompact_iff_compactSpace.mp (compact_brick ε)
  let p : C(K,liftedCore L ×ˢ square ε) := ⟨fun z => liftedMark L z.1 z.2,continuous_sigma fun i =>
    (((L i).path.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _⟩
  let f : C(K,liftedTube A ε) := ⟨fun z => ⟨(A z.1).liftCell ε z.2.val,mem_iUnion_of_mem z.1
    (mem_image_of_mem _ z.2.property)⟩,continuous_sigma fun i =>
      (continuousOn_iff_continuous_domRestrict.mp ((A i).continuous_liftCell (G.inChart i))).subtype_mk _⟩
  have sp : Surjective p := by
    rintro ⟨⟨v,w⟩,hv,hw⟩
    obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hv
    exact ⟨⟨i,⟨(w,t.val),hw,t.property⟩⟩,rfl⟩
  have sf : Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
    exact ⟨⟨i,⟨x,hx⟩⟩,rfl⟩
  obtain ⟨chart,mark⟩ := homeomorph_of_fibers p f (.of_surjective_continuous sp p.continuous)
    (.of_surjective_continuous sf f.continuous) (by
      rintro ⟨i,x⟩ ⟨j,y⟩
      exact ⟨fun eq => Subtype.ext ((G.fibers width i j x y).mpr eq),
        fun eq => (G.fibers width i j x y).mp (congrArg Subtype.val eq)⟩)
  exact ⟨⟨chart,fun i x => congrArg Subtype.val (mark ⟨i,x⟩)⟩⟩

/-- Tube surgery at an intermediate covering level remains inside any
chosen open set containing the lifted core, for sufficiently small width. -/
theorem small_lifted_tube_subset [Finite I] (A : (i : I) → ArcChart (L i)) {U : Set Y}
    (op : IsOpen U) (contains : liftedCore L ⊆ U) : ∀ᶠ ε in 𝓝[>] (0:ℝ), liftedTube A ε ⊆ U := by
  have one (i : I) : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ a : UnitCell, (A i).liftCell ε (expand ε a) ∈ U := by
    apply uniform_at_fiber
    intro u
    have inside : (A i).liftCell 0 (expand 0 u) ∈ U := by
      rw [ArcChart.zero_lift]
      exact contains (mem_iUnion_of_mem i (mem_range_self u.2))
    exact (A i).continuous_zero u (op.mem_nhds inside)
  filter_upwards [(eventually_all.mpr one).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with ε small pos y hy
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
  obtain ⟨a,rfl⟩ := expand_surjective pos (mem_brick.mp hx)
  exact small i a

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.SpatialPrism
