import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ClippedCharts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.WallAtlas

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Geometry Topology Filter LeanEval.KnotTheory
open Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights Lib.PolyhedralRegions Lib.PolyhedralPairs

structure TerminalRegion {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h) (W : Set A.lift.ambient) where
  carrier : Set A.lift.ambient
  compact : IsCompact carrier
  inside : carrier ⊆ W ∩ A.lift.projection ⁻¹' (A.side ∩ A.wallPatch)
  connected : IsPathConnected carrier
  charts : HasHalfSpaceCharts carrier
  sections : DoubleCoverSections carrier
  rim : ∀ x : D, A.lift.disk x ∈ frontier carrier ↔ x.val ∈ frontier B
  index : Type
  finiteIndex : Finite index
  sheets : index → PolyhedralSheet A.lift.projection
  covers : (⋃ i, (sheets i).image) = frontier carrier

private theorem path_connected_of_equiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (e : ContinuousMap.HomotopyEquiv X Y) : PathConnectedSpace Y := by
  obtain ⟨H⟩ := e.right_inv
  have j (y : Y) : Joined (e (e.invFun y)) y := ⟨H.evalAt y⟩
  exact ⟨⟨e (Classical.arbitrary X)⟩,fun y z =>
    (j y).symm.trans (((PathConnectedSpace.joined (e.invFun y) (e.invFun z)).map e.toFun.continuous).trans (j z))⟩

/-- Place a compact path-connected 3-manifold with boundary on the chosen
physical side at the top of the tetrahedral disk tower. Its boundary contains
the exact marked rim and has a finite physical polyhedral presentation. -/
theorem terminal_meridian_region {D U : Set R3} (b : AffineBasis (Fin 4) ℝ R3) (h : R3 ≃ₜ R3)
    (A : PreparedMeridian D (solid b) U h) (hd : IsCompact D) [PathConnectedSpace D]
    (germs : ∀ x ∈ D ∩ frontier (solid b), AffineGerm h x) {W : Set A.lift.ambient}
    (opened : IsOpen W) (allowed : range A.lift.disk ⊆ W) : Nonempty (TerminalRegion A W) := by
  classical
  let := A.lift.hausdorff
  obtain ⟨n,C,cover⟩ := meridian_wall_atlas b h A hd germs
  let (i : Fin n) : Fintype (C i).mesh.faces := (C i).finite.fintype
  let J := Σ i : Fin n, (C i).mesh.faces
  let : Fintype J := inferInstanceAs (Fintype (Σ i : Fin n, (C i).mesh.faces))
  let meshFace (z : J) := convexHull ℝ (z.2.val : Set R3)
  let marks : Unit ⊕ J → Set R3 := Sum.elim (fun _ => frontier A.side) meshFace
  have closed (j : Unit ⊕ J) : IsClosed (marks j) := by
    cases j with
    | inl => exact isClosed_frontier
    | inr z => exact (z.2.val.finite_toSet.isCompact_convexHull ℝ).isClosed
  have cuts (j : Unit ⊕ J) : HasCutPlanes (marks j) := by
    cases j with
    | inl => exact cuts_of_polyhedral_frontier A.sideCuts
    | inr z => exact cuts_convexHull z.2.val
  let O := A.wallPatch ∩ ((frontier A.side)ᶜ ∪ ⋃ i, interior (C i).mesh.space)
  have op : IsOpen O := A.openPatch.inter (isClosed_frontier.isOpen_compl.union (isOpen_iUnion (fun _ => isOpen_interior)))
  have inO : range A.lift.disk ⊆ A.lift.projection ⁻¹' O := by
    rintro _ ⟨x,rfl⟩
    change A.lift.projection (A.lift.disk x) ∈ O
    rw [A.lift.projects]
    refine ⟨(A.diskInside x.property).2,?_⟩
    by_cases hit : A.flatDisk x.val ∈ frontier A.side
    · exact Or.inr (cover (mem_image_of_mem _ ⟨x.property,(A.onWall x.val x.property).mp hit⟩))
    · exact Or.inl hit
  let W' := W ∩ A.lift.projection ⁻¹' O
  obtain ⟨T,compact,sub,sections,rim,F,covers⟩ := A.choose_mesh marks closed cuts (W := W')
    (opened.inter (op.preimage A.lift.projection.continuous)) (subset_inter allowed inO)
  let j : Unit ⊕ (Unit ⊕ J) := .inl ()
  have side : range A.lift.disk ⊆ A.lift.projection ⁻¹' Sum.elim (fun _ : Unit => A.side) marks j := by
    rintro _ ⟨x,rfl⟩
    change A.lift.projection (A.lift.disk x) ∈ A.side
    rw [A.lift.projects]
    exact (A.diskInside x.property).1
  obtain ⟨e,_⟩ := T.region_equiv j side
  let := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range A.lift.disk.continuous)
  have path := isPathConnected_iff_pathConnectedSpace.mpr (path_connected_of_equiv e)
  let _ := T.finiteVertex
  let _ := T.decideVertex
  have charts : HasHalfSpaceCharts (T.region j) := by
    apply T.clipped_halfspace_charts A.lift.localProjection j A.compactSide.isClosed
    intro w fw wall
    let y := (T.chart w).val
    have reg := compact.isClosed.frontier_subset fw
    have good : A.lift.projection y ∈ O := (sub reg).1.2
    change A.lift.projection y ∈ frontier A.side at wall
    obtain ⟨i,atI⟩ := mem_iUnion.mp (good.2.resolve_left (fun bad => bad wall))
    let χ := (C i).chart
    let height := (C i).normal
    have atZ : ∀ᶠ z in 𝓝 y, A.lift.projection z ∈ interior (C i).mesh.space :=
      (isOpen_interior.preimage A.lift.projection.continuous).mem_nhds atI
    refine ⟨χ,height,(C i).nonzero,atZ.mono (fun z hz => ((C i).models _ (interior_subset hz)).1),?_,?_⟩
    · have cont : Continuous (fun z : body T.faces => A.lift.projection (T.chart z).val) :=
        A.lift.projection.continuous.comp (continuous_subtype_val.comp T.chart.continuous)
      filter_upwards [(isOpen_interior.preimage cont).mem_nhds atI] with z hz
      obtain ⟨s,hs,hw⟩ := (C i).mesh.mem_space_iff.mp (interior_subset hz)
      obtain ⟨l,hl⟩ := (C i).affine s hs
      exact T.coordinates_on_piece (.inr (.inr (⟨i,⟨s,hs⟩⟩ : J))) χ l hl z hw
    · intro v pos
      obtain ⟨s,hs,hw⟩ := (C i).mesh.mem_space_iff.mp (interior_subset atI)
      have vs := T.support_in_side (.inr (.inr (⟨i,⟨s,hs⟩⟩ : J))) w hw pos.ne'
      have boundary := T.support_in_side (.inr (.inl ())) w wall pos.ne'
      exact ((C i).models _ ((C i).mesh.convexHull_subset_space hs vs)).2.mp boundary
  refine ⟨⟨T.region j,compact,?_,path,charts,sections,rim,_,inferInstance,F,covers⟩⟩
  exact fun y hy => ⟨(sub hy).1.1,(sub hy).2,(sub hy).1.2.1⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
