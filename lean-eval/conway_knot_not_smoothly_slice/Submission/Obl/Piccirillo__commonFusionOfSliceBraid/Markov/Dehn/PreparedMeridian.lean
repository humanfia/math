import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PhysicalTarget
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PhysicalSheets
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Meridian.ClosedDisks

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Geometry Topology LeanEval.KnotTheory
open Lib.PolyhedralPairs Lib.PolyhedralRegions Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights
open Piccirillo__collarTriangulatedRegion (Formulas)

/-- A finite cover tower for the exact marked disk. The open physical set
carries the original ball side throughout the construction. -/
structure PreparedMeridian (D B U : Set R3) (h : R3 ≃ₜ R3) where
  domainNonempty : D.Nonempty
  side : Set R3
  wallPatch : Set R3
  collar : Set R3
  flatDisk : C(R3,R3)
  compactSide : IsCompact side
  sideCuts : HasCutPlanes side
  within : side ⊆ (h '' B) ∩ U
  openPatch : IsOpen wallPatch
  original : h '' D ⊆ wallPatch
  sameSide : (h '' B) ∩ wallPatch ⊆ side
  diskInside : MapsTo flatDisk D (side ∩ wallPatch)
  formulas : Formulas flatDisk
  openCollar : IsOpen collar
  rimInCollar : D ∩ frontier B ⊆ collar
  fixed : EqOn flatDisk h collar
  single : ∀ x ∈ collar, ∀ y ∈ D, flatDisk x = flatDisk y → x = y
  onWall : ∀ x ∈ D, flatDisk x ∈ frontier side ↔ x ∈ frontier B
  bound : range (flatDisk.restrict D) ⊆ wallPatch
  lift : LiftedDisk (flatDisk.restrict D)
  reached : Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) (LiftedDisk.inOpen openPatch bound) lift
  terminal : DoubleCoverSections (range lift.disk)
  sheetCount : ℕ
  sheets : Fin sheetCount → PolyhedralSheet lift.projection
  sheetImage : (⋃ i, (sheets i).image) = range lift.disk

theorem prepare_meridian {D B U : Set R3} (hd : IsCompact D) (cd : HasCutPlanes D) (conv : Convex ℝ D)
    (ne : D.Nonempty) (cb : IsCompact B) (cuts : HasCutPlanes B) (sub : D ⊆ B) (h : R3 ≃ₜ R3)
    (good : ∀ x ∈ D ∩ frontier B, AffineGerm h x) (op : IsOpen U) (allowed : h '' D ⊆ U) :
    Nonempty (PreparedMeridian D B U h) := by
  classical
  obtain ⟨P,V,Z,f,cP,cut,small,ov,orig,same,inside,F,oz,rz,fixed,one,wall,_⟩ :=
    singular_disk_on_physical_side hd cb cuts sub h good op allowed zero_lt_one
  have disp := scaled_displacement_of_germs f f.continuous hd
    (fun _ _ => ⟨F.choose,Filter.Eventually.of_forall F.choose_spec⟩)
  obtain ⟨M,finite,space,forms,_⟩ := disp.triangulation hd cd (fun _ : Unit => D) (fun _ => Subset.rfl) (fun _ => cd)
  subst D
  let := isCompact_iff_compactSpace.mp hd
  let := conv.contractibleSpace ne
  let := conv.locallyPathConnectedSpace
  have bound : range (f.restrict M.space) ⊆ V := by
    rintro _ ⟨x,rfl⟩
    exact (inside x.property).2
  obtain ⟨L,reach,term⟩ := terminal_of_complex M finite f forms (LiftedDisk.inOpen ov bound) (fun _ _ => True)
  obtain ⟨N,_,splitN⟩ := term _ isOpen_univ (subset_univ _) (fun _ _ _ _ => trivial)
  obtain ⟨e,_⟩ := homotopy_equiv_of_strong_retraction (N.contains.trans interior_subset) N.deform N.continuous_deform
    N.at_zero N.at_one N.fixed
  obtain ⟨G,img⟩ := sheets_of_lifted_complex M f forms L
  let := finite.fintype
  let b := Fintype.equivFin M.faces
  refine ⟨⟨ne,P,V,Z,f,cP,cut,small,ov,orig,same,inside,F,oz,rz,fixed,one,wall,bound,L,reach,
    sections_of_equiv e.symm splitN,_,fun i => G (b.symm i),?_⟩⟩
  exact (b.symm.surjective.iUnion_comp (fun s => (G s).image)).trans img

/-- Every tetrahedral meridian in the frozen geometric problem admits the
prepared tower, in every open neighborhood of the original disk. -/
theorem tetrahedral_meridian_tower (t : Fin 4 → R3) (D : Set R3) (h : R3 ≃ₜ R3)
    (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3))
    (reg : ∀ x ∈ D ∩ frontier (solid t), AffineGerm h x) {U : Set R3}
    (op : IsOpen U) (inside : h '' D ⊆ U) : Nonempty (PreparedMeridian D (solid t) U h) := by
  classical
  let v := midpoint ℝ (t 0) (t 1)
  let s : Finset R3 := {v,t 2,t 3}
  have d : D = convexHull ℝ (s : Set R3) := by simpa [s,v] using mid
  have b := (finite_range t).isCompact_convexHull ℝ
  have Bcut : HasCutPlanes (solid t) := by
    simpa [solid] using cuts_convexHull (Finset.univ.image t)
  have vb : v ∈ solid t := (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ (mem_range_self 0))
    (subset_convexHull ℝ _ (mem_range_self 1))
  have cover : D ⊆ solid t := by
    rw [mid]
    apply convexHull_min _ (convex_convexHull ..)
    rintro x (rfl|rfl|rfl)
    · exact vb
    · exact subset_convexHull ℝ _ (mem_range_self 2)
    · exact subset_convexHull ℝ _ (mem_range_self 3)
  apply prepare_meridian (d.symm ▸ s.finite_toSet.isCompact_convexHull ℝ) (d.symm ▸ cuts_convexHull s)
    (d.symm ▸ convex_convexHull ℝ _) _ b Bcut cover h reg op inside
  exact ⟨v,mid.symm ▸ subset_convexHull ℝ _ (mem_insert _ _)⟩

namespace PreparedMeridian
variable {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h)

/-- Choose a terminal frontier triangulation compatible with any extra
finite family of wall charts or physical polyhedra supplied after the tower. -/
theorem choose_mesh {ι : Type} [Finite ι] (K : ι → Set R3) (closed : ∀ i, IsClosed (K i)) (cuts : ∀ i, HasCutPlanes (K i))
    {W : Set A.lift.ambient} (op : IsOpen W) (within : range A.lift.disk ⊆ W) :
    let sides := Sum.elim (fun _ : Unit => A.side) K
    ∃ T : RelativeNeighborhoodMesh A.lift.projection (range A.lift.disk) W sides,
      IsCompact (T.region (.inl ())) ∧ T.region (.inl ()) ⊆ W ∩ A.lift.projection ⁻¹' A.side ∧
      DoubleCoverSections (T.region (.inl ())) ∧
      (∀ x : D, A.lift.disk x ∈ frontier (T.region (.inl ())) ↔ x.val ∈ frontier B) ∧
      ∃ F : ↑T.faces ⊕ ↑T.faces → PolyhedralSheet A.lift.projection, (⋃ i, (F i).image) = frontier (T.region (.inl ())) := by
  classical
  intro sides
  let := A.lift.hausdorff
  have cm (j : Unit ⊕ ι) : IsClosed (sides j) := by cases j with | inl => exact A.compactSide.isClosed | inr i => exact closed i
  have cut (j : Unit ⊕ ι) : HasCutPlanes (sides j) := by cases j with | inl => exact A.sideCuts | inr i => exact cuts i
  obtain ⟨T'⟩ := relative_neighborhood_mesh A.lift.localProjection A.sheets op (A.sheetImage.subset.trans within) sides cm cut
  let T : RelativeNeighborhoodMesh A.lift.projection (range A.lift.disk) W sides := A.sheetImage ▸ T'
  have side : range A.lift.disk ⊆ A.lift.projection ⁻¹' sides (.inl ()) := by
    rintro _ ⟨x,rfl⟩
    change A.lift.projection (A.lift.disk x) ∈ A.side
    rw [A.lift.projects]
    exact (A.diskInside x.property).1
  obtain ⟨e,_⟩ := T.region_equiv (.inl ()) side
  refine ⟨T,T.region_compact A.lift.projection.continuous _ (cm _),?_,sections_of_equiv e A.terminal,?_,?_⟩
  · exact fun y hy => ⟨(T.level_subset (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hy.1)).2,hy.2⟩
  · intro x
    rw [T.marked_frontier A.lift.localProjection _ side (mem_range_self x),A.lift.projects]
    exact A.onWall x.val x.property
  · obtain ⟨x,hx⟩ := A.domainNonempty
    let : Nonempty A.lift.ambient := ⟨A.lift.disk ⟨x,hx⟩⟩
    exact T.frontier_sheets A.lift.localProjection _ (cm _) (cut _)

end PreparedMeridian
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
