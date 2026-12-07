-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RegularLiftedPatch.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CoordinateCells
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RealizedHeight
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.TerminalNeighborhoods

/-! A marked realization of the actual lifted disk with simultaneous cuts
for the physical coordinate change, the level surface and its chosen side. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Geometry Topology LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells PolyhedralSheet)
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

structure MarkedPatchData {Y ι : Type} [TopologicalSpace Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
    (F : LiftedCells q T ι) [Fintype ι] [Fintype F.vertices]
    (S U : Set Y) (level side : Set R3) where
  realization : body F.faces ≃ₜ F.space
  marked : Finset F.vertices
  projects : ∀ w : body F.faces, q (realization w).val = evaluate F.pos w.val
  onCell : ∀ i (w : body F.faces), w.val ∈ face (F.lifts i) → (realization w).val = F.sheet i (evaluate F.pos w.val)
  recognizes : ∀ w : body F.faces, w.val ∈ face marked ↔ (realization w).val ∈ S
  contains : S ⊆ F.space
  within : F.space ⊆ U
  star : ∀ w : body F.faces, 0 < mass marked w.val → (realization w).val ∈ interior F.space
  carries : ∀ D ∈ ({level,side} : Set (Set R3)), ∀ w : body F.faces, evaluate F.pos w.val ∈ D →
    ∃ i, w.val ∈ face (F.lifts i) ∧ F.hull i ⊆ D

structure RegularLiftedPatch {Y : Type} [TopologicalSpace Y] (q : Y → R3) (χ : R3 ≃ₜ R3)
    (S U : Set Y) (level side : Set R3) where
  index : Type
  indexFintype : Fintype index
  mesh : SimplicialComplex ℝ R3
  cells : LiftedCells q mesh index
  vertexFintype : Fintype cells.vertices
  coordinates : SimplexCoordinates mesh χ
  data : letI := indexFintype; letI := vertexFintype
         MarkedPatchData cells S U level side

private theorem carried_sheet {Y I : Type} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocalHomeomorph q) (P : I → PolyhedralSheet q) (T : Arrangement)
    (fit : ∀ i, IsUnionOfCells T (P i).base)
    [Fintype (PolyhedralSheet.SimplexIndex P T)] [Fintype (PolyhedralSheet.triangulate P T fit).vertices]
    {D : Set R3} (cells : IsUnionOfCells T D) :
    let F := PolyhedralSheet.triangulate P T fit
    ∀ w : body F.faces, evaluate F.pos w.val ∈ D →
      ∃ i, w.val ∈ face (F.lifts i) ∧ F.hull i ⊆ D := by
  classical
  intro F w inD
  obtain ⟨i,wi⟩ := RealizedRadial.has_carrier F w
  let x := evaluate F.pos w.val
  have base : x ∈ (P i.1).base := PolyhedralSheet.hull_inside P T fit i (RealizedRadial.in_hull F wi)
  obtain ⟨s,hs,xs,sub⟩ := level_carried_in_arrangement (fit i.1) cells (P i.1).compact.isBounded ⟨base,inD⟩
  let j : PolyhedralSheet.SimplexIndex P T := ⟨i.1,s,hs⟩
  have member : x ∈ F.hull j := xs
  obtain ⟨u,uj,pos⟩ := (F.image_weights j).symm.subset member
  have eq : w.val = u := F.weights_of_same_value hq.isLocallyInjective wi uj (congrArg (P i.1).sectionMap pos.symm)
  exact ⟨j,eq.symm ▸ uj,sub⟩

/-- Use the common refinement of the sheet cuts and the cuts from the
regular physical coordinates. Refined faces on a marked level or side are
accessible on the very same lifted sheet. -/
theorem regular_lifted_patch {Y I : Type} [TopologicalSpace Y] [T2Space Y] [Finite I]
    {q : Y → R3} (hq : IsLocalHomeomorph q) (P : I → PolyhedralSheet q)
    {U : Set Y} (op : IsOpen U) (inU : (⋃ i, (P i).image) ⊆ U)
    (χ : R3 ≃ₜ R3) (level side : Set R3)
    (G : Finset (R3 →ᵃ[ℝ] ℝ)) (regular : ∀ T : Arrangement, G ⊆ T.forms →
      (∀ V : Set R3, Nonempty (SimplexCoordinates (complex T V) χ)) ∧ IsUnionOfCells T level ∧ IsUnionOfCells T side) :
    Nonempty (RegularLiftedPatch q χ (⋃ i, (P i).image) U level side) := by
  classical
  let S := ⋃ i, (P i).image
  have cS : IsCompact S := isCompact_iUnion fun i => (P i).compact_image
  obtain ⟨n,B,sB,bU⟩ := PolyhedralSheet.patches_around hq cS op inU
  let inner := ⋃ i, (B i).image
  have cB : IsCompact inner := isCompact_iUnion fun i => (B i).compact_image
  obtain ⟨m,D,bD,dU⟩ := PolyhedralSheet.patches_around hq cB op bU
  let Idx := (I ⊕ Fin n) ⊕ Fin m
  let R : Idx → PolyhedralSheet q := Sum.elim (Sum.elim P B) D
  let src : Set Idx := range (fun i : I => Sum.inl (Sum.inl i))
  let mid : Set Idx := range (fun j : Fin n => Sum.inl (Sum.inr j))
  have overS : (⋃ i ∈ src, (R i).image) = S := by simp [src,R,S]
  have overB : (⋃ i ∈ mid, (R i).image) = inner := by simp [mid,R,inner]
  obtain ⟨H,each⟩ := HasCutPlanes.finite_family (fun i => (R i).base) (fun i => (R i).cuts)
  let T := ofForms (H ∪ G)
  have fit := each T (fun _ h => mem_ofForms (Finset.mem_union_left G h))
  obtain ⟨charts,lev,sideCells⟩ := regular T (fun _ h => mem_ofForms (Finset.mem_union_right H h))
  let F := PolyhedralSheet.triangulate R T fit
  let : Fintype I := Fintype.ofFinite _
  let (i : Idx) : Fintype (complex T (R i).base).faces := (faces_finite ..).fintype
  let : Fintype (PolyhedralSheet.SimplexIndex R T) := inferInstanceAs (Fintype (Σ i : Idx, (complex T (R i).base).faces))
  let : Fintype F.vertices := F.finite_vertices.fintype
  obtain ⟨e,projects,localForm⟩ := F.realization hq.isLocallyInjective
  let mark (K : Set Y) := Finset.univ.filter fun v : F.vertices => v.val ∈ K
  have recognizes (J : Set Idx) (K : Set Y) (hK : (⋃ i ∈ J, (R i).image) = K) (w : body F.faces) :
      w.val ∈ face (mark K) ↔ (e w).val ∈ K := by
    apply (PolyhedralSheet.induced_subfamily R T fit hq.isLocallyInjective J (mark K) (by simp [mark,hK]) e localForm w).trans
    rw [hK]
  have allEq : F.space = ⋃ i, (R i).image := PolyhedralSheet.triangulate_space R T fit
  have outer_in : (⋃ i, (D i).image) ⊆ F.space := by
    rw [allEq]
    rintro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨Sum.inr i,hi⟩
  have inAll : S ⊆ F.space := (sB.trans interior_subset).trans ((bD.trans interior_subset).trans outer_in)
  have allU : F.space ⊆ U := by
    rw [allEq]
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    rcases i with (i|i)|i
    · exact inU (mem_iUnion.mpr ⟨i,hi⟩)
    · exact bU (mem_iUnion.mpr ⟨i,hi⟩)
    · exact dU (mem_iUnion.mpr ⟨i,hi⟩)
  refine ⟨⟨_,inferInstance,_,F,inferInstance,(charts _).some,
    e,mark S,projects,localForm,recognizes src S overS,inAll,allU,?_,?_⟩⟩
  · intro w pos
    exact interior_mono outer_in (bD (positive_star_inside e _ _ _ _ (recognizes src S overS)
      (recognizes mid inner overB) sB w pos))
  · intro D hD w hw
    have hx : IsUnionOfCells T D := by
      rcases hD with eq | eq
      · exact eq ▸ lev
      · exact (show D = side from eq) ▸ sideCells
    exact carried_sheet hq R T fit hx w hw

theorem AffineLevelDisk.regular_lifted_patch {ρ : R3 → ℝ} {O : Set R3} (A : AffineLevelDisk ρ O)
    (L : LiftedDisk A.baseMap) {U : Set L.ambient} (op : IsOpen U) (inU : range L.disk ⊆ U) :
    Nonempty (RegularLiftedPatch L.projection A.chart.symm (range L.disk) U
      (A.chart '' {x | ρ x = 0}) (A.chart '' {x | A.sign * ρ x ≤ 0})) := by
  let := L.hausdorff
  let := A.finiteMesh.to_subtype
  obtain ⟨P,images⟩ := A.polyhedral_sheets L
  obtain ⟨G,regular⟩ := A.regular_arrangements
  rw [← images] at inU ⊢
  exact Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.regular_lifted_patch
    L.localProjection P op inU _ _ _ G regular

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
