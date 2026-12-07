-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/TerminalCorner.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SmoothClipCharts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CompressionDisk

/-! The finite compression tower ends in a compact region cut out by two
transversely meeting smooth faces. Its rim has a finite polyhedral
presentation, its two-fold covers split, and its singular disk carries
the original peripheral obstruction. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Topology Metric Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (PolyhedralSheet)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
open scoped ContDiff

structure PolyhedralPresentation {Y : Type} [TopologicalSpace Y] (S : Set Y) where
  projection : Y → R3
  localProjection : IsLocalHomeomorph projection
  index : Type
  finiteIndex : Fintype index
  sheets : index → PolyhedralSheet projection
  covers : (⋃ i, (sheets i).image) = S

theorem polyhedralPresentation_image {Y : Type} [TopologicalSpace Y] {q : Y → R3}
    (hq : IsLocalHomeomorph q) {ι : Type} [Fintype ι] (P : ι → PolyhedralSheet q) (g : Y ≃ₜ Y) :
    Nonempty (PolyhedralPresentation (g '' ⋃ i, (P i).image)) := by
  let q' := q ∘ g.symm
  let R (i : ι) : PolyhedralSheet q' := ⟨(P i).base,(P i).compact,(P i).cuts,g ∘ (P i).sectionMap,
    g.continuous.comp_continuousOn (P i).continuous,fun x hx => by simpa [q'] using (P i).project x hx⟩
  refine ⟨q',hq.comp g.symm.isOpenEmbedding.isLocalHomeomorph,ι,inferInstance,R,?_⟩
  rw [image_iUnion]
  exact iUnion_congr (fun i => image_comp g (P i).sectionMap (P i).base)

structure TerminalCorner {ρ : R3 → ℝ} {O : Set R3} (A : AffineLevelDisk ρ O)
    (L : LiftedDisk A.baseMap) (U : Set L.ambient) where
  cutoff : RegularCutoff (A.physicalProjection L) ρ
  compact : IsCompact (cornerRegion (A.physicalProjection L) ρ A.sign cutoff.height)
  within : cornerRegion (A.physicalProjection L) ρ A.sign cutoff.height ⊆ U
  sections : DoubleCoversSplit (cornerRegion (A.physicalProjection L) ρ A.sign cutoff.height)
  spineEquiv : Nonempty (ContinuousMap.HomotopyEquiv (range L.disk) (cornerRegion (A.physicalProjection L) ρ A.sign cutoff.height))
  polyhedral : PolyhedralPresentation (cornerRim (A.physicalProjection L) ρ A.sign cutoff.height)
  disk : C(RoundDisk,L.ambient)
  disk_inside : ∀ z, cutoff.height (disk z) < 0 ∧ A.sign * ρ (A.physicalProjection L (disk z)) ≤ 0
  rim : ∀ z : RoundDisk, ‖z.val‖ = 1 → ρ (A.physicalProjection L (disk z)) = 0
  essential : ¬∃ c : C(RoundDisk,{x | ρ x = 0}), ∀ z : RoundDisk, ‖z.val‖ = 1 →
    (c z).val = A.physicalProjection L (disk z)

theorem TerminalCorner.pathConnected {ρ : R3 → ℝ} {O : Set R3} {A : AffineLevelDisk ρ O}
    {L : LiftedDisk A.baseMap} {U : Set L.ambient} (C : TerminalCorner A L U) :
    IsPathConnected (cornerRegion (A.physicalProjection L) ρ A.sign C.cutoff.height) := by
  let := isPathConnected_iff_pathConnectedSpace.mp (A.lifted_range_pathConnected L)
  obtain ⟨e⟩ := C.spineEquiv
  exact isPathConnected_iff_pathConnectedSpace.mpr (pathConnected_of_domination e.toFun e.invFun e.right_inv)

theorem AffineLevelDisk.terminal_corner {ρ : R3 → ℝ} {O : Set R3} (A : AffineLevelDisk ρ O)
    (openO : IsOpen O) (dρ : Differentiable ℝ ρ) :
    ∃ L : LiftedDisk A.baseMap, Relation.ReflTransGen (DiskTowerStep (fun _ _ => True)) (A.start openO) L ∧
      ∀ U : Set L.ambient, IsOpen U → range L.disk ⊆ U → Nonempty (TerminalCorner A L U) := by
  classical
  obtain ⟨L,reach,split⟩ := A.terminal_spine openO
  refine ⟨L,reach,?_⟩
  intro U op sub
  let := L.hausdorff
  obtain ⟨P⟩ := A.regular_lifted_patch L op sub
  let := P.indexFintype
  let := P.vertexFintype
  let D := P.data
  have cl := A.chart.isClosedMap _ (isClosed_eq dρ.continuous continuous_const : IsClosed {x : R3 | ρ x = 0})
  have cs := A.chart.isClosedMap _ (isClosed_le (continuous_const.mul dρ.continuous) continuous_const :
    IsClosed {x : R3 | A.sign * ρ x ≤ 0})
  obtain ⟨Ψ,g,negative,within,region,rim⟩ := D.regular_cutoff P.coordinates L.localProjection ρ dρ A.sign
    (fun x => by rw [A.chart.image_eq_preimage_symm]; rfl) (fun x => by rw [A.chart.image_eq_preimage_symm]; rfl)
  have mapped : MapsTo L.projection (range L.disk) (A.chart '' {x : R3 | A.sign*ρ x ≤ 0}) := by
    rintro _ ⟨x,rfl⟩
    rw [L.projects]
    exact A.inSide (A.space ▸ x.property)
  let e := (g.isEmbedding.homeomorphImage D.clipped).trans (Homeomorph.setCongr region)
  obtain ⟨inside,H,cH,h0,h1,hfix⟩ := D.clipped_retract mapped
  obtain ⟨retract,_⟩ := Submission.Lib.LiftedPolyhedra.homotopy_equiv_of_strong_retraction inside H cH h0 h1 hfix
  let f := retract.trans e.toHomotopyEquiv
  obtain ⟨R,hR⟩ := D.clipped_rim_sheets cs cl A.sideCuts A.levelCuts
  obtain ⟨pres⟩ := polyhedralPresentation_image L.localProjection R g
  rw [hR,rim] at pres
  obtain ⟨side,edge,essential⟩ := A.lifted_data L
  obtain ⟨a,norm,_⟩ := roundDisk_chart
  let h := (A.lifted L).comp (⟨a.symm,a.symm.continuous⟩ : C(RoundDisk,Disk))
  have norm' (w : RoundDisk) : ‖(a.symm w).val‖ = ‖w.val‖ := (norm _).symm.trans
    (congrArg (fun u : RoundDisk => ‖u.val‖) (a.apply_symm_apply w))
  refine ⟨Ψ,region ▸ (D.clipped_compact L.projection.continuous cs).image g.continuous,within,
    doubleCoversSplit_of_domination split f.toFun f.invFun f.right_inv,⟨f⟩,
    pres,h,fun z => ⟨negative _ (mem_range_self (A.parameter (a.symm z))),side _⟩,?_,?_⟩
  · intro z hz
    let v : Square := ⟨(a.symm z).val,mem_sphere_zero_iff_norm.mpr ((norm' z).trans hz)⟩
    exact edge v
  · rintro ⟨c,hc⟩
    refine essential ⟨c.comp (⟨a,a.continuous⟩ : C(Disk,RoundDisk)), fun z => ?_⟩
    have n : ‖(a (includeSquare z)).val‖ = 1 := (norm _).trans (mem_sphere_zero_iff_norm.mp z.property)
    exact (hc _ n).trans (congrArg (fun u : Disk => A.physicalProjection L (A.lifted L u)) (a.symm_apply_apply _))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
