-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSourceFacets.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSourceFaceOrder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PLCellOnIntrinsicInterior
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.PLCellSphereCover
import Submission.DG.Topology.PiecewiseLinear.Section34CompactFacePoset
import Submission.DG.Topology.PiecewiseLinear.Section34CompactGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.Section34CompactBoundaryIncidence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSourceFacets.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace CompactSourceFaceProbe

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

theorem exists_facet_above_of_source_subset
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m l : Section34CompactLabelOf K K'} (hml : src m ⊆ src l) (hne : m ≠ l) :
    ∃ k : Section34CompactLabelOf K K',
      section34BoundedDim k + 1 = section34BoundedDim l ∧
        src m ⊆ src k ∧ src k ⊆ src l := by
  classical
  obtain ⟨_, hKfin, hK'fin, _, _, _, hcell, hboundary, hinter, hdim, _⟩ := hcut
  let : Finite (Section34CompactLabelOf K K') :=
    finite_section34CompactLabelOf hKfin hK'fin
  have hmlt := (hdim l m hml).resolve_left hne
  obtain ⟨n, hln⟩ : ∃ n, section34BoundedDim l = n + 1 :=
    ⟨section34BoundedDim l - 1, by omega⟩
  have hlcell : IsPLCellOn (n + 1) (src l) (srcBd l) := hln ▸ hcell l
  obtain ⟨q, hq, hqboundary⟩ := hlcell.exists_isPLHomeomorphOn_stdSimplex
  have hlsphere : IsPLSphere n (srcBd l) := by
    rw [hqboundary]
    exact hq.isPLSphere_image_stdSimplexBoundary
  let F := section34Face src l \ {l}
  have hcover : srcBd l = ⋃ i : F, src i.1 := by
    simpa only [F, iUnion_subtype] using hboundary l
  have hFball : ∀ i : F, IsPLBall (section34BoundedDim i.1) (src i.1) := by
    intro i
    obtain ⟨r, hr, _⟩ := (hcell i.1).exists_isPLHomeomorphOn_stdSimplex
    exact ⟨r, hr⟩
  have hFdim : ∀ i : F, section34BoundedDim i.1 ≤ n := by
    intro i
    have hneil : i.1 ≠ l := i.2.2
    have hlt := (hdim l i.1 i.2.1).resolve_left hneil
    omega
  obtain ⟨x, hxm, hxbd⟩ := (hcell m).sdiff_boundary_nonempty
  have hxB : x ∈ srcBd l := by
    rw [hboundary l]
    exact mem_iUnion₂.mpr ⟨m, ⟨hml, hne⟩, hxm⟩
  obtain ⟨k, hkdim, hxk⟩ := exists_cell_dim_eq_of_sphere_cover
    (fun i : F => section34BoundedDim i.1) (fun i : F => src i.1)
    hFball hcover hlsphere hFdim hxB
  have hxinter : x ∈ src m ∩ src k.1 := ⟨hxm, hxk⟩
  rw [hinter m k.1] at hxinter
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxinter
  have hjm : j = m := by
    by_contra hjne
    apply hxbd
    rw [hboundary m]
    exact mem_iUnion₂.mpr ⟨j, ⟨hj.1, hjne⟩, hxj⟩
  refine ⟨k.1, by omega, ?_, k.2.1⟩
  exact hjm ▸ hj.2

end CompactSourceFaceProbe

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSourceFacets.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSourceFaceOrder.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

namespace CompactSourceFaceProbe

private theorem cutStep_iff_source_subset_outerFace
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m : Section34CompactLabelOf K K'} (o : Section34CompactOuterVertexIndex K K')
    (hd : section34BoundedDim m = 1) :
    Section34CompactCutStep m (.outerFace o) ↔ src m ⊆ src (.outerFace o) := by
  cases m with
  | faceArc a => exact (hcut.faceArc_subset_outerFace_iff a o).symm
  | edgeArc i => exact ⟨False.elim, hcut.not_edgeArc_subset_outerFace i o⟩
  | outerArc q => exact (hcut.outerArc_subset_outerFace_iff q o).symm
  | _ => simp [section34BoundedDim] at hd

private theorem cutStep_iff_source_subset_outerArc
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m : Section34CompactLabelOf K K'} (q : Section34CompactOuterEdgeIndex K K')
    (hd : section34BoundedDim m = 0) :
    Section34CompactCutStep m (.outerArc q) ↔ src m ⊆ src (.outerArc q) := by
  cases m with
  | markedPoint p => exact (hcut.markedPoint_subset_outerArc_iff p q).symm
  | _ => simp [section34BoundedDim] at hd

theorem cut_step_iff_codimension_one_source_subset
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m l : Section34CompactLabelOf K K'}
    (hd : section34BoundedDim l = section34BoundedDim m + 1) :
    Section34CompactCutStep m l ↔ src m ⊆ src l := by
  cases l with
  | vertexBall w =>
    exact hcut.cutStep_iff_source_subset_vertexBall w
      (by change 3 = section34BoundedDim m + 1 at hd; omega)
  | tetraBall t =>
    exact hcut.cutStep_iff_source_subset_tetraBall t
      (by change 3 = section34BoundedDim m + 1 at hd; omega)
  | splitDisk e =>
    exact hcut.cutStep_iff_source_subset_splitDisk e
      (by change 2 = section34BoundedDim m + 1 at hd; omega)
  | faceDisk s =>
    exact hcut.cutStep_iff_source_subset_faceDisk s
      (by change 2 = section34BoundedDim m + 1 at hd; omega)
  | patch x =>
    exact hcut.cutStep_iff_source_subset_patch x
      (by change 2 = section34BoundedDim m + 1 at hd; omega)
  | outerFace o =>
    exact cutStep_iff_source_subset_outerFace hcut o
      (by change 2 = section34BoundedDim m + 1 at hd; omega)
  | faceArc a =>
    exact hcut.cutStep_iff_source_subset_faceArc a
      (by change 1 = section34BoundedDim m + 1 at hd; omega)
  | edgeArc i =>
    exact hcut.cutStep_iff_source_subset_edgeArc i
      (by change 1 = section34BoundedDim m + 1 at hd; omega)
  | outerArc q =>
    exact cutStep_iff_source_subset_outerArc hcut q
      (by change 1 = section34BoundedDim m + 1 at hd; omega)
  | markedPoint p => simp [section34BoundedDim] at hd

theorem cut_order_of_source_subset
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m l : Section34CompactLabelOf K K'} (hml : src m ⊆ src l) :
    Section34CompactCutLe m l := by
  have aux : ∀ d, ∀ l : Section34CompactLabelOf K K',
      section34BoundedDim l = d → ∀ m, src m ⊆ src l → Section34CompactCutLe m l := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro l hld m hml
        by_cases h : m = l
        · subst m
          exact Relation.ReflTransGen.refl
        obtain ⟨k, hkd, hmk, hkl⟩ := exists_facet_above_of_source_subset hcut hml h
        have hklt : section34BoundedDim k < d := by omega
        have hstep : Section34CompactCutStep k l :=
          (cut_step_iff_codimension_one_source_subset hcut (by omega)).2 hkl
        exact Relation.ReflTransGen.tail (ih _ hklt k rfl m hmk) hstep
  exact aux _ l rfl m hml

theorem source_subset_of_cut_order
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m l : Section34CompactLabelOf K K'} (hml : Section34CompactCutLe m l) :
    src m ⊆ src l := by
  induction hml using Relation.ReflTransGen.head_induction_on with
  | refl => exact subset_rfl
  | @head b c hab hbc ih =>
      exact ((cut_step_iff_codimension_one_source_subset hcut
        (Section34CompactCutStep.dim_succ hab)).1 hab).trans ih

end CompactSourceFaceProbe

theorem compactSourceFace_iff_cutLe (hcut : Section34CompactCutFrame C K K' src srcBd) :
    ∀ l m : Section34CompactLabelOf K K', src m ⊆ src l ↔ Section34CompactCutLe m l := by
  intro l m
  exact ⟨CompactSourceFaceProbe.cut_order_of_source_subset hcut,
    CompactSourceFaceProbe.source_subset_of_cut_order hcut⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSourceFaceOrder.lean ======
