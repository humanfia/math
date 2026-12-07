-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceArcEndpoints.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceIncidence.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceFacets.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceFaceOrder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.GraphSimplexCofaces
import Submission.DG.Topology.PiecewiseLinear.PLCellOnEndpoints
import Submission.DG.Topology.PiecewiseLinear.Section34SourceCutOrder
import Submission.DG.Topology.PiecewiseLinear.Section34IncidentEdges
import Submission.DG.Topology.PiecewiseLinear.Section34SplitDisksDisjoint
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.PLCellOnIntrinsicInterior
import Submission.DG.Topology.PiecewiseLinear.PLCellPullback
import Submission.DG.Topology.PiecewiseLinear.PLCellSphereCover
import Submission.DG.Topology.PiecewiseLinear.Section34Frame

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceArcEndpoints.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

private theorem exists_pair_markedPoint_cutStep_edgeArc
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (i : Section34EdgeArcIndex 𝒦 𝒦') :
    ∃ p q : Section34MarkIndex 𝒦 𝒦', p ≠ q ∧
      Section34CutStep (.markedPoint p) (.edgeArc i) ∧
      Section34CutStep (.markedPoint q) (.edgeArc i) := by
  classical
  obtain ⟨-, hsub, hmap, -⟩ := hcut
  have hgraph : convexHull ℝ (i.1.2.1 : Set Ea) ⊆
      ⋃ q ∈ {q : Finset Ea | q ∈ 𝒦.complex.faces ∧ q.card ≤ 2},
        convexHull ℝ (q : Set Ea) := by
    intro x hx
    have hxK := hsub.1.le (𝒦'.complex.convexHull_subset_space i.1.2.2.1 hx)
    have hxg := i.1.2.2.2.2 (show 𝒦'.map x ∈ simplexBody 𝒦' i.1.2.1 from ⟨x, hx, rfl⟩)
    rw [hmap] at hxg
    obtain ⟨q, ⟨hq, hqc⟩, y, hy, hyx⟩ := mem_iUnion₂.mp hxg
    have hyx' := 𝒦.bijOn.injOn (𝒦.complex.convexHull_subset_space hq hy) hxK hyx
    exact mem_iUnion₂.mpr ⟨q, ⟨hq, hqc⟩, hyx' ▸ hy⟩
  have het : convexHull ℝ (i.1.2.1 : Set Ea) ⊆ convexHull ℝ (i.1.1.1 : Set Ea) :=
    convexHull_min i.2 (convex_convexHull ℝ _)
  obtain ⟨s, t, hs, ht, hsc, htc, hst, hsi, hti, hes, het'⟩ :=
    hsub.exists_two_triangles_over_graph_simplex i.1.2.2.1 i.1.1.2.1 i.1.1.2.2 hgraph het
  let s' : Section34SimplexIndex 𝒦 3 := ⟨s, hs, hsc⟩
  let t' : Section34SimplexIndex 𝒦 3 := ⟨t, ht, htc⟩
  let p : Section34MarkIndex 𝒦 𝒦' :=
    ⟨(s', i.1.2), (subset_convexHull ℝ _).trans hes⟩
  let q : Section34MarkIndex 𝒦 𝒦' :=
    ⟨(t', i.1.2), (subset_convexHull ℝ _).trans het'⟩
  refine ⟨p, q, ?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro hpq
    exact hst (congrArg (fun r : Section34MarkIndex 𝒦 𝒦' => r.1.1.1) hpq)
  · exact (Finset.coe_subset.mpr hsi).trans (subset_convexHull ℝ _)
  · exact (Finset.coe_subset.mpr hti).trans (subset_convexHull ℝ _)

theorem Section34CutFrame.markedPoint_subset_edgeArc_iff
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (p : Section34MarkIndex 𝒦 𝒦') (i : Section34EdgeArcIndex 𝒦 𝒦') :
    src (.markedPoint p) ⊆ src (.edgeArc i) ↔
      p.1.2 = i.1.2 ∧ Section34Incident p.1.1.1 i.1.1.1 := by
  constructor
  · intro hp
    obtain ⟨-, -, -, hcell, hbd, -, hdim, -⟩ := id hcut
    have hmarkedBd (q : Section34MarkIndex 𝒦 𝒦')
        (hq : src (.markedPoint q) ⊆ src (.edgeArc i)) :
        src (.markedPoint q) ⊆ srcBd (.edgeArc i) := by
      rw [hbd]
      exact fun x hx => mem_iUnion₂.mpr ⟨.markedPoint q, ⟨hq, by simp⟩, hx⟩
    have hpointEq (q r : Section34MarkIndex 𝒦 𝒦')
        (hqr : src (.markedPoint q) = src (.markedPoint r)) : q = r := by
      rcases hdim (.markedPoint r) (.markedPoint q) hqr.subset with heq | hlt
      · exact Section34Label.markedPoint.inj heq
      · simp only [section34Dim, lt_self_iff_false] at hlt
    obtain ⟨p₁, p₂, hp₁₂, hs₁, hs₂⟩ := exists_pair_markedPoint_cutStep_edgeArc hcut i
    have hchoice := (hcell (.edgeArc i)).eq_or_eq_of_subset_boundary
      (hcell (.markedPoint p)) (hcell (.markedPoint p₁)) (hcell (.markedPoint p₂))
      (hmarkedBd p hp) (hmarkedBd p₁ (hcut.src_subset_of_cutStep hs₁))
      (hmarkedBd p₂ (hcut.src_subset_of_cutStep hs₂)) (fun h => hp₁₂ (hpointEq p₁ p₂ h))
    rcases hchoice with heq | heq
    · have hpp₁ := hpointEq p p₁ heq
      subst p
      exact hs₁
    · have hpp₂ := hpointEq p p₂ heq
      subst p
      exact hs₂
  · intro hp
    exact hcut.src_subset_of_cutStep (show Section34CutStep (.markedPoint p) (.edgeArc i) from hp)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceArcEndpoints.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceIncidence.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

private theorem eq_of_source_subset_of_dim_le
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {m l : Section34CutLabelOf 𝒦 𝒦'}
    (hml : src m ⊆ src l) (hd : section34Dim l ≤ section34Dim m) : m = l := by
  obtain ⟨-, -, -, -, -, -, hdim, -⟩ := hcut
  rcases hdim l m hml with heq | hlt
  · exact heq
  · omega

private theorem faceArc_vertex_eq
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (a : Section34ArcIndex 𝒦 𝒦')
    (w : Section34VertexIndex 𝒦 𝒦') (hsub : src (.faceArc a) ⊆ src (.vertexBall w)) :
    a.1.2 = w := by
  obtain ⟨-, -, -, hcell, -, -, -, -, -, harc, -, -, -, havoid, -⟩ := id hcut
  have hsf : src (.faceArc a) ⊆ src (.faceDisk a.1.1) := by
    rw [harc a]
    exact inter_subset_right
  obtain ⟨x, hx⟩ := (hcell (.faceArc a)).nonempty
  have hi : Section34Incident w.1 a.1.1.1 := by
    by_contra hi
    have hxm : x ∈ src (.faceDisk a.1.1) ∩ src (.vertexBall w) := ⟨hsf hx, hsub hx⟩
    rw [havoid a.1.1 w hi] at hxm
    exact hxm
  let b : Section34ArcIndex 𝒦 𝒦' := ⟨(a.1.1, w), hi⟩
  have hab : src (.faceArc a) ⊆ src (.faceArc b) := by
    rw [harc b]
    exact fun y hy => ⟨hsub hy, hsf hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hab le_rfl
  exact congrArg (fun r : Section34ArcIndex 𝒦 𝒦' => r.1.2) (Section34Label.faceArc.inj heq)

private theorem patch_vertex_eq
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (p : Section34PatchIndex 𝒦 𝒦')
    (w : Section34VertexIndex 𝒦 𝒦') (hsub : src (.patch p) ⊆ src (.vertexBall w)) :
    p.1.2 = w := by
  obtain ⟨-, -, -, hcell, -, -, -, -, -, -, -, hpatch, -, -, -, havoid, -⟩ := id hcut
  have hst : src (.patch p) ⊆ src (.tetraBall p.1.1) := by
    rw [hpatch p]
    exact inter_subset_left
  obtain ⟨x, hx⟩ := (hcell (.patch p)).nonempty
  have hi : Section34Incident w.1 p.1.1.1 := by
    by_contra hi
    have hxm : x ∈ src (.tetraBall p.1.1) ∩ src (.vertexBall w) := ⟨hst hx, hsub hx⟩
    rw [havoid p.1.1 w hi] at hxm
    exact hxm
  let q : Section34PatchIndex 𝒦 𝒦' := ⟨(p.1.1, w), hi⟩
  have hpq : src (.patch p) ⊆ src (.patch q) := by
    rw [hpatch q]
    exact fun y hy => ⟨hst hy, hsub hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hpq le_rfl
  exact congrArg (fun r : Section34PatchIndex 𝒦 𝒦' => r.1.2) (Section34Label.patch.inj heq)

private theorem patch_tetra_eq
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (p : Section34PatchIndex 𝒦 𝒦')
    (t : Section34SimplexIndex 𝒦 4) (hsub : src (.patch p) ⊆ src (.tetraBall t)) :
    p.1.1 = t := by
  obtain ⟨-, -, -, hcell, -, -, -, -, -, -, -, hpatch, -, -, -, havoid, -⟩ := id hcut
  have hsv : src (.patch p) ⊆ src (.vertexBall p.1.2) := by
    rw [hpatch p]
    exact inter_subset_right
  obtain ⟨x, hx⟩ := (hcell (.patch p)).nonempty
  have hi : Section34Incident p.1.2.1 t.1 := by
    by_contra hi
    have hxm : x ∈ src (.tetraBall t) ∩ src (.vertexBall p.1.2) := ⟨hsub hx, hsv hx⟩
    rw [havoid t p.1.2 hi] at hxm
    exact hxm
  let q : Section34PatchIndex 𝒦 𝒦' := ⟨(t, p.1.2), hi⟩
  have hpq : src (.patch p) ⊆ src (.patch q) := by
    rw [hpatch q]
    exact fun y hy => ⟨hsub hy, hsv hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hpq le_rfl
  exact congrArg (fun r : Section34PatchIndex 𝒦 𝒦' => r.1.1) (Section34Label.patch.inj heq)

private theorem markedPoint_tetra_incident
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (p : Section34MarkIndex 𝒦 𝒦')
    (t : Section34SimplexIndex 𝒦 4) (hsub : src (.markedPoint p) ⊆ src (.tetraBall t)) :
    Section34Incident p.1.1.1 t.1 := by
  obtain ⟨-, -, -, hcell, -, -, -, -, -, -, hmark, -, hedge, -, -, -, havoid, -⟩ := id hcut
  have hse : src (.markedPoint p) ⊆ src (.splitDisk p.1.2) := by
    rw [hmark p]
    exact inter_subset_left
  obtain ⟨x, hx⟩ := (hcell (.markedPoint p)).nonempty
  have hi : Section34Incident p.1.2.1 t.1 := by
    by_contra hi
    have hxm : x ∈ src (.tetraBall t) ∩ src (.splitDisk p.1.2) := ⟨hsub hx, hse hx⟩
    rw [havoid t p.1.2 hi] at hxm
    exact hxm
  let i : Section34EdgeArcIndex 𝒦 𝒦' := ⟨(t, p.1.2), hi⟩
  have hpi : src (.markedPoint p) ⊆ src (.edgeArc i) := by
    rw [hedge i]
    exact fun y hy => ⟨hsub hy, hse hy⟩
  exact ((hcut.markedPoint_subset_edgeArc_iff p i).mp hpi).2

private theorem edgeArc_tetra_eq
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (i : Section34EdgeArcIndex 𝒦 𝒦')
    (t : Section34SimplexIndex 𝒦 4) (hsub : src (.edgeArc i) ⊆ src (.tetraBall t)) :
    i.1.1 = t := by
  obtain ⟨-, -, -, hcell, -, -, -, -, -, -, -, -, hedge, -, -, -, havoid, -⟩ := id hcut
  have hse : src (.edgeArc i) ⊆ src (.splitDisk i.1.2) := by
    rw [hedge i]
    exact inter_subset_right
  obtain ⟨x, hx⟩ := (hcell (.edgeArc i)).nonempty
  have hi : Section34Incident i.1.2.1 t.1 := by
    by_contra hi
    have hxm : x ∈ src (.tetraBall t) ∩ src (.splitDisk i.1.2) := ⟨hsub hx, hse hx⟩
    rw [havoid t i.1.2 hi] at hxm
    exact hxm
  let j : Section34EdgeArcIndex 𝒦 𝒦' := ⟨(t, i.1.2), hi⟩
  have hij : src (.edgeArc i) ⊆ src (.edgeArc j) := by
    rw [hedge j]
    exact fun y hy => ⟨hsub hy, hse hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hij le_rfl
  exact congrArg (fun r : Section34EdgeArcIndex 𝒦 𝒦' => r.1.1) (Section34Label.edgeArc.inj heq)

private theorem faceArc_face_eq
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (a : Section34ArcIndex 𝒦 𝒦')
    (s : Section34SimplexIndex 𝒦 3) (hsub : src (.faceArc a) ⊆ src (.faceDisk s)) :
    a.1.1 = s := by
  obtain ⟨-, -, -, hcell, -, -, -, -, -, harc, -, -, -, havoid, -⟩ := id hcut
  have hsv : src (.faceArc a) ⊆ src (.vertexBall a.1.2) := by
    rw [harc a]
    exact inter_subset_left
  obtain ⟨x, hx⟩ := (hcell (.faceArc a)).nonempty
  have hi : Section34Incident a.1.2.1 s.1 := by
    by_contra hi
    have hxm : x ∈ src (.faceDisk s) ∩ src (.vertexBall a.1.2) := ⟨hsub hx, hsv hx⟩
    rw [havoid s a.1.2 hi] at hxm
    exact hxm
  let b : Section34ArcIndex 𝒦 𝒦' := ⟨(s, a.1.2), hi⟩
  have hab : src (.faceArc a) ⊆ src (.faceArc b) := by
    rw [harc b]
    exact fun y hy => ⟨hsv hy, hsub hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hab le_rfl
  exact congrArg (fun r : Section34ArcIndex 𝒦 𝒦' => r.1.1) (Section34Label.faceArc.inj heq)

private theorem markedPoint_face_eq
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (p : Section34MarkIndex 𝒦 𝒦')
    (s : Section34SimplexIndex 𝒦 3) (hsub : src (.markedPoint p) ⊆ src (.faceDisk s)) :
    p.1.1 = s := by
  obtain ⟨-, -, -, hcell, -, -, -, -, -, -, hmark, -, -, -, havoid, -⟩ := id hcut
  have hse : src (.markedPoint p) ⊆ src (.splitDisk p.1.2) := by
    rw [hmark p]
    exact inter_subset_left
  obtain ⟨x, hx⟩ := (hcell (.markedPoint p)).nonempty
  have hi : Section34Incident p.1.2.1 s.1 := by
    by_contra hi
    have hxm : x ∈ src (.faceDisk s) ∩ src (.splitDisk p.1.2) := ⟨hsub hx, hse hx⟩
    rw [havoid s p.1.2 hi] at hxm
    exact hxm
  let q : Section34MarkIndex 𝒦 𝒦' := ⟨(s, p.1.2), hi⟩
  have hpq : src (.markedPoint p) ⊆ src (.markedPoint q) := by
    rw [hmark q]
    exact fun y hy => ⟨hse hy, hsub hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hpq le_rfl
  exact congrArg (fun r : Section34MarkIndex 𝒦 𝒦' => r.1.1) (Section34Label.markedPoint.inj heq)

private theorem not_faceDisk_subset_vertexBall
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (s : Section34SimplexIndex 𝒦 3)
    (w : Section34VertexIndex 𝒦 𝒦') : ¬ src (.faceDisk s) ⊆ src (.vertexBall w) := by
  intro hsub
  obtain ⟨-, -, -, hcell, -, -, -, -, -, harc, -, -, -, havoid, -⟩ := id hcut
  obtain ⟨x, hx⟩ := (hcell (.faceDisk s)).nonempty
  have hi : Section34Incident w.1 s.1 := by
    by_contra hi
    have hxm : x ∈ src (.faceDisk s) ∩ src (.vertexBall w) := ⟨hx, hsub hx⟩
    rw [havoid s w hi] at hxm
    exact hxm
  let a : Section34ArcIndex 𝒦 𝒦' := ⟨(s, w), hi⟩
  have hsa : src (.faceDisk s) ⊆ src (.faceArc a) := by
    rw [harc a]
    exact fun y hy => ⟨hsub hy, hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hsa (by simp [section34Dim])
  cases heq

private theorem not_splitDisk_subset_tetraBall
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (e : Section34EdgeIndex 𝒦 𝒦')
    (t : Section34SimplexIndex 𝒦 4) : ¬ src (.splitDisk e) ⊆ src (.tetraBall t) := by
  intro hsub
  obtain ⟨-, -, -, hcell, -, -, -, -, -, -, -, -, hedge, -, -, -, havoid, -⟩ := id hcut
  obtain ⟨x, hx⟩ := (hcell (.splitDisk e)).nonempty
  have hi : Section34Incident e.1 t.1 := by
    by_contra hi
    have hxm : x ∈ src (.tetraBall t) ∩ src (.splitDisk e) := ⟨hsub hx, hx⟩
    rw [havoid t e hi] at hxm
    exact hxm
  let i : Section34EdgeArcIndex 𝒦 𝒦' := ⟨(t, e), hi⟩
  have hei : src (.splitDisk e) ⊆ src (.edgeArc i) := by
    rw [hedge i]
    exact fun y hy => ⟨hsub hy, hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hei (by simp [section34Dim])
  cases heq

private theorem not_faceArc_subset_splitDisk
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (a : Section34ArcIndex 𝒦 𝒦')
    (e : Section34EdgeIndex 𝒦 𝒦') : ¬ src (.faceArc a) ⊆ src (.splitDisk e) := by
  intro hsub
  obtain ⟨-, -, -, hcell, -, -, -, -, -, harc, hmark, -, -, -, havoid, -⟩ := id hcut
  have hsf : src (.faceArc a) ⊆ src (.faceDisk a.1.1) := by
    rw [harc a]
    exact inter_subset_right
  obtain ⟨x, hx⟩ := (hcell (.faceArc a)).nonempty
  have hi : Section34Incident e.1 a.1.1.1 := by
    by_contra hi
    have hxm : x ∈ src (.faceDisk a.1.1) ∩ src (.splitDisk e) := ⟨hsf hx, hsub hx⟩
    rw [havoid a.1.1 e hi] at hxm
    exact hxm
  let p : Section34MarkIndex 𝒦 𝒦' := ⟨(a.1.1, e), hi⟩
  have hap : src (.faceArc a) ⊆ src (.markedPoint p) := by
    rw [hmark p]
    exact fun y hy => ⟨hsub hy, hsf hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hap (by simp [section34Dim])
  cases heq

private theorem not_edgeArc_subset_faceDisk
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (i : Section34EdgeArcIndex 𝒦 𝒦')
    (s : Section34SimplexIndex 𝒦 3) : ¬ src (.edgeArc i) ⊆ src (.faceDisk s) := by
  intro hsub
  obtain ⟨-, -, -, hcell, -, -, -, -, -, -, hmark, -, hedge, -, havoid, -⟩ := id hcut
  have hse : src (.edgeArc i) ⊆ src (.splitDisk i.1.2) := by
    rw [hedge i]
    exact inter_subset_right
  obtain ⟨x, hx⟩ := (hcell (.edgeArc i)).nonempty
  have hi : Section34Incident i.1.2.1 s.1 := by
    by_contra hi
    have hxm : x ∈ src (.faceDisk s) ∩ src (.splitDisk i.1.2) := ⟨hsub hx, hse hx⟩
    rw [havoid s i.1.2 hi] at hxm
    exact hxm
  let p : Section34MarkIndex 𝒦 𝒦' := ⟨(s, i.1.2), hi⟩
  have hip : src (.edgeArc i) ⊆ src (.markedPoint p) := by
    rw [hmark p]
    exact fun y hy => ⟨hse hy, hsub hy⟩
  have heq := eq_of_source_subset_of_dim_le hcut hip (by simp [section34Dim])
  cases heq

variable [FiniteDimensional ℝ Ea]

private theorem faceArc_tetra_incident
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (a : Section34ArcIndex 𝒦 𝒦')
    (t : Section34SimplexIndex 𝒦 4) (hsub : src (.faceArc a) ⊆ src (.tetraBall t)) :
    Section34Incident a.1.1.1 t.1 := by
  obtain ⟨-, hdiv, hmap, -⟩ := id hcut
  obtain ⟨e, -, -, hes, -, hwe, -, -⟩ :=
    exists_section34EdgeIndex_pair_of_incident hdiv hmap a.1.1 a.1.2 a.2
  let p : Section34MarkIndex 𝒦 𝒦' := ⟨(a.1.1, e), hes⟩
  have hpa : Section34CutStep (.markedPoint p) (.faceArc a) := ⟨rfl, hwe⟩
  exact markedPoint_tetra_incident hcut p t ((hcut.src_subset_of_cutStep hpa).trans hsub)

private theorem exists_markedPoint_of_face
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (s : Section34SimplexIndex 𝒦 3) :
    ∃ p : Section34MarkIndex 𝒦 𝒦', p.1.1 = s := by
  classical
  obtain ⟨-, hdiv, hmap, -⟩ := hcut
  obtain ⟨v, hv⟩ := 𝒦.complex.nonempty_of_mem_faces s.2.1
  have hvK : {v} ∈ 𝒦.complex.faces :=
    𝒦.complex.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  let w : Section34VertexIndex 𝒦 𝒦' := ⟨{v}, hdiv.singleton_mem hvK,
    Finset.card_singleton v, by
      rintro y ⟨x, hx, rfl⟩
      rw [hmap]
      exact mem_iUnion₂.mpr ⟨{v}, ⟨hvK, by simp⟩, x, hx, rfl⟩⟩
  have hws : Section34Incident w.1 s.1 :=
    (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hv)).trans (subset_convexHull ℝ _)
  obtain ⟨e, -, -, hes, -⟩ := exists_section34EdgeIndex_pair_of_incident hdiv hmap s w hws
  exact ⟨⟨(s, e), hes⟩, rfl⟩

private theorem faceDisk_tetra_incident
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (s : Section34SimplexIndex 𝒦 3)
    (t : Section34SimplexIndex 𝒦 4) (hsub : src (.faceDisk s) ⊆ src (.tetraBall t)) :
    Section34Incident s.1 t.1 := by
  obtain ⟨p, hp⟩ := exists_markedPoint_of_face hcut s
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hmark, -⟩ := id hcut
  have hps : src (.markedPoint p) ⊆ src (.faceDisk s) := by
    rw [hmark p, hp]
    exact inter_subset_right
  have hi := markedPoint_tetra_incident hcut p t (hps.trans hsub)
  simpa only [hp] using hi

theorem Section34CutFrame.cutStep_iff_codimension_one_source_subset
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {m l : Section34CutLabelOf 𝒦 𝒦'}
    (hd : section34Dim l = section34Dim m + 1) : Section34CutStep m l ↔ src m ⊆ src l := by
  refine ⟨hcut.src_subset_of_cutStep, ?_⟩
  intro hsub
  obtain ⟨-, -, -, hcell, -, -, -, -, -, harc, hmark, hpatch, hedge, -, -, -, -, -, -, -, -,
    hvertexEdge, -⟩ := id hcut
  cases m <;> cases l <;> simp [section34Dim] at hd
  · rename_i e w
    obtain ⟨x, hx⟩ := (hcell (.splitDisk e)).nonempty
    exact hvertexEdge w e ⟨x, hsub hx, hx⟩
  · rename_i e t
    exact (not_splitDisk_subset_tetraBall hcut e t hsub).elim
  · rename_i s w
    exact (not_faceDisk_subset_vertexBall hcut s w hsub).elim
  · rename_i s t
    exact faceDisk_tetra_incident hcut s t hsub
  · rename_i p w
    exact patch_vertex_eq hcut p w hsub
  · rename_i p t
    exact patch_tetra_eq hcut p t hsub
  · rename_i a e
    exact (not_faceArc_subset_splitDisk hcut a e hsub).elim
  · rename_i a s
    exact faceArc_face_eq hcut a s hsub
  · rename_i a p
    have hsv : src (.patch p) ⊆ src (.vertexBall p.1.2) := by
      rw [hpatch p]
      exact inter_subset_right
    have hst : src (.patch p) ⊆ src (.tetraBall p.1.1) := by
      rw [hpatch p]
      exact inter_subset_left
    exact ⟨faceArc_vertex_eq hcut a p.1.2 (hsub.trans hsv),
      faceArc_tetra_incident hcut a p.1.1 (hsub.trans hst)⟩
  · rename_i i e
    change i.1.2 = e
    by_contra hne
    obtain ⟨x, hx⟩ := (hcell (.edgeArc i)).nonempty
    have hxe : x ∈ src (.splitDisk i.1.2) := by
      rw [hedge i] at hx
      exact hx.2
    exact disjoint_left.mp (section34_splitDisks_disjoint hcut hne) hxe (hsub hx)
  · rename_i i s
    exact (not_edgeArc_subset_faceDisk hcut i s hsub).elim
  · rename_i i p
    have hsv : src (.patch p) ⊆ src (.vertexBall p.1.2) := by
      rw [hpatch p]
      exact inter_subset_right
    have hst : src (.patch p) ⊆ src (.tetraBall p.1.1) := by
      rw [hpatch p]
      exact inter_subset_left
    obtain ⟨x, hx⟩ := (hcell (.edgeArc i)).nonempty
    have hxe : x ∈ src (.splitDisk i.1.2) := by
      rw [hedge i] at hx
      exact hx.2
    exact ⟨edgeArc_tetra_eq hcut i p.1.1 (hsub.trans hst),
      hvertexEdge p.1.2 i.1.2 ⟨x, hsv (hsub hx), hxe⟩⟩
  · rename_i p a
    have hsv : src (.faceArc a) ⊆ src (.vertexBall a.1.2) := by
      rw [harc a]
      exact inter_subset_left
    have hsf : src (.faceArc a) ⊆ src (.faceDisk a.1.1) := by
      rw [harc a]
      exact inter_subset_right
    obtain ⟨x, hx⟩ := (hcell (.markedPoint p)).nonempty
    have hxe : x ∈ src (.splitDisk p.1.2) := by
      rw [hmark p] at hx
      exact hx.1
    exact ⟨markedPoint_face_eq hcut p a.1.1 (hsub.trans hsf),
      hvertexEdge a.1.2 p.1.2 ⟨x, hsv (hsub hx), hxe⟩⟩
  · rename_i p i
    exact (hcut.markedPoint_subset_edgeArc_iff p i).mp hsub

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceIncidence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceFacets.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

theorem Section34CutFrame.exists_facet_above_of_source_subset
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    {m l : Section34CutLabelOf 𝒦 𝒦'} (hml : src m ⊆ src l) (hne : m ≠ l) :
    ∃ k : Section34CutLabelOf 𝒦 𝒦',
      section34Dim k + 1 = section34Dim l ∧ src m ⊆ src k ∧ src k ⊆ src l := by
  classical
  obtain ⟨_, _, _, hcell, hboundary, hinter, hdim, hLF, hcover, _⟩ := hcut
  have hsrcU (i : Section34CutLabelOf 𝒦 𝒦') : src i ⊆ U :=
    (subset_iUnion src i).trans hcover.subset
  have hfin : (section34Face src l).Finite := finite_face_of_locallyFinite U src l
    (fun i => (hcell i).nonempty) (hcell l).isCompact hsrcU hLF
  let F := section34Face src l \ {l}
  let _ : Finite F := (hfin.sdiff (t := {l})).to_subtype
  have hmlt := (hdim l m hml).resolve_left hne
  obtain ⟨n, hln⟩ : ∃ n, section34Dim l = n + 1 := ⟨section34Dim l - 1, by omega⟩
  have hlcell : IsPLCellOn (n + 1) (src l) (srcBd l) := hln ▸ hcell l
  obtain ⟨P, r, u, hr, hu, hlP, hlBd⟩ := hlcell
  let g : M → E3 := Function.invFunOn u P
  have hginj : InjOn g (src l) := by
    rw [hlP]
    exact Function.invFunOn_injOn_image u P
  have hmodelbd : r '' stdSimplexBoundary (n + 1) ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact hr.bijOn.mapsTo hx.1
  have hgbd : g '' srcBd l = r '' stdSimplexBoundary (n + 1) := by
    rw [hlBd]
    exact hu.injOn.invFunOn_image hmodelbd
  have hBsphere : IsPLSphere n (g '' srcBd l) := by
    rw [hgbd]
    exact hr.isPLSphere_image_stdSimplexBoundary
  have hFcover : g '' srcBd l = ⋃ i : F, g '' src i.1 := by
    rw [hboundary l]
    simp only [F, image_iUnion, iUnion_subtype]
  have hFball : ∀ i : F, IsPLBall (section34Dim i.1) (g '' src i.1) := by
    intro i
    obtain ⟨q, hq, _⟩ := (hcell i.1).exists_isPLHomeomorphOn_invFunOn hu
      (i.2.1.trans hlP.subset)
    exact ⟨q, hq⟩
  have hFdim : ∀ i : F, section34Dim i.1 ≤ n := by
    intro i
    have hil : i.1 ≠ l := i.2.2
    have hlt := (hdim l i.1 i.2.1).resolve_left hil
    omega
  obtain ⟨x, hxm, hxbd⟩ := (hcell m).sdiff_boundary_nonempty
  have hxB : x ∈ srcBd l := by
    rw [hboundary l]
    exact mem_iUnion₂.mpr ⟨m, ⟨hml, hne⟩, hxm⟩
  obtain ⟨k, hkdim, hxk⟩ := exists_cell_dim_eq_of_sphere_cover
    (fun i : F => section34Dim i.1) (fun i : F => g '' src i.1)
    hFball hFcover hBsphere hFdim (mem_image_of_mem g hxB)
  obtain ⟨y, hyk, hyx⟩ := hxk
  have hyxeq : y = x := hginj (k.2.1 hyk) (hml hxm) hyx
  have hxinter : x ∈ src m ∩ src k.1 := ⟨hxm, hyxeq ▸ hyk⟩
  rw [hinter m k.1] at hxinter
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxinter
  have hjm : j = m := by
    by_contra hjne
    apply hxbd
    rw [hboundary m]
    exact mem_iUnion₂.mpr ⟨j, ⟨hj.1, hjne⟩, hxj⟩
  refine ⟨k.1, by omega, ?_, k.2.1⟩
  exact hjm ▸ hj.2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceFacets.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceFaceOrder.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Cut

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

theorem Section34CutFrame.cutLe_iff_source_subset
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {m l : Section34CutLabelOf 𝒦 𝒦'} :
    Section34CutLe m l ↔ src m ⊆ src l := by
  refine ⟨hcut.src_subset_of_cutLe, ?_⟩
  have aux : ∀ d, ∀ l : Section34CutLabelOf 𝒦 𝒦',
      section34Dim l = d → ∀ m, src m ⊆ src l → Section34CutLe m l := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro l hld m hml
        by_cases h : m = l
        · subst m
          exact Relation.ReflTransGen.refl
        obtain ⟨k, hkd, hmk, hkl⟩ := hcut.exists_facet_above_of_source_subset hml h
        have hklt : section34Dim k < d := by omega
        have hstep : Section34CutStep k l :=
          (hcut.cutStep_iff_codimension_one_source_subset (by omega)).2 hkl
        exact Relation.ReflTransGen.tail (ih _ hklt k rfl m hmk) hstep
  exact aux _ l rfl m

end Cut

section Diagram

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {tgtV tgtVBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {tgtE tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem section34SourceFace_iff_cutLe
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) :
    ∀ l m : Section34CutLabelOf 𝒦 𝒦', src m ⊆ src l ↔ Section34CutLe m l := by
  intro l m
  exact hdata.1.cutLe_iff_source_subset.symm

end Diagram

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SourceFaceOrder.lean ======
