-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryThinness.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBoundaryThinness.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterIncidence.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactArcEndpoints.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraIncidence.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBoundaryIncidence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BoundaryFacets
import Submission.DG.Topology.PiecewiseLinear.SimplexBoundaryImage
import Submission.DG.Topology.PiecewiseLinear.Subcomplex
import Submission.DG.Topology.PiecewiseLinear.Section34CompactGeneralPosition
import Submission.DG.Topology.PiecewiseLinear.Section34CompactSourceIncidence
import Submission.DG.Topology.PiecewiseLinear.GraphSimplexCofaces
import Submission.DG.Topology.PiecewiseLinear.PLCellOnEndpoints
import Submission.DG.Topology.PiecewiseLinear.LinkSubdivision
import Submission.DG.Topology.PiecewiseLinear.Section34CompactIncidentEdges
import Submission.DG.Topology.PiecewiseLinear.FrontierBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryThinness.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem source_subset_of_top_simplex {ι : Type*}
    {dim : ι → ℕ} {src : ι → Set E}
    (hball : ∀ i, IsPLBall (dim i) (src i))
    (hinter : ∀ i j, src i ∩ src j =
      ⋃ k ∈ {k | src k ⊆ src i} ∩ {k | src k ⊆ src j}, src k)
    (hstrict : ∀ i j, src j ⊆ src i → j = i ∨ dim j < dim i)
    (T : Geometry.SimplicialComplex ℝ E) [Finite T.faces] {B : Set E}
    (htri : ∀ i, src i ⊆ B → (restrict T (src i)).space = src i)
    {i j : ι} (hiB : src i ⊆ B) {s : Finset E} (hs : s ∈ T.faces)
    (hcard : s.card = dim i + 1) (hsi : convexHull ℝ (s : Set E) ⊆ src i)
    (hsj : convexHull ℝ (s : Set E) ⊆ src j) : src i ⊆ src j := by
  have hx := centroid_mem_openSimplex (T.nonempty_of_mem_faces hs)
  have hxS := openSimplex_subset_convexHull s hx
  have hxij : s.centroid ℝ id ∈ src i ∩ src j := ⟨hsi hxS, hsj hxS⟩
  rw [hinter] at hxij
  obtain ⟨k, ⟨hki, hkj⟩, hxk⟩ := mem_iUnion₂.mp hxij
  have hkB : src k ⊆ B := hki.trans hiB
  obtain ⟨t, ht, hxt⟩ :=
    (restrict T (src k)).mem_space_iff.mp ((htri k hkB).symm ▸ hxk)
  have hsk : s ∈ (restrict T (src k)).faces := (restrict T (src k)).down_closed ht
    (face_subset_of_mem_openSimplex_of_mem_convexHull T hs ht.1 hx hxt)
    (T.nonempty_of_mem_faces hs)
  let _ : Finite (restrict T (src k)).faces := (restrict_faces_finite T (src k)).to_subtype
  have hle := card_le_of_isPLBall (restrict T (src k))
    ((htri k hkB).symm ▸ hball k) hsk
  rcases hstrict i k hki with rfl | hlt
  · exact hkj
  · omega

theorem exists_pair_cofaces_of_finite_cell_decomposition {ι : Type*} [Finite ι]
    {dim : ι → ℕ} {src srcBd : ι → Set E}
    (hparam : ∀ i, ∃ q : (Fin (dim i + 1) → ℝ) → E,
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin (dim i + 1))) (src i) ∧
        srcBd i = q '' stdSimplexBoundary (dim i))
    (hboundary : ∀ i, srcBd i = ⋃ j ∈ {j | src j ⊆ src i} \ {i}, src j)
    (hinter : ∀ i j, src i ∩ src j =
      ⋃ k ∈ {k | src k ⊆ src i} ∩ {k | src k ⊆ src j}, src k)
    (hstrict : ∀ i j, src j ⊆ src i → j = i ∨ dim j < dim i)
    {n : ℕ} {B : Set E} (hB : IsPLSphere (n + 1) B)
    (hcover : ∀ x ∈ B, ∃ i, src i ⊆ B ∧ x ∈ src i)
    {r : ι} (hr : dim r = n) (hrB : src r ⊆ B) :
    ∃ a b : ι, a ≠ b ∧ dim a = n + 1 ∧ dim b = n + 1 ∧
      src r ⊆ src a ∧ src a ⊆ B ∧ src r ⊆ src b ∧ src b ⊆ B ∧
      ∀ c : ι, dim c = n + 1 → src r ⊆ src c → src c ⊆ B → c = a ∨ c = b := by
  classical
  let _ : DecidableEq E := Classical.decEq E
  have hball (i : ι) : IsPLBall (dim i) (src i) := by
    obtain ⟨q, hq, -⟩ := hparam i
    exact ⟨q, hq⟩
  obtain ⟨L, hLfin, hLB⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨T, hTL, hTfin, htri⟩ := exists_isSubdivision_subcomplexes L
    (fun i : {i : ι // src i ⊆ B} => src i)
    (fun i => (hball i).isPolyhedron) (fun i => hLB.symm ▸ i.2)
  let _ : Finite T.faces := hTfin.to_subtype
  have hTB : T.space = B := hTL.space_eq.trans hLB
  have hTcell (i : ι) (hiB : src i ⊆ B) : (restrict T (src i)).space = src i :=
    restrict_space_of_eq_biUnion T (src i) (htri ⟨i, hiB⟩)
  have hTman : IsCombinatorialManifold (n + 1) T :=
    (hTB.symm ▸ hB).isCombinatorialManifold
  have hdim (i : ι) (hiB : src i ⊆ B) : dim i ≤ n + 1 := by
    let _ : Finite (restrict T (src i)).faces := (restrict_faces_finite T (src i)).to_subtype
    obtain ⟨x, hx⟩ := (hball i).nonempty
    obtain ⟨t, ht, -⟩ := (restrict T (src i)).mem_space_iff.mp ((hTcell i hiB).symm ▸ hx)
    obtain ⟨u, hu, -, huc⟩ := exists_face_superset_card_eq_of_isPLBall
      (restrict T (src i)) ((hTcell i hiB).symm ▸ hball i) ht
    have hbound := card_le_of_isPLSphere T (hTB.symm ▸ hB) hu.1
    omega
  let _ : Finite (restrict T (src r)).faces := (restrict_faces_finite T (src r)).to_subtype
  obtain ⟨x, hx⟩ := (hball r).nonempty
  obtain ⟨t, ht, -⟩ := (restrict T (src r)).mem_space_iff.mp ((hTcell r hrB).symm ▸ hx)
  obtain ⟨s, hsR, -, hsc⟩ := exists_face_superset_card_eq_of_isPLBall
    (restrict T (src r)) ((hTcell r hrB).symm ▸ hball r) ht
  have hs : s ∈ T.faces := hsR.1
  have hscard : s.card = n + 1 := hsc.trans (congrArg (· + 1) hr)
  obtain ⟨v, w, hvw, hpair⟩ := hTman.codimension_one_cofaces T hs hscard
  have hv : v ∉ s ∧ insert v s ∈ T.faces := by
    exact hpair.symm.subset (mem_insert v {w})
  have hw : w ∉ s ∧ insert w s ∈ T.faces := by
    exact hpair.symm.subset (mem_insert_of_mem v (mem_singleton w))
  have howner (u : E) (hu : u ∉ s ∧ insert u s ∈ T.faces) :
      ∃ c : ι, dim c = n + 1 ∧ src r ⊆ src c ∧ src c ⊆ B ∧
        convexHull ℝ (↑(insert u s) : Set E) ⊆ src c := by
    have hxu := centroid_mem_openSimplex (T.nonempty_of_mem_faces hu.2)
    have hxuB : (insert u s).centroid ℝ id ∈ B := hTB ▸
      T.convexHull_subset_space hu.2 (openSimplex_subset_convexHull _ hxu)
    obtain ⟨c, hcB, hxc⟩ := hcover _ hxuB
    obtain ⟨f, hf, hxf⟩ :=
      (restrict T (src c)).mem_space_iff.mp ((hTcell c hcB).symm ▸ hxc)
    have huc : insert u s ∈ (restrict T (src c)).faces :=
      (restrict T (src c)).down_closed hf
        (face_subset_of_mem_openSimplex_of_mem_convexHull T hu.2 hf.1 hxu hxf)
        (T.nonempty_of_mem_faces hu.2)
    let _ : Finite (restrict T (src c)).faces := (restrict_faces_finite T (src c)).to_subtype
    have hle := card_le_of_isPLBall (restrict T (src c))
      ((hTcell c hcB).symm ▸ hball c) huc
    have hicard : (insert u s).card = n + 2 := by
      rw [Finset.card_insert_of_notMem hu.1, hscard]
    have hdc : dim c = n + 1 := by have := hdim c hcB; omega
    refine ⟨c, hdc, ?_, hcB, huc.2⟩
    exact source_subset_of_top_simplex hball hinter hstrict T hTcell hrB hs hsc hsR.2
      ((convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert u s))).trans huc.2)
  have hunique (c : ι) (hdc : dim c = n + 1) (hrc : src r ⊆ src c)
      (hcB : src c ⊆ B) :
      ∃ u, {y | y ∉ s ∧ insert y s ∈ (restrict T (src c)).faces} = {u} := by
    let _ : Finite (restrict T (src c)).faces := (restrict_faces_finite T (src c)).to_subtype
    have hrcne : r ≠ c := by intro heq; subst c; omega
    have hrbd : src r ⊆ srcBd c := by
      rw [hboundary c]
      exact subset_iUnion₂_of_subset r ⟨hrc, hrcne⟩ subset_rfl
    have hparamc : ∃ q : (Fin (n + 2) → ℝ) → E,
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) (src c) ∧
          srcBd c = q '' stdSimplexBoundary (n + 1) := by
      have hcparam := hparam c
      rw [hdc] at hcparam
      exact hcparam
    obtain ⟨q, hq, hqc⟩ := hparamc
    have hcb : srcBd c = (boundaryComplex (n + 1) (restrict T (src c))).space := by
      have hqR : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)))
          (restrict T (src c)).space := (hTcell c hcB).symm ▸ hq
      rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex _ hqR,
        simplexBoundary_stdVertices_space]
      exact hqc
    have hsC : s ∈ (restrict T (src c)).faces := ⟨hs, hsR.2.trans hrc⟩
    have hxbd : s.centroid ℝ id ∈
        (boundaryComplex (n + 1) (restrict T (src c))).space :=
      hcb ▸ hrbd (hsR.2 (s.centroid_mem_convexHull (T.nonempty_of_mem_faces hs)))
    obtain ⟨f, hf, hxf⟩ :=
      (boundaryComplex (n + 1) (restrict T (src c))).mem_space_iff.mp hxbd
    have hsBd : s ∈ (boundaryComplex (n + 1) (restrict T (src c))).faces :=
      (boundaryComplex (n + 1) (restrict T (src c))).down_closed hf
        (face_subset_of_mem_openSimplex_of_mem_convexHull (restrict T (src c)) hsC
          (boundaryComplex_faces_subset (n + 1) (restrict T (src c)) hf)
          (centroid_mem_openSimplex (T.nonempty_of_mem_faces hs)) hxf)
        (T.nonempty_of_mem_faces hs)
    have hballc : IsPLBall (n + 1) (restrict T (src c)).space :=
      (hTcell c hcB).symm ▸ (hdc ▸ hball c)
    have hman := hballc.isCombinatorialManifoldWithBoundary
    exact (hman.mem_boundaryComplex_iff_unique_coface _ hscard).mp hsBd
  obtain ⟨a, hda, hra, haB, hva⟩ := howner v hv
  obtain ⟨b, hdb, hrb, hbB, hwb⟩ := howner w hw
  have hab : a ≠ b := by
    intro heq
    subst b
    obtain ⟨u, hu⟩ := hunique a hda hra haB
    have hvm : v ∈ {y | y ∉ s ∧ insert y s ∈ (restrict T (src a)).faces} :=
      ⟨hv.1, hv.2, hva⟩
    have hwm : w ∈ {y | y ∉ s ∧ insert y s ∈ (restrict T (src a)).faces} :=
      ⟨hw.1, hw.2, hwb⟩
    rw [hu, mem_singleton_iff] at hvm hwm
    exact hvw (hvm.trans hwm.symm)
  refine ⟨a, b, hab, hda, hdb, hra, haB, hrb, hbB, ?_⟩
  intro c hdc hrc hcB
  obtain ⟨u, hu⟩ := hunique c hdc hrc hcB
  have hum : u ∉ s ∧ insert u s ∈ (restrict T (src c)).faces := by
    change u ∈ {y | y ∉ s ∧ insert y s ∈ (restrict T (src c)).faces}
    rw [hu]
    exact mem_singleton u
  have huvw : u = v ∨ u = w := by
    exact hpair.subset ⟨hum.1, hum.2.1⟩
  have heq (d : ι) (hdd : dim d = n + 1)
      (hud : convexHull ℝ (↑(insert u s) : Set E) ⊆ src d) : c = d := by
    have hcsub : src c ⊆ src d := source_subset_of_top_simplex hball hinter hstrict T hTcell
      hcB hum.2.1 (by rw [Finset.card_insert_of_notMem hum.1, hscard, hdc]) hum.2.2 hud
    rcases hstrict d c hcsub with h | h
    · exact h
    · omega
  rcases huvw with rfl | rfl
  · exact Or.inl (heq a hda hva)
  · exact Or.inr (heq b hdb hwb)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryThinness.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBoundaryThinness.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace CompactSourceFaceProbe

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

private theorem compact_boundary_thin
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {r l : Section34CompactLabelOf K K'} {n : ℕ}
    (hr : section34BoundedDim r = n) (hl : section34BoundedDim l = n + 2)
    (hrl : src r ⊆ srcBd l) :
    ∃ a b : Section34CompactLabelOf K K', a ≠ b ∧
      section34BoundedDim a = n + 1 ∧ section34BoundedDim b = n + 1 ∧
      src r ⊆ src a ∧ src a ⊆ srcBd l ∧ src r ⊆ src b ∧ src b ⊆ srcBd l ∧
      ∀ c : Section34CompactLabelOf K K', section34BoundedDim c = n + 1 →
        src r ⊆ src c → src c ⊆ srcBd l → c = a ∨ c = b := by
  obtain ⟨-, hK, hK', -, -, -, hcell, hboundary, hinter, hstrict, -⟩ := hcut
  let _ : Finite (Section34CompactLabelOf K K') := finite_section34CompactLabelOf hK hK'
  have hcelll : IsPLCellOn (n + 2) (src l) (srcBd l) := hl ▸ hcell l
  obtain ⟨q, hq, hqB⟩ := hcelll.exists_isPLHomeomorphOn_stdSimplex
  have hB : IsPLSphere (n + 1) (srcBd l) := hqB.symm ▸
    hq.isPLSphere_image_stdSimplexBoundary
  apply exists_pair_cofaces_of_finite_cell_decomposition
    (fun i => (hcell i).exists_isPLHomeomorphOn_stdSimplex) hboundary hinter hstrict hB ?_ hr hrl
  intro x hx
  rw [hboundary l] at hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  refine ⟨i, ?_, hxi⟩
  rw [hboundary l]
  exact subset_iUnion₂_of_subset i hi subset_rfl

theorem split_disk_boundary_thin
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (e : Section34CompactEdgeIndex K K') (p : Section34CompactMarkIndex K K')
    (hp : src (.markedPoint p) ⊆ srcBd (.splitDisk e)) :
    ∃ a b : Section34CompactLabelOf K K', a ≠ b ∧
      section34BoundedDim a = 1 ∧ section34BoundedDim b = 1 ∧
      src (.markedPoint p) ⊆ src a ∧ src a ⊆ srcBd (.splitDisk e) ∧
      src (.markedPoint p) ⊆ src b ∧ src b ⊆ srcBd (.splitDisk e) ∧
      ∀ c : Section34CompactLabelOf K K', section34BoundedDim c = 1 →
        src (.markedPoint p) ⊆ src c → src c ⊆ srcBd (.splitDisk e) → c = a ∨ c = b := by
  exact compact_boundary_thin hcut (n := 0) rfl rfl hp

theorem vertex_ball_boundary_thin
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (w : Section34CompactVertexIndex K K') (r : Section34CompactLabelOf K K')
    (hr : section34BoundedDim r = 1) (hrw : src r ⊆ srcBd (.vertexBall w)) :
    ∃ a b : Section34CompactLabelOf K K', a ≠ b ∧
      section34BoundedDim a = 2 ∧ section34BoundedDim b = 2 ∧
      src r ⊆ src a ∧ src a ⊆ srcBd (.vertexBall w) ∧
      src r ⊆ src b ∧ src b ⊆ srcBd (.vertexBall w) ∧
      ∀ c : Section34CompactLabelOf K K', section34BoundedDim c = 2 →
        src r ⊆ src c → src c ⊆ srcBd (.vertexBall w) → c = a ∨ c = b := by
  exact compact_boundary_thin hcut hr rfl hrw

end CompactSourceFaceProbe

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBoundaryThinness.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterIncidence.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

theorem Section34CompactCutFrame.faceDisk_subset_base
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (s : Section34CompactSimplexIndex K 3) : src (.faceDisk s) ⊆ C := by
  obtain ⟨hC, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hface, -⟩ := hcut
  rw [hface s, ← hC]
  exact (closure_minimal sdiff_subset
    (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed).trans (K.convexHull_subset_space s.2.1)

theorem Section34CompactCutFrame.tetraBall_subset_base
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (t : Section34CompactSimplexIndex K 4) : src (.tetraBall t) ⊆ C := by
  obtain ⟨hC, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htetra, -⟩ := hcut
  rw [htetra t, ← hC]
  exact (closure_minimal sdiff_subset
    (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed).trans (K.convexHull_subset_space t.2.1)

theorem Section34CompactCutFrame.outerArc_sdiff_base_nonempty
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (q : Section34CompactOuterEdgeIndex K K') : (src (.outerArc q) \ C).Nonempty := by
  obtain ⟨-, -, -, -, -, -, hcell, -, -, -, -, -, -, -, -, -, hout, -⟩ := hcut
  have hnon := (hcell (.outerArc q)).nonempty
  rw [hout q] at hnon ⊢
  obtain ⟨x, hx⟩ := hnon.of_closure
  exact ⟨x, subset_closure hx, hx.2⟩

theorem Section34CompactCutFrame.outerFace_sdiff_base_nonempty
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (o : Section34CompactOuterVertexIndex K K') : (src (.outerFace o) \ C).Nonempty := by
  obtain ⟨-, -, -, -, -, -, hcell, -, -, -, -, -, -, -, -, hout, -⟩ := hcut
  have hnon := (hcell (.outerFace o)).nonempty
  rw [hout o] at hnon ⊢
  obtain ⟨x, hx⟩ := hnon.of_closure
  exact ⟨x, subset_closure hx, fun h => hx.2 (Or.inl h)⟩

theorem Section34CompactCutFrame.outerArc_subset_outerFace_iff
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (q : Section34CompactOuterEdgeIndex K K') (o : Section34CompactOuterVertexIndex K K') :
    src (.outerArc q) ⊆ src (.outerFace o) ↔ o.1.1 ⊆ q.1.1 := by
  obtain ⟨-, -, -, -, -, -, -, hbd, -, -, -, -, -, hpatch, -, -, -, -, -, -, -, -, -, -, -,
    hmeet, -⟩ := id hcut
  have hqD := hcut.outerArc_subset_splitDisk q
  have hoV := (hcut.outerFace_subset_vertexBall_iff o o.1).2 rfl
  obtain ⟨z, hzq, hzC⟩ := hcut.outerArc_sdiff_base_nonempty q
  constructor
  · intro hsub
    exact hmeet o.1 q.1 ⟨z, hoV (hsub hzq), hqD hzq⟩
  · intro how
    have hDV := (hcut.splitDisk_subset_vertexBall_iff q.1 o.1).2 how
    have hDBd : src (.splitDisk q.1) ⊆ srcBd (.vertexBall o.1) := by
      rw [hbd (.vertexBall o.1)]
      exact subset_iUnion₂_of_subset (.splitDisk q.1) ⟨hDV, by simp⟩ subset_rfl
    obtain ⟨a, b, hab, hda, hdb, hqa, ha, hqb, hb, hall⟩ :=
      CompactSourceFaceProbe.vertex_ball_boundary_thin hcut o.1 (.outerArc q) rfl
        (hqD.trans hDBd)
    obtain ⟨c, hcD, hdc, hqc, hcBd⟩ : ∃ c : Section34CompactLabelOf K K',
        c ≠ .splitDisk q.1 ∧ section34BoundedDim c = 2 ∧
          src (.outerArc q) ⊆ src c ∧ src c ⊆ srcBd (.vertexBall o.1) := by
      rcases hall (.splitDisk q.1) rfl hqD hDBd with hDa | hDb
      · exact ⟨b, fun hbD => hab (hDa.symm.trans hbD.symm), hdb, hqb, hb⟩
      · exact ⟨a, fun haD => hab (haD.trans hDb), hda, hqa, ha⟩
    have hcV := hcBd.trans (hcut.srcBd_subset_src (.vertexBall o.1))
    cases c with
    | splitDisk e =>
      have heq : e = q.1 := by
        by_contra heq
        exact Set.disjoint_left.mp (hcut.disjoint_splitDisk heq) (hqc hzq) (hqD hzq)
      exact (hcD (congrArg Section34BoundedLabel.splitDisk heq)).elim
    | faceDisk s => exact (hzC (hcut.faceDisk_subset_base s (hqc hzq))).elim
    | patch x =>
      have hqT : z ∈ src (.tetraBall x.1.1) := by
        have hzx := hqc hzq
        rw [hpatch x] at hzx
        exact hzx.1
      exact (hzC (hcut.tetraBall_subset_base x.1.1 hqT)).elim
    | outerFace o' =>
      have hoo : o' = o :=
        Subtype.ext ((hcut.outerFace_subset_vertexBall_iff o' o.1).mp hcV)
      simpa only [hoo] using hqc
    | _ => simp [section34BoundedDim] at hdc

theorem Section34CompactCutFrame.not_edgeArc_subset_outerFace
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (i : Section34CompactEdgeArcIndex K K') (o : Section34CompactOuterVertexIndex K K') :
    ¬ src (.edgeArc i) ⊆ src (.outerFace o) := by
  obtain ⟨-, -, -, -, -, -, hcell, hbd, -, -, -, -, -, hpatch, hedge, -, -, -, -, -, -, -, -, -, -,
    hmeet, -⟩ := id hcut
  intro hsub
  have hiD : src (.edgeArc i) ⊆ src (.splitDisk i.1.2) := by
    rw [hedge i]
    exact inter_subset_right
  have hiT : src (.edgeArc i) ⊆ src (.tetraBall i.1.1) := by
    rw [hedge i]
    exact inter_subset_left
  have hoV := (hcut.outerFace_subset_vertexBall_iff o o.1).2 rfl
  obtain ⟨z, hz⟩ := (hcell (.edgeArc i)).nonempty
  have hwe := hmeet o.1 i.1.2 ⟨z, hoV (hsub hz), hiD hz⟩
  have hwt : Section34Incident o.1.1 i.1.1.1 := fun x hx => i.2 (hwe hx)
  let p : Section34CompactPatchIndex K K' := ⟨(i.1.1, o.1), hwt⟩
  have hpV : src (.patch p) ⊆ src (.vertexBall o.1) := by
    rw [hpatch p]
    exact inter_subset_right
  have hip : src (.edgeArc i) ⊆ src (.patch p) := by
    rw [hpatch p]
    exact subset_inter hiT (hsub.trans hoV)
  have hproper {m : Section34CompactLabelOf K K'}
      (hm : src m ⊆ src (.vertexBall o.1)) (hne : m ≠ .vertexBall o.1) :
      src m ⊆ srcBd (.vertexBall o.1) := by
    rw [hbd (.vertexBall o.1)]
    exact subset_iUnion₂_of_subset m ⟨hm, hne⟩ subset_rfl
  have hDBd := hproper ((hcut.splitDisk_subset_vertexBall_iff i.1.2 o.1).2 hwe) (by simp)
  have hpBd := hproper hpV (by simp)
  have hoBd := hproper hoV (by simp)
  obtain ⟨a, b, -, -, -, -, -, -, -, hall⟩ :=
    CompactSourceFaceProbe.vertex_ball_boundary_thin hcut o.1 (.edgeArc i) rfl
      (hiD.trans hDBd)
  have hD := hall (.splitDisk i.1.2) rfl hiD hDBd
  have hP := hall (.patch p) rfl hip hpBd
  have hO := hall (.outerFace o) rfl hsub hoBd
  rcases hD with hD | hD
  · rcases hP with hP | hP
    · cases hD.trans hP.symm
    · rcases hO with hO | hO
      · cases hD.trans hO.symm
      · cases hP.trans hO.symm
  · rcases hP with hP | hP
    · rcases hO with hO | hO
      · cases hP.trans hO.symm
      · cases hD.trans hO.symm
    · cases hD.trans hP.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterIncidence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactArcEndpoints.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

private theorem exists_pair_markedPoint_cutStep_edgeArc
    (hcut : Section34CompactCutFrame C K K' src srcBd) (i : Section34CompactEdgeArcIndex K K') :
    ∃ p q : Section34CompactMarkIndex K K', p ≠ q ∧
      Section34CompactCutStep (.markedPoint p) (.edgeArc i) ∧
      Section34CompactCutStep (.markedPoint q) (.edgeArc i) := by
  classical
  obtain ⟨-, -, -, -, hsub, -⟩ := hcut
  have hgraph := i.1.2.2.2.2
  have het : convexHull ℝ (i.1.2.1 : Set E3) ⊆ convexHull ℝ (i.1.1.1 : Set E3) :=
    convexHull_min i.2 (convex_convexHull ℝ _)
  obtain ⟨s, t, hs, ht, hsc, htc, hst, hsi, hti, hes, het'⟩ :=
    hsub.exists_two_triangles_over_graph_simplex i.1.2.2.1 i.1.1.2.1 i.1.1.2.2 hgraph het
  let s' : Section34CompactSimplexIndex K 3 := ⟨s, hs, hsc⟩
  let t' : Section34CompactSimplexIndex K 3 := ⟨t, ht, htc⟩
  let p : Section34CompactMarkIndex K K' :=
    ⟨(s', i.1.2), (subset_convexHull ℝ _).trans hes⟩
  let q : Section34CompactMarkIndex K K' :=
    ⟨(t', i.1.2), (subset_convexHull ℝ _).trans het'⟩
  refine ⟨p, q, ?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro hpq
    exact hst (congrArg (fun r : Section34CompactMarkIndex K K' => r.1.1.1) hpq)
  · exact (Finset.coe_subset.mpr hsi).trans (subset_convexHull ℝ _)
  · exact (Finset.coe_subset.mpr hti).trans (subset_convexHull ℝ _)

private theorem markedPoint_subset_edgeArc_of_step
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {p : Section34CompactMarkIndex K K'} {i : Section34CompactEdgeArcIndex K K'}
    (hstep : Section34CompactCutStep (.markedPoint p) (.edgeArc i)) :
    src (.markedPoint p) ⊆ src (.edgeArc i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmark, -, hedge, -, -, -, -, -, -, -, -, -, -, -, -,
    hface, -⟩ := hcut
  rcases hstep with ⟨he, hi⟩
  rw [hmark p, hedge i]
  exact fun x hx => ⟨hface i.1.1 p.1.1 hi hx.2, he ▸ hx.1⟩

theorem Section34CompactCutFrame.markedPoint_subset_edgeArc_iff
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (p : Section34CompactMarkIndex K K') (i : Section34CompactEdgeArcIndex K K') :
    src (.markedPoint p) ⊆ src (.edgeArc i) ↔
      p.1.2 = i.1.2 ∧ Section34Incident p.1.1.1 i.1.1.1 := by
  constructor
  · intro hp
    obtain ⟨-, -, -, -, -, -, hcell, hbd, -, hdim, -⟩ := id hcut
    have hmarkedBd (q : Section34CompactMarkIndex K K')
        (hq : src (.markedPoint q) ⊆ src (.edgeArc i)) :
        src (.markedPoint q) ⊆ srcBd (.edgeArc i) := by
      rw [hbd]
      exact fun x hx => mem_iUnion₂.mpr ⟨.markedPoint q, ⟨hq, by simp⟩, hx⟩
    have hpointEq (q r : Section34CompactMarkIndex K K')
        (hqr : src (.markedPoint q) = src (.markedPoint r)) : q = r := by
      rcases hdim (.markedPoint r) (.markedPoint q) hqr.subset with heq | hlt
      · exact Section34BoundedLabel.markedPoint.inj heq
      · simp only [section34BoundedDim, lt_self_iff_false] at hlt
    obtain ⟨p₁, p₂, hp₁₂, hs₁, hs₂⟩ := exists_pair_markedPoint_cutStep_edgeArc hcut i
    have hchoice := (hcell (.edgeArc i)).eq_or_eq_of_subset_boundary
      (hcell (.markedPoint p)) (hcell (.markedPoint p₁)) (hcell (.markedPoint p₂))
      (hmarkedBd p hp) (hmarkedBd p₁ (markedPoint_subset_edgeArc_of_step hcut hs₁))
      (hmarkedBd p₂ (markedPoint_subset_edgeArc_of_step hcut hs₂))
      (fun h => hp₁₂ (hpointEq p₁ p₂ h))
    rcases hchoice with heq | heq
    · have hpp₁ := hpointEq p p₁ heq
      subst p
      exact hs₁
    · have hpp₂ := hpointEq p p₂ heq
      subst p
      exact hs₂
  · intro hp
    exact markedPoint_subset_edgeArc_of_step hcut
      (show Section34CompactCutStep (.markedPoint p) (.edgeArc i) from hp)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactArcEndpoints.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraIncidence.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

theorem Section34CompactCutFrame.faceArc_subset_tetraBall_iff
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (a : Section34CompactArcIndex K K') (t : Section34CompactSimplexIndex K 4) :
    src (.faceArc a) ⊆ src (.tetraBall t) ↔ Section34Incident a.1.1.1 t.1 := by
  obtain ⟨-, -, hfin, -, hsub, -, hcell, -, -, -, -, harc, hmark, -, hedge, -, -, -, -, -, -, -,
    havoid, -, -, -, -, hface, -⟩ := id hcut
  constructor
  · intro hAT
    obtain ⟨e, -, -, hes, -, hwe, -, -⟩ :=
      exists_section34CompactEdgeIndex_pair_of_incident hsub hfin a.1.1 a.1.2 a.2
    let p : Section34CompactMarkIndex K K' := ⟨(a.1.1, e), hes⟩
    have hpA : src (.markedPoint p) ⊆ src (.faceArc a) :=
      (hcut.cutStep_iff_source_subset_faceArc a rfl).1 ⟨rfl, hwe⟩
    have hpE : src (.markedPoint p) ⊆ src (.splitDisk e) := by
      rw [hmark p]
      exact inter_subset_left
    have het : Section34Incident e.1 t.1 := by
      by_contra het
      obtain ⟨z, hz⟩ := (hcell (.markedPoint p)).nonempty
      have hmem : z ∈ src (.tetraBall t) ∩ src (.splitDisk e) :=
        ⟨hAT (hpA hz), hpE hz⟩
      rw [havoid t e het] at hmem
      exact hmem
    let i : Section34CompactEdgeArcIndex K K' := ⟨(t, e), het⟩
    have hpI : src (.markedPoint p) ⊆ src (.edgeArc i) := by
      rw [hedge i]
      exact subset_inter (hpA.trans hAT) hpE
    exact ((hcut.markedPoint_subset_edgeArc_iff p i).1 hpI).2
  · intro hat
    rw [harc a]
    exact inter_subset_right.trans (hface t a.1.1 hat)

theorem Section34CompactCutFrame.faceDisk_subset_tetraBall_iff
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (s : Section34CompactSimplexIndex K 3) (t : Section34CompactSimplexIndex K 4) :
    src (.faceDisk s) ⊆ src (.tetraBall t) ↔ Section34Incident s.1 t.1 := by
  classical
  obtain ⟨-, -, -, -, hsub, -, -, -, -, -, -, harc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hface, -⟩ := id hcut
  constructor
  · intro hST
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces s.2.1
    have hvK : {v} ∈ K.faces :=
      K.down_closed s.2.1 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    let w : Section34CompactVertexIndex K K' := ⟨{v}, hsub.singleton_mem hvK, by simp,
      by
        rw [Finset.coe_singleton, convexHull_singleton]
        exact fun x hx => mem_iUnion₂.mpr
          ⟨{v}, ⟨hvK, by simp⟩, by simpa only [Finset.coe_singleton, convexHull_singleton]
            using hx⟩⟩
    have hws : Section34Incident w.1 s.1 :=
      (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hv)).trans (subset_convexHull ℝ _)
    let a : Section34CompactArcIndex K K' := ⟨(s, w), hws⟩
    apply (hcut.faceArc_subset_tetraBall_iff a t).1
    rw [harc a]
    exact inter_subset_right.trans hST
  · exact hface t s

private theorem edgeArc_subset_tetraBall_iff
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (i : Section34CompactEdgeArcIndex K K') (t : Section34CompactSimplexIndex K 4) :
    src (.edgeArc i) ⊆ src (.tetraBall t) ↔ i.1.1 = t := by
  obtain ⟨-, -, -, -, -, -, hcell, -, -, -, -, -, -, -, hedge, -, -, -, -, -, -, -, havoid, -⟩ :=
    id hcut
  have hiE : src (.edgeArc i) ⊆ src (.splitDisk i.1.2) := by
    rw [hedge i]
    exact inter_subset_right
  constructor
  · intro hiT
    have het : Section34Incident i.1.2.1 t.1 := by
      by_contra het
      obtain ⟨z, hz⟩ := (hcell (.edgeArc i)).nonempty
      have hmem : z ∈ src (.tetraBall t) ∩ src (.splitDisk i.1.2) := ⟨hiT hz, hiE hz⟩
      rw [havoid t i.1.2 het] at hmem
      exact hmem
    let j : Section34CompactEdgeArcIndex K K' := ⟨(t, i.1.2), het⟩
    have hij : src (.edgeArc i) ⊆ src (.edgeArc j) := by
      rw [hedge j]
      exact subset_inter hiT hiE
    have heq := hcut.eq_of_subset_of_dim_le hij le_rfl
    exact congrArg (fun k : Section34CompactEdgeArcIndex K K' => k.1.1)
      (Section34BoundedLabel.edgeArc.inj heq)
  · intro hit
    rw [hedge i, hit]
    exact inter_subset_left

theorem Section34CompactCutFrame.cutStep_iff_source_subset_tetraBall
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m : Section34CompactLabelOf K K'} (t : Section34CompactSimplexIndex K 4)
    (hd : section34BoundedDim m = 2) :
    Section34CompactCutStep m (.tetraBall t) ↔ src m ⊆ src (.tetraBall t) := by
  cases m with
  | splitDisk e => exact ⟨False.elim, hcut.not_splitDisk_subset_tetraBall e t⟩
  | faceDisk s => exact (hcut.faceDisk_subset_tetraBall_iff s t).symm
  | patch x => exact (hcut.patch_subset_tetraBall_iff x t).symm
  | outerFace o =>
    refine ⟨False.elim, fun hsub => ?_⟩
    obtain ⟨z, hz, hzC⟩ := hcut.outerFace_sdiff_base_nonempty o
    exact hzC (hcut.tetraBall_subset_base t (hsub hz))
  | _ => simp [section34BoundedDim] at hd

theorem Section34CompactCutFrame.cutStep_iff_source_subset_patch
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m : Section34CompactLabelOf K K'} (x : Section34CompactPatchIndex K K')
    (hd : section34BoundedDim m = 1) :
    Section34CompactCutStep m (.patch x) ↔ src m ⊆ src (.patch x) := by
  obtain ⟨-, -, -, -, -, -, hcell, -, -, -, -, harc, -, hpatch, hedge, -, -, -, -, -, -, -, -, -, -,
    hmeet, -⟩ := id hcut
  rw [hpatch x]
  cases m with
  | faceArc a =>
    constructor
    · rintro ⟨hw, ht⟩
      refine subset_inter ((hcut.faceArc_subset_tetraBall_iff a x.1.1).2 ht) ?_
      rw [harc a, hw]
      exact inter_subset_left
    · intro hsub
      exact ⟨hcut.faceArc_eq_of_subset_vertexBall a x.1.2 (hsub.trans inter_subset_right),
        (hcut.faceArc_subset_tetraBall_iff a x.1.1).1 (hsub.trans inter_subset_left)⟩
  | edgeArc i =>
    have hiE : src (.edgeArc i) ⊆ src (.splitDisk i.1.2) := by
      rw [hedge i]
      exact inter_subset_right
    constructor
    · rintro ⟨ht, hw⟩
      exact subset_inter ((edgeArc_subset_tetraBall_iff hcut i x.1.1).2 ht)
        (hiE.trans ((hcut.splitDisk_subset_vertexBall_iff i.1.2 x.1.2).2 hw))
    · intro hsub
      obtain ⟨z, hz⟩ := (hcell (.edgeArc i)).nonempty
      exact ⟨(edgeArc_subset_tetraBall_iff hcut i x.1.1).1 (hsub.trans inter_subset_left),
        hmeet x.1.2 i.1.2 ⟨z, (hsub hz).2, hiE hz⟩⟩
  | outerArc q =>
    refine ⟨False.elim, fun hsub => ?_⟩
    obtain ⟨z, hz, hzC⟩ := hcut.outerArc_sdiff_base_nonempty q
    exact hzC (hcut.tetraBall_subset_base x.1.1 (hsub hz).1)
  | _ => simp [section34BoundedDim] at hd

theorem Section34CompactCutFrame.cutStep_iff_source_subset_edgeArc
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m : Section34CompactLabelOf K K'} (i : Section34CompactEdgeArcIndex K K')
    (hd : section34BoundedDim m = 0) :
    Section34CompactCutStep m (.edgeArc i) ↔ src m ⊆ src (.edgeArc i) := by
  cases m with
  | markedPoint p => exact (hcut.markedPoint_subset_edgeArc_iff p i).symm
  | _ => simp [section34BoundedDim] at hd

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraIncidence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBoundaryIncidence.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

private theorem source_subset_boundary_of_ne
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    {m l : Section34CompactLabelOf K K'} (hml : src m ⊆ src l) (hne : m ≠ l) :
    src m ⊆ srcBd l := by
  obtain ⟨-, -, -, -, -, -, -, hbd, -⟩ := hcut
  rw [hbd l]
  exact subset_iUnion₂_of_subset m ⟨hml, hne⟩ subset_rfl

theorem Section34CompactCutFrame.tetra_eq_of_boundary_triangle
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (s : Section34CompactSimplexIndex K 3)
    (hs : convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space)
    {t u : Section34CompactSimplexIndex K 4}
    (hst : Section34Incident s.1 t.1) (hsu : Section34Incident s.1 u.1) : t = u := by
  classical
  let _ : DecidableEq E3 := Classical.decEq E3
  obtain ⟨-, hK, -, hman, -⟩ := hcut
  let _ : Finite K.faces := hK.to_subtype
  have hfront := frontier_space_eq_boundaryComplex_space (n := 2) hman
  have hsBd : s.1 ∈ (boundaryComplex 3 K).faces := by
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K) s.2.1
      (centroid_mem_openSimplex (K.nonempty_of_mem_faces s.2.1))
    rw [← hfront]
    exact hs (s.1.centroid_mem_convexHull (K.nonempty_of_mem_faces s.2.1))
  obtain ⟨v, hv⟩ := (hman.mem_boundaryComplex_iff_unique_coface K s.2.2).mp hsBd
  have huniq (a : Section34CompactSimplexIndex K 4) (hsa : Section34Incident s.1 a.1) :
      a.1 = insert v s.1 := by
    have hsub : s.1 ⊆ a.1 := face_subset_of_mem_openSimplex_of_mem_convexHull K s.2.1 a.2.1
      (centroid_mem_openSimplex (K.nonempty_of_mem_faces s.2.1))
      (convexHull_min hsa (convex_convexHull ℝ _)
        (s.1.centroid_mem_convexHull (K.nonempty_of_mem_faces s.2.1)))
    obtain ⟨w, hws, hwa⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨hsub, by rw [s.2.2, a.2.2]⟩
    have hw : w ∈ {x | x ∉ s.1 ∧ insert x s.1 ∈ K.faces} :=
      ⟨hws, hwa.symm ▸ a.2.1⟩
    have hwv : w = v := hv.subset hw
    rw [← hwa, hwv]
  exact Subtype.ext ((huniq t hst).trans (huniq u hsu).symm)

theorem Section34CompactCutFrame.exists_tetra_pair_of_not_boundary_triangle
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (s : Section34CompactSimplexIndex K 3)
    (hs : ¬ convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space) :
    ∃ t u : Section34CompactSimplexIndex K 4, t ≠ u ∧
      Section34Incident s.1 t.1 ∧ Section34Incident s.1 u.1 := by
  classical
  let _ : DecidableEq E3 := Classical.decEq E3
  obtain ⟨-, hK, -, hman, -⟩ := hcut
  let _ : Finite K.faces := hK.to_subtype
  have hsBd : s.1 ∉ (boundaryComplex 3 K).faces := by
    intro h
    apply hs
    rw [frontier_space_eq_boundaryComplex_space (n := 2) hman]
    exact (boundaryComplex 3 K).convexHull_subset_space h
  obtain ⟨v, w, hvw, hpair⟩ :=
    hman.codimension_one_cofaces_of_notMem_boundary K s.2.1 s.2.2 hsBd
  have hv : v ∉ s.1 ∧ insert v s.1 ∈ K.faces :=
    hpair.symm.subset (mem_insert v {w})
  have hw : w ∉ s.1 ∧ insert w s.1 ∈ K.faces :=
    hpair.symm.subset (mem_insert_of_mem v (mem_singleton w))
  let t : Section34CompactSimplexIndex K 4 :=
    ⟨insert v s.1, hv.2, by rw [Finset.card_insert_of_notMem hv.1, s.2.2]⟩
  let u : Section34CompactSimplexIndex K 4 :=
    ⟨insert w s.1, hw.2, by rw [Finset.card_insert_of_notMem hw.1, s.2.2]⟩
  refine ⟨t, u, ?_, ?_, ?_⟩
  · intro htu
    have hvu : v ∈ insert w s.1 := by
      change v ∈ u.1
      rw [← htu]
      exact Finset.mem_insert_self v s.1
    exact hvw ((Finset.mem_insert.mp hvu).resolve_right hv.1)
  · exact (Finset.coe_subset.mpr (Finset.subset_insert v s.1)).trans (subset_convexHull ℝ _)
  · exact (Finset.coe_subset.mpr (Finset.subset_insert w s.1)).trans (subset_convexHull ℝ _)

theorem Section34CompactCutFrame.faceArc_subset_outerFace_iff
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (a : Section34CompactArcIndex K K') (o : Section34CompactOuterVertexIndex K K') :
    src (.faceArc a) ⊆ src (.outerFace o) ↔ a.1.2 = o.1 ∧
      convexHull ℝ (a.1.1.1 : Set E3) ⊆ frontier K.space := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, harc, -, hpatch, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hex⟩ := id hcut
  have hAV : src (.faceArc a) ⊆ src (.vertexBall a.1.2) := by
    rw [harc a]
    exact inter_subset_left
  have hABd := source_subset_boundary_of_ne hcut hAV (by simp)
  let p (t : Section34CompactSimplexIndex K 4) (ht : Section34Incident a.1.1.1 t.1) :
      Section34CompactPatchIndex K K' :=
    ⟨(t, a.1.2), a.2.trans (convexHull_min ht (convex_convexHull ℝ _))⟩
  have hpV (t : Section34CompactSimplexIndex K 4) (ht : Section34Incident a.1.1.1 t.1) :
      src (.patch (p t ht)) ⊆ src (.vertexBall a.1.2) := by
    rw [hpatch (p t ht)]
    exact inter_subset_right
  have hAp (t : Section34CompactSimplexIndex K 4) (ht : Section34Incident a.1.1.1 t.1) :
      src (.faceArc a) ⊆ src (.patch (p t ht)) := by
    rw [hpatch (p t ht)]
    exact subset_inter ((hcut.faceArc_subset_tetraBall_iff a t).2 ht) hAV
  have hpBd (t : Section34CompactSimplexIndex K 4) (ht : Section34Incident a.1.1.1 t.1) :
      src (.patch (p t ht)) ⊆ srcBd (.vertexBall a.1.2) :=
    source_subset_boundary_of_ne hcut (hpV t ht) (by simp)
  have hoV := (hcut.outerFace_subset_vertexBall_iff o o.1).2 rfl
  constructor
  · intro hAO
    have hwo := hcut.faceArc_eq_of_subset_vertexBall a o.1 (hAO.trans hoV)
    refine ⟨hwo, ?_⟩
    by_contra hs
    obtain ⟨t, u, htu, ht, hu⟩ := hcut.exists_tetra_pair_of_not_boundary_triangle a.1.1 hs
    have hoV' : src (.outerFace o) ⊆ src (.vertexBall a.1.2) := by
      rw [hwo]
      exact hoV
    have hoBd := source_subset_boundary_of_ne hcut hoV' (by simp)
    obtain ⟨f, g, -, -, -, -, -, -, -, hall⟩ :=
      CompactSourceFaceProbe.vertex_ball_boundary_thin hcut a.1.2 (.faceArc a) rfl hABd
    have hA := hall (.patch (p t ht)) rfl (hAp t ht) (hpBd t ht)
    have hB := hall (.patch (p u hu)) rfl (hAp u hu) (hpBd u hu)
    have hO := hall (.outerFace o) rfl hAO hoBd
    have hne : (.patch (p t ht) : Section34CompactLabelOf K K') ≠ .patch (p u hu) := by
      intro h
      exact htu (congrArg (fun x : Section34CompactPatchIndex K K' => x.1.1)
        (Section34BoundedLabel.patch.inj h))
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hO with hO | hO
    all_goals first
      | exact hne (hA.trans hB.symm)
      | cases hA.trans hO.symm
      | cases hB.trans hO.symm
  · rintro ⟨hwo, hs⟩
    obtain ⟨t, ht⟩ := hex a.1.1
    obtain ⟨f, g, hfg, hdf, hdg, hAf, hf, hAg, hg, hall⟩ :=
      CompactSourceFaceProbe.vertex_ball_boundary_thin hcut a.1.2 (.faceArc a) rfl hABd
    obtain ⟨c, hcP, hdc, hAc, hcBd⟩ : ∃ c : Section34CompactLabelOf K K',
        c ≠ .patch (p t ht) ∧ section34BoundedDim c = 2 ∧
          src (.faceArc a) ⊆ src c ∧ src c ⊆ srcBd (.vertexBall a.1.2) := by
      rcases hall (.patch (p t ht)) rfl (hAp t ht) (hpBd t ht) with hPf | hPg
      · exact ⟨g, fun hgP => hfg (hPf.symm.trans hgP.symm), hdg, hAg, hg⟩
      · exact ⟨f, fun hfP => hfg (hfP.trans hPg), hdf, hAf, hf⟩
    have hcV := hcBd.trans (hcut.srcBd_subset_src (.vertexBall a.1.2))
    cases c with
    | splitDisk e =>
      have h := (hcut.cutStep_iff_source_subset_splitDisk e rfl).2 hAc
      exact h.elim
    | faceDisk s => exact (hcut.not_faceDisk_subset_vertexBall s a.1.2 hcV).elim
    | patch x =>
      have hxw := hcut.patch_eq_of_subset_vertexBall x a.1.2 hcV
      have hAT : src (.faceArc a) ⊆ src (.tetraBall x.1.1) := by
        rw [hpatch x] at hAc
        exact hAc.trans inter_subset_left
      have hxs := (hcut.faceArc_subset_tetraBall_iff a x.1.1).1 hAT
      have hxt := hcut.tetra_eq_of_boundary_triangle a.1.1 hs hxs ht
      have hxp : x = p t ht := Subtype.ext (Prod.ext hxt hxw)
      exact (hcP (congrArg Section34BoundedLabel.patch hxp)).elim
    | outerFace o' =>
      have hoo : o' = o := Subtype.ext
        (((hcut.outerFace_subset_vertexBall_iff o' a.1.2).1 hcV).trans hwo)
      simpa only [hoo] using hAc
    | _ => simp [section34BoundedDim] at hdc

theorem Section34CompactCutFrame.markedPoint_subset_outerArc_iff
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (p : Section34CompactMarkIndex K K') (q : Section34CompactOuterEdgeIndex K K') :
    src (.markedPoint p) ⊆ src (.outerArc q) ↔ p.1.2 = q.1 ∧
      convexHull ℝ (p.1.1.1 : Set E3) ⊆ frontier K.space := by
  obtain ⟨-, -, -, -, -, -, hcell, -, -, -, -, -, hmark, -, hedge, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hex⟩ := id hcut
  have hPD : src (.markedPoint p) ⊆ src (.splitDisk p.1.2) := by
    rw [hmark p]
    exact inter_subset_left
  have hQD := hcut.outerArc_subset_splitDisk q
  let i (t : Section34CompactSimplexIndex K 4) (ht : Section34Incident p.1.1.1 t.1) :
      Section34CompactEdgeArcIndex K K' :=
    ⟨(t, p.1.2), p.2.trans (convexHull_min ht (convex_convexHull ℝ _))⟩
  have hPi (t : Section34CompactSimplexIndex K 4) (ht : Section34Incident p.1.1.1 t.1) :
      src (.markedPoint p) ⊆ src (.edgeArc (i t ht)) :=
    (hcut.markedPoint_subset_edgeArc_iff p (i t ht)).2 ⟨rfl, ht⟩
  have hiD (t : Section34CompactSimplexIndex K 4) (ht : Section34Incident p.1.1.1 t.1) :
      src (.edgeArc (i t ht)) ⊆ src (.splitDisk p.1.2) := by
    rw [hedge (i t ht)]
    exact inter_subset_right
  have hiBd (t : Section34CompactSimplexIndex K 4) (ht : Section34Incident p.1.1.1 t.1) :
      src (.edgeArc (i t ht)) ⊆ srcBd (.splitDisk p.1.2) :=
    source_subset_boundary_of_ne hcut (hiD t ht) (by simp)
  constructor
  · intro hPQ
    have he : p.1.2 = q.1 := by
      by_contra he
      obtain ⟨z, hz⟩ := (hcell (.markedPoint p)).nonempty
      exact Set.disjoint_left.mp (hcut.disjoint_splitDisk he) (hPD hz) (hQD (hPQ hz))
    refine ⟨he, ?_⟩
    have hQD' : src (.outerArc q) ⊆ src (.splitDisk p.1.2) := by
      rw [he]
      exact hQD
    have hQBd := source_subset_boundary_of_ne hcut hQD' (by simp)
    by_contra hs
    obtain ⟨t, u, htu, ht, hu⟩ := hcut.exists_tetra_pair_of_not_boundary_triangle p.1.1 hs
    obtain ⟨f, g, -, -, -, -, -, -, -, hall⟩ :=
      CompactSourceFaceProbe.split_disk_boundary_thin hcut p.1.2 p (hPQ.trans hQBd)
    have hA := hall (.edgeArc (i t ht)) rfl (hPi t ht) (hiBd t ht)
    have hB := hall (.edgeArc (i u hu)) rfl (hPi u hu) (hiBd u hu)
    have hO := hall (.outerArc q) rfl hPQ hQBd
    have hne : (.edgeArc (i t ht) : Section34CompactLabelOf K K') ≠ .edgeArc (i u hu) := by
      intro h
      exact htu (congrArg (fun x : Section34CompactEdgeArcIndex K K' => x.1.1)
        (Section34BoundedLabel.edgeArc.inj h))
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hO with hO | hO
    all_goals first
      | exact hne (hA.trans hB.symm)
      | cases hA.trans hO.symm
      | cases hB.trans hO.symm
  · rintro ⟨he, hs⟩
    obtain ⟨t, ht⟩ := hex p.1.1
    obtain ⟨f, g, hfg, hdf, hdg, hPf, hf, hPg, hg, hall⟩ :=
      CompactSourceFaceProbe.split_disk_boundary_thin hcut p.1.2 p ((hPi t ht).trans (hiBd t ht))
    obtain ⟨c, hci, hdc, hPc, hcBd⟩ : ∃ c : Section34CompactLabelOf K K',
        c ≠ .edgeArc (i t ht) ∧ section34BoundedDim c = 1 ∧
          src (.markedPoint p) ⊆ src c ∧ src c ⊆ srcBd (.splitDisk p.1.2) := by
      rcases hall (.edgeArc (i t ht)) rfl (hPi t ht) (hiBd t ht) with hif | hig
      · exact ⟨g, fun hgi => hfg (hif.symm.trans hgi.symm), hdg, hPg, hg⟩
      · exact ⟨f, fun hfi => hfg (hfi.trans hig), hdf, hPf, hf⟩
    have hcD := hcBd.trans (hcut.srcBd_subset_src (.splitDisk p.1.2))
    have hstep := (hcut.cutStep_iff_source_subset_splitDisk p.1.2 hdc).2 hcD
    cases c with
    | edgeArc j =>
      have hje : j.1.2 = p.1.2 := hstep
      have hsj := ((hcut.markedPoint_subset_edgeArc_iff p j).1 hPc).2
      have hjt := hcut.tetra_eq_of_boundary_triangle p.1.1 hs hsj ht
      have hji : j = i t ht := Subtype.ext (Prod.ext hjt hje)
      exact (hci (congrArg Section34BoundedLabel.edgeArc hji)).elim
    | outerArc q' =>
      have hqe : q'.1 = p.1.2 := hstep
      have hqq : q' = q := Subtype.ext (hqe.trans he)
      simpa only [hqq] using hPc
    | _ => simp [Section34CompactCutStep] at hstep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBoundaryIncidence.lean ======
