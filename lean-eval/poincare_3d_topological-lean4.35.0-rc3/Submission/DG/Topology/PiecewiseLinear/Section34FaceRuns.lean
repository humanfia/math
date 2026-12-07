-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraCarriers.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceDiskIncidence.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLDiskChartArcSplit.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceRuns.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteManifoldCofaces
import Submission.DG.Topology.PiecewiseLinear.Section34TargetCells
import Submission.DG.Topology.PiecewiseLinear.PLCellOnEndpoints
import Submission.DG.Topology.PiecewiseLinear.PLCellOnIntrinsicInterior
import Submission.DG.Topology.PiecewiseLinear.CircleArcSplit
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskPrism

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraCarriers.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {f₁ : M₁ → M₂} {tgtV tgtVBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {tgtE tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

theorem Section34CutFrame.exists_tetrahedron_of_subdivision_face
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) {s : Finset Ea}
    (hs : s ∈ 𝒦'.complex.faces) :
    ∃ t : Section34SimplexIndex 𝒦 4, Section34Incident s t.1 := by
  obtain ⟨r, hr, hsr⟩ := hcut.2.1.exists_face_subset hs
  obtain ⟨t, ht, hrt, hcard⟩ := 𝒦.exists_tetrahedron_superset hcut.1 hr
  refine ⟨⟨t, ht, hcard⟩, ?_⟩
  exact (subset_convexHull ℝ _).trans
    (hsr.trans (convexHull_mono (Finset.coe_subset.mpr hrt)))

theorem Section34CutFrame.exists_simplexIndex_four_of_edge
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ t : Section34SimplexIndex 𝒦 4, Section34Incident e.1 t.1 := by
  exact hcut.exists_tetrahedron_of_subdivision_face e.2.1

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.exists_chart_tetrahedron
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) (t : Section34SimplexIndex 𝒦 4) :
    ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, H t.1 ⊆ c.source ∧
      (∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 t.1 → tgtV w ⊆ c.source) ∧
      ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 → fbl s ⊆ c.source := by
  obtain ⟨-, hcarrier, -, hext, -⟩ := hdata
  obtain ⟨-, -, -, -, -, hchart⟩ := hcarrier
  obtain ⟨c, hc, hHc⟩ := hchart t.1 t.2.1
  have hobs := (hext.1 t).trans (interior_subset.trans hHc)
  refine ⟨c, hc, hHc, ?_, ?_⟩
  · intro w hw z hz
    exact hobs (Or.inl (mem_iUnion₂.mpr ⟨⟨(t, w), hw⟩, rfl, hz⟩))
  · intro s hs z hz
    exact hobs (Or.inr (mem_iUnion₂.mpr ⟨s, hs, hz⟩))

theorem Section34NormalPlus.exists_chart_vertexBalls_of_edge
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ c ∈ (plGroupoid 3).maximalAtlas M₂,
      ∀ w : Section34VertexIndex 𝒦 𝒦', w.1 ⊆ e.1 → tgtV w ⊆ c.source := by
  obtain ⟨t, het⟩ := hdata.1.exists_simplexIndex_four_of_edge e
  obtain ⟨c, hc, -, hVc, -⟩ := hdata.exists_chart_tetrahedron t
  exact ⟨c, hc, fun w hw => hVc w ((Finset.coe_subset.mpr hw).trans het)⟩

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.vertexBall_boundary_eq_image
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) (w : Section34VertexIndex 𝒦 𝒦') :
    tgtVBd w = section34VertexBallImage srcBd f₁ w := by
  obtain ⟨hcut, -, hgraph, -, -, hV, -, hcell, -⟩ := hdata
  have himage := hcut.isPLCellOn_vertexBallImage hgraph.2.2.1 w
  have htarget := hcell w
  rw [hV w] at htarget
  exact htarget.boundary_eq himage

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.splitDisk_boundary_eq_image
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) (e : Section34EdgeIndex 𝒦 𝒦') :
    tgtEBd e = section34SplitDiskImage srcBd f₁ e := by
  obtain ⟨hcut, -, hgraph, -, -, -, hE, -, hcell, -⟩ := hdata
  have himage := hcut.isPLCellOn_splitDiskImage hgraph.2.2.1 e
  have htarget := hcell e
  rw [hE e] at htarget
  exact htarget.boundary_eq himage

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraCarriers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceDiskIncidence.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {f₁ : M₁ → M₂} {tgtV tgtVBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {tgtE tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}

theorem Section34FaceDiskFamily.faceDisk_inter_splitDisk_subset
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' tgtV tgtE tgtEBd fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) (s : Section34SimplexIndex 𝒦 3) (e : Section34EdgeIndex 𝒦 𝒦') :
    tgtD s ∩ tgtE e ⊆ tgtDBd s ∩ tgtEBd e := by
  obtain ⟨hcut, -, hgraph, -, -, hV, hE, -⟩ := id hdata
  have hf₁ := hgraph.2.2.1
  obtain ⟨-, -, hD3, hD4, -⟩ := id hdisk
  rintro z ⟨hzD, hzE⟩
  have hzE' : z ∈ section34SplitDiskImage src f₁ e := by rwa [hE e] at hzE
  obtain ⟨w, w', -, -, he⟩ := hcut.splitDiskImage_eq_inter hf₁.injOn e
  have hzV : z ∈ ⋃ v, tgtV v := by
    rw [he] at hzE'
    refine mem_iUnion.mpr ⟨w, ?_⟩
    rw [hV w]
    exact hzE'.1
  have hzDb : z ∈ tgtDBd s := by rw [← hD3 s]; exact ⟨hzD, hzV⟩
  refine ⟨hzDb, ?_⟩
  by_contra hzb
  obtain ⟨c, hc, hVc⟩ := hdata.exists_chart_vertexBalls_of_edge e
  have hVci : ∀ w : Section34VertexIndex 𝒦 𝒦', w.1 ⊆ e.1 →
      section34VertexBallImage src f₁ w ⊆ c.source := by
    intro w hw
    rw [section34VertexBallImage, ← hV w]
    exact hVc w hw
  have hznot : z ∉ section34SplitDiskImage srcBd f₁ e := by
    rwa [← hdata.splitDisk_boundary_eq_image e]
  have hzint := hcut.splitDiskImage_sdiff_subset_interior hf₁ e hc hVci ⟨hzE', hznot⟩
  apply (hD4 s hzDb).2
  refine interior_mono (iUnion₂_subset fun w _ => ?_) hzint
  rw [section34VertexBallImage, ← hV w]
  exact subset_iUnion tgtV w

theorem Section34FaceDiskFamily.faceDisk_inter_splitDisk_eq
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' tgtV tgtE tgtEBd fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) (p : Section34MarkIndex 𝒦 𝒦') :
    tgtD p.1.1 ∩ tgtE p.1.2 = tgtP p := by
  have hsub := hdisk.faceDisk_inter_splitDisk_subset hdata p.1.1 p.1.2
  obtain ⟨hD, -, -, -, -, -, -, -, -, hP, -⟩ := hdisk
  obtain ⟨-, -, -, -, -, -, -, -, hE, -⟩ := hdata
  rw [← hP p]
  exact Subset.antisymm hsub
    (inter_subset_inter (hD p.1.1).boundary_subset (hE p.1.2).boundary_subset)

theorem Section34FaceDiskFamily.faceDisk_inter_splitDisk_eq_empty
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' tgtV tgtE tgtEBd fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) {s : Section34SimplexIndex 𝒦 3} {e : Section34EdgeIndex 𝒦 𝒦'}
    (hse : ¬ Section34Incident e.1 s.1) : tgtD s ∩ tgtE e = ∅ := by
  have hsub := hdisk.faceDisk_inter_splitDisk_subset hdata s e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hP, -⟩ := hdisk
  exact subset_eq_empty hsub (hP s e hse)

omit [FiniteDimensional ℝ Ea] in
theorem Section34FaceDiskFamily.faceDisk_inter_vertexBall_eq
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' tgtV tgtE tgtEBd fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (a : Section34ArcIndex 𝒦 𝒦') : tgtD a.1.1 ∩ tgtV a.1.2 = tgtA a := by
  obtain ⟨hD, -, hD3, -, -, -, hA, -⟩ := hdisk
  rw [← hA a]
  apply Subset.antisymm
  · rintro z ⟨hzD, hzV⟩
    refine ⟨?_, hzV⟩
    rw [← hD3 a.1.1]
    exact ⟨hzD, mem_iUnion.mpr ⟨a.1.2, hzV⟩⟩
  · exact inter_subset_inter_left _ (hD a.1.1).boundary_subset

omit [FiniteDimensional ℝ Ea] in
theorem Section34FaceDiskFamily.exists_mem_faceArc_notMem_splitDisk
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' tgtV tgtE tgtEBd fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (a : Section34ArcIndex 𝒦 𝒦') : ∃ z ∈ tgtA a, ∀ e : Section34EdgeIndex 𝒦 𝒦', z ∉ tgtE e := by
  obtain ⟨-, -, -, -, -, hA, -, -, -, -, -, hAb⟩ := hdisk
  obtain ⟨z, hzA, hzB⟩ := (hA a).sdiff_boundary_nonempty
  refine ⟨z, hzA, fun e hze => hzB ?_⟩
  rw [hAb a]
  exact ⟨hzA, mem_iUnion.mpr ⟨e, hze⟩⟩

theorem Section34FaceDiskFamily.exists_faceDisk_inter_splitDisk_eq_singleton
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' tgtV tgtE tgtEBd fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) (s : Section34SimplexIndex 𝒦 3) (e : Section34EdgeIndex 𝒦 𝒦')
    (hse : Section34Incident e.1 s.1) :
    ∃ p : M₂, tgtD s ∩ tgtE e = {p} ∧ p ∈ tgtEBd e := by
  have heq := hdisk.faceDisk_inter_splitDisk_eq hdata ⟨(s, e), hse⟩
  obtain ⟨-, -, -, -, -, -, -, -, hP9, hP10, -⟩ := hdisk
  obtain ⟨p, hp⟩ := (hP9 ⟨(s, e), hse⟩).exists_eq_singleton
  refine ⟨p, heq.trans hp, ?_⟩
  have hpm : p ∈ tgtP ⟨(s, e), hse⟩ := hp.symm ▸ mem_singleton p
  rw [← hP10 ⟨(s, e), hse⟩] at hpm
  exact hpm.2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceDiskIncidence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLDiskChartArcSplit.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem IsPLCellOn.exists_arcs_in_chart_of_boundary_partition {D DB A B : Set M}
    (hD : IsPLCellOn 2 D DB) (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = DB)
    {p q : M} (hpq : p ≠ q) (hcap : A ∩ B = {p, q})
    (hAne : (A \ {p, q}).Nonempty) (hBne : (B \ {p, q}).Nonempty)
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hDc : D ⊆ c.source) :
    (∃ γ₁ : ℝ → EuclideanSpace ℝ (Fin 3), IsPLHomeomorphOn γ₁ (Icc 0 1) (c '' A) ∧
      γ₁ 0 = c p ∧ γ₁ 1 = c q) ∧
    ∃ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3), IsPLHomeomorphOn γ₂ (Icc 0 1) (c '' B) ∧
      γ₂ 0 = c p ∧ γ₂ 1 = c q := by
  have hAD : A ⊆ D := subset_union_left.trans (hAB.subset.trans hD.boundary_subset)
  have hBD : B ⊆ D := subset_union_right.trans (hAB.subset.trans hD.boundary_subset)
  have hAc : A ⊆ c.source := hAD.trans hDc
  have hBc : B ⊆ c.source := hBD.trans hDc
  have hpA : p ∈ A := (hcap.symm.subset (mem_insert p {q})).1
  have hqA : q ∈ A := (hcap.symm.subset (mem_insert_of_mem p (mem_singleton q))).1
  have hpc := hAc hpA
  have hqc := hAc hqA
  have hpqi : c p ≠ c q := fun h => hpq (c.injOn hpc hqc h)
  have hAi : IsClosed (c '' A) :=
    ((hD.isCompact.of_isClosed_subset hA hAD).image_of_continuousOn
      (c.continuousOn.mono hAc)).isClosed
  have hBi : IsClosed (c '' B) :=
    ((hD.isCompact.of_isClosed_subset hB hBD).image_of_continuousOn
      (c.continuousOn.mono hBc)).isClosed
  obtain ⟨r, hr, hrb⟩ := hD.exists_isPLHomeomorphOn_image_chart hc hDc
  have hcircle : IsPLSphere 1 (c '' DB) := by
    rw [hrb]
    exact ⟨r, hr.restrict isPolyhedron_stdSimplexBoundary_two fun x hx => hx.1⟩
  have hABi : c '' A ∪ c '' B = c '' DB := by rw [← image_union, hAB]
  have hcapi : c '' A ∩ c '' B = {c p, c q} := by
    have hi : c '' (A ∩ B) = c '' A ∩ c '' B := c.injOn.image_inter hAc hBc
    rw [← hi, hcap, image_pair]
  have hne : ∀ T : Set M, T ⊆ c.source → (T \ {p, q}).Nonempty →
      (c '' T \ {c p, c q}).Nonempty := by
    rintro T hTc ⟨z, hzT, hzne⟩
    refine ⟨c z, mem_image_of_mem c hzT, fun hz => hzne ?_⟩
    rcases hz with hz | hz
    · exact Or.inl (c.injOn (hTc hzT) hpc hz)
    · exact Or.inr (c.injOn (hTc hzT) hqc (mem_singleton_iff.mp hz))
  refine ⟨hcircle.exists_isPLHomeomorphOn_Icc_of_union_eq_of_inter_eq_pair hAi hBi hABi hpqi
    hcapi (hne A hAc hAne) (hne B hBc hBne), ?_⟩
  rw [union_comm] at hABi
  rw [inter_comm] at hcapi
  exact hcircle.exists_isPLHomeomorphOn_Icc_of_union_eq_of_inter_eq_pair hBi hAi hABi hpqi
    hcapi (hne B hBc hBne) (hne A hAc hAne)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLDiskChartArcSplit.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceRuns.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {f₁ : M₁ → M₂} {tgtV tgtVBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {tgtE tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}

omit [FiniteDimensional ℝ Ea] in
theorem Section34FaceDiskFamily.exists_arcs_of_inter_eq_pair
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' tgtV tgtE tgtEBd fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (s : Section34SimplexIndex 𝒦 3) {B₁ B₂ : Set M₂} (hB₁ : IsClosed B₁)
    (hB₂ : IsClosed B₂) (hcover : tgtDBd s ⊆ B₁ ∪ B₂)
    (hsub : B₁ ∪ B₂ ⊆ ⋃ w, tgtV w) {p q : M₂} (hpq : p ≠ q)
    (hinter : tgtD s ∩ B₁ ∩ B₂ = {p, q}) (hne₁ : ((tgtD s ∩ B₁) \ {p, q}).Nonempty)
    (hne₂ : ((tgtD s ∩ B₂) \ {p, q}).Nonempty)
    {chart : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
    (hchart : chart ∈ (plGroupoid 3).maximalAtlas M₂) (hDc : tgtD s ⊆ chart.source) :
    tgtDBd s = tgtD s ∩ B₁ ∪ tgtD s ∩ B₂ ∧
      (∃ γ₁ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn γ₁ (Icc 0 1) (chart '' (tgtD s ∩ B₁)) ∧
        γ₁ 0 = chart p ∧ γ₁ 1 = chart q) ∧
      ∃ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn γ₂ (Icc 0 1) (chart '' (tgtD s ∩ B₂)) ∧
        γ₂ 0 = chart p ∧ γ₂ 1 = chart q := by
  obtain ⟨hD, -, hD3, -⟩ := hdisk
  have hDc' : IsClosed (tgtD s) := (hD s).isCompact.isClosed
  have hunion : tgtD s ∩ B₁ ∪ tgtD s ∩ B₂ = tgtDBd s := by
    rw [← inter_union_distrib_left]
    apply Subset.antisymm
    · rw [← hD3 s]
      exact inter_subset_inter_right _ hsub
    · exact subset_inter (hD s).boundary_subset hcover
  have hinter' : tgtD s ∩ B₁ ∩ (tgtD s ∩ B₂) = {p, q} := by
    rw [← hinter]
    ext z
    simp only [mem_inter_iff]
    tauto
  exact ⟨hunion.symm, (hD s).exists_arcs_in_chart_of_boundary_partition (hDc'.inter hB₁)
    (hDc'.inter hB₂) hunion hpq hinter' hne₁ hne₂ hchart hDc⟩

omit [FiniteDimensional ℝ Ea] in
theorem Section34FaceDiskFamily.exists_arcs_of_holes
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (tgtV)
      (tgtE) (tgtEBd)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {B₁ B₂ : Set M₂} (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (hsub : B₁ ∪ B₂ ⊆ ⋃ w, tgtV w) {H : Fin 4 → Set M₂}
    (hHE : ∀ k, ∃ e : Section34EdgeIndex 𝒦 𝒦', H k = tgtE e)
    (h12 : B₁ ∩ B₂ = ⋃ k, H k) (s : Section34SimplexIndex 𝒦 3)
    (hcov : ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 →
      tgtV w ⊆ B₁ ∪ B₂)
    {i j : Fin 4} {p q : M₂} (hHi : tgtD s ∩ H i = {p}) (hHj : tgtD s ∩ H j = {q})
    (hHij : Disjoint (H i) (H j)) (hHo : ∀ k, k ≠ i → k ≠ j → tgtD s ∩ H k = ∅)
    {w₁ w₂ : Section34VertexIndex 𝒦 𝒦'} (hw₁ : Section34Incident w₁.1 s.1)
    (hw₂ : Section34Incident w₂.1 s.1) (hV₁ : tgtV w₁ ⊆ B₁)
    (hV₂ : tgtV w₂ ⊆ B₂)
    {chart : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
    (hchart : chart ∈ (plGroupoid 3).maximalAtlas M₂) (hDc : tgtD s ⊆ chart.source) :
    p ≠ q ∧ tgtDBd s = tgtD s ∩ B₁ ∪ tgtD s ∩ B₂ ∧ tgtD s ∩ B₁ ∩ (tgtD s ∩ B₂) = {p, q} ∧
      (∃ γ₁ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn γ₁ (Icc 0 1) (chart '' (tgtD s ∩ B₁)) ∧
        γ₁ 0 = chart p ∧ γ₁ 1 = chart q) ∧
      ∃ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn γ₂ (Icc 0 1) (chart '' (tgtD s ∩ B₂)) ∧
        γ₂ 0 = chart p ∧ γ₂ 1 = chart q := by
  have hpH : p ∈ H i := (hHi.symm.subset (mem_singleton p)).2
  have hqH : q ∈ H j := (hHj.symm.subset (mem_singleton q)).2
  have hpD : p ∈ tgtD s := (hHi.symm.subset (mem_singleton p)).1
  have hqD : q ∈ tgtD s := (hHj.symm.subset (mem_singleton q)).1
  have hpq : p ≠ q := fun h => Set.disjoint_left.mp hHij hpH (by rw [h]; exact hqH)
  have hinter : tgtD s ∩ B₁ ∩ B₂ = {p, q} := by
    apply Subset.antisymm
    · rintro z ⟨⟨hzD, hz1⟩, hz2⟩
      have hz12 : z ∈ B₁ ∩ B₂ := ⟨hz1, hz2⟩
      rw [h12] at hz12
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz12
      by_cases hki : k = i
      · subst hki
        exact Or.inl (hHi.subset ⟨hzD, hk⟩)
      · by_cases hkj : k = j
        · subst hkj
          exact Or.inr (hHj.subset ⟨hzD, hk⟩)
        · have h0 : z ∈ tgtD s ∩ H k := ⟨hzD, hk⟩
          rw [hHo k hki hkj] at h0
          exact h0.elim
    · have hHB : ∀ k, H k ⊆ B₁ ∩ B₂ := fun k => by
        rw [h12]
        exact subset_iUnion H k
      rintro z (rfl | rfl)
      · exact ⟨⟨hpD, (hHB i hpH).1⟩, (hHB i hpH).2⟩
      · exact ⟨⟨hqD, (hHB j hqH).1⟩, (hHB j hqH).2⟩
  have hcover : tgtDBd s ⊆ B₁ ∪ B₂ := by
    obtain ⟨-, -, hD3, -, -, -, -, hD8, -⟩ := hdisk
    intro z hz
    rw [← hD3 s] at hz
    obtain ⟨w, hzw⟩ := mem_iUnion.mp hz.2
    refine hcov w ?_ hzw
    by_contra hns
    have h0 : z ∈ tgtD s ∩ tgtV w := ⟨hz.1, hzw⟩
    rw [hD8 s w hns] at h0
    exact h0
  have hne : ∀ {B : Set M₂} {w : Section34VertexIndex 𝒦 𝒦'},
      Section34Incident w.1 s.1 → tgtV w ⊆ B →
      ((tgtD s ∩ B) \ {p, q}).Nonempty := by
    intro B w hw hVB
    obtain ⟨z, hzA, hzE⟩ := hdisk.exists_mem_faceArc_notMem_splitDisk ⟨(s, w), hw⟩
    have hzDV := (hdisk.faceDisk_inter_vertexBall_eq ⟨(s, w), hw⟩).symm.subset hzA
    refine ⟨z, ⟨hzDV.1, hVB hzDV.2⟩, ?_⟩
    rintro (rfl | rfl)
    · obtain ⟨e, he⟩ := hHE i
      exact hzE e (by rw [← he]; exact hpH)
    · obtain ⟨e, he⟩ := hHE j
      exact hzE e (by rw [← he]; exact hqH)
  obtain ⟨hDb, hγ₁, hγ₂⟩ := hdisk.exists_arcs_of_inter_eq_pair s hB₁ hB₂ hcover hsub hpq hinter
    (hne hw₁ hV₁) (hne hw₂ hV₂) hchart hDc
  refine ⟨hpq, hDb, ?_, hγ₁, hγ₂⟩
  rw [← hinter]
  ext z
  simp only [mem_inter_iff]
  tauto

theorem Section34FaceDiskFamily.exists_runs_of_face
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (tgtV)
      (tgtE) (tgtEBd)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {B₁ B₂ : Set M₂} (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (hsub : B₁ ∪ B₂ ⊆ ⋃ w, tgtV w)
    {eH : Fin 4 → Section34EdgeIndex 𝒦 𝒦'}
    (h12 : B₁ ∩ B₂ = ⋃ k, tgtE (eH k))
    (s : Section34SimplexIndex 𝒦 3)
    (hcov : ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 →
      tgtV w ⊆ B₁ ∪ B₂)
    {i j : Fin 4} (hij : eH i ≠ eH j) (hsi : Section34Incident (eH i).1 s.1)
    (hsj : Section34Incident (eH j).1 s.1)
    (hso : ∀ k, k ≠ i → k ≠ j → ¬ Section34Incident (eH k).1 s.1)
    {w₁ w₂ : Section34VertexIndex 𝒦 𝒦'} (hw₁ : Section34Incident w₁.1 s.1)
    (hw₂ : Section34Incident w₂.1 s.1) (hV₁ : tgtV w₁ ⊆ B₁)
    (hV₂ : tgtV w₂ ⊆ B₂)
    {chart : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
    (hchart : chart ∈ (plGroupoid 3).maximalAtlas M₂) (hDc : tgtD s ⊆ chart.source) :
    ∃ p q : M₂, p ∈ tgtEBd (eH i) ∧
      q ∈ tgtEBd (eH j) ∧
      tgtD s ∩ tgtE (eH i) = {p} ∧
      tgtD s ∩ tgtE (eH j) = {q} ∧
      (∀ k, k ≠ i → k ≠ j → tgtD s ∩ tgtE (eH k) = ∅) ∧
      tgtDBd s = tgtD s ∩ B₁ ∪ tgtD s ∩ B₂ ∧ tgtD s ∩ B₁ ∩ (tgtD s ∩ B₂) = {p, q} ∧
      (∃ γ₁ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn γ₁ (Icc 0 1) (chart '' (tgtD s ∩ B₁)) ∧
        γ₁ 0 = chart p ∧ γ₁ 1 = chart q) ∧
      ∃ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn γ₂ (Icc 0 1) (chart '' (tgtD s ∩ B₂)) ∧
        γ₂ 0 = chart p ∧ γ₂ 1 = chart q := by
  obtain ⟨p, hp, hpb⟩ := hdisk.exists_faceDisk_inter_splitDisk_eq_singleton hdata s _ hsi
  obtain ⟨q, hq, hqb⟩ := hdisk.exists_faceDisk_inter_splitDisk_eq_singleton hdata s _ hsj
  have hso' : ∀ k, k ≠ i → k ≠ j →
      tgtD s ∩ tgtE (eH k) = ∅ := fun k hki hkj =>
    hdisk.faceDisk_inter_splitDisk_eq_empty hdata (hso k hki hkj)
  have hdisj : Disjoint (tgtE (eH i)) (tgtE (eH j)) := by
    obtain ⟨hcut, -, hgraph, -, -, -, hE, -⟩ := hdata
    rw [hE (eH i), hE (eH j)]
    exact hcut.disjoint_splitDiskImage hgraph.2.2.1.injOn hij
  obtain ⟨-, hDb, hinter, hγ₁, hγ₂⟩ := hdisk.exists_arcs_of_holes hB₁ hB₂ hsub
    (fun k => ⟨eH k, rfl⟩) h12 s hcov hp hq hdisj hso' hw₁ hw₂
    hV₁ hV₂ hchart hDc
  exact ⟨p, q, hpb, hqb, hp, hq, hso', hDb, hinter, hγ₁, hγ₂⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceRuns.lean ======
