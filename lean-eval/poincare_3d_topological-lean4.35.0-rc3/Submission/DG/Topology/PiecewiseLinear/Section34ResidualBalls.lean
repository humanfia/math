-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryConnected.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraCofaces.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualEdgeCover.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualVertexCover.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualBalls.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundary
import Submission.DG.Topology.PiecewiseLinear.PLBallSphere
import Submission.DG.Topology.PiecewiseLinear.Section34ResidualUnion
import Submission.DG.Topology.PiecewiseLinear.Section34FaceRuns
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteManifoldCofaces
import Submission.DG.Topology.PiecewiseLinear.DiskBallNeighborhoodImage
import Submission.DG.Topology.PiecewiseLinear.Section34ResidualCoverLocal

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryConnected.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.isConnected_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {S B : Set M}
    (h : IsPLCellOn (n + 2) S B) : IsConnected B := by
  obtain ⟨P, r, u, hr, hu, -, rfl⟩ := h
  have hsub : r '' stdSimplexBoundary (n + 2) ⊆ P := by
    rintro _ ⟨z, hz, rfl⟩
    exact hr.bijOn.mapsTo hz.1
  exact (hr.isPLSphere_image_stdSimplexBoundary (n := n + 1)).isConnected.image u
    (hu.continuousOn.mono hsub)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryConnected.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraCofaces.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

omit [FiniteDimensional ℝ Ea] in
theorem LocallyFinitePLPieceIn.finite_simplexIndices_incident
    (K : LocallyFinitePLPieceIn Ea 3 M U) {s : Finset Ea} (hs : s.Nonempty) (n : ℕ) :
    {t : Section34SimplexIndex K n | Section34Incident s t.1}.Finite := by
  obtain ⟨p, hps⟩ := hs
  by_cases hp : p ∈ K.complex.space
  · have hfin : {r : K.complex.faces | p ∈ convexHull ℝ (r.1 : Set Ea)}.Finite := by
      simpa using K.locallyFinite.point_finite ⟨p, hp⟩
    let _ : Finite {r : K.complex.faces | p ∈ convexHull ℝ (r.1 : Set Ea)} := hfin.to_subtype
    let f : {t : Section34SimplexIndex K n | Section34Incident s t.1} →
        {r : K.complex.faces | p ∈ convexHull ℝ (r.1 : Set Ea)} :=
      fun t => ⟨⟨t.1.1, t.1.2.1⟩, t.2 hps⟩
    have hf : Function.Injective f := by
      intro t₁ t₂ h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun r => r.1.1) h
    let _ := Finite.of_injective f hf
    exact Set.toFinite _
  · have heq : {t : Section34SimplexIndex K n | Section34Incident s t.1} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact hp (K.complex.convexHull_subset_space t.2.1 (ht hps))
    rw [heq]
    exact finite_empty

theorem Section34CutFrame.exists_edgeIndex_of_vertex
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (w : Section34VertexIndex 𝒦 𝒦') :
    ∃ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 := by
  obtain ⟨t, hwt⟩ := hcut.exists_tetrahedron_of_subdivision_face w.2.1
  obtain ⟨m, _, eK, _, _, hwe, _⟩ := hcut.exists_patchEnum t hwt
  exact ⟨eK 0, hwe 0⟩

theorem Section34CutFrame.exists_tetra_pair_of_triangle
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd) (s : Section34SimplexIndex 𝒦 3) :
    ∃ t u : Section34SimplexIndex 𝒦 4, t ≠ u ∧
      Section34Incident s.1 t.1 ∧ Section34Incident s.1 u.1 := by
  classical
  have hlink := 𝒦.isPLSphere_geometricLink hcut.1 s.2.1 (k := 2) s.2.2 (by omega)
  have heq := geometricLink_space_eq_coface_vertices_of_card_le 𝒦.complex s.1
    (fun r hr _ => by simpa only [s.2.2] using 𝒦.card_le_four hcut.1 hr)
  obtain ⟨v, w, hvw, hpair⟩ := isPLSphere_zero_iff.mp hlink
  rw [heq] at hpair
  have hv : v ∉ s.1 ∧ insert v s.1 ∈ 𝒦.complex.faces :=
    hpair.symm.subset (mem_insert v {w})
  have hw : w ∉ s.1 ∧ insert w s.1 ∈ 𝒦.complex.faces :=
    hpair.symm.subset (mem_insert_of_mem v (mem_singleton w))
  let t : Section34SimplexIndex 𝒦 4 :=
    ⟨insert v s.1, hv.2, by rw [Finset.card_insert_of_notMem hv.1, s.2.2]⟩
  let u : Section34SimplexIndex 𝒦 4 :=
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

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TetraCofaces.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualEdgeCover.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}

theorem Section34NormalPlus.exists_mem_nhds_frontier_pair_subset_iUnion_residual
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34SimplexIndex 𝒦 4 → Set M₂} (hR : ∀ t, IsPLCellOn 3 (Rf t) (frontier (Rf t)))
    (hRH : ∀ t, Rf t ⊆ H t.1)
    (hDR : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34SimplexIndex 𝒦 4, frontier (Rf t) ⊆
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34SimplexIndex 𝒦 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w))
    (hio : ∀ (t : Section34SimplexIndex 𝒦 4) (a : Section34ArcIndex 𝒦 𝒦'),
      Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∈ Rf t ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∉ Rf t)
    (h7 : ∀ (t : Section34SimplexIndex 𝒦 4) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34VertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    {e : Section34EdgeIndex 𝒦 𝒦'}
    {w w' : Section34VertexIndex 𝒦 𝒦'} (hww' : w ≠ w') (hwe : w.1 ⊆ e.1)
    (hw'e : w'.1 ⊆ e.1) {z : M₂} (hzb : z ∈ section34SplitDiskImage srcBd f₁ e)
    {t : Section34SimplexIndex 𝒦 4} (het : Section34Incident e.1 t.1) (hzR : z ∈ Rf t) :
    ∃ U ∈ 𝓝 z, U ∩ frontier (section34VertexBallImage src f₁ w ∪
      section34VertexBallImage src f₁ w') ⊆
        ⋃ (t' : Section34SimplexIndex 𝒦 4) (_ : Section34Incident e.1 t'.1), Rf t' := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  obtain ⟨hD1, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hVball : ∀ u, IsPLCellOn 3 (section34VertexBallImage src f₁ u)
      (frontier (section34VertexBallImage src f₁ u)) := by
    intro u
    have hu := hcut.isPLCellOn_vertexBallImage hf₁ u
    rwa [hu.boundary_eq_frontier] at hu
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁ e
  have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
  obtain ⟨c, hc, -, hVc, -⟩ := hdata.exists_chart_tetrahedron t
  have hw : Section34Incident w.1 t.1 := fun x hx => het (hwe hx)
  have hw' : Section34Incident w'.1 t.1 := fun x hx => het (hw'e hx)
  have hW := (hVball w).union_of_inter_eq_of_subset_frontier_in_chart (hVball w') hEcell
    hinter (hcut.splitDiskImage_subset_frontier hf₁ hw'e) hc (hVc w hw) (hVc w' hw')
  have hzW : z ∈ frontier (section34VertexBallImage src f₁ w ∪
      section34VertexBallImage src f₁ w') :=
    hEcell.boundary_subset_frontier_union_in_chart (hVball w) (hVball w') hinter
      (hcut.splitDiskImage_subset_frontier hf₁ hwe) hc (hVc w hw) (hVc w' hw') hzb
  have hzE : z ∈ section34SplitDiskImage src f₁ e := hEcell.boundary_subset hzb
  have hzww : z ∈ section34VertexBallImage src f₁ w ∩
      section34VertexBallImage src f₁ w' := by
    rw [hinter]
    exact hzE
  have hzV : ∀ u, z ∈ section34VertexBallImage src f₁ u →
      section34VertexBallImage src f₁ u ⊆
        section34VertexBallImage src f₁ w ∪ section34VertexBallImage src f₁ w' := by
    intro u hzu
    by_cases huw : u = w
    · rw [huw]
      exact subset_union_left
    · by_cases huw' : u = w'
      · rw [huw']
        exact subset_union_right
      · have h0 : z ∈ section34VertexBallImage src f₁ u ∩
            section34VertexBallImage src f₁ w ∩
            section34VertexBallImage src f₁ w' := ⟨⟨hzu, hzww.1⟩, hzww.2⟩
        rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁.injOn huw huw' hww'] at h0
        exact h0.elim
  have hWt : ∀ t' : Section34SimplexIndex 𝒦 4, Section34Incident e.1 t'.1 →
      section34VertexBallImage src f₁ w ∪ section34VertexBallImage src f₁ w' ⊆
        ⋃ (u : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident u.1 t'.1),
          section34VertexBallImage src f₁ u := fun t' het' =>
    union_subset (subset_iUnion₂_of_subset w (fun x hx => het' (hwe hx)) subset_rfl)
      (subset_iUnion₂_of_subset w' (fun x hx => het' (hw'e hx)) subset_rfl)
  by_cases hzD : ∃ s, z ∈ tgtD s
  · obtain ⟨s, hzs'⟩ := hzD
    have hes : Section34Incident e.1 s.1 := by
      by_contra hes
      have h0 : z ∈ tgtD s ∩ section34SplitDiskImage src f₁ e := ⟨hzs', hzE⟩
      rw [hdisk.faceDisk_inter_splitDisk_eq_empty hdata hes] at h0
      exact h0
    obtain ⟨t₁, t₂, ht12, hs1, hs2⟩ :=
      hcut.exists_tetra_pair_of_triangle s
    have he1 : Section34Incident e.1 t₁.1 := fun x hx =>
      convexHull_min hs1 (convex_convexHull ℝ _) (hes hx)
    have he2 : Section34Incident e.1 t₂.1 := fun x hx =>
      convexHull_min hs2 (convex_convexHull ℝ _) (hes hx)
    have hRW := hdata.isPLCellOn_residual_union_vertexBallImage_pair hdisk (hR t₁) (hRH t₁) (hDR t₁)
      (hfr t₁) (hint t₁) (hio t₁) (h7 t₁) he1 hww' hwe hw'e
    obtain ⟨c₁, hc₁, hHc₁, hVc₁, -⟩ := hdata.exists_chart_tetrahedron t₁
    have hRWc : Rf t₁ ∪ (section34VertexBallImage src f₁ w ∪
        section34VertexBallImage src f₁ w') ⊆ c₁.source :=
      union_subset ((hRH t₁).trans hHc₁)
        (union_subset (hVc₁ w (fun x hx => he1 (hwe hx)))
          (hVc₁ w' (fun x hx => he1 (hw'e hx))))
    obtain ⟨U, hU, hUR⟩ := hdata.exists_mem_nhds_frontier_subset_union hdisk hR hDR hfr hint
      h7 h9 ht12 hs1 hs2 (hWt t₂ he2) hRW hc₁ hRWc hzs' hzV
    refine ⟨U, hU, fun q hq => ?_⟩
    rcases hUR hq with h | h
    · exact mem_iUnion₂.mpr ⟨t₁, he1, h⟩
    · exact mem_iUnion₂.mpr ⟨t₂, he2, h⟩
  · obtain ⟨U, hU, hUR, -⟩ := hdata.exists_mem_nhds_frontier_subset_residual (hR t) (hfr t)
      (hint t) hDc hW (hWt t het) hzR hzW (fun u _ hzu => hzV u hzu)
      (fun s _ hzs => hzD ⟨s, hzs⟩)
    exact ⟨U, hU, fun q hq => mem_iUnion₂.mpr ⟨t, het, hUR hq⟩⟩

theorem Section34NormalPlus.splitDiskImage_boundary_subset_iUnion_residual
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34SimplexIndex 𝒦 4 → Set M₂} (hR : ∀ t, IsPLCellOn 3 (Rf t) (frontier (Rf t)))
    (hRH : ∀ t, Rf t ⊆ H t.1)
    (hDR : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34SimplexIndex 𝒦 4, frontier (Rf t) ⊆
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34SimplexIndex 𝒦 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w))
    (hio : ∀ (t : Section34SimplexIndex 𝒦 4) (a : Section34ArcIndex 𝒦 𝒦'),
      Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∈ Rf t ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∉ Rf t)
    (h7 : ∀ (t : Section34SimplexIndex 𝒦 4) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34VertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    (e : Section34EdgeIndex 𝒦 𝒦') :
    section34SplitDiskImage srcBd f₁ e ⊆
      ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident e.1 t.1),
        Rf t ∩ section34SplitDiskImage src f₁ e := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hTfin := 𝒦.finite_simplexIndices_incident
    (Finset.card_pos.mp (by rw [e.2.2.1]; omega)) 4
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁ e
  have hEc : IsClosed (section34SplitDiskImage src f₁ e) := hEcell.isCompact.isClosed
  obtain ⟨w, w', hww', hew, -⟩ := hcut.splitDiskImage_eq_inter hf₁.injOn e
  have hwe : w.1 ⊆ e.1 := by
    have h : (w.1 : Set Ea) ⊆ e.1 := by
      rw [hew]
      exact subset_union_left
    exact Finset.coe_subset.mp h
  have hw'e : w'.1 ⊆ e.1 := by
    have h : (w'.1 : Set Ea) ⊆ e.1 := by
      rw [hew]
      exact subset_union_right
    exact Finset.coe_subset.mp h
  have hVball : ∀ u, IsPLCellOn 3 (section34VertexBallImage src f₁ u)
      (frontier (section34VertexBallImage src f₁ u)) := by
    intro u
    have hu := hcut.isPLCellOn_vertexBallImage hf₁ u
    rwa [hu.boundary_eq_frontier] at hu
  have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
  obtain ⟨c, hc, hVc⟩ := hdata.exists_chart_vertexBalls_of_edge e
  have hEbW : section34SplitDiskImage srcBd f₁ e ⊆
      frontier (section34VertexBallImage src f₁ w ∪
        section34VertexBallImage src f₁ w') :=
    hEcell.boundary_subset_frontier_union_in_chart (hVball w) (hVball w') hinter
      (hcut.splitDiskImage_subset_frontier hf₁ hwe) hc (hVc w hwe) (hVc w' hw'e)
  have hCovc : IsClosed (⋃ (t : Section34SimplexIndex 𝒦 4)
      (_ : Section34Incident e.1 t.1), Rf t ∩ section34SplitDiskImage src f₁ e) :=
    hTfin.isClosed_biUnion fun t _ => (hR t).isCompact.isClosed.inter hEc
  have hloc : ∀ z ∈ section34SplitDiskImage srcBd f₁ e,
      z ∈ ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident e.1 t.1),
        Rf t ∩ section34SplitDiskImage src f₁ e →
      ∃ U ∈ 𝓝 z, U ∩ section34SplitDiskImage srcBd f₁ e ⊆
        ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34SplitDiskImage src f₁ e := by
    intro z hzb hz
    obtain ⟨t, het, hzR, -⟩ := mem_iUnion₂.mp hz
    obtain ⟨U, hU, hUR⟩ := hdata.exists_mem_nhds_frontier_pair_subset_iUnion_residual hdisk
      hR hRH hDR hfr hint hio h7 h9 hww' hwe hw'e hzb het hzR
    refine ⟨U, hU, fun q hq => ?_⟩
    obtain ⟨t', het', hqR⟩ := mem_iUnion₂.mp (hUR ⟨hq.1, hEbW hq.2⟩)
    exact mem_iUnion₂.mpr ⟨t', het', hqR, hEcell.boundary_subset hq.2⟩
  rcases subset_or_disjoint_of_isPreconnected_of_locally_subset
    hEcell.isConnected_boundary.isPreconnected hCovc hloc with h | h
  · exact h
  · exfalso
    obtain ⟨t, het⟩ := hcut.exists_tetrahedron_of_subdivision_face e.2.1
    obtain ⟨q, hq⟩ := (hdata.isPLCellOn_residualEdgeArc hdisk (hR t) (hDR t) (hfr t)
      (hint t) (hio t) (h7 t) het).nonempty
    exact Set.disjoint_left.mp h
      (hdata.residual_inter_splitDiskImage_subset (hR t) (hint t) (h7 t) e hq)
      (mem_iUnion₂.mpr ⟨t, het, hq⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualEdgeCover.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualVertexCover.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}

theorem Section34NormalPlus.vertexBallImage_frontier_subset_iUnion_residual
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34SimplexIndex 𝒦 4 → Set M₂} (hR : ∀ t, IsPLCellOn 3 (Rf t) (frontier (Rf t)))
    (hRH : ∀ t, Rf t ⊆ H t.1)
    (hDR : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34SimplexIndex 𝒦 4, frontier (Rf t) ⊆
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34SimplexIndex 𝒦 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w))
    (hio : ∀ (t : Section34SimplexIndex 𝒦 4) (a : Section34ArcIndex 𝒦 𝒦'),
      Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∈ Rf t ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34VertexBallImage src f₁ a.1.2) ∧ z ∉ Rf t)
    (h7 : ∀ (t : Section34SimplexIndex 𝒦 4) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34VertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    (w : Section34VertexIndex 𝒦 𝒦') :
    frontier (section34VertexBallImage src f₁ w) ⊆
      (⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : w.1 ⊆ e.1),
        section34SplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34VertexBallImage src f₁ w := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hTfin := 𝒦.finite_simplexIndices_incident
    (Finset.card_pos.mp (by rw [w.2.2.1]; omega)) 4
  have hEfin : {e : Section34EdgeIndex 𝒦 𝒦' | w.1 ⊆ e.1}.Finite := by
    apply Set.Finite.of_finite_image
      (f := fun e : Section34EdgeIndex 𝒦 𝒦' => (⟨e.1, e.2.1⟩ : 𝒦'.complex.faces))
    · refine (𝒦'.cofaces_finite w.2.1).subset ?_
      rintro _ ⟨e, he, rfl⟩
      exact he
    · intro a _ b _ hab
      exact Subtype.ext (congrArg (fun r : 𝒦'.complex.faces => r.1) hab)
  obtain ⟨hD1, -, -, -, -, -, -, hD8, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hVball : ∀ u, IsPLCellOn 3 (section34VertexBallImage src f₁ u)
      (frontier (section34VertexBallImage src f₁ u)) := by
    intro u
    have hu := hcut.isPLCellOn_vertexBallImage hf₁ u
    rwa [hu.boundary_eq_frontier] at hu
  have hVc : ∀ u, IsClosed (section34VertexBallImage src f₁ u) := fun u =>
    (hVball u).isCompact.isClosed
  have hEc : ∀ e, IsClosed (section34SplitDiskImage src f₁ e) := fun e =>
    (hcut.isPLCellOn_splitDiskImage hf₁ e).isCompact.isClosed
  have hCovc : IsClosed ((⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : w.1 ⊆ e.1),
        section34SplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34VertexBallImage src f₁ w) :=
    (hEfin.isClosed_biUnion fun e _ => hEc e).union
      (hTfin.isClosed_biUnion fun t _ => (hR t).isCompact.isClosed.inter (hVc w))
  have hcapCov : ∀ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 →
      ∀ q ∈ section34SplitDiskImage src f₁ e,
      q ∈ (⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : w.1 ⊆ e.1),
        section34SplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34VertexBallImage src f₁ w := fun e he q hq =>
    Or.inl (mem_iUnion₂.mpr ⟨e, he, hq⟩)
  have hpatchCov : ∀ t : Section34SimplexIndex 𝒦 4, Section34Incident w.1 t.1 →
      ∀ q ∈ Rf t, q ∈ section34VertexBallImage src f₁ w →
      q ∈ (⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : w.1 ⊆ e.1),
        section34SplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34VertexBallImage src f₁ w := fun t ht q hq hqV =>
    Or.inr (mem_iUnion₂.mpr ⟨t, ht, hq, hqV⟩)
  have hloc : ∀ z ∈ frontier (section34VertexBallImage src f₁ w),
      z ∈ (⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : w.1 ⊆ e.1),
        section34SplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34VertexBallImage src f₁ w →
      ∃ U ∈ 𝓝 z, U ∩ frontier (section34VertexBallImage src f₁ w) ⊆
        (⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : w.1 ⊆ e.1),
          section34SplitDiskImage src f₁ e) ∪
        ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident w.1 t.1),
          Rf t ∩ section34VertexBallImage src f₁ w := by
    intro z hzS hz
    by_cases hzcap : ∃ e : Section34EdgeIndex 𝒦 𝒦', w.1 ⊆ e.1 ∧
        z ∈ section34SplitDiskImage src f₁ e
    · obtain ⟨e, hwe, hzE⟩ := hzcap
      obtain ⟨w', hww', hw'e, heww'⟩ : ∃ w' : Section34VertexIndex 𝒦 𝒦', w ≠ w' ∧
          w'.1 ⊆ e.1 ∧ (e.1 : Set Ea) = (w.1 : Set Ea) ∪ (w'.1 : Set Ea) := by
        obtain ⟨a, b, hab, habe, -⟩ := hcut.splitDiskImage_eq_inter hf₁.injOn e
        have hae : a.1 ⊆ e.1 := by
          have h : (a.1 : Set Ea) ⊆ e.1 := by
            rw [habe]
            exact subset_union_left
          exact Finset.coe_subset.mp h
        have hbe : b.1 ⊆ e.1 := by
          have h : (b.1 : Set Ea) ⊆ e.1 := by
            rw [habe]
            exact subset_union_right
          exact Finset.coe_subset.mp h
        rcases eq_or_eq_of_section34VertexIndex_subset e habe hwe with h | h
        · exact ⟨b, by rw [h]; exact hab, hbe, by rw [h]; exact habe⟩
        · exact ⟨a, by rw [h]; exact hab.symm, hae, by rw [h, union_comm]; exact habe⟩
      have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
      have hEcap : ∀ q ∈ frontier (section34VertexBallImage src f₁ w),
          q ∈ section34VertexBallImage src f₁ w' →
          q ∈ (⋃ (e : Section34EdgeIndex 𝒦 𝒦') (_ : w.1 ⊆ e.1),
            section34SplitDiskImage src f₁ e) ∪
          ⋃ (t : Section34SimplexIndex 𝒦 4) (_ : Section34Incident w.1 t.1),
            Rf t ∩ section34VertexBallImage src f₁ w := fun q hq hqw' =>
        hcapCov e hwe q (by rw [← hinter]; exact ⟨(hVc w).frontier_subset hq, hqw'⟩)
      by_cases hzb : z ∈ section34SplitDiskImage srcBd f₁ e
      · obtain ⟨t, het, hzR, -⟩ := mem_iUnion₂.mp
          (hdata.splitDiskImage_boundary_subset_iUnion_residual hdisk hR hRH hDR hfr hint hio h7
            h9 e hzb)
        obtain ⟨U, hU, hUR⟩ := hdata.exists_mem_nhds_frontier_pair_subset_iUnion_residual
          hdisk hR hRH hDR hfr hint hio h7 h9 hww' hwe hw'e hzb het hzR
        refine ⟨U, hU, fun q hq => ?_⟩
        by_cases hqw' : q ∈ section34VertexBallImage src f₁ w'
        · exact hEcap q hq.2 hqw'
        · obtain ⟨t', het', hqR⟩ := mem_iUnion₂.mp
            (hUR ⟨hq.1, mem_frontier_union_of_notMem (hVc w') hq.2 hqw'⟩)
          exact hpatchCov t' (fun x hx => het' (hwe hx)) q hqR ((hVc w).frontier_subset hq.2)
      · obtain ⟨c, hc, hVcsrc⟩ := hdata.exists_chart_vertexBalls_of_edge e
        have hends : (⋃ (u : Section34VertexIndex 𝒦 𝒦') (_ : u.1 ⊆ e.1),
            section34VertexBallImage src f₁ u) ⊆
            section34VertexBallImage src f₁ w ∪ section34VertexBallImage src f₁ w' := by
          refine iUnion₂_subset fun u hu => ?_
          rcases eq_or_eq_of_section34VertexIndex_subset e heww' hu with rfl | rfl
          · exact subset_union_left
          · exact subset_union_right
        have hzi : z ∈ interior (section34VertexBallImage src f₁ w ∪
            section34VertexBallImage src f₁ w') :=
          interior_mono hends
            (hcut.splitDiskImage_sdiff_subset_interior hf₁ e hc hVcsrc ⟨hzE, hzb⟩)
        refine ⟨interior (section34VertexBallImage src f₁ w ∪
          section34VertexBallImage src f₁ w'), isOpen_interior.mem_nhds hzi, fun q hq => ?_⟩
        by_cases hqw' : q ∈ section34VertexBallImage src f₁ w'
        · exact hEcap q hq.2 hqw'
        · exfalso
          refine hq.2.2 (mem_interior.mpr
            ⟨interior (section34VertexBallImage src f₁ w ∪
              section34VertexBallImage src f₁ w') ∩
                (section34VertexBallImage src f₁ w')ᶜ, ?_,
              isOpen_interior.inter (hVc w').isOpen_compl, ⟨hq.1, hqw'⟩⟩)
          intro y hy
          exact (interior_subset hy.1).resolve_right hy.2
    · rcases hz with hz | hz
      · obtain ⟨e, he, hzE⟩ := mem_iUnion₂.mp hz
        exact absurd ⟨e, he, hzE⟩ hzcap
      · obtain ⟨t, htw, hzR, hzV⟩ := mem_iUnion₂.mp hz
        have hzV' : ∀ u, z ∈ section34VertexBallImage src f₁ u →
            section34VertexBallImage src f₁ u ⊆
              section34VertexBallImage src f₁ w := by
          intro u hzu
          by_cases huw : u = w
          · exact (congrArg (section34VertexBallImage src f₁) huw).subset
          · exfalso
            obtain ⟨e, hze⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁.injOn huw hzu hzV
            exact hzcap ⟨e, hcut.subset_of_mem_splitDiskImage hf₁.injOn hze hzV, hze⟩
        by_cases hzD : ∃ s, z ∈ tgtD s
        · obtain ⟨s, hzs⟩ := hzD
          have hws : Section34Incident w.1 s.1 := by
            by_contra hws
            have h0 : z ∈ tgtD s ∩ section34VertexBallImage src f₁ w := ⟨hzs, hzV⟩
            rw [hD8 s w hws] at h0
            exact h0
          obtain ⟨t₁, t₂, ht12, hs1, hs2⟩ := hcut.exists_tetra_pair_of_triangle s
          have hw1 : Section34Incident w.1 t₁.1 := fun x hx =>
            convexHull_min hs1 (convex_convexHull ℝ _) (hws hx)
          have hw2 : Section34Incident w.1 t₂.1 := fun x hx =>
            convexHull_min hs2 (convex_convexHull ℝ _) (hws hx)
          have hRW := hdata.isPLCellOn_residual_union_vertexBallImage hdisk
            (hR t₁) (hRH t₁) (hDR t₁)
            (hfr t₁) (hint t₁) (hio t₁) (h7 t₁) hw1
          obtain ⟨c₁, hc₁, hHc₁, hVc₁, -⟩ := hdata.exists_chart_tetrahedron t₁
          have hRWc : Rf t₁ ∪ section34VertexBallImage src f₁ w ⊆ c₁.source :=
            union_subset ((hRH t₁).trans hHc₁) (hVc₁ w hw1)
          obtain ⟨U, hU, hUR⟩ := hdata.exists_mem_nhds_frontier_subset_union hdisk hR hDR hfr
            hint h7 h9 ht12 hs1 hs2 (subset_iUnion₂_of_subset w hw2 subset_rfl) hRW hc₁ hRWc
            hzs hzV'
          refine ⟨U, hU, fun q hq => ?_⟩
          rcases hUR hq with h | h
          · exact hpatchCov t₁ hw1 q h ((hVc w).frontier_subset hq.2)
          · exact hpatchCov t₂ hw2 q h ((hVc w).frontier_subset hq.2)
        · obtain ⟨U, hU, hUR, -⟩ := hdata.exists_mem_nhds_frontier_subset_residual (hR t)
            (hfr t) (hint t) hDc (hVball w) (subset_iUnion₂_of_subset w htw subset_rfl) hzR hzS
            (fun u _ hzu => hzV' u hzu) (fun s _ hzs => hzD ⟨s, hzs⟩)
          exact ⟨U, hU, fun q hq =>
            hpatchCov t htw q (hUR hq) ((hVc w).frontier_subset hq.2)⟩
  rcases subset_or_disjoint_of_isPreconnected_of_locally_subset
    (hVball w).isConnected_boundary.isPreconnected hCovc hloc with h | h
  · exact h
  · exfalso
    obtain ⟨e, he⟩ := hcut.exists_edgeIndex_of_vertex w
    obtain ⟨q, hq⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).nonempty
    exact Set.disjoint_left.mp h (hcut.splitDiskImage_subset_frontier hf₁ he hq)
      (hcapCov e he q hq)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualVertexCover.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualBalls.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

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
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}
  {tgtR tgtRBd : Section34SimplexIndex 𝒦 4 → Set M₂}
  {tgtX tgtXBd : Section34PatchIndex 𝒦 𝒦' → Set M₂}
  {tgtI tgtIBd : Section34EdgeArcIndex 𝒦 𝒦' → Set M₂}

theorem exists_section34ResidualBalls
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' tgtV tgtE tgtEBd fblBd tgtD tgtDBd tgtA tgtABd
      tgtP) :
    ∃ (tgtR tgtRBd : Section34SimplexIndex 𝒦 4 → Set M₂)
      (tgtX tgtXBd : Section34PatchIndex 𝒦 𝒦' → Set M₂)
      (tgtI tgtIBd : Section34EdgeArcIndex 𝒦 𝒦' → Set M₂),
      Section34ResidualPlus 𝒦 𝒦' H tgtV tgtE tgtEBd tgtD tgtA tgtP tgtR tgtRBd tgtX tgtXBd
        tgtI tgtIBd := by
  classical
  have hVb : tgtVBd = section34VertexBallImage srcBd f₁ :=
    funext hdata.vertexBall_boundary_eq_image
  have hEb : tgtEBd = section34SplitDiskImage srcBd f₁ :=
    funext hdata.splitDisk_boundary_eq_image
  obtain ⟨-, -, -, -, -, hV, hE, -⟩ := id hdata
  have hVe : tgtV = section34VertexBallImage src f₁ := funext hV
  have hEe : tgtE = section34SplitDiskImage src f₁ := funext hE
  subst tgtV tgtE tgtVBd tgtEBd
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, hP9, -⟩ := id hdisk
  choose Rf hR hDR hfr hint hRH hio using fun t => hdata.exists_residualBall hdisk t
  have h7 : ∀ (t : Section34SimplexIndex 𝒦 4) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34VertexBallImage src f₁ w = ∅ :=
    fun t w hw => hdata.residual_inter_vertexBallImage_eq_empty hdisk (hR t)
      (hfr t) (hint t) (hRH t) hw
  have h9 : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅ := fun t s hs =>
    hdata.residual_inter_faceDisk_eq_empty hdisk (hR t) (hfr t) (hint t) (h7 t) hs
  refine ⟨Rf, fun t => frontier (Rf t),
    fun x => Rf x.1.1 ∩ section34VertexBallImage src f₁ x.1.2,
    fun x => (⋃ (a : Section34ArcIndex 𝒦 𝒦')
      (_ : a.1.2 = x.1.2 ∧ Section34Incident a.1.1.1 x.1.1.1), tgtA a) ∪
      ⋃ (i : Section34EdgeArcIndex 𝒦 𝒦') (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1),
        Rf i.1.1 ∩ section34SplitDiskImage src f₁ i.1.2,
    fun i => Rf i.1.1 ∩ section34SplitDiskImage src f₁ i.1.2,
    fun i => ⋃ (p : Section34MarkIndex 𝒦 𝒦')
      (_ : p.1.2 = i.1.2 ∧ Section34Incident p.1.1.1 i.1.1.1), tgtP p, ?_⟩
  unfold Section34ResidualPlus
  beta_reduce
  refine ⟨hR, fun x => ?_, fun i => ?_, fun x => rfl, h7, fun t s hs => ?_, h9,
    fun t t' htt => ?_, fun i => rfl, fun t e he => ?_, fun i => ?_, fun t => ?_,
    fun i => rfl, fun x => rfl, fun i p hpi hpI => ?_, hRH, fun w => ?_, fun e => ?_⟩
  · have hU : (⋃ (i : Section34EdgeArcIndex 𝒦 𝒦') (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1),
        Rf i.1.1 ∩ section34SplitDiskImage src f₁ i.1.2) =
        ⋃ (i : Section34EdgeArcIndex 𝒦 𝒦') (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1),
          Rf x.1.1 ∩ section34SplitDiskImage src f₁ i.1.2 :=
      iUnion₂_congr fun i hi => by rw [hi.1]
    rw [hU]
    exact hdata.isPLCellOn_residualPatch_boundary hdisk (hR x.1.1) (hDR x.1.1)
      (hfr x.1.1) (hint x.1.1) (hio x.1.1) (h7 x.1.1) x.2
  · exact hdata.isPLCellOn_residualEdgeArc hdisk (hR i.1.1) (hDR i.1.1)
      (hfr i.1.1) (hint i.1.1) (hio i.1.1) (h7 i.1.1) i.2
  · exact inter_eq_right.mpr fun z hz =>
      (hR t).isCompact.isClosed.frontier_subset (hDR t s hs hz)
  · exact hdata.residual_inter_residual_subset hdisk hR hDR hfr hint h7 h9 htt
  · exact hcut.residual_inter_splitDiskImage_eq_empty hf₁.injOn (h7 t) he
  · exact hdata.residual_inter_splitDiskImage_subset (hR i.1.1) (hint i.1.1) (h7 i.1.1) i.1.2
  · apply Subset.antisymm
    · intro z hz
      rcases hfr t hz with hz' | hz'
      · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hz'
        exact Or.inr (mem_iUnion₂.mpr ⟨⟨(t, w), hw⟩, rfl,
          (hR t).isCompact.isClosed.frontier_subset hz, hzw⟩)
      · exact Or.inl hz'
    · rintro z (hz | hz)
      · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hz
        exact hDR t s hs hzs
      · obtain ⟨x, hxt, hzR, hzV⟩ := mem_iUnion₂.mp hz
        rw [hxt] at hzR
        refine ⟨subset_closure hzR, fun hzi => ?_⟩
        have hxw : Section34Incident x.1.2.1 t.1 := by
          rw [← hxt]
          exact x.2
        exact Set.disjoint_left.mp (hint t) hzi (mem_iUnion₂.mpr ⟨x.1.2, hxw, hzV⟩)
  · by_cases hpt : Section34Incident p.1.1.1 i.1.1.1
    · exact subset_iUnion₂_of_subset p ⟨hpi, hpt⟩ subset_rfl
    · exfalso
      obtain ⟨z, hz⟩ := (hP9 p).nonempty
      have hzD : z ∈ tgtD p.1.1 :=
        ((hdisk.faceDisk_inter_splitDisk_eq hdata p).symm.subset hz).1
      have h0 : z ∈ Rf i.1.1 ∩ tgtD p.1.1 := ⟨(hpI hz).1, hzD⟩
      rw [h9 i.1.1 p.1.1 hpt] at h0
      exact h0
  · intro z hz
    rcases hdata.vertexBallImage_frontier_subset_iUnion_residual hdisk hR hRH hDR hfr hint
      hio h7 h9 w hz with hzE | hzR
    · exact Or.inl hzE
    · obtain ⟨t, ht, hzR, hzV⟩ := mem_iUnion₂.mp hzR
      exact Or.inr (mem_iUnion₂.mpr ⟨⟨(t, w), ht⟩, rfl, hzR, hzV⟩)
  · intro z hz
    obtain ⟨t, het, hzR, hzE⟩ := mem_iUnion₂.mp
      (hdata.splitDiskImage_boundary_subset_iUnion_residual hdisk hR hRH hDR hfr hint hio h7 h9
        e hz)
    exact mem_iUnion₂.mpr ⟨⟨(t, e), het⟩, rfl, hzR, hzE⟩

end Diagram

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualBalls.lean ======
