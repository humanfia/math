-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualForeignFace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPairs.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualCoverLocal.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34ResidualForeignVertex

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualForeignFace.lean ======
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

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.exists_mem_nhds_sdiff_iUnion_subset_residual
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (hDc : ∀ s, IsClosed (tgtD s))
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {z : M₂} (hzR : z ∈ R)
    (hzfr : z ∈ frontier (⋃ w, section34VertexBallImage src f₁ w))
    (hzD : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 → z ∉ tgtD s) :
    ∃ U ∈ 𝓝 z, U \ ⋃ w, section34VertexBallImage src f₁ w ⊆ interior R := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hVball : ∀ u, IsPLCellOn 3 (section34VertexBallImage src f₁ u)
      (frontier (section34VertexBallImage src f₁ u)) := by
    intro u
    have hu := hcut.isPLCellOn_vertexBallImage hf₁ u
    rwa [hu.boundary_eq_frontier] at hu
  have hintAll : Disjoint (interior R) (⋃ w, section34VertexBallImage src f₁ w) := by
    refine Set.disjoint_left.mpr fun y hy hyV => ?_
    obtain ⟨w, hyw⟩ := mem_iUnion.mp hyV
    by_cases hw : Section34Incident w.1 t.1
    · exact Set.disjoint_left.mp hint hy (mem_iUnion₂.mpr ⟨w, hw, hyw⟩)
    · have hm : y ∈ R ∩ section34VertexBallImage src f₁ w := ⟨interior_subset hy, hyw⟩
      rw [h7 w hw] at hm
      exact hm
  have hzRf : z ∈ frontier R := by
    refine ⟨subset_closure hzR, fun hzi => ?_⟩
    obtain ⟨y, hyR, hyV⟩ := mem_closure_iff.mp hzfr.1 (interior R) isOpen_interior hzi
    exact Set.disjoint_left.mp hintAll hyR hyV
  have hzmem : ∃ u, z ∈ section34VertexBallImage src f₁ u := by
    rcases hfr hzRf with hzV | hzD'
    · obtain ⟨u, -, hzu⟩ := mem_iUnion₂.mp hzV
      exact ⟨u, hzu⟩
    · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hzD'
      exact (hzD s hs hzs).elim
  have hinc : ∀ u, z ∈ section34VertexBallImage src f₁ u → Section34Incident u.1 t.1 := by
    intro u hzu
    by_contra hu
    have h0 : z ∈ R ∩ section34VertexBallImage src f₁ u := ⟨hzR, hzu⟩
    rw [h7 u hu] at h0
    exact h0
  have hfrW : ∀ {W : Set M₂}, W ⊆ ⋃ w, section34VertexBallImage src f₁ w → z ∈ W →
      z ∈ frontier W := fun hW hzW => ⟨subset_closure hzW, fun hzi => hzfr.2 (interior_mono hW hzi)⟩
  obtain ⟨u, hzu⟩ := hzmem
  have hu := hinc u hzu
  by_cases h2 : ∃ u', u' ≠ u ∧ z ∈ section34VertexBallImage src f₁ u'
  · obtain ⟨u', hu'u, hzu'⟩ := h2
    have hu' := hinc u' hzu'
    obtain ⟨e, hze⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁.injOn hu'u.symm hzu hzu'
    have hue := hcut.subset_of_mem_splitDiskImage hf₁.injOn hze hzu
    have hu'e := hcut.subset_of_mem_splitDiskImage hf₁.injOn hze hzu'
    have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hu'u.symm hue hu'e
    obtain ⟨chart, hchart, -, hVsrc, -⟩ := hdata.exists_chart_tetrahedron t
    have hWball : IsPLCellOn 3 (section34VertexBallImage src f₁ u ∪
        section34VertexBallImage src f₁ u')
        (frontier (section34VertexBallImage src f₁ u ∪ section34VertexBallImage src f₁ u')) :=
      (hVball u).union_of_inter_eq_of_subset_frontier_in_chart (hVball u')
        (hcut.isPLCellOn_splitDiskImage hf₁ e) hinter
        (hcut.splitDiskImage_subset_frontier hf₁ hu'e) hchart (hVsrc u hu) (hVsrc u' hu')
    have hWU : section34VertexBallImage src f₁ u ∪
        section34VertexBallImage src f₁ u' ⊆ ⋃ w, section34VertexBallImage src f₁ w :=
      union_subset (subset_iUnion _ u) (subset_iUnion _ u')
    obtain ⟨U, hU, -, hUR⟩ := hdata.exists_mem_nhds_frontier_subset_residual hR hfr hint hDc
      hWball (union_subset (subset_iUnion₂_of_subset u hu subset_rfl)
        (subset_iUnion₂_of_subset u' hu' subset_rfl)) hzR (hfrW hWU (Or.inl hzu))
      (fun v _ hzv => by
        by_cases hvu : v = u
        · subst hvu
          exact subset_union_left
        · by_cases hvu' : v = u'
          · subst hvu'
            exact subset_union_right
          · have h0 : z ∈ section34VertexBallImage src f₁ v ∩
                section34VertexBallImage src f₁ u ∩
                section34VertexBallImage src f₁ u' := ⟨⟨hzv, hzu⟩, hzu'⟩
            rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁.injOn hvu hvu' hu'u.symm] at h0
            exact h0.elim)
      hzD
    exact ⟨U, hU, fun y hy => hUR ⟨hy.1, fun hyW => hy.2 (hWU hyW)⟩⟩
  · obtain ⟨U, hU, -, hUR⟩ := hdata.exists_mem_nhds_frontier_subset_residual hR hfr hint hDc
      (hVball u) (subset_iUnion₂_of_subset u hu subset_rfl) hzR (hfrW (subset_iUnion _ u) hzu)
      (fun v _ hzv => by
        by_cases hvu : v = u
        · subst hvu
          exact subset_rfl
        · exact absurd ⟨v, hvu, hzv⟩ h2)
      hzD
    exact ⟨U, hU, fun y hy => hUR ⟨hy.1, fun hyW => hy.2 (subset_iUnion _ u hyW)⟩⟩

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.residual_inter_faceDisk_eq_empty
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {s : Section34SimplexIndex 𝒦 3} (hs : ¬ Section34Incident s.1 t.1) :
    R ∩ tgtD s = ∅ := by
  classical
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hRc : IsClosed R := hR.isCompact.isClosed
  obtain ⟨hD1, -, hD3, hD4, hD5, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  obtain ⟨x, hxs, hxt⟩ := not_subset.mp hs
  obtain ⟨y, hys, hyx⟩ := Finset.exists_mem_ne (by rw [s.2.2]; norm_num) x
  have hxyK : ({x, y} : Finset Ea) ∈ 𝒦.complex.faces :=
    𝒦.complex.down_closed s.2.1 (Finset.insert_subset hxs (Finset.singleton_subset_iff.mpr hys))
      (Finset.insert_nonempty x {y})
  obtain ⟨n, w, e, hn, hw0, -⟩ := hcut.exists_vertexIndex_path hyx.symm hxyK
  have hw0s : Section34Incident (w 0).1 s.1 := by
    change ((w 0).1 : Set Ea) ⊆ _
    rw [hw0, Finset.coe_singleton, singleton_subset_iff]
    exact subset_convexHull ℝ _ hxs
  have hw0t : ¬ Section34Incident (w 0).1 t.1 := by
    change ¬ ((w 0).1 : Set Ea) ⊆ _
    rw [hw0, Finset.coe_singleton, singleton_subset_iff]
    exact hxt
  obtain ⟨z₀, hz₀⟩ := (hdisk.2.2.2.2.2.1 ⟨(s, w 0), hw0s⟩).nonempty
  rw [← hdisk.faceDisk_inter_vertexBall_eq ⟨(s, w 0), hw0s⟩] at hz₀
  have hz₀R : z₀ ∉ R := fun hz₀R => by
    have h0 : z₀ ∈ R ∩ section34VertexBallImage src f₁ (w 0) := ⟨hz₀R, hz₀.2⟩
    rw [h7 (w 0) hw0t] at h0
    exact h0
  have hconn : IsConnected (tgtD s \ tgtDBd s) :=
    (hD1 s).isConnected_of_sdiff_subset subset_rfl sdiff_subset
  have hcl : closure (tgtD s \ tgtDBd s) = tgtD s := (hD1 s).closure_sdiff_boundary
  have hDsV : ∀ z ∈ tgtD s \ tgtDBd s, z ∉ ⋃ w, section34VertexBallImage src f₁ w :=
    fun z hz hzV => hz.2 (by rw [← hD3 s]; exact ⟨hz.1, hzV⟩)
  have hdisj : Disjoint (tgtD s \ tgtDBd s) (frontier R) := by
    refine Set.disjoint_left.mpr fun z hz hzR => ?_
    rcases hfr hzR with hz' | hz'
    · obtain ⟨u, -, hzu⟩ := mem_iUnion₂.mp hz'
      exact hDsV z hz (mem_iUnion.mpr ⟨u, hzu⟩)
    · obtain ⟨s', hs', hzs'⟩ := mem_iUnion₂.mp hz'
      have hne : s ≠ s' := by
        rintro rfl
        exact hs hs'
      exact Set.disjoint_left.mp (hD5 s s' hne) hz.1 hzs'
  have hout : tgtD s \ tgtDBd s ⊆ Rᶜ := by
    rcases DifferentialGeometry.Topology.subset_interior_or_subset_compl_of_disjoint_frontier
      hRc hconn.isPreconnected hdisj
      with hsub | hsub
    · refine absurd ?_ hz₀R
      have h := closure_mono (hsub.trans interior_subset) (hcl.symm.subset hz₀.1)
      rwa [hRc.closure_eq] at h
    · exact hsub
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  obtain ⟨hzR, hzD⟩ := hz
  by_cases hzb : z ∈ tgtDBd s
  · obtain ⟨U, hU, hUR⟩ := hdata.exists_mem_nhds_sdiff_iUnion_subset_residual hR hfr hint hDc
      h7 hzR (hD4 s hzb) (fun s' hs' hzs' => by
        have hne : s ≠ s' := by
          rintro rfl
          exact hs hs'
        exact Set.disjoint_left.mp (hD5 s s' hne) hzD hzs')
    have hzc : z ∈ closure (tgtD s \ tgtDBd s) := by
      rw [hcl]
      exact hzD
    obtain ⟨q', hq'U, hq'D⟩ := mem_closure_iff_nhds.mp hzc U hU
    exact hout hq'D (interior_subset (hUR ⟨hq'U, hDsV q' hq'D⟩))
  · exact hout ⟨hzD, hzb⟩ hzR
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualForeignFace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPairs.lean ======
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

omit [FiniteDimensional ℝ Ea] in
theorem Section34FaceDiskFamily.interior_residual_inter_residual_eq_empty
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34SimplexIndex 𝒦 4 → Set M₂} (hR : ∀ t, IsPLCellOn 3 (Rf t) (frontier (Rf t)))
    (hDR : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34SimplexIndex 𝒦 4, frontier (Rf t) ⊆
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34SimplexIndex 𝒦 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w))
    (h7 : ∀ (t : Section34SimplexIndex 𝒦 4) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34VertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    {t t' : Section34SimplexIndex 𝒦 4} (htt : t ≠ t') :
    interior (Rf t') ∩ Rf t = ∅ := by
  classical
  obtain ⟨hD1, -⟩ := id hdisk
  have hsub : ¬ t'.1 ⊆ t.1 := fun h => htt (Subtype.ext
    (Finset.eq_of_subset_of_card_le h (le_of_eq (by rw [t.2.2, t'.2.2]))).symm)
  obtain ⟨x, hxt', hxt⟩ := Finset.not_subset.mp hsub
  have hcard : (t'.1.erase x).card = 3 := by
    rw [Finset.card_erase_of_mem hxt', t'.2.2]
  obtain ⟨y, z, u, hyz, -, -, hyzu⟩ := Finset.card_eq_three.mp hcard
  have hy : y ∈ t'.1.erase x := by
    rw [hyzu]
    simp
  have hz : z ∈ t'.1.erase x := by
    rw [hyzu]
    simp
  have hxyz : ({x, y, z} : Finset Ea) ⊆ t'.1 := Finset.insert_subset hxt'
    (Finset.insert_subset (Finset.mem_of_mem_erase hy)
      (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hz)))
  let s : Section34SimplexIndex 𝒦 3 :=
    ⟨{x, y, z}, 𝒦.complex.down_closed t'.2.1 hxyz (Finset.insert_nonempty _ _),
      Finset.card_eq_three.mpr ⟨x, y, z, (Finset.ne_of_mem_erase hy).symm,
        (Finset.ne_of_mem_erase hz).symm, hyz, rfl⟩⟩
  have hs' : Section34Incident s.1 t'.1 := fun q hq => subset_convexHull ℝ _ (hxyz hq)
  have hs : ¬ Section34Incident s.1 t.1 :=
    SimplicialComplex.not_section34Incident_of_notMem_left t.2.1
      (𝒦.complex.down_closed t'.2.1 (Finset.singleton_subset_iff.mpr hxt')
        (Finset.singleton_nonempty x))
      (Finset.mem_insert_self x _) hxt
  have hdisj : Disjoint (interior (Rf t')) (frontier (Rf t)) := by
    refine Set.disjoint_left.mpr fun q hq hqR => ?_
    rcases hfr t hqR with hq' | hq'
    · obtain ⟨w, -, hqw⟩ := mem_iUnion₂.mp hq'
      by_cases hw' : Section34Incident w.1 t'.1
      · exact Set.disjoint_left.mp (hint t') hq (mem_iUnion₂.mpr ⟨w, hw', hqw⟩)
      · have h0 : q ∈ Rf t' ∩ section34VertexBallImage src f₁ w :=
          ⟨interior_subset hq, hqw⟩
        rw [h7 t' w hw'] at h0
        exact h0
    · obtain ⟨s', -, hqs'⟩ := mem_iUnion₂.mp hq'
      by_cases hs'' : Section34Incident s'.1 t'.1
      · exact Set.disjoint_left.mp disjoint_interior_frontier hq (hDR t' s' hs'' hqs')
      · have h0 : q ∈ Rf t' ∩ tgtD s' := ⟨interior_subset hq, hqs'⟩
        rw [h9 t' s' hs''] at h0
        exact h0
  have hconn : IsConnected (interior (Rf t')) :=
    (hR t').isConnected_of_sdiff_subset
      (by rw [(hR t').sdiff_boundary_eq_interior]) interior_subset
  rcases DifferentialGeometry.Topology.subset_interior_or_subset_compl_of_disjoint_frontier
    (hR t).isCompact.isClosed hconn.isPreconnected hdisj with hsub' | hsub'
  · exfalso
    obtain ⟨q, hq⟩ := (hD1 s).nonempty
    have hqR' : q ∈ Rf t' := (hR t').isCompact.isClosed.frontier_subset (hDR t' s hs' hq)
    have hqcl := (hR t').subset_closure_interior hqR'
    have hqR : q ∈ Rf t :=
      closure_minimal (hsub'.trans interior_subset) (hR t).isCompact.isClosed hqcl
    have h0 : q ∈ Rf t ∩ tgtD s := ⟨hqR, hq⟩
    rw [h9 t s hs] at h0
    exact h0
  · exact eq_empty_iff_forall_notMem.mpr fun q hq => hsub' hq.1 hq.2

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.residual_inter_residual_subset
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34SimplexIndex 𝒦 4 → Set M₂} (hR : ∀ t, IsPLCellOn 3 (Rf t) (frontier (Rf t)))
    (hDR : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34SimplexIndex 𝒦 4, frontier (Rf t) ⊆
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34SimplexIndex 𝒦 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w))
    (h7 : ∀ (t : Section34SimplexIndex 𝒦 4) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34VertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    {t t' : Section34SimplexIndex 𝒦 4} (htt : t ≠ t') :
    Rf t ∩ Rf t' ⊆ ⋃ s, tgtD s := by
  obtain ⟨hD1, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hb := hdisk.interior_residual_inter_residual_eq_empty hR hDR hfr hint h7 h9 htt
  have hb' := hdisk.interior_residual_inter_residual_eq_empty hR hDR hfr hint h7 h9 htt.symm
  intro y hy
  by_contra hyD
  have hyD' : ∀ s : Section34SimplexIndex 𝒦 3, y ∉ tgtD s := fun s hys =>
    hyD (mem_iUnion.mpr ⟨s, hys⟩)
  have hyi : y ∉ interior (Rf t) := fun hyi => by
    have h0 : y ∈ interior (Rf t) ∩ Rf t' := ⟨hyi, hy.2⟩
    rw [hb'] at h0
    exact h0
  have hyfr : y ∈ frontier (⋃ w, section34VertexBallImage src f₁ w) := by
    rcases hfr t ⟨subset_closure hy.1, hyi⟩ with hyV | hyV'
    · obtain ⟨w, -, hyw⟩ := mem_iUnion₂.mp hyV
      refine ⟨subset_closure (mem_iUnion.mpr ⟨w, hyw⟩), fun hyint => ?_⟩
      have hyc := (hR t).subset_closure_interior hy.1
      obtain ⟨q, hqV, hqR⟩ := mem_closure_iff.mp hyc _ isOpen_interior hyint
      obtain ⟨u, hqu⟩ := mem_iUnion.mp (interior_subset hqV)
      by_cases hu : Section34Incident u.1 t.1
      · exact Set.disjoint_left.mp (hint t) hqR (mem_iUnion₂.mpr ⟨u, hu, hqu⟩)
      · have h0 : q ∈ Rf t ∩ section34VertexBallImage src f₁ u :=
          ⟨interior_subset hqR, hqu⟩
        rw [h7 t u hu] at h0
        exact h0
    · obtain ⟨s, -, hys⟩ := mem_iUnion₂.mp hyV'
      exact absurd hys (hyD' s)
  obtain ⟨U, hU, hUR⟩ := hdata.exists_mem_nhds_sdiff_iUnion_subset_residual (hR t) (hfr t)
    (hint t) hDc (h7 t) hy.1 hyfr fun s _ => hyD' s
  obtain ⟨U', hU', hUR'⟩ := hdata.exists_mem_nhds_sdiff_iUnion_subset_residual (hR t')
    (hfr t') (hint t') hDc (h7 t') hy.2 hyfr fun s _ => hyD' s
  have hyc : y ∈ closure (⋃ w, section34VertexBallImage src f₁ w)ᶜ := by
    rw [closure_compl]
    exact hyfr.2
  obtain ⟨q, ⟨hqU, hqU'⟩, hqV⟩ := mem_closure_iff_nhds.mp hyc (U ∩ U') (Filter.inter_mem hU hU')
  have h0 : q ∈ interior (Rf t') ∩ Rf t :=
    ⟨hUR' ⟨hqU', hqV⟩, interior_subset (hUR ⟨hqU, hqV⟩)⟩
  rw [hb] at h0
  exact h0

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualPairs.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualCoverLocal.lean ======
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

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.exists_mem_nhds_frontier_subset_union
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34SimplexIndex 𝒦 4 → Set M₂} (hR : ∀ t, IsPLCellOn 3 (Rf t) (frontier (Rf t)))
    (hDR : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34SimplexIndex 𝒦 4, frontier (Rf t) ⊆
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34SimplexIndex 𝒦 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w))
    (h7 : ∀ (t : Section34SimplexIndex 𝒦 4) (w : Section34VertexIndex 𝒦 𝒦'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34VertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34SimplexIndex 𝒦 4) (s : Section34SimplexIndex 𝒦 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    {t₁ t₂ : Section34SimplexIndex 𝒦 4} (ht : t₁ ≠ t₂)
    {s : Section34SimplexIndex 𝒦 3} (hs₁ : Section34Incident s.1 t₁.1)
    (hs₂ : Section34Incident s.1 t₂.1) {W : Set M₂}
    (hWt : W ⊆ ⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t₂.1),
      section34VertexBallImage src f₁ w)
    (hRW : IsPLCellOn 3 (Rf t₁ ∪ W) (frontier (Rf t₁ ∪ W)))
    {c : OpenPartialHomeomorph M₂ E3} (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hRWc : Rf t₁ ∪ W ⊆ c.source) {z : M₂} (hzD : z ∈ tgtD s)
    (hzV : ∀ w, z ∈ section34VertexBallImage src f₁ w →
      section34VertexBallImage src f₁ w ⊆ W) :
    ∃ U ∈ 𝓝 z, U ∩ frontier W ⊆ Rf t₁ ∪ Rf t₂ := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  obtain ⟨hD1, -, -, -, hD5, -⟩ := id hdisk
  have hVc : ∀ u, IsClosed (section34VertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.isClosed
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hR₁c : IsClosed (Rf t₁) := (hR t₁).isCompact.isClosed
  have hR₂c : IsClosed (Rf t₂) := (hR t₂).isCompact.isClosed
  have hb := hdisk.interior_residual_inter_residual_eq_empty hR hDR hfr hint h7 h9 ht
  let V := {u : Section34VertexIndex 𝒦 𝒦' |
    Section34Incident u.1 t₂.1 ∧ z ∉ section34VertexBallImage src f₁ u}
  let D := {s' : Section34SimplexIndex 𝒦 3 |
    Section34Incident s'.1 t₂.1 ∧ z ∉ tgtD s'}
  let F := (⋃ u ∈ V, section34VertexBallImage src f₁ u) ∪ ⋃ s' ∈ D, tgtD s'
  have hVfin : V.Finite := (finite_setOf_section34Incident_graphIndex
    hcut.2.1 (graphSkeletonSpace 𝒦) 1 t₂.2.1).subset fun u hu => hu.1
  have hDfin : D.Finite := (finite_setOf_section34Incident t₂).subset fun s' hs' => hs'.1
  have hFc : IsClosed F := (hVfin.isClosed_biUnion fun u _ => hVc u).union
    (hDfin.isClosed_biUnion fun s' _ => hDc s')
  have hzF : z ∉ F := by
    rintro (hz | hz)
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      exact hu.2 hzu
    · obtain ⟨s', hs', hzs'⟩ := mem_iUnion₂.mp hz
      exact hs'.2 hzs'
  have hDsub : tgtD s ⊆ Rf t₁ := fun q hq => hR₁c.frontier_subset (hDR t₁ s hs₁ hq)
  have hRO : Fᶜ ∩ frontier (Rf t₂) ⊆ Rf t₁ ∪ W := by
    rintro q ⟨hqF, hqR⟩
    rcases hfr t₂ hqR with hq | hq
    · obtain ⟨u, hut, hqu⟩ := mem_iUnion₂.mp hq
      by_cases hzu : z ∈ section34VertexBallImage src f₁ u
      · exact Or.inr (hzV u hzu hqu)
      · exact (hqF (Or.inl (mem_iUnion₂.mpr ⟨u, ⟨hut, hzu⟩, hqu⟩))).elim
    · obtain ⟨s', hst, hqs'⟩ := mem_iUnion₂.mp hq
      by_cases hzs' : z ∈ tgtD s'
      · have hss : s' = s := by
          by_contra hne
          exact Set.disjoint_left.mp (hD5 s' s hne) hzs' hzD
        rw [hss] at hqs'
        exact Or.inl (hDsub hqs')
      · exact (hqF (Or.inr (mem_iUnion₂.mpr ⟨s', ⟨hst, hzs'⟩, hqs'⟩))).elim
  have hintd : Disjoint (interior (Rf t₂)) (interior (Rf t₁ ∪ W)) := by
    refine Set.disjoint_left.mpr fun q hq hq' => ?_
    rcases interior_subset hq' with hq1 | hqW
    · have h0 : q ∈ interior (Rf t₂) ∩ Rf t₁ := ⟨hq, hq1⟩
      rw [hb] at h0
      exact h0
    · exact Set.disjoint_left.mp (hint t₂) hq (hWt hqW)
  have hz₂ : z ∈ Rf t₂ := hR₂c.frontier_subset (hDR t₂ s hs₂ hzD)
  have hzfr : z ∈ frontier (Rf t₁ ∪ W) := by
    refine ⟨subset_closure (Or.inl (hDsub hzD)), fun hzi => ?_⟩
    have hzc := (hR t₂).subset_closure_interior hz₂
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.mp hzc _ isOpen_interior hzi
    exact Set.disjoint_left.mp hintd hq' hq
  obtain ⟨U, hU, -, hUR⟩ := hRW.exists_mem_nhds_of_inter_frontier_subset_in_chart (hR t₂) hc hRWc
    hFc.isOpen_compl hRO hintd hzF hz₂ hzfr
  refine ⟨interior U, interior_mem_nhds.mpr hU, fun q hq => ?_⟩
  have hqc : q ∈ closure Wᶜ := by
    rw [closure_compl]
    exact hq.2.2
  have hsub : interior U ∩ Wᶜ ⊆ Rf t₁ ∪ Rf t₂ := fun q' hq' => by
    by_cases h1 : q' ∈ Rf t₁
    · exact Or.inl h1
    · exact Or.inr (interior_subset (hUR ⟨interior_subset hq'.1, fun h => h.elim h1 hq'.2⟩))
  have h := closure_mono hsub (isOpen_interior.inter_closure ⟨hq.1, hqc⟩)
  rwa [(hR₁c.union hR₂c).closure_eq] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualCoverLocal.lean ======
