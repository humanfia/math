-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualOuterArc.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterEnumeration.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualOuterDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualBalls.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CompactResidualTiling
import Submission.DG.Topology.PiecewiseLinear.PolygonCircleParametrization
import Submission.DG.Topology.PiecewiseLinear.Section34CompactFaceEnvelopes

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualOuterArc.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}
  {fblBd tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set E3}
  {tgtA tgtABd : Section34CompactArcIndex K K' → Set E3}
  {tgtP : Section34CompactMarkIndex K K' → Set E3}

theorem Section34CompactCutFrame.exists_boundaryTriangle_pair
    (hcut : Section34CompactCutFrame C K K' src srcBd) (e : Section34CompactEdgeIndex K K')
    (he : convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space) :
    ∃ s₁ s₂ : Section34CompactSimplexIndex K 3, s₁ ≠ s₂ ∧
      convexHull ℝ (s₁.1 : Set E3) ⊆ frontier K.space ∧
      convexHull ℝ (s₂.1 : Set E3) ⊆ frontier K.space ∧
      Section34Incident e.1 s₁.1 ∧ Section34Incident e.1 s₂.1 ∧
      ∀ s : Section34CompactSimplexIndex K 3, convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space →
        Section34Incident e.1 s.1 → s = s₁ ∨ s = s₂ := by
  let _ : DecidableEq E3 := Classical.decEq E3
  obtain ⟨-, hK, -, hman, hsub, -⟩ := id hcut
  let _ : Finite K.faces := hK.to_subtype
  let _ : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hfr := frontier_space_eq_boundaryComplex_space (n := 2) hman
  have hne : e.1.Nonempty := Finset.card_pos.mp (by rw [e.2.2.1]; norm_num)
  have hm := centroid_mem_openSimplex hne
  have hmconv : e.1.centroid ℝ id ∈ convexHull ℝ (e.1 : Set E3) :=
    openSimplex_subset_convexHull e.1 hm
  have hmB : e.1.centroid ℝ id ∈ (boundaryComplex 3 K).space := by
    rw [← hfr]
    exact he hmconv
  obtain ⟨σ, hσ, hmσ⟩ := exists_face_mem_openSimplex K (boundaryComplex_space_subset 3 K hmB)
  have hσB : σ ∈ (boundaryComplex 3 K).faces :=
    mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K) hσ hmσ hmB
  have heσ : convexHull ℝ (e.1 : Set E3) ⊆ convexHull ℝ (σ : Set E3) :=
    hsub.convexHull_subset_of_mem_openSimplex hσ e.2.1 hm (openSimplex_subset_convexHull σ hmσ)
  have hσ2 : σ.card = 1 + 1 := by
    obtain ⟨σ', ⟨hσ', hσ'card⟩, hmσ'⟩ := mem_iUnion₂.mp (e.2.2.2 hmconv)
    have hle := Finset.card_le_card (face_subset_of_mem_openSimplex_of_mem_convexHull K hσ hσ'
      hmσ hmσ')
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ)
    by_contra hne2
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by omega : σ.card = 1)
    obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp e.2.2.1
    have ha : a ∈ convexHull ℝ (({u} : Finset E3) : Set E3) :=
      heσ (subset_convexHull ℝ _ (by rw [heab]; simp))
    have hb : b ∈ convexHull ℝ (({u} : Finset E3) : Set E3) :=
      heσ (subset_convexHull ℝ _ (by rw [heab]; simp))
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at ha hb
    exact hab (ha.trans hb.symm)
  have hL := isCombinatorialManifold_boundaryComplex (n := 2) K hman
  obtain ⟨a, b, hab, hcof⟩ := hL.codimension_one_cofaces (boundaryComplex 3 K) hσB hσ2
  have haσ : a ∉ σ ∧ insert a σ ∈ (boundaryComplex 3 K).faces := by
    have h : a ∈ {w | w ∉ σ ∧ insert w σ ∈ (boundaryComplex (2 + 1) K).faces} := by
      rw [hcof]
      exact mem_insert a {b}
    exact h
  have hbσ : b ∉ σ ∧ insert b σ ∈ (boundaryComplex 3 K).faces := by
    have h : b ∈ {w | w ∉ σ ∧ insert w σ ∈ (boundaryComplex (2 + 1) K).faces} := by
      rw [hcof]
      exact mem_insert_of_mem a (mem_singleton b)
    exact h
  let s₁ : Section34CompactSimplexIndex K 3 := ⟨insert a σ, boundaryComplex_faces_subset 3 K haσ.2,
    by rw [Finset.card_insert_of_notMem haσ.1, hσ2]⟩
  let s₂ : Section34CompactSimplexIndex K 3 := ⟨insert b σ, boundaryComplex_faces_subset 3 K hbσ.2,
    by rw [Finset.card_insert_of_notMem hbσ.1, hσ2]⟩
  have hinc : ∀ x : E3, Section34Incident e.1 (insert x σ) := fun x z hz =>
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert x σ))
      (heσ (subset_convexHull ℝ _ hz))
  refine ⟨s₁, s₂, fun h => ?_, ?_, ?_, hinc a, hinc b, fun s hs hes => ?_⟩
  · have ha' : a ∈ insert b σ := by
      change a ∈ s₂.1
      rw [← h]
      exact Finset.mem_insert_self a σ
    exact hab ((Finset.mem_insert.mp ha').resolve_right haσ.1)
  · rw [hfr]
    exact (boundaryComplex 3 K).convexHull_subset_space haσ.2
  · rw [hfr]
    exact (boundaryComplex 3 K).convexHull_subset_space hbσ.2
  · have hσs : σ ⊆ s.1 := face_subset_of_mem_openSimplex_of_mem_convexHull K hσ s.2.1 hmσ
      (convexHull_min hes (convex_convexHull ℝ _) hmconv)
    have hsB : s.1 ∈ (boundaryComplex 3 K).faces := by
      apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K) s.2.1
        (centroid_mem_openSimplex (K.nonempty_of_mem_faces s.2.1))
      rw [← hfr]
      exact hs (s.1.centroid_mem_convexHull (K.nonempty_of_mem_faces s.2.1))
    obtain ⟨x, hxσ, hxs⟩ := Finset.exists_eq_insert_iff.mpr ⟨hσs, by rw [hσ2, s.2.2]⟩
    have hx : x ∈ {w | w ∉ σ ∧ insert w σ ∈ (boundaryComplex (2 + 1) K).faces} :=
      ⟨hxσ, by rw [hxs]; exact hsB⟩
    rw [hcof] at hx
    rcases hx with hx | hx
    · refine Or.inl (Subtype.ext ?_)
      rw [← hxs, hx]
    · refine Or.inr (Subtype.ext ?_)
      rw [← hxs, mem_singleton_iff.mp hx]

theorem closure_sdiff_eq_of_arc_pair {X Y S U : Set E3} {p₁ p₂ : E3} {γY : ℝ → E3}
    (hγY : IsPLHomeomorphOn γY (Icc 0 1) Y) (hγY0 : γY 0 = p₁) (hγY1 : γY 1 = p₂)
    (hXY : X ∪ Y = S) (hXYi : X ∩ Y = {p₁, p₂}) (hXcl : closure (X \ {p₁, p₂}) = X)
    (hUc : IsClosed U) (hXU : X \ {p₁, p₂} ⊆ U) (hYU : Disjoint (Y \ {p₁, p₂}) U) :
    closure (S \ U) = Y := by
  have hXU' : X ⊆ U := by
    rw [← hXcl]
    exact closure_minimal hXU hUc
  have hpX : ({p₁, p₂} : Set E3) ⊆ X := by
    rw [← hXYi]
    exact inter_subset_left
  have heq : S \ U = Y \ {p₁, p₂} := by
    apply Subset.antisymm
    · rintro z ⟨hzS, hzU⟩
      rw [← hXY] at hzS
      rcases hzS with hzX | hzY
      · exact absurd (hXU' hzX) hzU
      · exact ⟨hzY, fun hzp => hzU (hXU' (hpX hzp))⟩
    · intro z hz
      refine ⟨?_, Set.disjoint_left.mp hYU hz⟩
      rw [← hXY]
      exact Or.inr hz.1
  rw [heq, ← hγY0, ← hγY1]
  exact hγY.closure_sdiff_endpoints zero_lt_one

theorem Section34CompactCutFrame.exists_residual_outerArc
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34CompactSimplexIndex K 4 → Set E3} (hR : ∀ t, IsPLBall 3 (Rf t))
    (hDR : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34CompactSimplexIndex K 4, frontier (Rf t) ⊆
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34CompactSimplexIndex K 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w))
    (hio : ∀ (t : Section34CompactSimplexIndex K 4) (a : Section34CompactArcIndex K K'),
      Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ Rf t ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ Rf t)
    (h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    (e : Section34CompactEdgeIndex K K')
    (he : convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space) :
    ∃ δ : ℝ → E3, IsPLHomeomorphOn δ (Icc 0 1)
        (closure (section34CompactSplitDiskImage srcBd f₁ e \
          ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
            Rf t ∩ section34CompactSplitDiskImage src f₁ e)) ∧
      ({δ 0, δ 1} : Set E3) = ⋃ (p : Section34CompactMarkIndex K K')
        (_ : p.1.2 = e ∧ convexHull ℝ (p.1.1.1 : Set E3) ⊆ frontier K.space), tgtP p := by
  obtain ⟨-, hKfin, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hex⟩ := id hcut
  have _ := finite_section34CompactSimplexIndex hKfin 4
  obtain ⟨-, -, -, -, hD5, -⟩ := id hdisk
  have hmark := hdisk.faceDisk_inter_splitDiskImage_eq hcut hf₁
  have hEcell := hcut.isPLCellOn_splitDiskImage hf₁ e
  have hS : IsPLSphere 1 (section34CompactSplitDiskImage srcBd f₁ e) :=
    hEcell.isPLSphere_one_of_two
  have hEbE : section34CompactSplitDiskImage srcBd f₁ e ⊆ section34CompactSplitDiskImage src f₁ e :=
    hEcell.boundary_subset
  have hEc : IsClosed (section34CompactSplitDiskImage src f₁ e) := hEcell.isCompact.isClosed
  have hUc : IsClosed (⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
      Rf t ∩ section34CompactSplitDiskImage src f₁ e) :=
    isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      (hR t).isPolyhedron.isClosed.inter hEc
  have hUS : (⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
      Rf t ∩ section34CompactSplitDiskImage src f₁ e) ⊆ section34CompactSplitDiskImage srcBd f₁ e :=
    iUnion₂_subset fun t _ =>
      hcut.residual_inter_splitDiskImage_subset hf₁ (hR t) (hint t) (h7 t) e
  obtain ⟨s₁, s₂, hs12, hs1b, hs2b, hes1, hes2, hsuniq⟩ := hcut.exists_boundaryTriangle_pair e he
  obtain ⟨p₁, hp₁, hp₁b⟩ :=
    hdisk.exists_faceDisk_inter_splitDiskImage_eq_singleton hcut hf₁ s₁ e hes1
  obtain ⟨p₂, hp₂, hp₂b⟩ :=
    hdisk.exists_faceDisk_inter_splitDiskImage_eq_singleton hcut hf₁ s₂ e hes2
  have hp₁D : p₁ ∈ tgtD s₁ := (hp₁.symm.subset (mem_singleton p₁)).1
  have hp₂D : p₂ ∈ tgtD s₂ := (hp₂.symm.subset (mem_singleton p₂)).1
  have hp12 : p₁ ≠ p₂ := fun h => Set.disjoint_left.mp (hD5 s₁ s₂ hs12) hp₁D (by rw [h]; exact hp₂D)
  obtain ⟨t₁, hst₁⟩ := hex s₁
  have het₁ : Section34Incident e.1 t₁.1 := fun x hx =>
    convexHull_min hst₁ (convex_convexHull ℝ _) (hes1 hx)
  obtain ⟨γ₁, hγ₁, hγ₁b⟩ := hcut.exists_residualEdgeArc hf₁ hdisk (hR t₁) (hDR t₁) (hfr t₁)
    (hint t₁) (hio t₁) (h7 t₁) het₁
  have hmarkI : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident e.1 s.1 → ∀ x : E3,
      tgtD s ∩ section34CompactSplitDiskImage src f₁ e = {x} → x ∈ Rf t₁ →
      x ∈ ({γ₁ 0, γ₁ 1} : Set E3) := by
    intro s hes x hx hxR
    have hxD : x ∈ tgtD s := (hx.symm.subset (mem_singleton x)).1
    have hst : Section34Incident s.1 t₁.1 := by
      by_contra h
      have h0 : x ∈ Rf t₁ ∩ tgtD s := ⟨hxR, hxD⟩
      rw [h9 t₁ s h] at h0
      exact h0
    rw [hγ₁b]
    refine mem_iUnion₂.mpr ⟨⟨(s, e), hes⟩, ⟨rfl, hst⟩, (hmark _).subset ?_⟩
    change x ∈ tgtD s ∩ section34CompactSplitDiskImage src f₁ e
    rw [hx]
    exact mem_singleton x
  have hp₁I : p₁ ∈ ({γ₁ 0, γ₁ 1} : Set E3) :=
    hmarkI s₁ hes1 p₁ hp₁ ((hR t₁).isPolyhedron.isClosed.frontier_subset (hDR t₁ s₁ hst₁ hp₁D))
  have hI₁S : Rf t₁ ∩ section34CompactSplitDiskImage src f₁ e ⊆
      section34CompactSplitDiskImage srcBd f₁ e :=
    hcut.residual_inter_splitDiskImage_subset hf₁ (hR t₁) (hint t₁) (h7 t₁) e
  have hout : ∃ x ∈ section34CompactSplitDiskImage srcBd f₁ e,
      x ∉ ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
        Rf t ∩ section34CompactSplitDiskImage src f₁ e := by
    obtain ⟨δ, hδ, hδ0, hδ1, -, -⟩ := hS.exists_isPLHomeomorphOn_closure_sdiff hγ₁ hI₁S
    have hp₁cl : p₁ ∈ closure (section34CompactSplitDiskImage srcBd f₁ e \
        (Rf t₁ ∩ section34CompactSplitDiskImage src f₁ e)) := by
      rcases hp₁I with h | h
      · rw [h, ← hδ0]
        exact hδ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
      · rw [mem_singleton_iff.mp h, ← hδ1]
        exact hδ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
    have hFc : IsClosed (⋃ (t : Section34CompactSimplexIndex K 4) (_ : t ≠ t₁), Rf t) :=
      isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
        (hR t).isPolyhedron.isClosed
    have hp₁F : p₁ ∉ ⋃ (t : Section34CompactSimplexIndex K 4) (_ : t ≠ t₁), Rf t := by
      intro h
      obtain ⟨t, htt, hp₁R⟩ := mem_iUnion₂.mp h
      have hs1t : ¬ Section34Incident s₁.1 t.1 := fun h' =>
        htt (hcut.tetra_eq_of_boundary_triangle s₁ hs1b h' hst₁)
      have h0 : p₁ ∈ Rf t ∩ tgtD s₁ := ⟨hp₁R, hp₁D⟩
      rw [h9 t s₁ hs1t] at h0
      exact h0
    obtain ⟨x, hxF, hxS, hxI⟩ := mem_closure_iff_nhds.mp hp₁cl _ (hFc.isOpen_compl.mem_nhds hp₁F)
    refine ⟨x, hxS, fun hxU => ?_⟩
    obtain ⟨t, -, hxR, hxE⟩ := mem_iUnion₂.mp hxU
    by_cases htt : t = t₁
    · rw [htt] at hxR
      exact hxI ⟨hxR, hxE⟩
    · exact hxF (mem_iUnion₂.mpr ⟨t, htt, hxR⟩)
  have hin : ∃ y ∈ ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
      Rf t ∩ section34CompactSplitDiskImage src f₁ e, y ∉ ({p₁, p₂} : Set E3) := by
    have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hy : γ₁ (1 / 2) ∈ Rf t₁ ∩ section34CompactSplitDiskImage src f₁ e :=
      hγ₁.bijOn.mapsTo hhalf
    have hyend : γ₁ (1 / 2) ∉ ({γ₁ 0, γ₁ 1} : Set E3) := by
      rintro (h | h)
      · have := hγ₁.bijOn.injOn hhalf ⟨le_rfl, zero_le_one⟩ h
        norm_num at this
      · have := hγ₁.bijOn.injOn hhalf ⟨zero_le_one, le_rfl⟩ (mem_singleton_iff.mp h)
        norm_num at this
    refine ⟨γ₁ (1 / 2), mem_iUnion₂.mpr ⟨t₁, het₁, hy⟩, ?_⟩
    rintro (h | h)
    · exact hyend (by rw [h]; exact hp₁I)
    · rw [mem_singleton_iff] at h
      refine hyend ?_
      rw [h]
      exact hmarkI s₂ hes2 p₂ hp₂ (by rw [← h]; exact hy.1)
  obtain ⟨A, B, γA, γB, hγA, hγB, hγA0, hγA1, hγB0, hγB1, hAB, hABi⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hS hp₁b hp₂b hp12
  have hAS : A ⊆ section34CompactSplitDiskImage srcBd f₁ e := by
    rw [← hAB]
    exact subset_union_left
  have hBS : B ⊆ section34CompactSplitDiskImage srcBd f₁ e := by
    rw [← hAB]
    exact subset_union_right
  have hAcl : closure (A \ {p₁, p₂}) = A := by
    rw [← hγA0, ← hγA1]
    exact hγA.closure_sdiff_endpoints zero_lt_one
  have hBcl : closure (B \ {p₁, p₂}) = B := by
    rw [← hγB0, ← hγB1]
    exact hγB.closure_sdiff_endpoints zero_lt_one
  have hAconn : IsConnected (A \ {p₁, p₂}) := by
    rw [← hγA0, ← hγA1]
    exact hγA.isConnected_sdiff_endpoints zero_lt_one
  have hBconn : IsConnected (B \ {p₁, p₂}) := by
    rw [← hγB0, ← hγB1]
    exact hγB.isConnected_sdiff_endpoints zero_lt_one
  have hopen : ∀ z ∈ section34CompactSplitDiskImage srcBd f₁ e,
      z ∈ ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
        Rf t ∩ section34CompactSplitDiskImage src f₁ e →
      z ∉ ({p₁, p₂} : Set E3) →
      ∃ V ∈ 𝓝 z, V ∩ section34CompactSplitDiskImage srcBd f₁ e ⊆
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ e := by
    intro z hzb hzU hzp
    obtain ⟨t, het, hzR, hzE⟩ := mem_iUnion₂.mp hzU
    obtain ⟨w, w', hww', hew, -⟩ := hcut.splitDiskImage_eq_inter hf₁ e
    have hwe : w.1 ⊆ e.1 := by
      have h : (w.1 : Set E3) ⊆ e.1 := by
        rw [hew]
        exact subset_union_left
      exact Finset.coe_subset.mp h
    have hw'e : w'.1 ⊆ e.1 := by
      have h : (w'.1 : Set E3) ⊆ e.1 := by
        rw [hew]
        exact subset_union_right
      exact Finset.coe_subset.mp h
    have hVball : ∀ u, IsPLBall 3 (section34CompactVertexBallImage src f₁ u) := fun u =>
      (hcut.isPLCellOn_vertexBallImage hf₁ u).isPLBall_three
    have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
    have hEbW : section34CompactSplitDiskImage srcBd f₁ e ⊆
        frontier (section34CompactVertexBallImage src f₁ w ∪
          section34CompactVertexBallImage src f₁ w') :=
      boundary_subset_frontier_union_of_inter_eq (hVball w) (hVball w') hEcell hinter
        (hcut.splitDiskImage_subset_frontier hf₁ hwe)
    obtain ⟨V, hV, hVR⟩ := hcut.exists_mem_nhds_frontier_pair_subset_iUnion_residual hf₁ hdisk
      hR hDR hfr hint hio h7 h9 hww' hwe hw'e hzb (fun s hes hzs hsb => by
        rcases hsuniq s hsb hes with h | h
        · rw [h] at hzs
          have hz : z ∈ tgtD s₁ ∩ section34CompactSplitDiskImage src f₁ e := ⟨hzs, hzE⟩
          rw [hp₁] at hz
          exact hzp (Or.inl hz)
        · rw [h] at hzs
          have hz : z ∈ tgtD s₂ ∩ section34CompactSplitDiskImage src f₁ e := ⟨hzs, hzE⟩
          rw [hp₂] at hz
          exact hzp (Or.inr hz)) het hzR
    refine ⟨V, hV, fun q hq => ?_⟩
    obtain ⟨t', het', hqR⟩ := mem_iUnion₂.mp (hVR ⟨hq.1, hEbW hq.2⟩)
    exact mem_iUnion₂.mpr ⟨t', het', hqR, hEbE hq.2⟩
  have hloc : ∀ (Z : Set E3), Z ⊆ section34CompactSplitDiskImage srcBd f₁ e →
      ∀ y ∈ Z \ {p₁, p₂},
      y ∈ ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
        Rf t ∩ section34CompactSplitDiskImage src f₁ e →
      ∃ V ∈ 𝓝 y, V ∩ (Z \ {p₁, p₂}) ⊆
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ e := by
    intro Z hZ y hy hyU
    obtain ⟨V, hV, hVU⟩ := hopen y (hZ hy.1) hyU hy.2
    exact ⟨V, hV, fun q hq => hVU ⟨hq.1, hZ hq.2.1⟩⟩
  have hAU := subset_or_disjoint_of_isPreconnected_of_locally_subset hAconn.isPreconnected hUc
    (hloc A hAS)
  have hBU := subset_or_disjoint_of_isPreconnected_of_locally_subset hBconn.isPreconnected hUc
    (hloc B hBS)
  have hBd : ({p₁, p₂} : Set E3) = ⋃ (p : Section34CompactMarkIndex K K')
      (_ : p.1.2 = e ∧ convexHull ℝ (p.1.1.1 : Set E3) ⊆ frontier K.space), tgtP p := by
    apply Subset.antisymm
    · rintro y (hy | hy)
      · refine mem_iUnion₂.mpr ⟨⟨(s₁, e), hes1⟩, ⟨rfl, hs1b⟩, (hmark _).subset ?_⟩
        change y ∈ tgtD s₁ ∩ section34CompactSplitDiskImage src f₁ e
        rw [hp₁, hy]
        exact mem_singleton p₁
      · refine mem_iUnion₂.mpr ⟨⟨(s₂, e), hes2⟩, ⟨rfl, hs2b⟩, (hmark _).subset ?_⟩
        change y ∈ tgtD s₂ ∩ section34CompactSplitDiskImage src f₁ e
        rw [hp₂, mem_singleton_iff.mp hy]
        exact mem_singleton p₂
    · intro y hy
      obtain ⟨p, ⟨hpe, hpb⟩, hyp⟩ := mem_iUnion₂.mp hy
      rw [← hmark] at hyp
      have hes : Section34Incident e.1 p.1.1.1 := by
        rw [← hpe]
        exact p.2
      rw [hpe] at hyp
      rcases hsuniq p.1.1 hpb hes with h | h
      · rw [h, hp₁] at hyp
        exact Or.inl hyp
      · rw [h, hp₂] at hyp
        exact Or.inr hyp
  rcases hAU with hAU | hAU <;> rcases hBU with hBU | hBU
  · exfalso
    obtain ⟨x, hxS, hxU⟩ := hout
    apply hxU
    rw [← hAB] at hxS
    rcases hxS with hx | hx
    · rw [← hAcl] at hx
      exact closure_minimal hAU hUc hx
    · rw [← hBcl] at hx
      exact closure_minimal hBU hUc hx
  · refine ⟨γB, ?_, by rw [hγB0, hγB1]; exact hBd⟩
    rw [closure_sdiff_eq_of_arc_pair hγB hγB0 hγB1 hAB hABi hAcl hUc hAU hBU]
    exact hγB
  · refine ⟨γA, ?_, by rw [hγA0, hγA1]; exact hBd⟩
    rw [closure_sdiff_eq_of_arc_pair hγA hγA0 hγA1 (by rw [union_comm]; exact hAB)
      (by rw [inter_comm]; exact hABi) hBcl hUc hBU hAU]
    exact hγA
  · exfalso
    obtain ⟨y, hyU, hyp⟩ := hin
    have hyS := hUS hyU
    rw [← hAB] at hyS
    rcases hyS with hy | hy
    · exact Set.disjoint_left.mp hAU ⟨hy, hyp⟩ hyU
    · exact Set.disjoint_left.mp hBU ⟨hy, hyp⟩ hyU

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualOuterArc.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterEnumeration.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

theorem Section34CompactCutFrame.exists_boundaryLink_cycle
    (hcut : Section34CompactCutFrame C K K' src srcBd) {u : E3}
    (huK : ({u} : Finset E3) ∈ K.faces) (hub : u ∈ frontier K.space) :
    ∃ (m : ℕ) (v : Fin (m + 2) → E3), 1 ≤ m ∧ Function.Injective v ∧ (∀ k, v k ≠ u) ∧
      (∀ k, ∃ τ ∈ K.faces, convexHull ℝ (τ : Set E3) ⊆ frontier K.space ∧ u ∈ τ ∧
        v (k - 1) ∈ τ ∧ v k ∈ τ) ∧
      (∀ τ ∈ K.faces, convexHull ℝ (τ : Set E3) ⊆ frontier K.space → τ.card = 3 → u ∈ τ →
        ∃ k, v (k - 1) ∈ τ ∧ v k ∈ τ) ∧
      ∀ z : E3, z ≠ u → ∀ τ ∈ K.faces, convexHull ℝ (τ : Set E3) ⊆ frontier K.space →
        u ∈ τ → z ∈ τ → ∃ k, z = v k := by
  let _ : DecidableEq E3 := Classical.decEq E3
  obtain ⟨-, hK, -, hman, -⟩ := id hcut
  let _ : Finite K.faces := hK.to_subtype
  let _ : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hfr : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space (n := 2) hman
  have hLK := boundaryComplex_faces_subset 3 K
  have hL : IsCombinatorialManifold 2 (boundaryComplex 3 K) :=
    isCombinatorialManifold_boundaryComplex (n := 2) K hman
  have hLb : ∀ s ∈ (boundaryComplex 3 K).faces,
      convexHull ℝ (s : Set E3) ⊆ frontier K.space := fun s hs => by
    rw [hfr]
    exact (boundaryComplex 3 K).convexHull_subset_space hs
  have hbL : ∀ s ∈ K.faces, convexHull ℝ (s : Set E3) ⊆ frontier K.space →
      s ∈ (boundaryComplex 3 K).faces := fun s hs hsb =>
    mem_faces_of_mem_openSimplex_of_mem_space hLK hs
      (centroid_mem_openSimplex (K.nonempty_of_mem_faces hs))
      (by rw [← hfr]; exact hsb (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs)))
  have huL : ({u} : Finset E3) ∈ (boundaryComplex 3 K).faces := hbL _ huK (by
    rw [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff]
    exact hub)
  let Lk := SimplicialComplex.geometricLink (boundaryComplex 3 K) {u}
  let _ : Finite Lk.faces := ((boundaryComplex_faces_finite 3 K).subset
    (geometricLink_faces_subset (boundaryComplex 3 K) {u})).to_subtype
  have hmemLk : ∀ t : Finset E3, t ∈ Lk.faces ↔
      t.Nonempty ∧ Disjoint {u} t ∧ {u} ∪ t ∈ (boundaryComplex 3 K).faces := fun t =>
    mem_geometricLink_faces_iff (boundaryComplex 3 K)
  have hsphere : IsPLSphere 1 Lk.space := hL u huL
  have hLk1 : IsCombinatorialManifold 1 Lk := by
    rw [isCombinatorialManifold_one_iff]
    refine ⟨fun s hs => ?_, fun v hv => ?_⟩
    · obtain ⟨-, hdisj, hU⟩ := (hmemLk s).mp hs
      have h1 := hL.card_le (boundaryComplex 3 K) hU
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at h1
      omega
    · obtain ⟨-, hdisj, hU⟩ := (hmemLk {v}).mp hv
      have hcard : ({u} ∪ {v} : Finset E3).card = 1 + 1 := by
        rw [Finset.card_union_of_disjoint hdisj]
        simp
      obtain ⟨a, b, hab, hset⟩ := hL.codimension_one_cofaces (boundaryComplex 3 K) hU hcard
      refine ⟨a, b, hab, ?_⟩
      rw [← hset]
      ext x
      simp only [mem_ofPred_eq]
      have heq : ({u} ∪ {v, x} : Finset E3) = insert x ({u} ∪ {v}) := by
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      constructor
      · rintro ⟨hxv, hx⟩
        obtain ⟨-, hdx, hUx⟩ := (hmemLk {v, x}).mp hx
        refine ⟨fun hx' => ?_, by rw [← heq]; exact hUx⟩
        rcases Finset.mem_union.mp hx' with h | h
        · exact Finset.disjoint_left.mp hdx h (by simp)
        · exact hxv (Finset.mem_singleton.mp h)
      · rintro ⟨hx', hx⟩
        refine ⟨fun h => hx' (Finset.mem_union_right _ (by rw [h]; simp)), ?_⟩
        refine (hmemLk {v, x}).mpr ⟨Finset.insert_nonempty _ _, ?_, by rw [heq]; exact hx⟩
        rw [Finset.disjoint_singleton_left]
        intro hu
        rcases Finset.mem_insert.mp hu with h | h
        · exact Finset.disjoint_singleton_left.mp hdisj (by rw [← h]; simp)
        · exact hx' (Finset.mem_union_left _ (by rw [Finset.mem_singleton.mp h]; simp))
  let _ : Fintype Lk.vertices := (SimplicialComplex.finite_vertices Lk).fintype
  have hconn := edgeGraph_connected_of_isConnected_space Lk hsphere.isConnected
  have hdeg := ncard_neighborSet_edgeGraph_eq_two hLk1
  obtain ⟨g⟩ := (SimplicialComplex.edgeGraph Lk).exists_cycleGraphIsoOfConnectedDegreeTwo hconn hdeg
  have h3 := (SimplicialComplex.edgeGraph Lk).three_le_card_of_connected_degree_two hconn hdeg
  generalize Fintype.card Lk.vertices = N at g h3
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hvert : ∀ k : Fin (m + 2), ({(g k : E3)} : Finset E3) ∈ Lk.faces := fun k => (g k).2
  have hvu : ∀ k : Fin (m + 2), (g k : E3) ≠ u := fun k h => by
    obtain ⟨-, hdisj, -⟩ := (hmemLk _).mp (hvert k)
    exact Finset.disjoint_singleton.mp hdisj h.symm
  have hadj : ∀ k l : Fin (m + 2), (SimplicialComplex.edgeGraph Lk).Adj (g k) (g l) ↔
      k - l = 1 ∨ l - k = 1 := fun k l => by
    rw [g.map_adj_iff]
    exact SimpleGraph.cycleGraph_adj
  refine ⟨m, fun k => (g k : E3), by omega, fun k l h => g.injective (Subtype.ext h), hvu,
    fun k => ?_, fun τ hτ hτb hτ3 huτ => ?_, fun z hzu τ hτ hτb huτ hzτ => ?_⟩
  · obtain ⟨-, -, hU⟩ := (hmemLk _).mp ((hadj (k - 1) k).mpr (Or.inr (sub_sub_cancel k 1))).2
    refine ⟨_, hLK hU, hLb _ hU, Finset.mem_union_left _ (Finset.mem_singleton_self u),
      Finset.mem_union_right _ (Finset.mem_insert_self _ _),
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · have hτL := hbL τ hτ hτb
    have hcardt : (τ.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem huτ, hτ3]
    obtain ⟨a, b, hab, hteq⟩ := Finset.card_eq_two.mp hcardt
    have htLk : ({a, b} : Finset E3) ∈ Lk.faces := by
      rw [← hteq]
      refine (hmemLk _).mpr ⟨?_, ?_, ?_⟩
      · rw [hteq]
        exact Finset.insert_nonempty _ _
      · rw [Finset.disjoint_singleton_left]
        exact Finset.notMem_erase u τ
      · rw [← Finset.insert_eq, Finset.insert_erase huτ]
        exact hτL
    have haτ : a ∈ τ := Finset.mem_of_mem_erase (by rw [hteq]; simp)
    have hbτ : b ∈ τ := Finset.mem_of_mem_erase (by rw [hteq]; simp)
    have ha : ({a} : Finset E3) ∈ Lk.faces := Lk.down_closed htLk (by simp)
      (Finset.singleton_nonempty a)
    have hb : ({b} : Finset E3) ∈ Lk.faces := Lk.down_closed htLk (by simp)
      (Finset.singleton_nonempty b)
    obtain ⟨ka, hka⟩ := g.surjective ⟨a, ha⟩
    obtain ⟨kb, hkb⟩ := g.surjective ⟨b, hb⟩
    have hga : (g ka : E3) = a := by rw [hka]
    have hgb : (g kb : E3) = b := by rw [hkb]
    have hadjab : (SimplicialComplex.edgeGraph Lk).Adj (g ka) (g kb) := by
      rw [hka, hkb]
      exact ⟨fun h => hab (congrArg Subtype.val h), htLk⟩
    rcases (hadj ka kb).mp hadjab with h | h
    · refine ⟨ka, ?_, by change (g ka : E3) ∈ τ; rw [hga]; exact haτ⟩
      have hkb' : kb = ka - 1 := by rw [← h, sub_sub_cancel]
      change (g (ka - 1) : E3) ∈ τ
      rw [← hkb', hgb]
      exact hbτ
    · refine ⟨kb, ?_, by change (g kb : E3) ∈ τ; rw [hgb]; exact hbτ⟩
      have hka' : ka = kb - 1 := by rw [← h, sub_sub_cancel]
      change (g (kb - 1) : E3) ∈ τ
      rw [← hka', hga]
      exact haτ
  · have hτL := hbL τ hτ hτb
    have hzLk : ({z} : Finset E3) ∈ Lk.faces := by
      refine (hmemLk _).mpr ⟨Finset.singleton_nonempty z, Finset.disjoint_singleton.mpr hzu.symm,
        (boundaryComplex 3 K).down_closed hτL ?_
          ⟨u, Finset.mem_union_left _ (Finset.mem_singleton_self u)⟩⟩
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · rw [Finset.mem_singleton.mp hq]
        exact huτ
      · rw [Finset.mem_singleton.mp hq]
        exact hzτ
    obtain ⟨k, hk⟩ := g.surjective ⟨z, hzLk⟩
    exact ⟨k, by change z = (g k : E3); rw [hk]⟩

theorem Section34CompactCutFrame.exists_outerEnum_of_vertex
    (hcut : Section34CompactCutFrame C K K' src srcBd) {w : Section34CompactVertexIndex K K'}
    {u : E3} (hwu : w.1 = {u}) (huK : ({u} : Finset E3) ∈ K.faces)
    (hub : u ∈ frontier K.space) :
    ∃ (m : ℕ) (sK : Fin (m + 2) → Section34CompactSimplexIndex K 3)
      (eK : Fin (m + 2) → Section34CompactEdgeIndex K K'),
      (∀ k, convexHull ℝ ((sK k).1 : Set E3) ⊆ frontier K.space) ∧
      (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34CompactSimplexIndex K 3, convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34CompactEdgeIndex K K', convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space →
        w.1 ⊆ e.1 → ∃ k, e = eK k := by
  obtain ⟨-, -, -, -, hsub, -⟩ := id hcut
  obtain ⟨m, v, hm1, hvinj, hvu, htri, htricomp, hvcomp⟩ :=
    hcut.exists_boundaryLink_cycle huK hub
  have hkk : ∀ k : Fin (m + 2), k - 1 ≠ k := fun k h => one_ne_zero (sub_eq_self.mp h)
  have huv : ∀ k : Fin (m + 2), ({u, v k} : Finset E3) ∈ K.faces := fun k => by
    obtain ⟨τ, hτ, -, huτ, -, hvτ⟩ := htri k
    exact K.down_closed hτ (Finset.insert_subset huτ (Finset.singleton_subset_iff.mpr hvτ))
      (Finset.insert_nonempty _ _)
  have hedge : ∀ k : Fin (m + 2), ∃ e : Section34CompactEdgeIndex K K', u ∈ e.1 ∧
      convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ u (v k) ∧
      ∀ e' : Section34CompactEdgeIndex K K', u ∈ e'.1 →
        convexHull ℝ (e'.1 : Set E3) ⊆ segment ℝ u (v k) → e' = e := fun k =>
    hcut.exists_edgeIndex_mem_subset_segment (hvu k).symm (huv k)
  choose eK hueK heKseg heKu using hedge
  have hsub3 : ∀ k : Fin (m + 2), ∃ τ ∈ K.faces, convexHull ℝ (τ : Set E3) ⊆ frontier K.space ∧
      ({u, v (k - 1), v k} : Finset E3) ⊆ τ := fun k => by
    obtain ⟨τ, hτ, hτb, huτ, hv1τ, hvτ⟩ := htri k
    exact ⟨τ, hτ, hτb, Finset.insert_subset huτ (Finset.insert_subset hv1τ
      (Finset.singleton_subset_iff.mpr hvτ))⟩
  choose τK hτK hτKb hτKsub using hsub3
  have htri3 : ∀ k : Fin (m + 2), ({u, v (k - 1), v k} : Finset E3).card = 3 := fun k =>
    Finset.card_eq_three.mpr ⟨u, _, _, (hvu _).symm, (hvu _).symm,
      fun h => hkk k (hvinj h), rfl⟩
  let sK : Fin (m + 2) → Section34CompactSimplexIndex K 3 := fun k =>
    ⟨{u, v (k - 1), v k}, K.down_closed (hτK k) (hτKsub k) (Finset.insert_nonempty _ _),
      htri3 k⟩
  have hsKu : ∀ k, u ∈ (sK k).1 := fun k => Finset.mem_insert_self _ _
  have hcard2 : ∀ e : Section34CompactEdgeIndex K K', 1 < e.1.card := fun e => by
    rw [e.2.2.1]
    norm_num
  have h2ne : (1 : Fin (m + 2)) + 1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hsKinj : Function.Injective sK := by
    intro i j hij
    have hmem : ∀ x, x ∈ (sK i).1 → x ∈ (sK j).1 := fun x hx => by
      rw [← hij]
      exact hx
    have hgi := hmem (v i) (by simp [sK])
    have hgi' := hmem (v (i - 1)) (by simp [sK])
    simp only [sK, Finset.mem_insert, Finset.mem_singleton] at hgi hgi'
    rcases hgi with h | h | h
    · exact absurd h (hvu i)
    · have hij1 := hvinj h
      rcases hgi' with h' | h' | h'
      · exact absurd h' (hvu _)
      · exact absurd (hvinj h') (by rw [hij1]; exact hkk (j - 1))
      · have hij2 := hvinj h'
        exfalso
        apply h2ne
        have hii : i - 1 - 1 = i := by rw [hij2, hij1]
        rw [sub_sub] at hii
        exact sub_eq_self.mp hii
    · exact hvinj h
  have heKinj : Function.Injective eK := by
    intro i j hij
    by_contra hne
    obtain ⟨x, hx, hxu⟩ := Finset.exists_mem_ne (hcard2 (eK i)) u
    have hx1 : x ∈ segment ℝ u (v i) := heKseg i (subset_convexHull ℝ _ hx)
    have hx2 : x ∈ segment ℝ u (v j) := heKseg j (by rw [← hij]; exact subset_convexHull ℝ _ hx)
    have h := segment_inter_segment_subset_of_mem_faces (huv i) (huv j) ⟨hx1, hx2⟩
    have hsubu : ({u, v i} : Set E3) ∩ {u, v j} ⊆ {u} := by
      rintro y ⟨hy1, hy2⟩
      rcases hy1 with hy1 | hy1
      · exact hy1
      · rcases hy2 with hy2 | hy2
        · exact hy2
        · exact absurd (hvinj ((mem_singleton_iff.mp hy1).symm.trans
            (mem_singleton_iff.mp hy2))) hne
    have h' := convexHull_mono hsubu h
    rw [convexHull_singleton] at h'
    exact hxu h'
  refine ⟨m, sK, eK, fun k => (convexHull_mono (Finset.coe_subset.mpr (hτKsub k))).trans
    (hτKb k), fun k => ?_, fun k => ?_, hsKinj, heKinj, fun k l => ?_, fun s hs hws => ?_,
    fun e he hwe => ?_⟩
  · intro z hz
    rw [hwu, Finset.coe_singleton, mem_singleton_iff] at hz
    rw [hz]
    exact subset_convexHull ℝ _ (hsKu k)
  · rw [hwu]
    exact Finset.singleton_subset_iff.mpr (hueK k)
  · rw [section34Incident_iff_mem_of_subset_segment (sK k).2.1 (huv l) (hcard2 (eK l))
      (heKseg l) (hsKu k)]
    simp only [sK, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact absurd h (hvu l)
      · exact Or.inr (eq_sub_iff_add_eq.mp (hvinj h))
      · exact Or.inl (hvinj h)
    · rintro (h | h)
      · rw [h]
        exact Or.inr (Or.inr rfl)
      · refine Or.inr (Or.inl ?_)
        rw [← h, add_sub_cancel_right]
  · have hus : u ∈ s.1 := by
      by_contra hus
      exact not_section34Incident_of_notMem_left s.2.1 huK (by rw [hwu]; simp) hus hws
    obtain ⟨k, hv1s, hvs⟩ := htricomp s.1 s.2.1 hs s.2.2 hus
    refine ⟨k, Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · exact Finset.insert_subset hus (Finset.insert_subset hv1s
        (Finset.singleton_subset_iff.mpr hvs))
    · rw [s.2.2]
      exact (htri3 k).ge
  · have hue : u ∈ e.1 := hwe (by rw [hwu]; exact Finset.mem_singleton_self u)
    obtain ⟨s₁, s₂, -, hs1b, -, hes1, -, -⟩ := hcut.exists_boundaryTriangle_pair e he
    obtain ⟨x, hx, y, hy, hxy, hexy⟩ :=
      exists_segment_of_incident_section34CompactEdgeIndex hsub s₁.2.1 e hes1
    have hxyK : ({x, y} : Finset E3) ∈ K.faces :=
      K.down_closed s₁.2.1 (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
        (Finset.insert_nonempty _ _)
    have hux : u ∈ segment ℝ x y := hexy (subset_convexHull ℝ _ hue)
    have hu' := mem_convexHull_inter_of_mem_segment huK hxyK hux
      (by rw [Finset.coe_singleton, convexHull_singleton]; exact mem_singleton u)
    have huxy : u = x ∨ u = y := by
      by_contra hne
      rw [not_or] at hne
      have hnot : u ∉ ({x, y} : Finset E3) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact hne
      rw [Finset.inter_singleton_of_notMem hnot, Finset.coe_empty, convexHull_empty] at hu'
      exact hu'
    have hus1 : u ∈ s₁.1 := by
      rcases huxy with h | h
      · rw [h]
        exact hx
      · rw [h]
        exact hy
    obtain ⟨z, hz, hzu, hez⟩ : ∃ z ∈ s₁.1, z ≠ u ∧
        convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ u z := by
      rcases huxy with h | h
      · rw [← h] at hexy hxy
        exact ⟨y, hy, hxy.symm, hexy⟩
      · rw [← h, segment_symm] at hexy
        rw [← h] at hxy
        exact ⟨x, hx, hxy, hexy⟩
    obtain ⟨k, hk⟩ := hvcomp z hzu s₁.1 s₁.2.1 hs1b hus1 hz
    refine ⟨k, heKu k e hue ?_⟩
    rw [← hk]
    exact hez

theorem Section34CompactCutFrame.exists_edgePair_of_mem_segment
    (hcut : Section34CompactCutFrame C K K' src srcBd) {a b : E3} (hab : a ≠ b)
    (habK : ({a, b} : Finset E3) ∈ K.faces) {w : Section34CompactVertexIndex K K'} {p : E3}
    (hwp : w.1 = {p}) (hp : p ∈ segment ℝ a b) (hpa : p ≠ a) (hpb : p ≠ b) :
    ∃ e₀ e₁ : Section34CompactEdgeIndex K K', e₀ ≠ e₁ ∧ w.1 ⊆ e₀.1 ∧ w.1 ⊆ e₁.1 ∧
      convexHull ℝ (e₀.1 : Set E3) ⊆ segment ℝ a b ∧
      convexHull ℝ (e₁.1 : Set E3) ⊆ segment ℝ a b ∧
      ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 →
        convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a b → e = e₀ ∨ e = e₁ := by
  have hpw : p ∈ w.1 := by
    rw [hwp]
    exact Finset.mem_singleton_self p
  have hcard2 : ∀ e : Section34CompactEdgeIndex K K', 1 < e.1.card := fun e => by
    rw [e.2.2.1]
    norm_num
  have hedge_eq : ∀ e e' : Section34CompactEdgeIndex K K', e.1 ⊆ e'.1 → e = e' := fun e e' h =>
    Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [e.2.2.1, e'.2.2.1]))
  obtain ⟨n, wv, ev, -, hw0, hwn, hwpt, hev, -, hsurj, hfar⟩ :=
    hcut.exists_vertexIndex_path hab habK
  obtain ⟨i, hi, hwi⟩ := hsurj w ⟨p, hp, hwp⟩
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [← hwi, hwp] at hw0
    exact hpa (Finset.singleton_injective hw0)
  have hin : i ≠ n := by
    intro h
    rw [h] at hwi
    rw [← hwi, hwp] at hwn
    exact hpb (Finset.singleton_injective hwn)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj2 : j + 2 ≤ n := by omega
  have hevseg : ∀ i < n, convexHull ℝ ((ev i).1 : Set E3) ⊆ segment ℝ a b := by
    intro i hi
    refine convexHull_min (fun z hz => ?_) (convex_segment a b)
    rw [Finset.mem_coe, hev i hi, Finset.mem_union] at hz
    rcases hz with hz | hz
    · obtain ⟨q, hq, hwq, -⟩ := hwpt i hi.le
      rw [hwq, Finset.mem_singleton] at hz
      rw [hz]
      exact hq
    · obtain ⟨q, hq, hwq, -⟩ := hwpt (i + 1) hi
      rw [hwq, Finset.mem_singleton] at hz
      rw [hz]
      exact hq
  have hwe0 : w.1 ⊆ (ev j).1 := by
    rw [hwi, hev j (by omega)]
    exact Finset.subset_union_right
  have hwe1 : w.1 ⊆ (ev (j + 1)).1 := by
    rw [hwi, hev (j + 1) (by omega)]
    exact Finset.subset_union_left
  have hne_e : ev j ≠ ev (j + 1) := by
    intro h
    have h1 : (wv j).1 ⊆ (ev (j + 1)).1 := by
      rw [← h, hev j (by omega)]
      exact Finset.subset_union_left
    have h2 : (wv (j + 2)).1 ⊆ (ev (j + 1)).1 := by
      rw [hev (j + 1) (by omega)]
      exact Finset.subset_union_right
    exact hfar j (by omega) (j + 2) hj2 (by omega) (ev (j + 1)) h1 h2
  refine ⟨ev j, ev (j + 1), hne_e, hwe0, hwe1, hevseg j (by omega), hevseg (j + 1) (by omega),
    fun e hwe hes => ?_⟩
  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (hcard2 e) p
  have hqK : ({q} : Finset E3) ∈ K'.faces :=
    K'.down_closed e.2.1 (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_nonempty q)
  obtain ⟨wq, hwq⟩ := exists_section34CompactVertexIndex_eq_singleton hqK
    (e.2.2.2 (subset_convexHull ℝ _ hq))
  obtain ⟨i', hi', rfl⟩ := hsurj wq ⟨q, hes (subset_convexHull ℝ _ hq), hwq⟩
  have hqe : (wv i').1 ⊆ e.1 := by
    rw [hwq]
    exact Finset.singleton_subset_iff.mpr hq
  have hpe' : (wv (j + 1)).1 ⊆ e.1 := by
    rw [← hwi]
    exact hwe
  have hi'ne : i' ≠ j + 1 := by
    intro h
    rw [h, ← hwi, hwp] at hwq
    exact hqp (Finset.singleton_injective hwq).symm
  have hcase : i' = j ∨ i' = j + 2 := by
    by_contra hne
    rw [not_or] at hne
    rcases Nat.lt_or_gt_of_ne hi'ne with h | h
    · exact hfar i' hi' (j + 1) (by omega) (by omega) e hqe hpe'
    · exact hfar (j + 1) (by omega) i' hi' (by omega) e hpe' hqe
  rcases hcase with h | h
  · refine Or.inl (hedge_eq (ev j) e ?_).symm
    rw [hev j (by omega)]
    rw [h] at hqe
    exact Finset.union_subset hqe hpe'
  · refine Or.inr (hedge_eq (ev (j + 1)) e ?_).symm
    rw [hev (j + 1) (by omega)]
    rw [h] at hqe
    exact Finset.union_subset hpe' hqe

theorem Section34CompactCutFrame.exists_outerEnum_of_edge
    (hcut : Section34CompactCutFrame C K K' src srcBd) {a b : E3} (hab : a ≠ b)
    (habK : ({a, b} : Finset E3) ∈ K.faces) (habb : segment ℝ a b ⊆ frontier K.space)
    {w : Section34CompactVertexIndex K K'} {p : E3} (hwp : w.1 = {p}) (hp : p ∈ segment ℝ a b)
    (hpa : p ≠ a) (hpb : p ≠ b) :
    ∃ (sK : Fin 2 → Section34CompactSimplexIndex K 3)
      (eK : Fin 2 → Section34CompactEdgeIndex K K'),
      (∀ k, convexHull ℝ ((sK k).1 : Set E3) ⊆ frontier K.space) ∧
      (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34CompactSimplexIndex K 3, convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34CompactEdgeIndex K K', convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space →
        w.1 ⊆ e.1 → ∃ k, e = eK k := by
  obtain ⟨-, -, -, -, hsub, -⟩ := id hcut
  have hpw : p ∈ w.1 := by
    rw [hwp]
    exact Finset.mem_singleton_self p
  have hbaK : ({b, a} : Finset E3) ∈ K.faces := by
    rw [Finset.pair_comm]
    exact habK
  obtain ⟨e₀, e₁, he01, hwe0, hwe1, he0s, he1s, heuniq⟩ :=
    hcut.exists_edgePair_of_mem_segment hab habK hwp hp hpa hpb
  obtain ⟨s₁, s₂, hs12, hs1b, hs2b, hes1, hes2, hsuniq⟩ :=
    hcut.exists_boundaryTriangle_pair e₀ (he0s.trans habb)
  have hab_s : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident w.1 s.1 →
      a ∈ s.1 ∧ b ∈ s.1 := fun s hws => by
    refine ⟨?_, ?_⟩
    · by_contra has
      exact not_section34Incident_of_notMem_right s.2.1 hbaK hpw
        (by rw [segment_symm]; exact hp) hpb has hws
    · by_contra hbs
      exact not_section34Incident_of_notMem_right s.2.1 habK hpw hp hpa hbs hws
  have hws_of : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident e₀.1 s.1 →
      Section34Incident w.1 s.1 := fun s h z hz => h (hwe0 hz)
  have hinc_all : ∀ s : Section34CompactSimplexIndex K 3, Section34Incident w.1 s.1 →
      ∀ e : Section34CompactEdgeIndex K K', convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a b →
        Section34Incident e.1 s.1 := fun s hws e hes =>
    section34Incident_of_subset_segment hes (hab_s s hws).1 (hab_s s hws).2
  refine ⟨![s₁, s₂], ![e₀, e₁], fun k => ?_, fun k => ?_, fun k => ?_, fun i j hij => ?_,
    fun i j hij => ?_, fun k l => ?_, fun s hs hws => ?_, fun e he hwe => ?_⟩
  · fin_cases k
    · exact hs1b
    · exact hs2b
  · fin_cases k
    · exact hws_of s₁ hes1
    · exact hws_of s₂ hes2
  · fin_cases k
    · exact hwe0
    · exact hwe1
  · fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij hs12
      | exact absurd hij hs12.symm
  · fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij he01
      | exact absurd hij he01.symm
  · fin_cases k <;> fin_cases l
    · exact iff_of_true hes1 (by decide)
    · exact iff_of_true (hinc_all s₁ (hws_of s₁ hes1) e₁ he1s) (by decide)
    · exact iff_of_true hes2 (by decide)
    · exact iff_of_true (hinc_all s₂ (hws_of s₂ hes2) e₁ he1s) (by decide)
  · rcases hsuniq s hs (hinc_all s hws e₀ he0s) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · obtain ⟨s', s'', -, -, -, hes', -, -⟩ := hcut.exists_boundaryTriangle_pair e he
    obtain ⟨x, hx, y, hy, -, hexy⟩ :=
      exists_segment_of_incident_section34CompactEdgeIndex hsub s'.2.1 e hes'
    have hxyK : ({x, y} : Finset E3) ∈ K.faces :=
      K.down_closed s'.2.1 (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
        (Finset.insert_nonempty _ _)
    have hpe : p ∈ e.1 := hwe hpw
    have hpxy : p ∈ segment ℝ x y := hexy (subset_convexHull ℝ _ hpe)
    have hpc := segment_inter_segment_subset_of_mem_faces hxyK habK ⟨hpxy, hp⟩
    have hax := eq_or_eq_of_mem_convexHull_inter_pair hpc hpb
    rw [Set.pair_comm a b] at hpc
    have hbx := eq_or_eq_of_mem_convexHull_inter_pair hpc hpa
    have hseg : segment ℝ x y = segment ℝ a b := by
      rcases hax with h1 | h1 <;> rcases hbx with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, segment_symm]
      · exact absurd (h1.trans h2.symm) hab
    have hes : convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a b := by
      rw [← hseg]
      exact hexy
    rcases heuniq e hwe hes with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

theorem Section34CompactCutFrame.exists_outerEnum
    (hcut : Section34CompactCutFrame C K K' src srcBd) {w : Section34CompactVertexIndex K K'}
    (hw : (w.1 : Set E3) ⊆ frontier K.space) :
    ∃ (m : ℕ) (sK : Fin (m + 2) → Section34CompactSimplexIndex K 3)
      (eK : Fin (m + 2) → Section34CompactEdgeIndex K K'),
      (∀ k, convexHull ℝ ((sK k).1 : Set E3) ⊆ frontier K.space) ∧
      (∀ k, Section34Incident w.1 (sK k).1) ∧
      (∀ k, w.1 ⊆ (eK k).1) ∧ Function.Injective sK ∧ Function.Injective eK ∧
      (∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k) ∧
      (∀ s : Section34CompactSimplexIndex K 3, convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space →
        Section34Incident w.1 s.1 → ∃ k, s = sK k) ∧
      ∀ e : Section34CompactEdgeIndex K K', convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space →
        w.1 ⊆ e.1 → ∃ k, e = eK k := by
  obtain ⟨-, hK, -, hman, -⟩ := id hcut
  obtain ⟨p, hwp⟩ := Finset.card_eq_one.mp w.2.2.1
  have hpw : p ∈ (w.1 : Set E3) := by
    rw [hwp]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
  have hpb : p ∈ frontier K.space := hw hpw
  let _ : Finite K.faces := hK.to_subtype
  have hpK : p ∈ K.space := (isPolyhedron_space K).isClosed.frontier_subset hpb
  obtain ⟨σ, hσ, hpσ⟩ := exists_face_mem_openSimplex K hpK
  obtain ⟨σ', ⟨hσ', hσ'card⟩, hpσ'⟩ := mem_iUnion₂.mp (w.2.2.2 (subset_convexHull ℝ _ hpw))
  have hle := Finset.card_le_card (face_subset_of_mem_openSimplex_of_mem_convexHull K hσ hσ'
    hpσ hpσ')
  have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ)
  have hpconv := openSimplex_subset_convexHull σ hpσ
  by_cases h1 : σ.card = 1
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hpconv
    rw [hpconv] at hwp hpb
    obtain ⟨m, sK, eK, h⟩ := hcut.exists_outerEnum_of_vertex hwp hσ hpb
    exact ⟨m, sK, eK, h⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by omega : σ.card = 2)
    have hpab : p ∈ segment ℝ a b := by
      rw [← convexHull_pair, ← Finset.coe_pair]
      exact hpconv
    have hvert : ∀ x : E3, ({x} : Finset E3) ∈ K.faces → p = x → False := fun x hx hpx => by
      have hs := face_subset_of_mem_openSimplex_of_mem_convexHull K hσ hx hpσ
        (by rw [Finset.coe_singleton, convexHull_singleton, hpx]; exact mem_singleton x)
      have := Finset.card_le_card hs
      rw [Finset.card_singleton, Finset.card_pair hab] at this
      omega
    have ha : ({a} : Finset E3) ∈ K.faces :=
      K.down_closed hσ (by simp) (Finset.singleton_nonempty a)
    have hb : ({b} : Finset E3) ∈ K.faces :=
      K.down_closed hσ (by simp) (Finset.singleton_nonempty b)
    have hsegσ : segment ℝ a b = convexHull ℝ (({a, b} : Finset E3) : Set E3) := by
      rw [Finset.coe_pair, convexHull_pair]
    have habb : segment ℝ a b ⊆ frontier K.space := by
      let _ : DecidableEq E3 := Classical.decEq E3
      have hfr : frontier K.space = (boundaryComplex 3 K).space :=
        frontier_space_eq_boundaryComplex_space (n := 2) hman
      have hσL := mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K) hσ
        hpσ (by rw [← hfr]; exact hpb)
      rw [hsegσ, hfr]
      exact (boundaryComplex 3 K).convexHull_subset_space hσL
    obtain ⟨sK, eK, h⟩ := hcut.exists_outerEnum_of_edge hab hσ habb hwp hpab (hvert a ha)
      (hvert b hb)
    exact ⟨0, sK, eK, h⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterEnumeration.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualOuterDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}
  {fblBd tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set E3}
  {tgtA tgtABd : Section34CompactArcIndex K K' → Set E3}
  {tgtP : Section34CompactMarkIndex K K' → Set E3}

theorem Section34CompactFaceDiskFamily.exists_faceArc_runs_of_edges
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {w : Section34CompactVertexIndex K K'} {m : ℕ}
    {sK : Fin (m + 2) → Section34CompactSimplexIndex K 3}
    {eK : Fin (m + 2) → Section34CompactEdgeIndex K K'}
    (hwsK : ∀ k, Section34Incident w.1 (sK k).1)
    (hweK : ∀ k, w.1 ⊆ (eK k).1) (heinj : Function.Injective eK)
    (hinc : ∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k)
    (hedge : ∀ (k : Fin (m + 2)) (e : Section34CompactEdgeIndex K K'), w.1 ⊆ e.1 →
      Section34Incident e.1 (sK k).1 → ∃ l, e = eK l) (k : Fin (m + 2)) :
    ∃ ρ : ℝ → E3, IsPLHomeomorphOn ρ (Icc 0 1) (tgtA ⟨(sK k, w), hwsK k⟩) ∧
      tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ (eK k) = {ρ 1} ∧
      ∀ l, l + 1 = k → tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ (eK l) = {ρ 0} := by
  obtain ⟨-, -, -, -, -, hA6, -, -, -, -, -, hA12⟩ := id hdisk
  have hEsub : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 →
      section34CompactSplitDiskImage src f₁ e ⊆ section34CompactVertexBallImage src f₁ w :=
    fun e he => (hcut.splitDiskImage_subset_frontier hf₁ he).trans
      (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed.frontier_subset
  have hrV : tgtA ⟨(sK k, w), hwsK k⟩ =
      tgtD (sK k) ∩ section34CompactVertexBallImage src f₁ w :=
    (hdisk.faceDisk_inter_vertexBallImage_eq ⟨(sK k, w), hwsK k⟩).symm
  obtain ⟨p, hp, -⟩ := hdisk.exists_faceDisk_inter_splitDiskImage_eq_singleton hcut hf₁ (sK k)
    (eK k) ((hinc k k).mpr (Or.inl rfl))
  obtain ⟨q, hq, -⟩ := hdisk.exists_faceDisk_inter_splitDiskImage_eq_singleton hcut hf₁ (sK k)
    (eK (k - 1)) ((hinc k (k - 1)).mpr (Or.inr (sub_add_cancel k 1)))
  have hpred : ∀ l, l + 1 = k → l = k - 1 := fun l hl => by rw [← hl, add_sub_cancel_right]
  have hpD : p ∈ tgtD (sK k) := (hp.symm.subset (mem_singleton p)).1
  have hpE : p ∈ section34CompactSplitDiskImage src f₁ (eK k) :=
    (hp.symm.subset (mem_singleton p)).2
  have hqD : q ∈ tgtD (sK k) := (hq.symm.subset (mem_singleton q)).1
  have hqE : q ∈ section34CompactSplitDiskImage src f₁ (eK (k - 1)) :=
    (hq.symm.subset (mem_singleton q)).2
  have hne : k - 1 ≠ k := fun h => one_ne_zero (sub_eq_self.mp h)
  have hqp : q ≠ p := fun h => Set.disjoint_left.mp
    (hcut.disjoint_splitDiskImage hf₁ (heinj.ne hne)) hqE (by rw [h]; exact hpE)
  have hbd : tgtABd ⟨(sK k, w), hwsK k⟩ = {q, p} := by
    rw [hA12, hrV]
    apply Subset.antisymm
    · rintro z ⟨⟨hzD, hzV⟩, hzE⟩
      obtain ⟨e, hze⟩ := mem_iUnion.mp hzE
      have hwe := hcut.subset_of_mem_splitDiskImage hf₁ hze hzV
      have hse : Section34Incident e.1 (sK k).1 := by
        by_contra hse
        have h0 : z ∈ tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ e := ⟨hzD, hze⟩
        rw [hdisk.faceDisk_inter_splitDiskImage_eq_empty hcut hf₁ hse] at h0
        exact h0
      obtain ⟨l, rfl⟩ := hedge k e hwe hse
      rcases (hinc k l).mp hse with hl | hl
      · rw [hl] at hze
        exact Or.inr (hp.subset ⟨hzD, hze⟩)
      · rw [hpred l hl] at hze
        exact Or.inl (hq.subset ⟨hzD, hze⟩)
    · rintro z (hz | hz)
      · rw [hz]
        exact ⟨⟨hqD, hEsub (eK (k - 1)) (hweK (k - 1)) hqE⟩, mem_iUnion.mpr ⟨_, hqE⟩⟩
      · rw [mem_singleton_iff.mp hz]
        exact ⟨⟨hpD, hEsub (eK k) (hweK k) hpE⟩, mem_iUnion.mpr ⟨_, hpE⟩⟩
  obtain ⟨γ, hγ, hγb⟩ := (hA6 ⟨(sK k, w), hwsK k⟩).exists_isPLHomeomorphOn_Icc
  rw [hbd] at hγb
  rcases Set.pair_eq_pair_iff.mp hγb with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨γ, hγ, by rw [hp, h1], fun l hl => by rw [hpred l hl, hq, h0]⟩
  · obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ → E3, ρ = fun x => γ (1 - x) := ⟨_, rfl⟩
    have hρ : IsPLHomeomorphOn ρ (Icc 0 1) (tgtA ⟨(sK k, w), hwsK k⟩) := by
      rw [hρdef]
      exact isPLHomeomorphOn_comp_one_sub hγ
    have hρ0 : ρ 0 = γ 1 := by
      rw [hρdef]
      norm_num
    have hρ1 : ρ 1 = γ 0 := by
      rw [hρdef]
      norm_num
    exact ⟨ρ, hρ, by rw [hρ1, hp, h1], fun l hl => by rw [hρ0, hpred l hl, hq, h0]⟩

theorem Section34CompactCutFrame.isPLSphere_outerCircle
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34CompactSimplexIndex K 4 → Set E3} (hR : ∀ t, IsPLBall 3 (Rf t))
    (hDR : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34CompactSimplexIndex K 4, frontier (Rf t) ⊆
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34CompactSimplexIndex K 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w))
    (hio : ∀ (t : Section34CompactSimplexIndex K 4) (a : Section34CompactArcIndex K K'),
      Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ Rf t ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ Rf t)
    (h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    {w : Section34CompactVertexIndex K K'} {m : ℕ}
    {sK : Fin (m + 2) → Section34CompactSimplexIndex K 3}
    {eK : Fin (m + 2) → Section34CompactEdgeIndex K K'}
    (hsb : ∀ k, convexHull ℝ ((sK k).1 : Set E3) ⊆ frontier K.space)
    (hwsK : ∀ k, Section34Incident w.1 (sK k).1) (hweK : ∀ k, w.1 ⊆ (eK k).1)
    (hsinj : Function.Injective sK) (heinj : Function.Injective eK)
    (hinc : ∀ k l, Section34Incident (eK l).1 (sK k).1 ↔ l = k ∨ l + 1 = k)
    (hscomp : ∀ s : Section34CompactSimplexIndex K 3,
      convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space → Section34Incident w.1 s.1 →
        ∃ k, s = sK k)
    (hecomp : ∀ e : Section34CompactEdgeIndex K K',
      convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space → w.1 ⊆ e.1 → ∃ k, e = eK k) :
    IsPLSphere 1 ((⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, closure (section34CompactSplitDiskImage srcBd f₁ (eK k) \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident (eK k).1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ (eK k))) := by
  obtain ⟨-, -, -, -, hD5, -⟩ := id hdisk
  have hmark := hdisk.faceDisk_inter_splitDiskImage_eq hcut hf₁
  have hrD : ∀ k, tgtA ⟨(sK k, w), hwsK k⟩ ⊆ tgtD (sK k) := fun k z hz =>
    ((hdisk.faceDisk_inter_vertexBallImage_eq ⟨(sK k, w), hwsK k⟩).symm.subset hz).1
  have hQE : ∀ e : Section34CompactEdgeIndex K K',
      closure (section34CompactSplitDiskImage srcBd f₁ e \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ e) ⊆
        section34CompactSplitDiskImage src f₁ e := fun e =>
    (closure_minimal sdiff_subset
      (hcut.isPLCellOn_splitDiskImage hf₁ e).isPLSphere_one_of_two.isPolyhedron.isClosed).trans
      (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset
  have hedge : ∀ (k : Fin (m + 2)) (e : Section34CompactEdgeIndex K K'), w.1 ⊆ e.1 →
      Section34Incident e.1 (sK k).1 → ∃ l, e = eK l := fun k e hwe hes =>
    hecomp e ((convexHull_min hes (convex_convexHull ℝ _)).trans (hsb k)) hwe
  choose ρ hρ hρ1 hρ0 using hdisk.exists_faceArc_runs_of_edges hcut hf₁ hwsK hweK heinj hinc hedge
  have hQ : ∀ k : Fin (m + 2), ∃ σ : ℝ → E3, IsPLHomeomorphOn σ (Icc 0 1)
      (closure (section34CompactSplitDiskImage srcBd f₁ (eK k) \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident (eK k).1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ (eK k))) ∧
      σ 0 = ρ k 1 ∧ σ 1 = ρ (k + 1) 0 := by
    intro k
    have heb : convexHull ℝ ((eK k).1 : Set E3) ⊆ frontier K.space :=
      (convexHull_min ((hinc k k).mpr (Or.inl rfl)) (convex_convexHull ℝ _)).trans (hsb k)
    obtain ⟨δ, hδ, hδb⟩ := hcut.exists_residual_outerArc hf₁ hdisk hR hDR hfr hint hio h7 h9
      (eK k) heb
    have hmarks : ({δ 0, δ 1} : Set E3) = {ρ k 1, ρ (k + 1) 0} := by
      rw [hδb]
      apply Subset.antisymm
      · intro y hy
        obtain ⟨p, ⟨hpe, hpb⟩, hyp⟩ := mem_iUnion₂.mp hy
        rw [← hmark] at hyp
        have hes : Section34Incident (eK k).1 p.1.1.1 := by
          rw [← hpe]
          exact p.2
        have hws : Section34Incident w.1 p.1.1.1 := fun z hz => hes (hweK k hz)
        obtain ⟨j, hj⟩ := hscomp p.1.1 hpb hws
        rw [hj, hpe] at hyp
        rw [hj] at hes
        rcases (hinc j k).mp hes with h | h
        · rw [← h, hρ1 k] at hyp
          exact Or.inl hyp
        · rw [← h, hρ0 (k + 1) k rfl] at hyp
          exact Or.inr hyp
      · rintro y (hy | hy)
        · refine mem_iUnion₂.mpr ⟨⟨(sK k, eK k), (hinc k k).mpr (Or.inl rfl)⟩,
            ⟨rfl, hsb k⟩, (hmark _).subset ?_⟩
          change y ∈ tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ (eK k)
          rw [hρ1 k, hy]
          exact mem_singleton _
        · refine mem_iUnion₂.mpr ⟨⟨(sK (k + 1), eK k), (hinc (k + 1) k).mpr (Or.inr rfl)⟩,
            ⟨rfl, hsb (k + 1)⟩, (hmark _).subset ?_⟩
          change y ∈ tgtD (sK (k + 1)) ∩ section34CompactSplitDiskImage src f₁ (eK k)
          rw [hρ0 (k + 1) k rfl, mem_singleton_iff.mp hy]
          exact mem_singleton _
    rcases Set.pair_eq_pair_iff.mp hmarks with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨δ, hδ, h0, h1⟩
    · obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ → E3, σ = fun x => δ (1 - x) := ⟨_, rfl⟩
      have hσ : IsPLHomeomorphOn σ (Icc 0 1)
          (closure (section34CompactSplitDiskImage srcBd f₁ (eK k) \
            ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident (eK k).1 t.1),
              Rf t ∩ section34CompactSplitDiskImage src f₁ (eK k))) := by
        rw [hσdef]
        exact isPLHomeomorphOn_comp_one_sub hδ
      have hσ0 : σ 0 = δ 1 := by
        rw [hσdef]
        norm_num
      have hσ1 : σ 1 = δ 0 := by
        rw [hσdef]
        norm_num
      exact ⟨σ, hσ, by rw [hσ0, h1], by rw [hσ1, h0]⟩
  choose σ hσ hσ0 hσ1 using hQ
  have hρm : ∀ k (x : ℝ), x ∈ Icc (0 : ℝ) 1 → ρ k x ∈ tgtA ⟨(sK k, w), hwsK k⟩ := fun k x hx =>
    (hρ k).bijOn.mapsTo hx
  have hσm : ∀ k (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
      σ k x ∈ closure (section34CompactSplitDiskImage srcBd f₁ (eK k) \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident (eK k).1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ (eK k)) := fun k x hx =>
    (hσ k).bijOn.mapsTo hx
  refine isPLSphere_one_iUnion_union_iUnion_of_cycle hρ hσ hσ0 hσ1 (fun k => ?_) (fun k => ?_)
    (fun k l hkl => (hD5 _ _ (hsinj.ne hkl)).mono (hrD k) (hrD l))
    (fun k l hkl => (hcut.disjoint_splitDiskImage hf₁ (heinj.ne hkl)).mono (hQE _) (hQE _))
    (fun k l h1 h2 => ?_)
  · apply Subset.antisymm
    · rintro z ⟨hzA, hzQ⟩
      rw [← hρ1 k]
      exact ⟨hrD k hzA, hQE _ hzQ⟩
    · rintro z hz
      rw [mem_singleton_iff.mp hz]
      exact ⟨hρm k 1 ⟨zero_le_one, le_rfl⟩, by rw [← hσ0 k]; exact hσm k 0 ⟨le_rfl, zero_le_one⟩⟩
  · apply Subset.antisymm
    · rintro z ⟨hzQ, hzA⟩
      rw [hσ1 k, ← hρ0 (k + 1) k rfl]
      exact ⟨hrD (k + 1) hzA, hQE _ hzQ⟩
    · rintro z hz
      rw [mem_singleton_iff.mp hz]
      refine ⟨hσm k 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hσ1 k]
      exact hρm (k + 1) 0 ⟨le_rfl, zero_le_one⟩
  · refine Set.disjoint_left.mpr fun z hzA hzQ => ?_
    have h0 : z ∈ tgtD (sK k) ∩ section34CompactSplitDiskImage src f₁ (eK l) :=
      ⟨hrD k hzA, hQE _ hzQ⟩
    rw [hdisk.faceDisk_inter_splitDiskImage_eq_empty hcut hf₁
      (fun h => ((hinc k l).mp h).elim h1 h2)] at h0
    exact h0

theorem closure_sdiff_eq_of_disk_pair {S D₀ D₁ J P : Set E3} {q₁ : (Fin 3 → ℝ) → E3}
    (hq₁ : IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hq₁J : q₁ '' stdSimplexBoundary 2 = J) (hD : D₀ ∪ D₁ = S) (hDi : D₀ ∩ D₁ = J)
    (hD₀P : D₀ ⊆ P) (hD₁P : Disjoint (D₁ \ J) P) : closure (S \ P) = D₁ := by
  have heq : S \ P = D₁ \ J := by
    apply Subset.antisymm
    · rintro z ⟨hzS, hzP⟩
      rw [← hD] at hzS
      rcases hzS with hz | hz
      · exact absurd (hD₀P hz) hzP
      · refine ⟨hz, fun hzJ => hzP (hD₀P ?_)⟩
        rw [← hDi] at hzJ
        exact hzJ.1
    · intro z hz
      refine ⟨?_, Set.disjoint_left.mp hD₁P hz⟩
      rw [← hD]
      exact Or.inr hz.1
  rw [heq, ← hq₁J]
  exact hq₁.closure_sdiff_image_stdSimplexBoundary (n := 1)

theorem Section34CompactCutFrame.exists_residual_outerDisk
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {Rf : Section34CompactSimplexIndex K 4 → Set E3} (hR : ∀ t, IsPLBall 3 (Rf t))
    (hDR : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      Section34Incident s.1 t.1 → tgtD s ⊆ frontier (Rf t))
    (hfr : ∀ t : Section34CompactSimplexIndex K 4, frontier (Rf t) ⊆
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w) ∪
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : ∀ t : Section34CompactSimplexIndex K 4, Disjoint (interior (Rf t))
      (⋃ (w : Section34CompactVertexIndex K K') (_ : Section34Incident w.1 t.1),
        section34CompactVertexBallImage src f₁ w))
    (hio : ∀ (t : Section34CompactSimplexIndex K 4) (a : Section34CompactArcIndex K K'),
      Section34Incident a.1.1.1 t.1 → ∀ y ∈ tgtA a,
      (∀ e : Section34CompactEdgeIndex K K', y ∉ section34CompactSplitDiskImage src f₁ e) →
      ∀ U ∈ 𝓝 y,
        (∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∈ Rf t ∧
          z ∉ tgtD a.1.1) ∧
        ∃ z ∈ U, z ∈ frontier (section34CompactVertexBallImage src f₁ a.1.2) ∧ z ∉ Rf t)
    (h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅)
    (h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅)
    (w : Section34CompactVertexIndex K K') (hw : (w.1 : Set E3) ⊆ frontier K.space) :
    ∃ q : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
        (closure (frontier (section34CompactVertexBallImage src f₁ w) \
          ((⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
            section34CompactSplitDiskImage src f₁ e) ∪
          ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
            Rf t ∩ section34CompactVertexBallImage src f₁ w))) ∧
      q '' stdSimplexBoundary 2 =
        (⋃ (a : Section34CompactArcIndex K K')
          (_ : a.1.2 = w ∧ convexHull ℝ (a.1.1.1 : Set E3) ⊆ frontier K.space), tgtA a) ∪
        ⋃ (e : Section34CompactEdgeIndex K K')
          (_ : convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space ∧ w.1 ⊆ e.1),
          closure (section34CompactSplitDiskImage srcBd f₁ e \
            ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
              Rf t ∩ section34CompactSplitDiskImage src f₁ e) := by
  obtain ⟨-, hKfin, hK'fin, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hex⟩ := id hcut
  have _ := finite_section34CompactSimplexIndex hKfin 4
  have _ := finite_section34CompactGraphIndex hK'fin (section34CompactGraphSkeleton K) 1
  have _ := finite_section34CompactGraphIndex hK'fin (section34CompactGraphSkeleton K) 2
  obtain ⟨hD1, -, -, -, -, -, hA7, hD8, -⟩ := id hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hVball : ∀ u, IsPLBall 3 (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isPLBall_three
  have hVc : ∀ u, IsClosed (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hVball u).isPolyhedron.isClosed
  have hEc : ∀ e, IsClosed (section34CompactSplitDiskImage src f₁ e) := fun e =>
    (hcut.isPLCellOn_splitDiskImage hf₁ e).isCompact.isClosed
  have hmark := hdisk.faceDisk_inter_splitDiskImage_eq hcut hf₁
  have hQEb : ∀ e : Section34CompactEdgeIndex K K',
      closure (section34CompactSplitDiskImage srcBd f₁ e \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ e) ⊆
        section34CompactSplitDiskImage srcBd f₁ e := fun e =>
    closure_minimal sdiff_subset
      (hcut.isPLCellOn_splitDiskImage hf₁ e).isPLSphere_one_of_two.isPolyhedron.isClosed
  have hQE : ∀ e : Section34CompactEdgeIndex K K',
      closure (section34CompactSplitDiskImage srcBd f₁ e \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ e) ⊆
        section34CompactSplitDiskImage src f₁ e := fun e =>
    (hQEb e).trans (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset
  obtain ⟨Cov, hCov⟩ : ∃ Cov : Set E3, Cov =
      (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
        section34CompactSplitDiskImage src f₁ e) ∪
      ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
        Rf t ∩ section34CompactVertexBallImage src f₁ w := ⟨_, rfl⟩
  obtain ⟨Jset, hJset⟩ : ∃ Jset : Set E3, Jset =
      (⋃ (a : Section34CompactArcIndex K K')
        (_ : a.1.2 = w ∧ convexHull ℝ (a.1.1.1 : Set E3) ⊆ frontier K.space), tgtA a) ∪
      ⋃ (e : Section34CompactEdgeIndex K K')
        (_ : convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space ∧ w.1 ⊆ e.1),
        closure (section34CompactSplitDiskImage srcBd f₁ e \
          ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
            Rf t ∩ section34CompactSplitDiskImage src f₁ e) := ⟨_, rfl⟩
  rw [← hCov, ← hJset]
  have hCovc : IsClosed Cov := by
    rw [hCov]
    exact (isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun _ => hEc e).union
      (isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
        (hR t).isPolyhedron.isClosed.inter (hVc w))
  have hcapCov : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 →
      ∀ q ∈ section34CompactSplitDiskImage src f₁ e, q ∈ Cov := fun e he q hq => by
    rw [hCov]
    exact Or.inl (mem_iUnion₂.mpr ⟨e, he, hq⟩)
  have hpatchCov : ∀ t : Section34CompactSimplexIndex K 4, Section34Incident w.1 t.1 →
      ∀ q ∈ Rf t, q ∈ section34CompactVertexBallImage src f₁ w → q ∈ Cov := fun t ht q hq hqV => by
    rw [hCov]
    exact Or.inr (mem_iUnion₂.mpr ⟨t, ht, hq, hqV⟩)
  have hAJ : ∀ a : Section34CompactArcIndex K K', a.1.2 = w →
      convexHull ℝ (a.1.1.1 : Set E3) ⊆ frontier K.space → tgtA a ⊆ Jset := fun a haw hab z hz => by
    rw [hJset]
    exact Or.inl (mem_iUnion₂.mpr ⟨a, ⟨haw, hab⟩, hz⟩)
  have hQJ : ∀ e : Section34CompactEdgeIndex K K',
      convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space → w.1 ⊆ e.1 →
      closure (section34CompactSplitDiskImage srcBd f₁ e \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ e) ⊆ Jset := fun e heb hwe z hz => by
    rw [hJset]
    exact Or.inr (mem_iUnion₂.mpr ⟨e, ⟨heb, hwe⟩, hz⟩)
  have hmarkQ : ∀ (e : Section34CompactEdgeIndex K K') (s : Section34CompactSimplexIndex K 3),
      convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space → Section34Incident e.1 s.1 →
      convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space → ∀ z ∈ tgtD s,
      z ∈ section34CompactSplitDiskImage src f₁ e →
      z ∈ closure (section34CompactSplitDiskImage srcBd f₁ e \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ e) := by
    intro e s heb hes hsb z hzD hzE
    obtain ⟨δ, hδ, hδb⟩ := hcut.exists_residual_outerArc hf₁ hdisk hR hDR hfr hint hio h7 h9 e heb
    have hz : z ∈ ({δ 0, δ 1} : Set E3) := by
      rw [hδb]
      exact mem_iUnion₂.mpr ⟨⟨(s, e), hes⟩, ⟨rfl, hsb⟩, (hmark _).subset ⟨hzD, hzE⟩⟩
    rcases hz with hz | hz
    · rw [hz]
      exact hδ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    · rw [mem_singleton_iff.mp hz]
      exact hδ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hArc : ∀ a : Section34CompactArcIndex K K', a.1.2 = w →
      tgtA a ⊆ tgtD a.1.1 ∩ frontier (section34CompactVertexBallImage src f₁ w) := by
    intro a haw z hz
    have hz' : z ∈ tgtDBd a.1.1 ∩ section34CompactVertexBallImage src f₁ a.1.2 :=
      (hA7 a).symm.subset hz
    rw [haw] at hz'
    exact ⟨(hD1 a.1.1).boundary_subset hz'.1, subset_closure hz'.2, fun hzi =>
      (hdisk.2.2.2.1 a.1.1 hz'.1).2 (interior_mono (subset_iUnion _ w) hzi)⟩
  have hJS : Jset ⊆ frontier (section34CompactVertexBallImage src f₁ w) := by
    rw [hJset]
    refine union_subset (iUnion₂_subset fun a ha => (hArc a ha.1).trans inter_subset_right)
      (iUnion₂_subset fun e he => (hQE e).trans (hcut.splitDiskImage_subset_frontier hf₁ he.2))
  obtain ⟨m, sK, eK, hsb, hwsK, hweK, hsinj, heinj, hinc, hscomp, hecomp⟩ :=
    hcut.exists_outerEnum hw
  have hJ := hcut.isPLSphere_outerCircle hf₁ hdisk hR hDR hfr hint hio h7 h9 hsb hwsK hweK
    hsinj heinj hinc hscomp hecomp
  have heKb : ∀ k, convexHull ℝ ((eK k).1 : Set E3) ⊆ frontier K.space := fun k =>
    (convexHull_min ((hinc k k).mpr (Or.inl rfl)) (convex_convexHull ℝ _)).trans (hsb k)
  have hJeq : (⋃ k, tgtA ⟨(sK k, w), hwsK k⟩) ∪
      ⋃ k, closure (section34CompactSplitDiskImage srcBd f₁ (eK k) \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident (eK k).1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ (eK k)) = Jset := by
    rw [hJset]
    congr 1
    · ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨k, hy⟩
        exact ⟨⟨(sK k, w), hwsK k⟩, ⟨rfl, hsb k⟩, hy⟩
      · rintro ⟨a, ⟨haw, hab⟩, hy⟩
        have hwa : Section34Incident w.1 a.1.1.1 := by
          rw [← haw]
          exact a.2
        obtain ⟨k, hk⟩ := hscomp a.1.1 hab hwa
        have ha : a = ⟨(sK k, w), hwsK k⟩ := Subtype.ext (Prod.ext hk haw)
        rw [ha] at hy
        exact ⟨k, hy⟩
    · ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨k, hy⟩
        exact ⟨eK k, ⟨heKb k, hweK k⟩, hy⟩
      · rintro ⟨e, ⟨heb, hwe⟩, hy⟩
        obtain ⟨k, rfl⟩ := hecomp e heb hwe
        exact ⟨k, hy⟩
  rw [hJeq] at hJ
  obtain ⟨D₀, D₁, q₀, q₁, hq₀, hq₁, hq₀J, hq₁J, hDU, hDI⟩ :=
    exists_isPLBall_pair_of_isPLSphere_two (hVball w).isPLSphere_frontier hJ hJS
  have hloc : ∀ z ∈ frontier (section34CompactVertexBallImage src f₁ w), z ∈ Cov → z ∉ Jset →
      ∃ U ∈ 𝓝 z, U ∩ frontier (section34CompactVertexBallImage src f₁ w) ⊆ Cov := by
    intro z hzS hz hzJ
    by_cases hzcap : ∃ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 ∧
        z ∈ section34CompactSplitDiskImage src f₁ e
    · obtain ⟨e, hwe, hzE⟩ := hzcap
      obtain ⟨w', hww', hw'e⟩ : ∃ w' : Section34CompactVertexIndex K K', w ≠ w' ∧
          w'.1 ⊆ e.1 := by
        obtain ⟨a, b, hab, habe, -⟩ := hcut.splitDiskImage_eq_inter hf₁ e
        have hae : a.1 ⊆ e.1 := by
          have h : (a.1 : Set E3) ⊆ e.1 := by
            rw [habe]
            exact subset_union_left
          exact Finset.coe_subset.mp h
        have hbe : b.1 ⊆ e.1 := by
          have h : (b.1 : Set E3) ⊆ e.1 := by
            rw [habe]
            exact subset_union_right
          exact Finset.coe_subset.mp h
        rcases eq_or_eq_of_section34CompactVertexIndex_subset e habe hwe with h | h
        · exact ⟨b, by rw [h]; exact hab, hbe⟩
        · exact ⟨a, by rw [h]; exact hab.symm, hae⟩
      have hinter := hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww' hwe hw'e
      have hEcap : ∀ q ∈ frontier (section34CompactVertexBallImage src f₁ w),
          q ∈ section34CompactVertexBallImage src f₁ w' → q ∈ Cov := fun q hq hqw' =>
        hcapCov e hwe q (by rw [← hinter]; exact ⟨(hVc w).frontier_subset hq, hqw'⟩)
      by_cases hzb : z ∈ section34CompactSplitDiskImage srcBd f₁ e
      · obtain ⟨t, het, hzR, hzs⟩ : ∃ t : Section34CompactSimplexIndex K 4,
            Section34Incident e.1 t.1 ∧ z ∈ Rf t ∧ ∀ s : Section34CompactSimplexIndex K 3,
              Section34Incident e.1 s.1 → z ∈ tgtD s →
                ¬ convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space := by
          by_cases hei : convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space
          · have hzU : z ∈ ⋃ (t : Section34CompactSimplexIndex K 4)
                (_ : Section34Incident e.1 t.1),
                  Rf t ∩ section34CompactSplitDiskImage src f₁ e := by
              by_contra hzU
              exact hzJ (hQJ e hei hwe (subset_closure ⟨hzb, hzU⟩))
            obtain ⟨t, het, hzR, -⟩ := mem_iUnion₂.mp hzU
            exact ⟨t, het, hzR, fun s hes hzs hsb =>
              hzJ (hQJ e hei hwe (hmarkQ e s hei hes hsb z hzs hzE))⟩
          · obtain ⟨t, het, hzR, -⟩ := mem_iUnion₂.mp
              (hcut.splitDiskImage_boundary_subset_iUnion_residual hf₁ hdisk hR hDR hfr hint hio
                h7 h9 e hei hzb)
            exact ⟨t, het, hzR, fun s hes _ h =>
              hei ((convexHull_min hes (convex_convexHull ℝ _)).trans h)⟩
        obtain ⟨U, hU, hUR⟩ := hcut.exists_mem_nhds_frontier_pair_subset_iUnion_residual hf₁
          hdisk hR hDR hfr hint hio h7 h9 hww' hwe hw'e hzb hzs het hzR
        refine ⟨U, hU, fun q hq => ?_⟩
        by_cases hqw' : q ∈ section34CompactVertexBallImage src f₁ w'
        · exact hEcap q hq.2 hqw'
        · obtain ⟨t', het', hqR⟩ := mem_iUnion₂.mp
            (hUR ⟨hq.1, mem_frontier_union_of_notMem (hVc w') hq.2 hqw'⟩)
          exact hpatchCov t' (fun x hx => het' (hwe hx)) q hqR ((hVc w).frontier_subset hq.2)
      · have hzi : z ∈ interior (⋃ u, section34CompactVertexBallImage src f₁ u) :=
          hcut.splitDiskImage_sdiff_subset_interior hf₁ e ⟨hzE, hzb⟩
        have hFc : IsClosed (⋃ (u : Section34CompactVertexIndex K K') (_ : u ≠ w ∧ u ≠ w'),
            section34CompactVertexBallImage src f₁ u) :=
          isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite fun _ => hVc u
        have hzww : z ∈ section34CompactVertexBallImage src f₁ w ∩
            section34CompactVertexBallImage src f₁ w' := by
          rw [hinter]
          exact hzE
        have hzF : z ∉ ⋃ (u : Section34CompactVertexIndex K K') (_ : u ≠ w ∧ u ≠ w'),
            section34CompactVertexBallImage src f₁ u := by
          intro h
          obtain ⟨u, ⟨huw, huw'⟩, hzu⟩ := mem_iUnion₂.mp h
          have h0 : z ∈ section34CompactVertexBallImage src f₁ u ∩
              section34CompactVertexBallImage src f₁ w ∩
              section34CompactVertexBallImage src f₁ w' := ⟨⟨hzu, hzww.1⟩, hzww.2⟩
          rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁ huw huw' hww'] at h0
          exact h0
        refine ⟨interior (⋃ u, section34CompactVertexBallImage src f₁ u) ∩
          (⋃ (u : Section34CompactVertexIndex K K') (_ : u ≠ w ∧ u ≠ w'),
            section34CompactVertexBallImage src f₁ u)ᶜ,
          (isOpen_interior.inter hFc.isOpen_compl).mem_nhds ⟨hzi, hzF⟩, fun q hq => ?_⟩
        by_cases hqw' : q ∈ section34CompactVertexBallImage src f₁ w'
        · exact hEcap q hq.2 hqw'
        · exfalso
          refine hq.2.2 (mem_interior.mpr
            ⟨interior (⋃ u, section34CompactVertexBallImage src f₁ u) ∩
            (⋃ (u : Section34CompactVertexIndex K K') (_ : u ≠ w ∧ u ≠ w'),
              section34CompactVertexBallImage src f₁ u)ᶜ ∩
            (section34CompactVertexBallImage src f₁ w')ᶜ, fun y hy => ?_,
            (isOpen_interior.inter hFc.isOpen_compl).inter (hVc w').isOpen_compl,
            ⟨hq.1, hqw'⟩⟩)
          obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
          obtain ⟨u, hyu⟩ := mem_iUnion.mp (interior_subset hy1)
          by_cases huw : u = w
          · rw [← huw]
            exact hyu
          · by_cases huw' : u = w'
            · rw [huw'] at hyu
              exact absurd hyu hy3
            · exact absurd (mem_iUnion₂.mpr ⟨u, ⟨huw, huw'⟩, hyu⟩) hy2
    · rw [hCov] at hz
      rcases hz with hz | hz
      · obtain ⟨e, he, hzE⟩ := mem_iUnion₂.mp hz
        exact absurd ⟨e, he, hzE⟩ hzcap
      · obtain ⟨t, htw, hzR, hzV⟩ := mem_iUnion₂.mp hz
        have hzV' : ∀ u, z ∈ section34CompactVertexBallImage src f₁ u →
            section34CompactVertexBallImage src f₁ u ⊆
              section34CompactVertexBallImage src f₁ w := by
          intro u hzu
          by_cases huw : u = w
          · exact (congrArg (section34CompactVertexBallImage src f₁) huw).subset
          · exfalso
            obtain ⟨e, hze⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ huw hzu hzV
            exact hzcap ⟨e, hcut.subset_of_mem_splitDiskImage hf₁ hze hzV, hze⟩
        by_cases hzD : ∃ s, z ∈ tgtD s
        · obtain ⟨s, hzs⟩ := hzD
          have hws : Section34Incident w.1 s.1 := by
            by_contra hws
            have h0 : z ∈ tgtD s ∩ section34CompactVertexBallImage src f₁ w := ⟨hzs, hzV⟩
            rw [hD8 s w hws] at h0
            exact h0
          have hsi : ¬ convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space := fun hsb =>
            hzJ (hAJ ⟨(s, w), hws⟩ rfl hsb
              ((hdisk.faceDisk_inter_vertexBallImage_eq ⟨(s, w), hws⟩).subset ⟨hzs, hzV⟩))
          obtain ⟨t₁, t₂, ht12, hs1, hs2⟩ := hcut.exists_tetra_pair_of_not_boundary_triangle s hsi
          have hw1 : Section34Incident w.1 t₁.1 := fun x hx =>
            convexHull_min hs1 (convex_convexHull ℝ _) (hws hx)
          have hw2 : Section34Incident w.1 t₂.1 := fun x hx =>
            convexHull_min hs2 (convex_convexHull ℝ _) (hws hx)
          have hRW := hcut.isPLBall_residual_union_vertexBallImage hf₁ hdisk (hR t₁) (hDR t₁)
            (hfr t₁) (hint t₁) (hio t₁) (h7 t₁) hw1
          obtain ⟨U, hU, hUR⟩ := hcut.exists_mem_nhds_frontier_subset_union hf₁ hdisk hR hDR hfr
            hint h7 h9 ht12 hs1 hs2 (subset_iUnion₂_of_subset w hw2 subset_rfl) hRW hzs hzV'
          refine ⟨U, hU, fun q hq => ?_⟩
          rcases hUR hq with h | h
          · exact hpatchCov t₁ hw1 q h ((hVc w).frontier_subset hq.2)
          · exact hpatchCov t₂ hw2 q h ((hVc w).frontier_subset hq.2)
        · obtain ⟨U, hU, hUR, -⟩ := hcut.exists_mem_nhds_frontier_subset_residual hf₁ (hR t)
            (hfr t) (hint t) hDc (hVball w) (subset_iUnion₂_of_subset w htw subset_rfl) hzR hzS
            (fun u _ hzu => hzV' u hzu) (fun s _ hzs => hzD ⟨s, hzs⟩)
          exact ⟨U, hU, fun q hq =>
            hpatchCov t htw q (hUR hq) ((hVc w).frontier_subset hq.2)⟩
  have hDS : ∀ {D : Set E3}, D ⊆ D₀ ∪ D₁ →
      D ⊆ frontier (section34CompactVertexBallImage src f₁ w) :=
    fun hD => hD.trans hDU.subset
  have hside : ∀ (D : Set E3) (q : (Fin 3 → ℝ) → E3), IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D →
      q '' stdSimplexBoundary 2 = Jset → D ⊆ D₀ ∪ D₁ →
      D \ q '' stdSimplexBoundary 2 ⊆ Cov ∨ Disjoint (D \ q '' stdSimplexBoundary 2) Cov := by
    intro D q hq hqJ hDsub
    refine subset_or_disjoint_of_isPreconnected_of_locally_subset
      (hq.isConnected_sdiff_image_stdSimplexBoundary (n := 1)).isPreconnected hCovc
      fun y hy hyC => ?_
    obtain ⟨U, hU, hUC⟩ := hloc y (hDS hDsub hy.1) hyC (by rw [← hqJ]; exact hy.2)
    exact ⟨U, hU, fun x hx => hUC ⟨hx.1, hDS hDsub hx.2.1⟩⟩
  have hD0 := hside D₀ q₀ hq₀ hq₀J subset_union_left
  have hD1 := hside D₁ q₁ hq₁ hq₁J subset_union_right
  have hcl : ∀ (D : Set E3) (q : (Fin 3 → ℝ) → E3), IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D →
      D \ q '' stdSimplexBoundary 2 ⊆ Cov → D ⊆ Cov := fun D q hq h z hz => by
    rw [← hq.closure_sdiff_image_stdSimplexBoundary (n := 1)] at hz
    exact closure_minimal h hCovc hz
  rcases hD0 with hD0 | hD0 <;> rcases hD1 with hD1 | hD1
  · exfalso
    obtain ⟨y₀, hy₀A, hy₀E⟩ := hdisk.exists_mem_faceArc_notMem_splitDiskImage ⟨(sK 0, w), hwsK 0⟩
    obtain ⟨t₀, hst₀⟩ := hex (sK 0)
    have hy₀D : y₀ ∈ tgtD (sK 0) :=
      ((hdisk.faceDisk_inter_vertexBallImage_eq ⟨(sK 0, w), hwsK 0⟩).symm.subset hy₀A).1
    have hFc : IsClosed ((⋃ e, section34CompactSplitDiskImage src f₁ e) ∪
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : t ≠ t₀), Rf t) :=
      (isClosed_iUnion_of_finite fun e => hEc e).union
        (isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
          (hR t).isPolyhedron.isClosed)
    have hy₀F : y₀ ∉ (⋃ e, section34CompactSplitDiskImage src f₁ e) ∪
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : t ≠ t₀), Rf t := by
      rintro (h | h)
      · obtain ⟨e, he⟩ := mem_iUnion.mp h
        exact hy₀E e he
      · obtain ⟨t, htt, hy₀R⟩ := mem_iUnion₂.mp h
        have hs0t : ¬ Section34Incident (sK 0).1 t.1 := fun h' =>
          htt (hcut.tetra_eq_of_boundary_triangle (sK 0) (hsb 0) h' hst₀)
        have h0 : y₀ ∈ Rf t ∩ tgtD (sK 0) := ⟨hy₀R, hy₀D⟩
        rw [h9 t (sK 0) hs0t] at h0
        exact h0
    obtain ⟨-, z, hzU, hzS, hzR⟩ :=
      hio t₀ ⟨(sK 0, w), hwsK 0⟩ hst₀ y₀ hy₀A hy₀E _ (hFc.isOpen_compl.mem_nhds hy₀F)
    have hzS' : z ∈ D₀ ∪ D₁ := hDU.symm.subset hzS
    have hzC : z ∈ Cov := by
      rcases hzS' with hz | hz
      · exact hcl D₀ q₀ hq₀ hD0 hz
      · exact hcl D₁ q₁ hq₁ hD1 hz
    rw [hCov] at hzC
    rcases hzC with hz | hz
    · obtain ⟨e, -, hze⟩ := mem_iUnion₂.mp hz
      exact hzU (Or.inl (mem_iUnion.mpr ⟨e, hze⟩))
    · obtain ⟨t, -, hzR', -⟩ := mem_iUnion₂.mp hz
      by_cases htt : t = t₀
      · rw [htt] at hzR'
        exact hzR hzR'
      · exact hzU (Or.inr (mem_iUnion₂.mpr ⟨t, htt, hzR'⟩))
  · refine ⟨q₁, ?_, hq₁J⟩
    rw [closure_sdiff_eq_of_disk_pair hq₁ hq₁J hDU hDI (hcl D₀ q₀ hq₀ hD0)
      (by rw [← hq₁J]; exact hD1)]
    exact hq₁
  · refine ⟨q₀, ?_, hq₀J⟩
    rw [closure_sdiff_eq_of_disk_pair hq₀ hq₀J (by rw [union_comm]; exact hDU)
      (by rw [inter_comm]; exact hDI) (hcl D₁ q₁ hq₁ hD1) (by rw [← hq₀J]; exact hD0)]
    exact hq₀
  · exfalso
    obtain ⟨e, hwe⟩ := hcut.exists_edgeIndex_of_vertex w
    obtain ⟨qE, hqE, hqEb⟩ :=
      (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
    obtain ⟨z, hz⟩ := (hqE.isConnected_sdiff_image_stdSimplexBoundary (n := 1)).nonempty
    have hz' : z ∈ section34CompactSplitDiskImage src f₁ e \
        section34CompactSplitDiskImage srcBd f₁ e := by
      rw [hqEb]
      exact hz
    have hzC := hcapCov e hwe z hz'.1
    have hzJ : z ∉ Jset := by
      rw [hJset]
      rintro (hzJ | hzJ)
      · obtain ⟨a, ⟨haw, -⟩, hza⟩ := mem_iUnion₂.mp hzJ
        exact hz'.2 (hdisk.faceDisk_inter_splitDiskImage_subset hcut hf₁ a.1.1 e
          ⟨(hArc a haw hza).1, hz'.1⟩).2
      · obtain ⟨e', -, hze'⟩ := mem_iUnion₂.mp hzJ
        have hee : e' = e := by
          by_contra h
          exact Set.disjoint_left.mp (hcut.disjoint_splitDiskImage hf₁ h) (hQE e' hze') hz'.1
        rw [hee] at hze'
        exact hz'.2 (hQEb e hze')
    have hzS : z ∈ D₀ ∪ D₁ :=
      hDU.symm.subset (hcut.splitDiskImage_subset_frontier hf₁ hwe hz'.1)
    rcases hzS with hz0 | hz1
    · exact Set.disjoint_left.mp hD0 ⟨hz0, by rw [hq₀J]; exact hzJ⟩ hzC
    · exact Set.disjoint_left.mp hD1 ⟨hz1, by rw [hq₁J]; exact hzJ⟩ hzC

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualOuterDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualBalls.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Helpers

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}

theorem Section34CompactCutFrame.frontier_sdiff_iUnion_eq_of_patch
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (Rf : Section34CompactSimplexIndex K 4 → Set E3) (w : Section34CompactVertexIndex K K') :
    frontier (section34CompactVertexBallImage src f₁ w) \
        ((⋃ e, section34CompactSplitDiskImage src f₁ e) ∪
          ⋃ x : Section34CompactPatchIndex K K',
            Rf x.1.1 ∩ section34CompactVertexBallImage src f₁ x.1.2) =
      frontier (section34CompactVertexBallImage src f₁ w) \
        ((⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
          section34CompactSplitDiskImage src f₁ e) ∪
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
          Rf t ∩ section34CompactVertexBallImage src f₁ w) := by
  have hVc : IsClosed (section34CompactVertexBallImage src f₁ w) :=
    (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed
  apply Subset.antisymm
  · rintro z ⟨hzS, hzn⟩
    refine ⟨hzS, fun hz => hzn ?_⟩
    rcases hz with hz | hz
    · obtain ⟨e, -, hze⟩ := mem_iUnion₂.mp hz
      exact Or.inl (mem_iUnion.mpr ⟨e, hze⟩)
    · obtain ⟨t, ht, hzR, hzV⟩ := mem_iUnion₂.mp hz
      exact Or.inr (mem_iUnion.mpr ⟨⟨(t, w), ht⟩, hzR, hzV⟩)
  · rintro z ⟨hzS, hzn⟩
    have hzV : z ∈ section34CompactVertexBallImage src f₁ w := hVc.frontier_subset hzS
    refine ⟨hzS, fun hz => hzn ?_⟩
    rcases hz with hz | hz
    · obtain ⟨e, hze⟩ := mem_iUnion.mp hz
      exact Or.inl (mem_iUnion₂.mpr ⟨e, hcut.subset_of_mem_splitDiskImage hf₁ hze hzV, hze⟩)
    · obtain ⟨x, hzR, hzx⟩ := mem_iUnion.mp hz
      by_cases hxw : x.1.2 = w
      · refine Or.inr (mem_iUnion₂.mpr ⟨x.1.1, ?_, hzR, hzV⟩)
        rw [← hxw]
        exact x.2
      · obtain ⟨e, hze⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ (Ne.symm hxw) hzV hzx
        exact Or.inl (mem_iUnion₂.mpr ⟨e, hcut.subset_of_mem_splitDiskImage hf₁ hze hzV, hze⟩)

theorem Section34CompactCutFrame.splitDiskImage_boundary_sdiff_iUnion_eq
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (Rf : Section34CompactSimplexIndex K 4 → Set E3) (e : Section34CompactEdgeIndex K K') :
    section34CompactSplitDiskImage srcBd f₁ e \
        ⋃ i : Section34CompactEdgeArcIndex K K',
          Rf i.1.1 ∩ section34CompactSplitDiskImage src f₁ i.1.2 =
      section34CompactSplitDiskImage srcBd f₁ e \
        ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
          Rf t ∩ section34CompactSplitDiskImage src f₁ e := by
  have hEbE := (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset
  apply Subset.antisymm
  · rintro z ⟨hzb, hzn⟩
    refine ⟨hzb, fun hz => hzn ?_⟩
    obtain ⟨t, het, hzR, hzE⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨⟨(t, e), het⟩, hzR, hzE⟩
  · rintro z ⟨hzb, hzn⟩
    refine ⟨hzb, fun hz => hzn ?_⟩
    obtain ⟨i, hzR, hzE⟩ := mem_iUnion.mp hz
    by_cases hie : i.1.2 = e
    · refine mem_iUnion₂.mpr ⟨i.1.1, ?_, hzR, ?_⟩
      · rw [← hie]
        exact i.2
      · rw [← hie]
        exact hzE
    · exact absurd (hEbE hzb) (Set.disjoint_left.mp (hcut.disjoint_splitDiskImage hf₁ hie) hzE)

end Helpers

section Leaves

variable {C V : Set (EuclideanSpace ℝ (Fin 3))}
  {h f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))}
  {src srcBd : Section34CompactLabelOf K K' → Set (EuclideanSpace ℝ (Fin 3))}
  {H : Finset (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))}
  {env : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}

theorem exists_compactResidualBalls (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hcar : Section34CompactCarrierControl K h ε H)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {fbl fblBd : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (htrace : Section34CompactTrace K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd)
    {tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {tgtA tgtABd : Section34CompactArcIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    {tgtP : Section34CompactMarkIndex K K' → Set (EuclideanSpace ℝ (Fin 3))}
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP) :
    ∃ (tgtR tgtRBd : Section34CompactSimplexIndex K 4 → Set (EuclideanSpace ℝ (Fin 3)))
      (tgtX tgtXBd : Section34CompactPatchIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
      (tgtI tgtIBd : Section34CompactEdgeArcIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
      (tgtO tgtOBd : Section34CompactOuterVertexIndex K K' → Set (EuclideanSpace ℝ (Fin 3)))
      (tgtQ tgtQBd : Section34CompactOuterEdgeIndex K K' → Set (EuclideanSpace ℝ (Fin 3))),
      Section34CompactResidualPlus K K' H (section34CompactVertexBallImage src f₁)
        (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) tgtD tgtA tgtP tgtR tgtRBd tgtX tgtXBd
        tgtI tgtIBd tgtO tgtOBd tgtQ tgtQBd := by
  let _ := htrace
  obtain ⟨-, hKfin, -⟩ := id hcut
  have _ := finite_section34CompactSimplexIndex hKfin 4
  obtain ⟨-, hf₁, -, -, hcore, -, -, -, -, hHt, -⟩ := id hgraph
  obtain ⟨hfbl, -, -, -, -, -, -, -, -, hfblH, hext⟩ := id hinv
  obtain ⟨-, -, hHcell⟩ := id hcar
  obtain ⟨-, hD2, -, -, -, -, -, -, hP9, -⟩ := id hdisk
  have hDfbl : ∀ s, tgtD s ⊆ fbl s := fun s => (hD2 s).trans (hfbl s).boundary_subset
  choose Rf hR hDR hfr hint hio using fun t => hcut.exists_residualBall hf₁ hdisk t
  have h7 : ∀ (t : Section34CompactSimplexIndex K 4) (w : Section34CompactVertexIndex K K'),
      ¬ Section34Incident w.1 t.1 → Rf t ∩ section34CompactVertexBallImage src f₁ w = ∅ :=
    fun t w hw => hcut.residual_inter_vertexBallImage_eq_empty hf₁ hdisk hext hDfbl hcore (hR t)
      (hfr t) (hint t) hw
  have h9 : ∀ (t : Section34CompactSimplexIndex K 4) (s : Section34CompactSimplexIndex K 3),
      ¬ Section34Incident s.1 t.1 → Rf t ∩ tgtD s = ∅ := fun t s hs =>
    hcut.residual_inter_faceDisk_eq_empty hf₁ hdisk (hR t) (hfr t) (hint t) (h7 t) hs
  have hVc : ∀ u, IsClosed (section34CompactVertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.isClosed
  refine ⟨Rf, fun t => frontier (Rf t),
    fun x => Rf x.1.1 ∩ section34CompactVertexBallImage src f₁ x.1.2,
    fun x => (⋃ (a : Section34CompactArcIndex K K')
      (_ : a.1.2 = x.1.2 ∧ Section34Incident a.1.1.1 x.1.1.1), tgtA a) ∪
      ⋃ (i : Section34CompactEdgeArcIndex K K') (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1),
        Rf i.1.1 ∩ section34CompactSplitDiskImage src f₁ i.1.2,
    fun i => Rf i.1.1 ∩ section34CompactSplitDiskImage src f₁ i.1.2,
    fun i => ⋃ (p : Section34CompactMarkIndex K K')
      (_ : p.1.2 = i.1.2 ∧ Section34Incident p.1.1.1 i.1.1.1), tgtP p,
    fun o => closure (section34CompactVertexBallImage srcBd f₁ o.1 \
      ((⋃ e, section34CompactSplitDiskImage src f₁ e) ∪
        ⋃ x : Section34CompactPatchIndex K K',
          Rf x.1.1 ∩ section34CompactVertexBallImage src f₁ x.1.2)),
    fun o => (⋃ (a : Section34CompactArcIndex K K')
      (_ : a.1.2 = o.1 ∧
        convexHull ℝ (a.1.1.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space), tgtA a) ∪
      ⋃ (q : Section34CompactOuterEdgeIndex K K') (_ : o.1.1 ⊆ q.1.1),
        closure (section34CompactSplitDiskImage srcBd f₁ q.1 \
          ⋃ i : Section34CompactEdgeArcIndex K K',
            Rf i.1.1 ∩ section34CompactSplitDiskImage src f₁ i.1.2),
    fun q => closure (section34CompactSplitDiskImage srcBd f₁ q.1 \
      ⋃ i : Section34CompactEdgeArcIndex K K',
        Rf i.1.1 ∩ section34CompactSplitDiskImage src f₁ i.1.2),
    fun q => ⋃ (p : Section34CompactMarkIndex K K')
      (_ : p.1.2 = q.1 ∧
        convexHull ℝ (p.1.1.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space), tgtP p, ?_⟩
  unfold Section34CompactResidualPlus
  beta_reduce
  refine ⟨fun t => (hR t).isPLCellOn_frontier, fun x => ?_, fun i => ?_, fun o => ?_, fun q => ?_,
    fun x => rfl, h7, fun t s hs => ?_, h9, fun t t' htt => ?_, fun i => rfl, fun t e he => ?_,
    fun i => ?_, fun t => ?_, fun i => rfl, fun x => rfl, fun i p hpi hpI => ?_, fun t => ?_,
    fun o => rfl, fun q => rfl, fun w => ?_, fun e => ?_, fun o => rfl, fun q => rfl⟩
  · obtain ⟨q, hq, hqb⟩ := hcut.exists_residualPatch_boundary hf₁ hdisk (hR x.1.1) (hDR x.1.1)
      (hfr x.1.1) (hint x.1.1) (hio x.1.1) (h7 x.1.1) x.2
    have hU : (⋃ (i : Section34CompactEdgeArcIndex K K') (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1),
        Rf i.1.1 ∩ section34CompactSplitDiskImage src f₁ i.1.2) =
        ⋃ (i : Section34CompactEdgeArcIndex K K') (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1),
          Rf x.1.1 ∩ section34CompactSplitDiskImage src f₁ i.1.2 :=
      iUnion₂_congr fun i hi => by rw [hi.1]
    rw [hU, ← hqb]
    exact isPLCellOn_id_of_isPLBall hq
  · obtain ⟨γ, hγ, hγb⟩ := hcut.exists_residualEdgeArc hf₁ hdisk (hR i.1.1) (hDR i.1.1)
      (hfr i.1.1) (hint i.1.1) (hio i.1.1) (h7 i.1.1) i.2
    rw [← hγb]
    exact isPLCellOn_one_of_isPLHomeomorphOn_Icc hγ
  · obtain ⟨q, hq, hqb⟩ := hcut.exists_residual_outerDisk hf₁ hdisk hR hDR hfr hint hio h7 h9
      o.1 o.2
    rw [(hcut.isPLCellOn_vertexBallImage hf₁ o.1).boundary_eq_frontier,
      hcut.frontier_sdiff_iUnion_eq_of_patch hf₁ Rf o.1]
    have hQ : (⋃ (q : Section34CompactOuterEdgeIndex K K') (_ : o.1.1 ⊆ q.1.1),
        closure (section34CompactSplitDiskImage srcBd f₁ q.1 \
          ⋃ i : Section34CompactEdgeArcIndex K K',
            Rf i.1.1 ∩ section34CompactSplitDiskImage src f₁ i.1.2)) =
        ⋃ (e : Section34CompactEdgeIndex K K')
          (_ : convexHull ℝ (e.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space ∧
            o.1.1 ⊆ e.1),
          closure (section34CompactSplitDiskImage srcBd f₁ e \
            ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident e.1 t.1),
              Rf t ∩ section34CompactSplitDiskImage src f₁ e) := by
      ext y
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨q, hq, hy⟩
        rw [hcut.splitDiskImage_boundary_sdiff_iUnion_eq hf₁ Rf q.1] at hy
        exact ⟨q.1, ⟨q.2, hq⟩, hy⟩
      · rintro ⟨e, ⟨heb, he⟩, hy⟩
        refine ⟨⟨e, heb⟩, he, ?_⟩
        rw [hcut.splitDiskImage_boundary_sdiff_iUnion_eq hf₁ Rf e]
        exact hy
    rw [hQ, ← hqb]
    exact isPLCellOn_id_of_isPLBall hq
  · obtain ⟨δ, hδ, hδb⟩ := hcut.exists_residual_outerArc hf₁ hdisk hR hDR hfr hint hio h7 h9
      q.1 q.2
    rw [hcut.splitDiskImage_boundary_sdiff_iUnion_eq hf₁ Rf q.1, ← hδb]
    exact isPLCellOn_one_of_isPLHomeomorphOn_Icc hδ
  · exact inter_eq_right.mpr fun z hz =>
      (hR t).isPolyhedron.isClosed.frontier_subset (hDR t s hs hz)
  · exact hcut.residual_inter_residual_subset hf₁ hdisk hR hDR hfr hint h7 h9 htt
  · exact hcut.residual_inter_splitDiskImage_eq_empty hf₁ (h7 t) he
  · exact hcut.residual_inter_splitDiskImage_subset hf₁ (hR i.1.1) (hint i.1.1) (h7 i.1.1) i.1.2
  · apply Subset.antisymm
    · intro z hz
      rcases hfr t hz with hz' | hz'
      · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hz'
        exact Or.inr (mem_iUnion₂.mpr ⟨⟨(t, w), hw⟩, rfl,
          (hR t).isPolyhedron.isClosed.frontier_subset hz, hzw⟩)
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
        ((hdisk.faceDisk_inter_splitDiskImage_eq hcut hf₁ p).symm.subset hz).1
      have h0 : z ∈ Rf i.1.1 ∩ tgtD p.1.1 := ⟨(hpI hz).1, hzD⟩
      rw [h9 i.1.1 p.1.1 hpt] at h0
      exact h0
  · refine ((hHcell t.1 t.2.1).isPLBall_three).subset_of_isCompact_frontier_subset
      (hR t).isPolyhedron.isCompact fun z hz => ?_
    rcases hfr t hz with hz' | hz'
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hz'
      exact interior_subset ((hHt w t.1 t.2.1 hw) (Or.inr hzw))
    · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hz'
      exact interior_subset (hfblH s t hs (hDfbl s hzs))
  · rw [(hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_eq_frontier]
    apply Subset.antisymm
    · intro z hz
      have hsplit : z ∈ (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
          section34CompactSplitDiskImage src f₁ e) ∪
          ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
            Rf t ∩ section34CompactVertexBallImage src f₁ w →
          z ∈ (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
            section34CompactSplitDiskImage src f₁ e) ∪
            ⋃ (x : Section34CompactPatchIndex K K') (_ : x.1.2 = w),
              Rf x.1.1 ∩ section34CompactVertexBallImage src f₁ x.1.2 := by
        rintro (hzC | hzC)
        · exact Or.inl hzC
        · obtain ⟨t, ht, hzR, hzV⟩ := mem_iUnion₂.mp hzC
          exact Or.inr (mem_iUnion₂.mpr ⟨⟨(t, w), ht⟩, rfl, hzR, hzV⟩)
      by_cases hwo : (w.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space
      · by_cases hzC : z ∈ (⋃ (e : Section34CompactEdgeIndex K K') (_ : w.1 ⊆ e.1),
            section34CompactSplitDiskImage src f₁ e) ∪
            ⋃ (t : Section34CompactSimplexIndex K 4) (_ : Section34Incident w.1 t.1),
              Rf t ∩ section34CompactVertexBallImage src f₁ w
        · exact Or.inl (hsplit hzC)
        · have hz' := (hcut.frontier_sdiff_iUnion_eq_of_patch hf₁ Rf w).symm.subset ⟨hz, hzC⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨⟨w, hwo⟩, rfl, subset_closure
            ⟨((hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_eq_frontier).symm.subset hz,
              hz'.2⟩⟩)
      · exact Or.inl (hsplit (hcut.vertexBallImage_frontier_subset_iUnion_residual hf₁ hdisk hR
          hDR hfr hint hio h7 h9 w hwo hz))
    · rintro z ((hz | hz) | hz)
      · obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hz
        exact hcut.splitDiskImage_subset_frontier hf₁ he hze
      · obtain ⟨x, hxw, hzx⟩ := mem_iUnion₂.mp hz
        have hxw' : Section34Incident w.1 x.1.1.1 := by
          rw [← hxw]
          exact x.2
        rw [hxw] at hzx
        exact residual_inter_vertexBallImage_subset_frontier (hR x.1.1) (hint x.1.1) hxw' hzx
      · obtain ⟨o, how, hzo⟩ := mem_iUnion₂.mp hz
        have hS : IsClosed (section34CompactVertexBallImage srcBd f₁ o.1) := by
          rw [(hcut.isPLCellOn_vertexBallImage hf₁ o.1).boundary_eq_frontier]
          exact isClosed_frontier
        have h := closure_minimal sdiff_subset hS hzo
        rw [how, (hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_eq_frontier] at h
        exact h
  · apply Subset.antisymm
    · intro z hz
      by_cases heo : convexHull ℝ (e.1 : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier K.space
      · by_cases hzU : z ∈ ⋃ (t : Section34CompactSimplexIndex K 4)
            (_ : Section34Incident e.1 t.1), Rf t ∩ section34CompactSplitDiskImage src f₁ e
        · obtain ⟨t, het, hzR, hzE⟩ := mem_iUnion₂.mp hzU
          exact Or.inl (mem_iUnion₂.mpr ⟨⟨(t, e), het⟩, rfl, hzR, hzE⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨⟨e, heo⟩, rfl, subset_closure
            ((hcut.splitDiskImage_boundary_sdiff_iUnion_eq hf₁ Rf e).symm.subset ⟨hz, hzU⟩)⟩)
      · obtain ⟨t, het, hzR, hzE⟩ := mem_iUnion₂.mp
          (hcut.splitDiskImage_boundary_subset_iUnion_residual hf₁ hdisk hR hDR hfr hint hio h7 h9
            e heo hz)
        exact Or.inl (mem_iUnion₂.mpr ⟨⟨(t, e), het⟩, rfl, hzR, hzE⟩)
    · rintro z (hz | hz)
      · obtain ⟨i, hie, hzi⟩ := mem_iUnion₂.mp hz
        rw [← hie]
        exact hcut.residual_inter_splitDiskImage_subset hf₁ (hR i.1.1) (hint i.1.1) (h7 i.1.1)
          i.1.2 hzi
      · obtain ⟨q, hqe, hzq⟩ := mem_iUnion₂.mp hz
        have hEbc : IsClosed (section34CompactSplitDiskImage srcBd f₁ q.1) :=
          (hcut.isPLCellOn_splitDiskImage hf₁ q.1).isPLSphere_one_of_two.isPolyhedron.isClosed
        have h := closure_minimal sdiff_subset hEbc hzq
        rw [hqe] at h
        exact h

end Leaves

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactResidualBalls.lean ======
