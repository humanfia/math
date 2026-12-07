-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualBall.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellChartLocalSide.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualLocalSide.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualForeignVertex.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CompactResidualBall
import Submission.DG.Topology.PiecewiseLinear.Section34TetraPocket
import Submission.DG.Topology.BicollarLocalSide
import Submission.DG.Topology.PiecewiseLinear.BicollarEmbedding
import Submission.DG.Topology.PiecewiseLinear.ChartImagePLCell
import Submission.DG.Topology.PiecewiseLinear.PLCellOnClosure
import Submission.DG.Topology.PiecewiseLinear.Section34FaceBalls

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualBall.lean ======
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

theorem Section34NormalPlus.exists_residualBall
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (hdisk : Section34FaceDiskFamily 𝒦 𝒦' (section34VertexBallImage src f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP) (t : Section34SimplexIndex 𝒦 4) :
    ∃ R : Set M₂, IsPLCellOn 3 R (frontier R) ∧
      (∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 → tgtD s ⊆ frontier R) ∧
      frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
          section34VertexBallImage src f₁ w) ∪
        ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s ∧
      Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
        (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w) ∧
      R ⊆ H t.1 ∧
      ∀ arc : Section34ArcIndex 𝒦 𝒦', Section34Incident arc.1.1.1 t.1 → ∀ y ∈ tgtA arc,
        (∀ e : Section34EdgeIndex 𝒦 𝒦', y ∉ section34SplitDiskImage src f₁ e) →
        ∀ W ∈ 𝓝 y,
          (∃ z ∈ W, z ∈ frontier (section34VertexBallImage src f₁ arc.1.2) ∧ z ∈ R ∧
            z ∉ tgtD arc.1.1) ∧
          ∃ z ∈ W, z ∈ frontier (section34VertexBallImage src f₁ arc.1.2) ∧ z ∉ R := by
  classical
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hmap := hcut.2.2.1
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, htabcd⟩ := Finset.card_eq_four.mp t.2.2
  have ht := t.2.1
  have ha : a ∈ t.1 := by rw [htabcd]; simp
  have hb : b ∈ t.1 := by rw [htabcd]; simp
  have hc : c ∈ t.1 := by rw [htabcd]; simp
  have hd : d ∈ t.1 := by rw [htabcd]; simp
  have hpK : ∀ {u v : Ea}, u ∈ t.1 → v ∈ t.1 → ({u, v} : Finset Ea) ∈ 𝒦.complex.faces :=
    fun hu hv =>
    𝒦.complex.down_closed ht (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
      (Finset.insert_nonempty _ _)
  have htri : ∀ {x y z : Ea}, x ∈ t.1 → y ∈ t.1 → z ∈ t.1 → x ≠ y → x ≠ z → y ≠ z →
      ∃ s : Section34SimplexIndex 𝒦 3, s.1 = {x, y, z} := by
    intro x y z hx hy hz hxy hxz hyz
    refine ⟨⟨{x, y, z}, 𝒦.complex.down_closed ht ?_ (Finset.insert_nonempty _ _),
      Finset.card_eq_three.mpr ⟨_, _, _, hxy, hxz, hyz, rfl⟩⟩, rfl⟩
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  obtain ⟨sacd, hsacd⟩ := htri ha hc hd hac had hcd
  obtain ⟨sabc, hsabc⟩ := htri ha hb hc hab hac hbc
  obtain ⟨sbcd, hsbcd⟩ := htri hb hc hd hbc hbd hcd
  obtain ⟨sabd, hsabd⟩ := htri ha hb hd hab had hbd
  obtain ⟨ea, hea₁, hea₂, hea⟩ := hcut.exists_edgeIndex_mem_subset_segment had (hpK ha hd)
  obtain ⟨eb, heb₁, heb₂, heb⟩ := hcut.exists_edgeIndex_mem_subset_segment hbc (hpK hb hc)
  obtain ⟨ec, hec₁, hec₂, hec⟩ := hcut.exists_edgeIndex_mem_subset_segment hac.symm (hpK hc ha)
  obtain ⟨ed, hed₁, hed₂, hed⟩ := hcut.exists_edgeIndex_mem_subset_segment hbd.symm (hpK hd hb)
  obtain ⟨chart, hchart, hHsrc, hVchart, hfchart⟩ := hdata.exists_chart_tetrahedron t
  obtain ⟨-, hcar, -, hext, -, -, -, -, -, -, -, -, hfbl, -⟩ := id hdata
  obtain ⟨hD1, hD2, -, -, -, -, hA7, -⟩ := id hdisk
  have hDfbl : ∀ s, tgtD s ⊆ fbl s := fun s => (hD2 s).trans (hfbl s).boundary_subset
  have hDchart : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      tgtD s ⊆ chart.source := fun s hs => (hDfbl s).trans (hfchart s hs)
  obtain ⟨R₀, A, Ω, hR₀, hRf, hAB₁, hΩB₂, ⟨qA, hqA, hqAb⟩, ⟨qΩ, hqΩ, hqΩb⟩,
      hΩB₁, hAB₂, hdisj⟩ :=
    hdata.exists_isPLBall_of_tetra_in_chart hdisk ht htabcd hab hac had hbc hbd hcd hea₁
      hea₂ hea heb₁ heb₂ heb hec₁ hec₂ hec hed₁ hed₂ hed hsacd hsabc hsbcd hsabd
      hchart hVchart hDchart
  set V := section34VertexBallImage src f₁
  set B₁ := section34ClawBall V a b c d
  set B₂ := section34ClawBall V d c a b
  let C₁ := chart '' B₁
  let C₂ := chart '' B₂
  let F : Fin 4 → Section34SimplexIndex 𝒦 3 := ![sacd, sabc, sbcd, sabd]
  let Vs := ⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1), V w
  let Ds := ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s
  have hfaces : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      s = sacd ∨ s = sabc ∨ s = sbcd ∨ s = sabd := by
    intro s hs
    rcases section34SimplexIndex_eq_of_incident ht htabcd hab hac had hbc hbd hcd s hs with
      h | h | h | h
    · exact Or.inl (Subtype.ext (h.trans hsacd.symm))
    · exact Or.inr (Or.inl (Subtype.ext (h.trans hsabc.symm)))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (h.trans hsbcd.symm))))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext (h.trans hsabd.symm))))
  have hsegt : ∀ {u v : Ea}, u ∈ t.1 → v ∈ t.1 → segment ℝ u v ⊆ convexHull ℝ (t.1 : Set Ea) :=
    fun hu hv => (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu)
      (subset_convexHull ℝ _ hv)
  have hFinc : ∀ {s : Section34SimplexIndex 𝒦 3} {x y z : Ea}, s.1 = {x, y, z} →
      x ∈ t.1 → y ∈ t.1 → z ∈ t.1 → Section34Incident s.1 t.1 := by
    intro s x y z hs hx hy hz u hu
    rw [hs] at hu
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ hx
    · exact subset_convexHull ℝ _ hy
    · exact subset_convexHull ℝ _ hz
  have hpinc : ∀ {w : Section34VertexIndex 𝒦 𝒦'} {p : Ea}, w.1 = {p} →
      p ∈ convexHull ℝ (t.1 : Set Ea) → Section34Incident w.1 t.1 := by
    intro w p hw hp z hz
    rw [hw, Finset.coe_singleton] at hz
    rw [mem_singleton_iff.mp hz]
    exact hp
  have hB₁inc : B₁ ⊆ ⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
      V w := by
    intro z hz
    obtain ⟨w, ⟨p, hw, hp⟩, hzw⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨w, hpinc hw ?_, hzw⟩
    rcases hp with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hsegt ha hb h
    · exact hsegt ha hc h
    · exact hsegt hb hd h
  have hB₂inc : B₂ ⊆ ⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
      V w := by
    intro z hz
    obtain ⟨w, ⟨p, hw, hp⟩, hzw⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨w, hpinc hw ?_, hzw⟩
    rcases hp with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hsegt hd hc h
    · exact hsegt hd ha h
    · exact hsegt hc hb h
  have hVsH : Vs ⊆ H t.1 := by
    intro z hzV
    obtain ⟨w, hw, hz⟩ := mem_iUnion₂.mp hzV
    exact interior_subset (hext.1 t (Or.inl
      (mem_iUnion₂.mpr ⟨⟨(t, w), hw⟩, rfl, hz⟩)))
  have hDsH : Ds ⊆ H t.1 := by
    intro z hzD
    obtain ⟨s, hs, hz⟩ := mem_iUnion₂.mp hzD
    exact interior_subset (hext.1 t (Or.inr (mem_iUnion₂.mpr ⟨s, hs, hDfbl s hz⟩)))
  have hVsSrc : Vs ⊆ chart.source := hVsH.trans hHsrc
  have hDsSrc : Ds ⊆ chart.source := hDsH.trans hHsrc
  have hB₁src : B₁ ⊆ chart.source := hB₁inc.trans hVsSrc
  have hB₂src : B₂ ⊆ chart.source := hB₂inc.trans hVsSrc
  have hB₁M := hcut.isPLCellOn_section34ClawBall hf₁ ht ha hb hc hd hab hac hbd had hbc hcd
    hchart hVchart
  have hB₂M := hcut.isPLCellOn_section34ClawBall hf₁ ht hd hc ha hb hcd.symm had.symm hbc.symm
    hbd.symm hac.symm hab hchart hVchart
  obtain ⟨hB₁, hfr₁⟩ := hB₁M.isPLBall_image_chart hchart hB₁src
  obtain ⟨hB₂, hfr₂⟩ := hB₂M.isPLBall_image_chart hchart hB₂src
  have hFt : ∀ k, Section34Incident (F k).1 t.1 := by
    intro k
    fin_cases k
    exacts [hFinc hsacd ha hc hd, hFinc hsabc ha hb hc, hFinc hsbcd hb hc hd,
      hFinc hsabd ha hb hd]
  have hDall : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      chart '' tgtD s ∩ C₁ ⊆ qA '' stdSimplexBoundary 2 ∧
        chart '' tgtD s ∩ C₂ ⊆ qΩ '' stdSimplexBoundary 2 := by
    intro s hs
    rcases hfaces s hs with rfl | rfl | rfl | rfl
    · exact ⟨hqAb 0, hqΩb 0⟩
    · exact ⟨hqAb 1, hqΩb 1⟩
    · exact ⟨hqAb 2, hqΩb 2⟩
    · exact ⟨hqAb 3, hqΩb 3⟩
  have hDfront : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      chart '' tgtD s ⊆ frontier R₀ := by
    intro s hs z hz
    rw [hRf]
    refine Or.inl (Or.inr ?_)
    rcases hfaces s hs with rfl | rfl | rfl | rfl
    · exact mem_iUnion.mpr ⟨0, hz⟩
    · exact mem_iUnion.mpr ⟨1, hz⟩
    · exact mem_iUnion.mpr ⟨2, hz⟩
    · exact mem_iUnion.mpr ⟨3, hz⟩
  have hfrontSupp : frontier R₀ ⊆ chart '' (Vs ∪ Ds) := by
    rw [hRf]
    rintro z ((hzA | hzD) | hzΩ)
    · exact image_mono (hB₁inc.trans subset_union_left)
        (hB₁.isPolyhedron.isClosed.frontier_subset (hAB₁ hzA))
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hzD
      exact image_mono (show tgtD (F k) ⊆ Vs ∪ Ds from fun z hz =>
        Or.inr (mem_iUnion₂.mpr ⟨F k, hFt k, hz⟩)) hk
    · exact image_mono (hB₂inc.trans subset_union_left)
        (hB₂.isPolyhedron.isClosed.frontier_subset (hΩB₂ hzΩ))
  have hHball := (hcar.2.2.2.2.1 t.1 t.2.1).isPLBall_image_chart hchart hHsrc
  have hR₀H : R₀ ⊆ chart '' H t.1 := hHball.1.subset_of_isCompact_frontier_subset
    hR₀.isPolyhedron.isCompact (hfrontSupp.trans (image_mono (union_subset hVsH hDsH)))
  have hR₀target : R₀ ⊆ chart.target := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hR₀H hz
    exact chart.map_source (hHsrc hx)
  let R := chart.symm '' R₀
  have hRpre := hR₀.isPLCellOn_frontier.image_chart_symm hchart hR₀target
  have hRF : chart.symm '' frontier R₀ = frontier R := hRpre.boundary_eq_frontier
  have hR : IsPLCellOn 3 R (frontier R) := by
    rw [← hRF]
    exact hRpre
  have hRimage : chart '' R = R₀ := chart.image_symm_image_of_subset_target hR₀target
  have hRH : R ⊆ H t.1 := by
    calc R ⊆ chart.symm '' (chart '' H t.1) := image_mono hR₀H
      _ = H t.1 := chart.symm_image_image_of_subset_source hHsrc
  have hRsrc : R ⊆ chart.source := hRH.trans hHsrc
  have hfront : frontier R ⊆ Vs ∪ Ds := by
    rw [← hRF]
    calc chart.symm '' frontier R₀ ⊆ chart.symm '' (chart '' (Vs ∪ Ds)) :=
          image_mono hfrontSupp
      _ = Vs ∪ Ds := chart.symm_image_image_of_subset_source (union_subset hVsSrc hDsSrc)
  have hRint : Disjoint (interior R) Vs := by
    refine Set.disjoint_left.mpr fun z hz hzV => ?_
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hzV
    have hzi : chart z ∈ interior R₀ := by
      have hi : chart '' interior R ⊆ interior (chart '' R) :=
        interior_maximal (image_mono interior_subset)
          (chart.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hRsrc))
      rw [hRimage] at hi
      exact hi (mem_image_of_mem chart hz)
    have hzB := section34VertexBallImage_subset_clawBall_union hmap ht htabcd hw hzw
    have hci : chart z ∈ C₁ ∪ C₂ := by
      rcases hzB with hzB | hzB
      · exact Or.inl (mem_image_of_mem chart hzB)
      · exact Or.inr (mem_image_of_mem chart hzB)
    exact Set.disjoint_left.mp hdisj hzi hci
  have hbd : ∀ {P : Set E3} {q : (Fin 3 → ℝ) → E3},
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P → q '' stdSimplexBoundary 2 ⊆ P :=
    fun hq => by
      rw [← hq.image_eq]
      exact image_mono fun x hx => hx.1
  have hAR : A ⊆ frontier R₀ := by rw [hRf]; exact subset_union_left.trans subset_union_left
  have hΩR : Ω ⊆ frontier R₀ := by rw [hRf]; exact subset_union_right
  have hRB₁ : frontier R₀ ∩ C₁ ⊆ A := by
    rw [hRf]
    rintro z ⟨(hzA | hzD) | hzΩ, hzB⟩
    · exact hzA
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hzD
      exact hbd hqA (hqAb k ⟨hk, hzB⟩)
    · exact hΩB₁ ⟨hzΩ, hzB⟩
  have hRB₂ : frontier R₀ ∩ C₂ ⊆ Ω := by
    rw [hRf]
    rintro z ⟨(hzA | hzD) | hzΩ, hzB⟩
    · exact hAB₂ ⟨hzA, hzB⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hzD
      exact hbd hqΩ (hqΩb k ⟨hk, hzB⟩)
    · exact hzΩ
  refine ⟨R, hR, ?_, hfront, hRint, hRH, ?_⟩
  · intro s hs z hz
    rw [← hRF]
    exact ⟨chart z, hDfront s hs (mem_image_of_mem chart hz), chart.left_inv (hDchart s hs hz)⟩
  · intro arc hs y hy hyE W hW
    have hws : Section34Incident arc.1.2.1 arc.1.1.1 := arc.2
    have hwt : Section34Incident arc.1.2.1 t.1 := fun z hz =>
      convexHull_min hs (convex_convexHull ℝ _) (hws hz)
    have hyDV : y ∈ tgtDBd arc.1.1 ∩ V arc.1.2 := by
      rw [hA7 arc]
      exact hy
    have hyD : y ∈ tgtD arc.1.1 := (hD1 arc.1.1).boundary_subset hyDV.1
    have hysrc : y ∈ chart.source := hVchart arc.1.2 hwt hyDV.2
    have hytarget : chart y ∈ chart.target := chart.map_source hysrc
    let C : Section34VertexIndex 𝒦 𝒦' → Set E3 := fun w => chart '' V w
    let O := (⋃ u ∈ {u : Section34VertexIndex 𝒦 𝒦' |
      Section34Incident u.1 t.1 ∧ u ≠ arc.1.2}, C u)ᶜ
    have hfin := finite_setOf_section34Incident_graphIndex hcut.2.1 (graphSkeletonSpace 𝒦)
      1 t.2.1
    have hfin' : {u : Section34VertexIndex 𝒦 𝒦' |
        Section34Incident u.1 t.1 ∧ u ≠ arc.1.2}.Finite := hfin.subset fun u hu => hu.1
    have hCclosed : ∀ u : Section34VertexIndex 𝒦 𝒦', Section34Incident u.1 t.1 →
        IsClosed (C u) := fun u hu =>
      ((hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.image_of_continuousOn
        (chart.continuousOn.mono (hVchart u hu))).isClosed
    have hO : IsOpen O :=
      (hfin'.isClosed_biUnion fun u hu => hCclosed u hu.1).isOpen_compl
    have hyO : chart y ∈ O := by
      intro hyu
      obtain ⟨u, ⟨hut, hu⟩, x, hx, hxy⟩ := mem_iUnion₂.mp hyu
      have hxy' : x = y := chart.injOn (hVchart u hut hx) hysrc hxy
      have hyu' : y ∈ V u := hxy' ▸ hx
      obtain ⟨e, he⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁.injOn
        (Ne.symm hu) hyDV.2 hyu'
      exact hyE e he
    let N := chart.symm ⁻¹' W ∩ chart.target
    have hsymm : ContinuousAt chart.symm (chart y) :=
      (chart.continuousOn_symm _ hytarget).continuousAt (chart.open_target.mem_nhds hytarget)
    have hW' : W ∈ 𝓝 (chart.symm (chart y)) := by rwa [chart.left_inv hysrc]
    have hN : N ∈ 𝓝 (chart y) :=
      Filter.inter_mem (hsymm.preimage_mem_nhds hW') (chart.open_target.mem_nhds hytarget)
    have hN' := Filter.inter_mem hN (hO.mem_nhds hyO)
    have hfrV : ∀ {B : Set E3} {z : E3}, IsClosed B →
        (∀ z ∈ B, ∃ u, Section34Incident u.1 t.1 ∧ z ∈ C u) →
        C arc.1.2 ⊆ B → z ∈ frontier B → z ∈ O → z ∈ frontier (C arc.1.2) := by
      intro B z hBc hcov hVB hzB hzO
      obtain ⟨u, hut, hzu⟩ := hcov z (hBc.frontier_subset hzB)
      by_cases huw : u = arc.1.2
      · rw [huw] at hzu
        exact ⟨subset_closure hzu, fun hzi => hzB.2 (interior_mono hVB hzi)⟩
      · exact absurd (mem_iUnion₂.mpr ⟨u, ⟨hut, huw⟩, hzu⟩) hzO
    have hcov₁ : ∀ z ∈ C₁, ∃ u, Section34Incident u.1 t.1 ∧ z ∈ C u := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hB₁inc hx)
      exact ⟨u, hu, mem_image_of_mem chart hxu⟩
    have hcov₂ : ∀ z ∈ C₂, ∃ u, Section34Incident u.1 t.1 ∧ z ∈ C u := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hB₂inc hx)
      exact ⟨u, hu, mem_image_of_mem chart hxu⟩
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp arc.1.2.2.2.1
    have hpw : p ∈ (arc.1.2.1 : Set Ea) := by
      rw [hp]
      exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
    have hpg : 𝒦.map p ∈ graphSkeletonSpace 𝒦 := by
      rw [← hmap]
      exact arc.1.2.2.2.2 ⟨p, subset_convexHull ℝ _ hpw, rfl⟩
    obtain ⟨x, hx, y', hy', hpxy⟩ :=
      exists_mem_segment_of_mem_convexHull_of_map_mem_graphSkeleton ht (hwt hpw) hpg
    have hcoord :
        (∃ z ∈ N, z ∈ frontier (C arc.1.2) ∧ z ∈ R₀ ∧ z ∉ chart '' tgtD arc.1.1) ∧
        ∃ z ∈ N, z ∈ frontier (C arc.1.2) ∧ z ∉ R₀ := by
      rcases SimplicialComplex.mem_claw_or_mem_claw_of_mem_segment htabcd hx hy' hpxy with
        hcl | hcl
      · have hVBM : V arc.1.2 ⊆ B₁ := fun z hz =>
          mem_iUnion₂.mpr ⟨arc.1.2, ⟨p, hp, hcl⟩, hz⟩
        have hVB : C arc.1.2 ⊆ C₁ := image_mono hVBM
        have hyq : chart y ∈ qA '' stdSimplexBoundary 2 := (hDall arc.1.1 hs).1
          ⟨mem_image_of_mem chart hyD, mem_image_of_mem chart (hVBM hyDV.2)⟩
        obtain ⟨⟨z, hzN, hzB, hzR, hzq⟩, ⟨z', hz'N, hz'B, hz'R⟩⟩ :=
          exists_mem_frontier_of_mem_boundary_disk hB₁ hR₀.isPolyhedron.isClosed hqA hAB₁
            hAR hRB₁ (hdisj.mono_right subset_union_left) hyq hN'
        refine ⟨⟨z, hzN.1, hfrV hB₁.isPolyhedron.isClosed hcov₁ hVB hzB hzN.2, hzR,
          fun hzD => hzq ?_⟩,
          ⟨z', hz'N.1, hfrV hB₁.isPolyhedron.isClosed hcov₁ hVB hz'B hz'N.2, hz'R⟩⟩
        exact (hDall arc.1.1 hs).1 ⟨hzD, hB₁.isPolyhedron.isClosed.frontier_subset hzB⟩
      · have hVBM : V arc.1.2 ⊆ B₂ := fun z hz =>
          mem_iUnion₂.mpr ⟨arc.1.2, ⟨p, hp, hcl⟩, hz⟩
        have hVB : C arc.1.2 ⊆ C₂ := image_mono hVBM
        have hyq : chart y ∈ qΩ '' stdSimplexBoundary 2 := (hDall arc.1.1 hs).2
          ⟨mem_image_of_mem chart hyD, mem_image_of_mem chart (hVBM hyDV.2)⟩
        obtain ⟨⟨z, hzN, hzB, hzR, hzq⟩, ⟨z', hz'N, hz'B, hz'R⟩⟩ :=
          exists_mem_frontier_of_mem_boundary_disk hB₂ hR₀.isPolyhedron.isClosed hqΩ hΩB₂
            hΩR hRB₂ (hdisj.mono_right subset_union_right) hyq hN'
        refine ⟨⟨z, hzN.1, hfrV hB₂.isPolyhedron.isClosed hcov₂ hVB hzB hzN.2, hzR,
          fun hzD => hzq ?_⟩,
          ⟨z', hz'N.1, hfrV hB₂.isPolyhedron.isClosed hcov₂ hVB hz'B hz'N.2, hz'R⟩⟩
        exact (hDall arc.1.1 hs).2 ⟨hzD, hB₂.isPolyhedron.isClosed.frontier_subset hzB⟩
    have hVcell := hcut.isPLCellOn_vertexBallImage hf₁ arc.1.2
    have hVfr : chart '' frontier (V arc.1.2) = frontier (C arc.1.2) := by
      have h := (hVcell.isPLBall_image_chart hchart (hVchart arc.1.2 hwt)).2
      rwa [hVcell.boundary_eq_frontier] at h
    have hpull : ∀ z ∈ frontier (C arc.1.2), chart.symm z ∈ frontier (V arc.1.2) := by
      intro z hz
      rw [← hVfr] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [chart.left_inv (hVchart arc.1.2 hwt (hVcell.isCompact.isClosed.frontier_subset hx))]
      exact hx
    obtain ⟨⟨z, hzN, hzV, hzR, hzD⟩, ⟨z', hz'N, hz'V, hz'R⟩⟩ := hcoord
    refine ⟨⟨chart.symm z, hzN.1, hpull z hzV, ⟨z, hzR, rfl⟩, fun hz => hzD ?_⟩,
      ⟨chart.symm z', hz'N.1, hpull z' hz'V, fun hz => hz'R ?_⟩⟩
    · exact ⟨chart.symm z, hz, chart.right_inv hzN.2⟩
    · have hm := mem_image_of_mem chart hz
      rw [hRimage, chart.right_inv hz'N.2] at hm
      exact hm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualBall.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellChartLocalSide.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  {c : OpenPartialHomeomorph M E3}

theorem IsPLCellOn.isBicollared_frontier_in_chart {V VB : Set M} (hV : IsPLCellOn 3 V VB)
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hVc : V ⊆ c.source) :
    IsBicollared (frontier V) := by
  obtain ⟨hVi, hVfr⟩ := hV.isPLBall_image_chart hc hVc
  have hS : IsPLSphere 2 (frontier (c '' V)) := hVi.isPLSphere_frontier
  have hpoly : IsPolyhedralManifold (n := 3) 2 (frontier (c '' V)) := by
    have h := isPolyhedralSphere_chart_symm_image (chartAt E3 (0 : E3))
      (chart_mem_atlas _ _) hS (by rw [chartAt_self_eq]; exact subset_univ _)
    simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, image_id] using h.isPolyhedralManifold
  have hSt : frontier (c '' V) ⊆ c.target := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hVi.isPolyhedron.isClosed.frontier_subset hz
    exact c.map_source (hVc hx)
  have hnhds : c.target ∈ 𝓝ˢ (frontier (c '' V)) :=
    subset_interior_iff_mem_nhdsSet.mp (c.open_target.interior_eq.symm ▸ hSt)
  have hi : IsOpenEmbedding (fun x : c.target => c.symm x) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap c.continuousOn_symm.domRestrict
      (fun x y hxy => Subtype.ext (c.symm.injOn x.2 y.2 hxy))
    intro U hU
    change IsOpen ((c.symm ∘ Subtype.val) '' U)
    rw [image_comp]
    apply c.isOpen_image_symm_of_subset_target (c.open_target.isOpenMap_subtype_val U hU)
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hbi := hpoly.isBicollared_image (hpoly.isTwoSided hS.isConnected) hnhds hi
  have heq : c.symm '' frontier (c '' V) = frontier V := by
    rw [← hVfr, hV.boundary_eq_frontier]
    exact c.symm_image_image_of_subset_source (hV.isCompact.isClosed.frontier_subset.trans hVc)
  rwa [heq] at hbi

theorem IsPLCellOn.exists_mem_nhds_of_inter_frontier_subset_in_chart {V VB R RB O : Set M}
    (hV : IsPLCellOn 3 V VB) (hR : IsPLCellOn 3 R RB)
    (hc : c ∈ (plGroupoid 3).maximalAtlas M) (hVc : V ⊆ c.source)
    (hO : IsOpen O) (hRO : O ∩ frontier R ⊆ V)
    (hint : Disjoint (interior R) (interior V)) {y : M} (hyO : y ∈ O)
    (hyR : y ∈ R) (hyV : y ∈ frontier V) :
    ∃ U ∈ 𝓝 y, U ∩ frontier V ⊆ R ∧ U \ V ⊆ interior R := by
  have hbi := hV.isBicollared_frontier_in_chart hc hVc
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E3 M
  let _ : LocallyConnectedSpace (frontier V) := hbi.locallyConnectedSpace
  have hVreg : V ⊆ closure (interior V) := by
    rw [← hV.sdiff_boundary_eq_interior, hV.closure_sdiff_boundary]
  have hyRc : y ∈ closure (interior R) := by
    rw [← hR.sdiff_boundary_eq_interior, hR.closure_sdiff_boundary]
    exact hyR
  exact hbi.exists_mem_nhds_of_inter_frontier_subset hV.isCompact.isClosed hR.isCompact.isClosed
    hVreg hO hRO hint hyO hyRc hyV

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellChartLocalSide.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualLocalSide.lean ======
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

omit [FiniteDimensional ℝ Ea] [MetricSpace M₂] [ChartedSpace E3 M₂] in
theorem Section34CutFrame.vertexBallImage_inter_inter_eq_empty
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : InjOn f₁ (section34CutNeighborhood src))
    {w₁ w₂ w₃ : Section34VertexIndex 𝒦 𝒦'} (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃)
    (h₂₃ : w₂ ≠ w₃) :
    section34VertexBallImage src f₁ w₁ ∩ section34VertexBallImage src f₁ w₂ ∩
      section34VertexBallImage src f₁ w₃ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨e, hxe⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ h₁₂ hx₁ hx₂
  obtain ⟨a, b, -, habe, -⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hw : ∀ w : Section34VertexIndex 𝒦 𝒦',
      x ∈ section34VertexBallImage src f₁ w → w = a ∨ w = b := fun w hxw =>
    eq_or_eq_of_section34VertexIndex_subset e habe
      (hcut.subset_of_mem_splitDiskImage hf₁ hxe hxw)
  rcases hw w₁ hx₁ with h1 | h1 <;> rcases hw w₂ hx₂ with h2 | h2 <;>
    rcases hw w₃ hx₃ with h3 | h3
  all_goals first
    | exact h₁₂ (h1.trans h2.symm)
    | exact h₁₃ (h1.trans h3.symm)
    | exact h₂₃ (h2.trans h3.symm)

omit [FiniteDimensional ℝ Ea] in
theorem Section34NormalPlus.exists_mem_nhds_frontier_subset_residual
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (section34VertexBallImage src f₁) (section34VertexBallImage srcBd f₁)
      (section34SplitDiskImage src f₁) (section34SplitDiskImage srcBd f₁) fbl fblBd)
    {t : Section34SimplexIndex 𝒦 4} {R W : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hfr : frontier R ⊆ (⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
        section34VertexBallImage src f₁ w) ∪
      ⋃ (s : Section34SimplexIndex 𝒦 3) (_ : Section34Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident w.1 t.1), section34VertexBallImage src f₁ w))
    (hDc : ∀ s, IsClosed (tgtD s)) (hW : IsPLCellOn 3 W (frontier W))
    (hWt : W ⊆ ⋃ (w : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident w.1 t.1),
      section34VertexBallImage src f₁ w)
    {y : M₂} (hyR : y ∈ R) (hyW : y ∈ frontier W)
    (hyV : ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 t.1 →
      y ∈ section34VertexBallImage src f₁ w → section34VertexBallImage src f₁ w ⊆ W)
    (hyD : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 → y ∉ tgtD s) :
    ∃ U ∈ 𝓝 y, U ∩ frontier W ⊆ R ∧ U \ W ⊆ interior R := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hVfin := finite_setOf_section34Incident_graphIndex hcut.2.1 (graphSkeletonSpace 𝒦)
    1 t.2.1
  have hVc : ∀ u, IsClosed (section34VertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.isClosed
  have hfin : {u : Section34VertexIndex 𝒦 𝒦' |
      Section34Incident u.1 t.1 ∧ y ∉ section34VertexBallImage src f₁ u}.Finite :=
    hVfin.subset fun u hu => hu.1
  let F := (⋃ u ∈ {u : Section34VertexIndex 𝒦 𝒦' |
      Section34Incident u.1 t.1 ∧ y ∉ section34VertexBallImage src f₁ u},
        section34VertexBallImage src f₁ u) ∪
      ⋃ s ∈ {s : Section34SimplexIndex 𝒦 3 | Section34Incident s.1 t.1}, tgtD s
  have hFc : IsClosed F :=
    (hfin.isClosed_biUnion fun u _ => hVc u).union
      ((finite_setOf_section34Incident t).isClosed_biUnion fun s _ => hDc s)
  obtain ⟨chart, hchart, -, hVchart, -⟩ := hdata.exists_chart_tetrahedron t
  have hWsrc : W ⊆ chart.source := hWt.trans (iUnion₂_subset fun w hw => hVchart w hw)
  refine hW.exists_mem_nhds_of_inter_frontier_subset_in_chart hR hchart hWsrc
    hFc.isOpen_compl ?_ (hint.mono_right (interior_subset.trans hWt)) ?_ hyR hyW
  · rintro z ⟨hzF, hzR⟩
    rcases hfr hzR with hz | hz
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      by_cases hyu : y ∈ section34VertexBallImage src f₁ u
      · exact hyV u hu hyu hzu
      · exact (hzF (Or.inl (mem_iUnion₂.mpr ⟨u, ⟨hu, hyu⟩, hzu⟩))).elim
    · exact (hzF (Or.inr hz)).elim
  · rintro (hy | hy)
    · obtain ⟨u, ⟨-, hu⟩, hyu⟩ := mem_iUnion₂.mp hy
      exact hu hyu
    · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hy
      exact hyD s hs hys

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualLocalSide.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualForeignVertex.lean ======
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
theorem Section34NormalPlus.residual_inter_vertexBallImage_eq_empty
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
    (hRH : R ⊆ H t.1) {w' : Section34VertexIndex 𝒦 𝒦'}
    (hw' : ¬ Section34Incident w'.1 t.1) :
    R ∩ section34VertexBallImage src f₁ w' = ∅ := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  obtain ⟨-, -, -, hext, -, -, -, -, -, -, -, -, hfbl, -⟩ := id hdata
  have hDfbl : ∀ s, tgtD s ⊆ fbl s := fun s =>
    (hdisk.2.1 s).trans (hfbl s).boundary_subset
  have hRc : IsClosed R := hR.isCompact.isClosed
  have hVball : ∀ u, IsPLCellOn 3 (section34VertexBallImage src f₁ u)
      (frontier (section34VertexBallImage src f₁ u)) := by
    intro u
    have hu := hcut.isPLCellOn_vertexBallImage hf₁ u
    rwa [hu.boundary_eq_frontier] at hu
  have hVconn : ∀ u, IsConnected (interior (section34VertexBallImage src f₁ u)) := by
    intro u
    exact (hVball u).isConnected_of_sdiff_subset
      (by rw [(hVball u).sdiff_boundary_eq_interior]) interior_subset
  obtain ⟨hD1, -, -, -, -, -, -, hD8, -⟩ := hdisk
  have hDc : ∀ s, IsClosed (tgtD s) := fun s => (hD1 s).isCompact.isClosed
  have hnot : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      ¬ Section34Incident w'.1 s.1 := fun s hs hws =>
    hw' fun z hz => convexHull_min hs (convex_convexHull ℝ _) (hws hz)
  have hDV : ∀ s : Section34SimplexIndex 𝒦 3, Section34Incident s.1 t.1 →
      ∀ z ∈ section34VertexBallImage src f₁ w', z ∉ tgtD s := by
    intro s hs z hzV hzD
    have h0 : z ∈ tgtD s ∩ section34VertexBallImage src f₁ w' := ⟨hzD, hzV⟩
    rw [hD8 s w' (hnot s hs)] at h0
    exact h0
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp w'.2.2.1
  have hpw : p ∈ (w'.1 : Set Ea) := by
    rw [hp]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
  let y := h (𝒦'.map p)
  have hycore : y ∈ h '' simplexBody 𝒦' w'.1 :=
    ⟨𝒦'.map p, ⟨p, subset_convexHull ℝ _ hpw, rfl⟩, rfl⟩
  have hyint : y ∈ interior (section34VertexBallImage src f₁ w') := hext.2.1 w' hycore
  obtain ⟨O, hO⟩ : ∃ O : Set M₂,
      O = section34TetraObstacle (section34VertexBallImage src f₁) fbl t :=
    ⟨_, rfl⟩
  have hfrO : frontier R ⊆ O := by
    rw [hO]
    intro z hz
    rcases hfr hz with hz | hz
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      exact Or.inl (mem_iUnion₂.mpr ⟨⟨(t, u), hu⟩, rfl, hzu⟩)
    · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hz
      exact Or.inr (mem_iUnion₂.mpr ⟨s, hs, hDfbl s hzs⟩)
  have hfrHi : frontier R ⊆ interior (H t.1) := by
    rw [hO] at hfrO
    exact hfrO.trans (hext.1 t)
  have hboundary : Disjoint (frontier (H t.1)) R := by
    refine Set.disjoint_left.mpr fun z hzH hzR => ?_
    have hzfr : z ∈ frontier R :=
      ⟨subset_closure hzR, fun hzi => hzH.2 (interior_mono hRH hzi)⟩
    exact hzH.2 (hfrHi hzfr)
  have hyR : y ∉ R := by
    by_cases hyH : y ∈ H t.1
    · obtain ⟨hyO, q, hqC, hqH⟩ := hext.2.2 t w' hw' y hycore hyH
      rw [← hO] at hyO hqC
      have havoid : Disjoint (connectedComponentIn (H t.1 \ O) y) (frontier R) := by
        refine Set.disjoint_left.mpr fun z hz hzR => ?_
        exact (connectedComponentIn_subset (H t.1 \ O) y hz).2 (hfrO hzR)
      rcases DifferentialGeometry.Topology.subset_interior_or_subset_compl_of_disjoint_frontier
        hRc (isPreconnected_connectedComponentIn (F := H t.1 \ O) (x := y)) havoid
        with hsub | hsub
      · exact (Set.disjoint_left.mp hboundary hqH (interior_subset (hsub hqC))).elim
      · exact hsub (mem_connectedComponentIn ⟨hyH, hyO⟩)
    · exact fun hyr => hyH (hRH hyr)
  have hintV : interior (section34VertexBallImage src f₁ w') ⊆ Rᶜ := by
    have hdisj : Disjoint (interior (section34VertexBallImage src f₁ w'))
        (frontier R) := by
      refine Set.disjoint_left.mpr fun z hz hzR => ?_
      rcases hfr hzR with hz' | hz'
      · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz'
        have hne : w' ≠ u := by
          rintro rfl
          exact hw' hu
        exact Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hne) hz hzu
      · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hz'
        exact hDV s hs z (interior_subset hz) hzs
    rcases DifferentialGeometry.Topology.subset_interior_or_subset_compl_of_disjoint_frontier
      hRc
      (hVconn w').isPreconnected hdisj with hsub | hsub
    · exact absurd (interior_subset (hsub hyint)) hyR
    · exact hsub
  have hRVfr : ∀ z ∈ R, z ∈ section34VertexBallImage src f₁ w' → z ∈ frontier R := by
    intro z hzR hzV
    refine ⟨subset_closure hzR, fun hzi => ?_⟩
    have hzc : z ∈ closure (interior (section34VertexBallImage src f₁ w')) :=
      (hVball w').subset_closure_interior hzV
    obtain ⟨q, hqR, hqV⟩ := mem_closure_iff.mp hzc (interior R) isOpen_interior hzi
    exact hintV hqV (interior_subset hqR)
  refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  obtain ⟨hzR, hzV⟩ := hz
  rcases hfr (hRVfr z hzR hzV) with hz' | hz'
  · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz'
    have hne : u ≠ w' := by
      rintro rfl
      exact hw' hu
    have hzfr : z ∈ frontier (section34VertexBallImage src f₁ u) :=
      ⟨subset_closure hzu, fun hzi =>
        Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hne) hzi hzV⟩
    obtain ⟨U, hU, -, hUR⟩ := hdata.exists_mem_nhds_frontier_subset_residual hR hfr hint hDc
      (hVball u) (subset_iUnion₂_of_subset u hu subset_rfl) hzR hzfr
      (fun v hv hzv => by
        by_cases hvu : v = u
        · subst hvu
          exact subset_rfl
        · have hvw : v ≠ w' := by
            rintro rfl
            exact hw' hv
          have h0 : z ∈ section34VertexBallImage src f₁ v ∩
              section34VertexBallImage src f₁ u ∩
              section34VertexBallImage src f₁ w' := ⟨⟨hzv, hzu⟩, hzV⟩
          rw [hcut.vertexBallImage_inter_inter_eq_empty hf₁.injOn hvu hvw hne] at h0
          exact h0.elim)
      (fun s hs => hDV s hs z hzV)
    have hzc : z ∈ closure (interior (section34VertexBallImage src f₁ w')) :=
      (hVball w').subset_closure_interior hzV
    obtain ⟨q, hqU, hqV⟩ := mem_closure_iff_nhds.mp hzc U hU
    have hqu : q ∉ section34VertexBallImage src f₁ u := fun hqu =>
      Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hne.symm) hqV hqu
    exact hintV hqV (interior_subset (hUR ⟨hqU, hqu⟩))
  · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.mp hz'
    exact hDV s hs z hzV hzs

omit [FiniteDimensional ℝ Ea] [MetricSpace M₂] [ChartedSpace E3 M₂] in
theorem Section34CutFrame.residual_inter_splitDiskImage_eq_empty
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : InjOn f₁ (section34CutNeighborhood src))
    {t : Section34SimplexIndex 𝒦 4} {R : Set M₂}
    (h7 : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 t.1 →
      R ∩ section34VertexBallImage src f₁ w = ∅)
    {e : Section34EdgeIndex 𝒦 𝒦'} (he : ¬ Section34Incident e.1 t.1) :
    R ∩ section34SplitDiskImage src f₁ e = ∅ := by
  obtain ⟨a, b, -, habe, hE⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  rw [hE]
  by_cases ha : Section34Incident a.1 t.1
  · by_cases hb : Section34Incident b.1 t.1
    · refine absurd ?_ he
      change (e.1 : Set Ea) ⊆ _
      rw [habe]
      exact union_subset ha hb
    · exact subset_eq_empty (inter_subset_inter_right _ inter_subset_right) (h7 b hb)
  · exact subset_eq_empty (inter_subset_inter_right _ inter_subset_left) (h7 a ha)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ResidualForeignVertex.lean ======
