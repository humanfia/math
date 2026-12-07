-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ModelCurveCrossingDiskInterior.lean, DifferentialGeometry/Topology/PiecewiseLinear/OutermostCircleCrosscutTopology.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicSeparatingReturn.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CurveCrossingCellInterior
import Submission.DG.Topology.PiecewiseLinear.PLModelIntersection
import Submission.DG.Topology.PiecewiseLinear.CircleComplementaryArc
import Submission.DG.Topology.PiecewiseLinear.OutermostCircleCrosscut
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicMeridianSystem
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicTraceCrossing
import Submission.DG.Topology.PiecewiseLinear.Section34IntrinsicTraceLocalization
import Submission.DG.Topology.PiecewiseLinear.Section34MouthConnectivity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ModelCurveCrossingDiskInterior.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  {P : Set E3} {u : E3 → M}

theorem IsPLHomeomorphInto.closure_image_of_isCompact
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P) {A : Set E3} (hAP : A ⊆ P) :
    closure (u '' A) = u '' closure A := by
  have hcl : closure A ⊆ P := closure_minimal hAP hP.isClosed
  have hclosed : IsClosed (u '' closure A) :=
    ((hP.of_isClosed_subset isClosed_closure hcl).image_of_continuousOn
      (hu.continuousOn.mono hcl)).isClosed
  exact subset_antisymm (closure_minimal (image_mono subset_closure) hclosed)
    (ContinuousOn.image_closure (hu.continuousOn.mono hcl))

theorem IsPLHomeomorphInto.eventually_mem_image_iff_of_isCompact
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P)
    {A B : Set E3} (hAP : A ⊆ P) (hBP : B ⊆ P) {x : E3} (hxP : x ∈ P)
    (hlocal : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ B) :
    ∀ᶠ y in 𝓝 (u x), y ∈ u '' A ↔ y ∈ u '' B := by
  obtain ⟨O, hOO, hO, hxO⟩ := _root_.mem_nhds_iff.mp hlocal
  have hclosed : IsClosed (u '' (P \ O)) :=
    ((hP.diff hO).image_of_continuousOn (hu.continuousOn.mono sdiff_subset)).isClosed
  have hxout : u x ∉ u '' (P \ O) := by
    rintro ⟨z, hz, hzx⟩
    exact hz.2 (hu.injOn hz.1 hxP hzx ▸ hxO)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hxout] with y hy
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzO : z ∈ O := by
      by_contra hzO
      exact hy ⟨z, ⟨hAP hz, hzO⟩, rfl⟩
    exact ⟨z, (hOO hzO).mp hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hzO : z ∈ O := by
      by_contra hzO
      exact hy ⟨z, ⟨hBP hz, hzO⟩, rfl⟩
    exact ⟨z, (hOO hzO).mpr hz, rfl⟩

theorem HasPLCurveCrossingOnAt.mem_closure_inter_model_diskInterior_in_chart
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P)
    {S A B D : Set E3} (hSP : S ⊆ P) (hAP : A ⊆ P) (hBP : B ⊆ P)
    {x : E3} (hxP : x ∈ P) (c : OpenPartialHomeomorph M E3) (hxc : u x ∈ c.source)
    (hc : HasPLCurveCrossingOnAt (c '' ((u '' S) ∩ c.source))
      (c '' ((u '' A) ∩ c.source)) (c '' ((u '' B) ∩ c.source)) (c (u x)))
    {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDS : D ⊆ S)
    (hboundary : ∀ᶠ y in 𝓝 x, y ∈ q '' stdSimplexBoundary 2 ↔ y ∈ B) :
    x ∈ closure (A ∩ (D \ q '' stdSimplexBoundary 2)) := by
  have hDP : D ⊆ P := hDS.trans hSP
  have hDbD : q '' stdSimplexBoundary 2 ⊆ D := by
    rw [← hq.image_eq]
    exact image_mono fun z hz => hz.1
  have hcell : IsPLCellOn 2 (u '' D) (u '' (q '' stdSimplexBoundary 2)) :=
    ⟨D, q, u, hq, hu.mono_of_polyhedron (IsPLBall.isPolyhedron ⟨q, hq⟩) hDP, rfl, rfl⟩
  have hlocal := hu.eventually_mem_image_iff_of_isCompact hP (hDbD.trans hDP) hBP hxP hboundary
  have hacc := HasPLCurveCrossingOnAt.mem_closure_inter_cellInterior_in_chart c hxc hc
    hcell (image_mono hDS) hlocal
  have himage : u '' (A ∩ (D \ q '' stdSimplexBoundary 2)) =
      (u '' A) ∩ ((u '' D) \ u '' (q '' stdSimplexBoundary 2)) := by
    rw [hu.injOn.image_inter hAP (sdiff_subset.trans hDP),
      (hu.injOn.mono hDP).image_sdiff_subset hDbD]
  have hsub : A ∩ (D \ q '' stdSimplexBoundary 2) ⊆ P := inter_subset_left.trans hAP
  rw [← himage, hu.closure_image_of_isCompact hP hsub] at hacc
  obtain ⟨z, hz, hzx⟩ := hacc
  have hzP : z ∈ P := closure_minimal hsub hP.isClosed hz
  exact hu.injOn hzP hxP hzx ▸ hz

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ModelCurveCrossingDiskInterior.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/OutermostCircleCrosscutTopology.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.eventually_mem_arc_iff {J B : Set E} (hJ : IsPLSphere 1 J)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) B) (hBJ : B ⊆ J)
    {x : E} (hx : x ∈ B \ {η 0, η 1}) :
    ∀ᶠ y in 𝓝 x, y ∈ B ↔ y ∈ J := by
  obtain ⟨R, δ, hδ, -, -, hBR, hmeet⟩ :=
    exists_complementary_arc_of_isPLSphere_one hJ hη hBJ
  have hRball : IsPLBall 1 R :=
    (isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hδ
  have hR : IsClosed R := hRball.isPolyhedron.isClosed
  have hxR : x ∉ R := fun h => hx.2 (hmeet.subset ⟨hx.1, h⟩)
  filter_upwards [hR.isOpen_compl.mem_nhds hxR] with y hy
  exact ⟨fun h => hBJ h, fun h => (hBR.symm.subset h).resolve_right hy⟩

theorem exists_boundary_arc_avoiding_disjoint_circles_of_disk_accumulation
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hL : IsCombinatorialManifold 2 L)
    {D J : Set E} {q : (Fin 3 → ℝ) → E} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDJ : q '' stdSimplexBoundary 2 = J) (hDL : D ⊆ L.space) (hJ : IsPLSphere 1 J)
    {ι : Type*} {F : ι → Set E} (hF : ∀ i, IsPLSphere 1 (F i)) (hFL : ∀ i, F i ⊆ L.space)
    (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    (hfinite : (J ∩ ⋃ i, F i).Finite) (hno : ∀ i, ¬ F i ⊆ D)
    (hacc : ∀ i, ∀ x ∈ J ∩ F i, ∀ (Q : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q → Q ⊆ L.space →
      (∀ᶠ y in 𝓝 x, y ∈ r '' stdSimplexBoundary 2 ↔ y ∈ J) →
      x ∈ closure (F i ∩ (Q \ r '' stdSimplexBoundary 2)))
    (hmeet : (J ∩ ⋃ i, F i).Nonempty) :
    ∃ (i : ι) (B : Set E) (η : ℝ → E), IsPLHomeomorphOn η (Icc 0 1) B ∧
      B ⊆ J ∧ ({η 0, η 1} : Set E) ⊆ F i ∧ B ∩ (⋃ j, F j) = {η 0, η 1} := by
  obtain ⟨p, hpJ, hpF⟩ := hmeet
  obtain ⟨i₀, hpi₀⟩ := mem_iUnion.mp hpF
  have hcl := hacc i₀ p ⟨hpJ, hpi₀⟩ D q hq hDL
    (Filter.Eventually.of_forall fun _ => by rw [hDJ])
  rw [hDJ] at hcl
  have hnon : (F i₀ ∩ (D \ J)).Nonempty := by
    by_contra hnon
    rw [Set.not_nonempty_iff_eq_empty.mp hnon, closure_empty] at hcl
    exact hcl
  obtain ⟨x, hxF, hxD, hxJ⟩ := hnon
  have hDclosed := (show IsPLBall 2 D from ⟨q, hq⟩).isPolyhedron.isClosed
  have hboundary := (hL.inter_closure_sdiff_disk L hq hDL).trans hDJ
  obtain ⟨A₀, α₀, hα₀, hA₀F, hxA₀, hα₀0, hα₀1⟩ :=
    exists_arc_through_point_with_endpoints_outside (hF i₀) hDclosed (hno i₀) hxF
  have hA₀fin : (A₀ ∩ J).Finite := hfinite.subset fun y hy =>
    ⟨hy.2, mem_iUnion.mpr ⟨i₀, hA₀F hy.1⟩⟩
  obtain ⟨A, α, hα, hAA₀, hα0J, hα1J, hAJ, -, -⟩ :=
    exists_crossing_subarc_of_finite_boundary_intersection hα₀ (hA₀F.trans (hFL i₀))
      hDclosed hboundary hA₀fin (Or.inr hα₀0) (Or.inr hα₀1) ⟨hxA₀, hxD, hxJ⟩
  have hAD : A ⊆ D := fun y hy => (hAA₀ hy).2
  have hAF : A ⊆ F i₀ := fun y hy => hA₀F (hAA₀ hy).1
  obtain ⟨D₀, _, R₀, _, q₀, _, δ₀, _, hq₀, _, hδ₀, _, hδ₀0, hδ₀1, _, _,
      hDunion, _, hq₀A, _, hD₀J, _, hRunion, _⟩ :=
    exists_disk_pair_with_boundary_arcs_of_proper_arc hq hα hAD (by rw [hDJ]; exact hAJ)
  have hD₀D : D₀ ⊆ D := subset_union_left.trans hDunion.subset
  have hR₀J : R₀ ⊆ J := subset_union_left.trans (hRunion.trans hDJ).subset
  have hAR₀ : A ∩ R₀ = {α 0, α 1} := by
    apply Subset.antisymm
    · exact fun y hy => hAJ.subset ⟨hy.1, hR₀J hy.2⟩
    · intro y hy
      have hyR : y ∈ R₀ := by
        rw [← hδ₀0, ← hδ₀1] at hy
        exact (pair_subset (hδ₀.bijOn.mapsTo (by norm_num))
          (hδ₀.bijOn.mapsTo (by norm_num))) hy
      exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
        (hα.bijOn.mapsTo (by norm_num))) hy, hyR⟩
  obtain ⟨i, A', B, D', q', β, η, hβ, hη, hη0, hη1, hA'F, hBR₀, hA'B,
      hq', hD'D₀, _, hq'B, hclean⟩ :=
    exists_innermost_disk_with_boundary_subarc L hL hq₀ (hD₀D.trans hDL)
      hα hδ₀ hδ₀0 hδ₀1 hAR₀ hq₀A hF hFL hdis
      (hfinite.subset fun y hy => ⟨hR₀J hy.1, hy.2⟩)
      (fun j hj => hno j (hj.trans hD₀D)) i₀ hAF
  have hBJ : B ⊆ J := hBR₀.trans hR₀J
  have hends : ({η 0, η 1} : Set E) ⊆ F i := by
    rw [hη0, hη1]
    exact (pair_subset (hβ.bijOn.mapsTo (by norm_num))
      (hβ.bijOn.mapsTo (by norm_num))).trans hA'F
  refine ⟨i, B, η, hη, hBJ, hends, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hyB, hyF⟩
    by_contra hyends
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyF
    have hyA' : y ∉ A' := by
      intro hy
      exact hyends (by simpa only [hη0, hη1] using hA'B.subset ⟨hy, hyB⟩)
    have hlocB := hJ.eventually_mem_arc_iff hη hBJ ⟨hyB, hyends⟩
    have hclosedA' := ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn
      hβ).isPolyhedron.isClosed
    have hlocbd : ∀ᶠ z in 𝓝 y, z ∈ q' '' stdSimplexBoundary 2 ↔ z ∈ J := by
      filter_upwards [hclosedA'.isOpen_compl.mem_nhds hyA', hlocB] with z hz hzB
      rw [hq'B]
      exact (or_iff_right hz).trans hzB
    have hcy := hacc j y ⟨hBJ hyB, hyj⟩ D' q' hq'
      ((hD'D₀.trans hD₀D).trans hDL) hlocbd
    rw [hq'B, (hclean j).symm.inter_eq, closure_empty] at hcy
    exact hcy
  · intro y hy
    exact ⟨(pair_subset (hη.bijOn.mapsTo (by norm_num))
      (hη.bijOn.mapsTo (by norm_num))) hy, mem_iUnion.mpr ⟨i, hends hy⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/OutermostCircleCrosscutTopology.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicSeparatingReturn.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U W : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ h : M₁ → M₂}
  {η : M₁ → ℝ} {H : Finset Ea → Set M₂} {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea}
  {fbl fblBd : Section34SimplexIndex 𝒦 3 → Set M₂}

open Classical in
theorem exists_section34_vertex_circle_or_return_arc_of_model_disk
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hgraph : Section34GraphFrame U W h η H 𝒦 𝒦' src cr f₁)
    (hinv : Section34FaceBallInvariants 𝒦 𝒦' h H (section34VertexBallImage src f₁)
      (section34SplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34SimplexIndex 𝒦 3) {P J Δ : Set E3} {u : E3 → M₂}
    (hP : IsCombinatorialSolidTorus P) (hu : IsPLHomeomorphInto 3 u P)
    (hUP : u '' P = section34FaceTorus (section34VertexBallImage src f₁) s)
    (hfront : u '' frontier P =
      frontier (section34FaceTorus (section34VertexBallImage src f₁) s))
    (hJ : IsPLSphere 1 J) (hJF : J ⊆ u ⁻¹' fblBd s)
    {q : (Fin 3 → ℝ) → E3} (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hqJ : q '' stdSimplexBoundary 2 = J) (hΔP : Δ ⊆ frontier P) :
    (∃ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 ∧
      u '' J ⊆ section34VertexBallImage src f₁ w) ∨
    ∃ (w : Section34VertexIndex 𝒦 𝒦') (e : Section34EdgeIndex 𝒦 𝒦')
      (B : Set E3) (β : ℝ → E3), Section34Incident w.1 s.1 ∧
      IsPLHomeomorphOn β (Icc 0 1) B ∧ B ⊆ J ∧
      B ⊆ u ⁻¹' section34VertexBallImage srcBd f₁ w ∧
      ({β 0, β 1} : Set E3) ⊆ u ⁻¹' section34SplitDiskImage srcBd f₁ e ∧
      B ∩ u ⁻¹' (⋃ d, section34SplitDiskImage src f₁ d) = {β 0, β 1} := by
  have hf₁ := hgraph.2.2.1
  have hfrP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  have hJΔ : J ⊆ Δ := by
    rw [← hqJ, ← hq.image_eq]
    exact image_mono fun x hx => hx.1
  have hJfr : J ⊆ frontier P := hJΔ.trans hΔP
  have hJP : J ⊆ P := hJfr.trans hfrP
  have hactual : u '' J ⊆ fblBd s ∩ frontier (⋃ v, section34VertexBallImage src f₁ v) := by
    rintro _ ⟨x, hx, rfl⟩
    apply (section34Trace_eq_inter_frontier_faceTorus hcut hf₁ hinv s).symm.subset
    exact ⟨hJF hx, hfront.subset ⟨x, hJfr hx, rfl⟩⟩
  have hJactual : IsPolyhedralSphere (n := 3) 1 (u '' J) :=
    hJ.isPolyhedralSphere_image_of_maximalAtlas_cover hu hJP (by
      intro y hy
      obtain ⟨c, hc, hyc, -⟩ := hinv.2.2.2.2.1 s y (hactual hy)
      exact ⟨c, hc, hyc⟩)
  let g := Function.invFunOn u P
  have hleft : LeftInvOn g u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn g u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  let I := {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1}
  let G : I → Set E3 := fun e => g '' section34SplitDiskImage srcBd f₁ e.1
  have hmer := fun e : I => hcut.intrinsic_splitDisk_meridian hf₁ s hu hUP e.1 e.2
  have hG : ∀ i, IsPLSphere 1 (G i) := by
    intro i
    obtain ⟨r, hr, hrG⟩ := (hmer i).1
    rw [show G i = r '' stdSimplexBoundary 2 from hrG]
    exact hr.isPLSphere_image_stdSimplexBoundary
  have hGfr : ∀ i, G i ⊆ frontier P :=
    fun i x hx => (((hmer i).2.2.1).symm.subset hx).1
  have hGP : ∀ i, G i ⊆ P := fun i => (hGfr i).trans hfrP
  have hEUP (i : I) : section34SplitDiskImage srcBd f₁ i.1 ⊆ u '' P := by
    rw [hUP]
    exact (hcut.isPLCellOn_splitDiskImage hf₁ i.1).boundary_subset.trans
      (hcut.splitDiskImage_subset_faceTorus hf₁ s i.1 i.2)
  have hGimage : ∀ i, u '' G i = section34SplitDiskImage srcBd f₁ i.1 := by
    intro i
    change u '' (g '' section34SplitDiskImage srcBd f₁ i.1) = _
    rw [image_image]
    calc
      (u ∘ g) '' section34SplitDiskImage srcBd f₁ i.1 =
          id '' section34SplitDiskImage srcBd f₁ i.1 :=
        image_congr fun y hy => hright (hEUP i hy)
      _ = _ := image_id _
  have hinc : ∀ x ∈ J, ∀ e : Section34EdgeIndex 𝒦 𝒦',
      u x ∈ section34SplitDiskImage src f₁ e → Section34Incident e.1 s.1 := by
    intro x hx e hxe
    by_contra he
    exact disjoint_left.mp (hinv.disjoint_splitDiskImage_of_not_incident hcut hf₁ s e he)
      ((hinv.1 s).boundary_subset (hJF hx)) hxe
  have hγ : ∀ x ∈ J, ∀ e : Section34EdgeIndex 𝒦 𝒦',
      (he : Section34Incident e.1 s.1) → u x ∈ section34SplitDiskImage src f₁ e →
      x ∈ G ⟨e, he⟩ := by
    intro x hx e he hxe
    exact ((hmer ⟨e, he⟩).2.2.1).subset
      ⟨hJfr hx, u x, hxe, hleft (hJP hx)⟩
  by_cases hmeet : (J ∩ ⋃ i, G i).Nonempty
  · right
    have hno : ∀ i, ¬ G i ⊆ Δ := by
      intro i hi
      obtain ⟨D, r, hr, hDΔ, hrG⟩ := hq.exists_disk_subset_of_circle_subset (hG i) hi
      exact (hmer i).2.2.2.2.2 ⟨D, r, hr, hDΔ.trans hΔP, hrG.symm⟩
    have hGdis : Pairwise fun i j => Disjoint (G i) (G j) := by
      intro i j hij
      apply disjoint_left.mpr
      intro x hxi hxj
      have hne : i.1 ≠ j.1 := fun heq => hij (Subtype.ext heq)
      exact disjoint_left.mp (hcut.disjoint_splitDiskImage hf₁.injOn hne)
        ((hcut.isPLCellOn_splitDiskImage hf₁ i.1).boundary_subset
          ((hGimage i).subset ⟨x, hxi, rfl⟩))
        ((hcut.isPLCellOn_splitDiskImage hf₁ j.1).boundary_subset
          ((hGimage j).subset ⟨x, hxj, rfl⟩))
    have hfinite := hinv.2.2.2.2.2.2.2.1 s
    have hfin : (J ∩ ⋃ i, G i).Finite := by
      apply Set.Finite.of_finite_image (f := u) (hfinite.subset ?_)
        (hu.injOn.mono (inter_subset_left.trans hJP))
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx.2
      exact ⟨hJF hx.1, mem_iUnion.mpr ⟨i.1, (hGimage i).subset ⟨x, hxi, rfl⟩⟩⟩
    obtain ⟨L, hLfin, hL, -, hLfr⟩ := hP.isPLTorus_frontier.exists_combinatorial_triangulation
    let _ : Finite L.faces := hLfin.to_subtype
    have hacc : ∀ i, ∀ x ∈ J ∩ G i, ∀ (D : Set E3) (r : (Fin 3 → ℝ) → E3),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D → D ⊆ L.space →
        (∀ᶠ y in 𝓝 x, y ∈ r '' stdSimplexBoundary 2 ↔ y ∈ J) →
        x ∈ closure (G i ∩ (D \ r '' stdSimplexBoundary 2)) := by
      intro i x hx D r hr hDL hlocal
      obtain ⟨c, -, hxc, hc⟩ := hinv.curve_crossing_face_torus_in_chart hcut hgraph s
        hJactual hactual i.1 ⟨⟨x, hx.1, rfl⟩, (hGimage i).subset ⟨x, hx.2, rfl⟩⟩
      have hc' : HasPLCurveCrossingOnAt (c '' ((u '' frontier P) ∩ c.source))
          (c '' ((u '' G i) ∩ c.source)) (c '' ((u '' J) ∩ c.source)) (c (u x)) := by
        rw [hfront, hGimage]
        exact hc.swap
      exact HasPLCurveCrossingOnAt.mem_closure_inter_model_diskInterior_in_chart hu
        hP.isPolyhedron.isCompact hfrP (hGP i) hJP (hJP hx.1) c hxc hc' hr
          (hDL.trans hLfr.subset) hlocal
    obtain ⟨i, B, β, hβ, hBJ, hends, hBG⟩ :=
      exists_boundary_arc_avoiding_disjoint_circles_of_disk_accumulation L hL hq hqJ
        (hΔP.trans hLfr.symm.subset) hJ hG
        (fun i => (hGfr i).trans hLfr.symm.subset) hGdis hfin hno hacc hmeet
    have hBE : B ∩ u ⁻¹' (⋃ e, section34SplitDiskImage src f₁ e) = {β 0, β 1} := by
      apply Subset.antisymm
      · rintro x ⟨hxB, hxE⟩
        obtain ⟨e, hxe⟩ := mem_iUnion.mp hxE
        exact hBG.subset ⟨hxB, mem_iUnion.mpr
          ⟨⟨e, hinc x (hBJ hxB) e hxe⟩, hγ x (hBJ hxB) e (hinc x (hBJ hxB) e hxe) hxe⟩⟩
      · intro x hx
        exact ⟨(pair_subset (hβ.bijOn.mapsTo (by norm_num))
          (hβ.bijOn.mapsTo (by norm_num))) hx,
          mem_iUnion.mpr ⟨i.1, (hcut.isPLCellOn_splitDiskImage hf₁ i.1).boundary_subset
            ((hGimage i).subset ⟨x, hends hx, rfl⟩)⟩⟩
    obtain ⟨w, hws, hw⟩ := hcut.exists_vertex_boundary_of_model_arc_avoiding_split_disks
      hf₁ s hu hUP hβ (hBJ.trans hJP)
      (fun x hx => (hactual ⟨x, hBJ hx, rfl⟩).2) (by
        intro e
        apply disjoint_left.mpr
        rintro x ⟨hxB, hxends⟩ hxe
        exact hxends (hBE.subset ⟨hxB, mem_iUnion.mpr ⟨e, hxe⟩⟩))
    exact ⟨w, i.1, B, β, hws, hβ, hBJ, hw,
      fun x hx => (hGimage i).subset ⟨x, hends hx, rfl⟩, hBE⟩
  · left
    have hJE : ∀ e : Section34EdgeIndex 𝒦 𝒦',
        Disjoint (u '' J) (section34SplitDiskImage src f₁ e) := by
      intro e
      apply disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ hxe
      exact hmeet ⟨x, hx, mem_iUnion.mpr
        ⟨⟨e, hinc x hx e hxe⟩, hγ x hx e (hinc x hx e hxe) hxe⟩⟩
    exact hcut.exists_vertex_ball_of_connected_subset_faceTorus hf₁ s hJactual.isConnected
      ((image_mono hJP).trans hUP.subset) hJE

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34IntrinsicSeparatingReturn.lean ======
