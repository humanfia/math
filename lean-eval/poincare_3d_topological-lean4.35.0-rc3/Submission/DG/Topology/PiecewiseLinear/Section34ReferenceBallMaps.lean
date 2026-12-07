-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/MarkedSphereFamilyMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryMarkedMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ReferenceSphereMaps.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ReferenceBallMaps.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.HoledSphereClosed
import Submission.DG.Topology.PiecewiseLinear.LocallyFinitePLHomeomorphGluing
import Submission.DG.Topology.PiecewiseLinear.BallPairRelativeGluing
import Submission.DG.Topology.PiecewiseLinear.Section34BoundaryDiskFamilies
import Submission.DG.Topology.PiecewiseLinear.CompactEmbeddingApproximation
import Submission.DG.Topology.PiecewiseLinear.Section34VertexIncidentEdge
import Submission.DG.Topology.PiecewiseLinear.Section34IncidentEdgeFinite

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedSphereFamilyMap.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

open Classical in
theorem IsPLSphere.exists_isPLHomeomorphOn_disk_family
    {ι : Type*} [Finite ι] {S : Set E} {S' : Set F}
    (hS : IsPLSphere 2 S) (hS' : IsPLSphere 2 S')
    {D : ι → Set E} {D' : ι → Set F}
    {q : ι → (Fin 3 → ℝ) → E} {q' : ι → (Fin 3 → ℝ) → F}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hq' : ∀ i, IsPLHomeomorphOn (q' i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D' i))
    (hDS : ∀ i, D i ⊆ S) (hD'S' : ∀ i, D' i ⊆ S')
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hdis' : Pairwise fun i j => Disjoint (D' i) (D' j))
    (i₀ : ι) :
    ∃ G : E → F, IsPLHomeomorphOn G S S' ∧ ∀ i, G '' D i = D' i := by
  classical
  let J : ι → Set E := fun i => q i '' stdSimplexBoundary 2
  let J' : ι → Set F := fun i => q' i '' stdSimplexBoundary 2
  let R : Set E := S \ ⋃ i, (D i \ J i)
  let R' : Set F := S' \ ⋃ i, (D' i \ J' i)
  have hJsub : ∀ i, J i ⊆ D i := by
    intro i
    rintro _ ⟨z, hz, rfl⟩
    exact (hq i).bijOn.mapsTo hz.1
  have hJ'sub : ∀ i, J' i ⊆ D' i := by
    intro i
    rintro _ ⟨z, hz, rfl⟩
    exact (hq' i).bijOn.mapsTo hz.1
  have hJpoly : ∀ i, IsPolyhedron (J i) := fun i =>
    ((hq i).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
  have hJ'spoly : ∀ i, IsPolyhedron (J' i) := fun i =>
    ((hq' i).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
  have hJR : ∀ i, J i ⊆ R := by
    intro i x hx
    refine ⟨hDS i (hJsub i hx), ?_⟩
    intro hxhole
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxhole
    by_cases hij : j = i
    · subst j
      exact hxj.2 hx
    · exact disjoint_left.mp (hdis hij) hxj.1 (hJsub i hx)
  have hJ'R' : ∀ i, J' i ⊆ R' := by
    intro i x hx
    refine ⟨hD'S' i (hJ'sub i hx), ?_⟩
    intro hxhole
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxhole
    by_cases hij : j = i
    · subst j
      exact hxj.2 hx
    · exact disjoint_left.mp (hdis' hij) hxj.1 (hJ'sub i hx)
  have hRDi : ∀ i, R ∩ D i = J i := by
    intro i
    apply Subset.antisymm
    · intro x hx
      by_contra hxJ
      exact hx.1.2 (mem_iUnion.mpr ⟨i, hx.2, hxJ⟩)
    · intro x hx
      exact ⟨hJR i hx, hJsub i hx⟩
  have hR'D'i : ∀ i, R' ∩ D' i = J' i := by
    intro i
    apply Subset.antisymm
    · intro x hx
      by_contra hxJ
      exact hx.1.2 (mem_iUnion.mpr ⟨i, hx.2, hxJ⟩)
    · intro x hx
      exact ⟨hJ'R' i hx, hJ'sub i hx⟩
  have hRclosed : IsClosed R := hS.isClosed_holed_disk_family hq hDS hdis i₀
  have hR'closed : IsClosed R' := hS'.isClosed_holed_disk_family hq' hD'S' hdis' i₀
  obtain ⟨φ, hφ⟩ :=
    (hq i₀).isPLSphere_image_stdSimplexBoundary.exists_isPLHomeomorphOn
      (hq' i₀).isPLSphere_image_stdSimplexBoundary
  obtain ⟨G₀, hG₀, -, hG₀J, -⟩ :=
    hS.exists_isPLHomeomorphOn_holed hS' hq hq' hDS hD'S' hdis hdis' i₀ hφ
  have hG₀Ji : ∀ i, IsPLHomeomorphOn G₀ (J i) (J' i) := by
    intro i
    have h := hG₀.restrict (hJpoly i) (hJR i)
    rwa [hG₀J i] at h
  choose f hf hfeq using fun i =>
    exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary (hq i) (hq' i) (hG₀Ji i)
  have hbase : ∀ i, EqOn G₀ (f i) (R ∩ D i) := by
    intro i
    rw [hRDi i]
    exact (hfeq i).symm
  have hbaseMeet : ∀ i, G₀ '' (R ∩ D i) = R' ∩ D' i := by
    intro i
    rw [hRDi i, hR'D'i i]
    exact hG₀J i
  have hcompat : ∀ i j, EqOn (f i) (f j) (D i ∩ D j) := by
    intro i j
    by_cases hij : i = j
    · subst j
      exact fun _ _ => rfl
    · intro x hx
      exact (disjoint_left.mp (hdis hij) hx.1 hx.2).elim
  have hmeet : ∀ i j, f i '' (D i ∩ D j) = D' i ∩ D' j := by
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [inter_self] using (hf i).bijOn.image_eq
    · rw [Set.disjoint_iff_inter_eq_empty.mp (hdis hij), image_empty,
        Set.disjoint_iff_inter_eq_empty.mp (hdis' hij)]
  have hcover : R ∪ ⋃ i, D i = S := by
    apply Subset.antisymm
    · exact union_subset (fun _ hx => hx.1) (iUnion_subset hDS)
    · intro x hx
      by_cases hD : ∃ i, x ∈ D i
      · exact Or.inr (mem_iUnion.mpr hD)
      · refine Or.inl ⟨hx, ?_⟩
        intro hxhole
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hxhole
        exact hD ⟨i, hxi.1⟩
  have hcover' : R' ∪ ⋃ i, D' i = S' := by
    apply Subset.antisymm
    · exact union_subset (fun _ hx => hx.1) (iUnion_subset hD'S')
    · intro x hx
      by_cases hD : ∃ i, x ∈ D' i
      · exact Or.inr (mem_iUnion.mpr hD)
      · refine Or.inl ⟨hx, ?_⟩
        intro hxhole
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hxhole
        exact hD ⟨i, hxi.1⟩
  have hlocal : ∀ x ∈ S, ∃ V ∈ 𝓝 x, {i | (D i ∩ V).Nonempty}.Finite := by
    intro x _
    exact ⟨univ, Filter.univ_mem, Set.toFinite _⟩
  have hlocal' : ∀ x ∈ S', ∃ V ∈ 𝓝 x, {i | (D' i ∩ V).Nonempty}.Finite := by
    intro x _
    exact ⟨univ, Filter.univ_mem, Set.toFinite _⟩
  obtain ⟨G, hG, -, hGD⟩ :=
    exists_isPLHomeomorphOn_union_of_locallyFinite_pieces
      hRclosed hR'closed (fun i => (IsPLBall.isPolyhedron ⟨q i, hq i⟩).isClosed)
      (fun i => (IsPLBall.isPolyhedron ⟨q' i, hq' i⟩).isClosed)
      hG₀ hf hbase hbaseMeet hcompat hmeet hcover hcover' hlocal hlocal'
  exact ⟨G, hG, fun i => (hGD i).2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedSphereFamilyMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryMarkedMap.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E3 M₁]
  [TopologicalSpace M₂] [T2Space M₂] [ChartedSpace E3 M₂]
  [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]

open Classical in
theorem exists_isPLHomeomorphInto_boundary_disk_family
    {ι : Type*} [Finite ι]
    {P PB : Set M₁} {Q QB : Set M₂}
    (hP : IsPLCellOn 3 P PB) (hQ : IsPLCellOn 3 Q QB)
    {D J : ι → Set M₁} {D' J' : ι → Set M₂}
    (hD : ∀ i, IsPLCellOn 2 (D i) (J i))
    (hD' : ∀ i, IsPLCellOn 2 (D' i) (J' i))
    (hDP : ∀ i, D i ⊆ PB) (hD'Q : ∀ i, D' i ⊆ QB)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hdis' : Pairwise fun i j => Disjoint (D' i) (D' j))
    (i₀ : ι) :
    ∃ f : M₁ → M₂, IsPLHomeomorphInto 3 f PB ∧
      f '' PB = QB ∧ ∀ i, f '' D i = D' i := by
  classical
  obtain ⟨A, r, u, hr, hu, rfl, rfl⟩ := hP
  obtain ⟨B, s, v, hs, hv, rfl, rfl⟩ := hQ
  have hA : IsPLBall 3 A := ⟨r, hr⟩
  have hB : IsPLBall 3 B := ⟨s, hs⟩
  have hAfr : r '' stdSimplexBoundary 3 = frontier A :=
    hr.image_stdSimplexBoundary_eq_frontier
  have hBfr : s '' stdSimplexBoundary 3 = frontier B :=
    hs.image_stdSimplexBoundary_eq_frontier
  have hAfrA : frontier A ⊆ A := hA.isPolyhedron.isClosed.frontier_subset
  have hBfrB : frontier B ⊆ B := hB.isPolyhedron.isClosed.frontier_subset
  let DA : ι → Set E3 := fun i => Function.invFunOn u A '' D i
  let DB : ι → Set E3 := fun i => Function.invFunOn v B '' D' i
  have hDA : ∀ i, D i ⊆ u '' A := fun i =>
    (hDP i).trans (by rw [hAfr]; exact image_mono hAfrA)
  have hDB : ∀ i, D' i ⊆ v '' B := fun i =>
    (hD'Q i).trans (by rw [hBfr]; exact image_mono hBfrB)
  have hDAfr : ∀ i, DA i ⊆ frontier A := by
    intro i
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier A := by
      rw [← hAfr]
      exact hDP i hx
    rw [hu.injOn.leftInvOn_invFunOn (hAfrA hz)]
    exact hz
  have hDBfr : ∀ i, DB i ⊆ frontier B := by
    intro i
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ v '' frontier B := by
      rw [← hBfr]
      exact hD'Q i hx
    rw [hv.injOn.leftInvOn_invFunOn (hBfrB hz)]
    exact hz
  have hDAdis : Pairwise fun i j => Disjoint (DA i) (DA j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hx' := hu.injOn.bijOn_image.invOn_invFunOn.2 (hDA i hx)
    have hy' := hu.injOn.bijOn_image.invOn_invFunOn.2 (hDA j hy)
    have hxy : x = y := by rw [← hx', ← hy', hyx]
    exact disjoint_left.mp (hdis hij) hx (hxy ▸ hy)
  have hDBdis : Pairwise fun i j => Disjoint (DB i) (DB j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hx' := hv.injOn.bijOn_image.invOn_invFunOn.2 (hDB i hx)
    have hy' := hv.injOn.bijOn_image.invOn_invFunOn.2 (hDB j hy)
    have hxy : x = y := by rw [← hx', ← hy', hyx]
    exact disjoint_left.mp (hdis' hij) hx (hxy ▸ hy)
  have hqExists : ∀ i, ∃ q : (Fin 3 → ℝ) → E3,
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (DA i) ∧
      Function.invFunOn u A '' J i = q '' stdSimplexBoundary 2 :=
    fun i => (hD i).exists_isPLHomeomorphOn_invFunOn hu (hDA i)
  choose q hq hqJ using hqExists
  have hq'Exists : ∀ i, ∃ q' : (Fin 3 → ℝ) → E3,
      IsPLHomeomorphOn q' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (DB i) ∧
      Function.invFunOn v B '' J' i = q' '' stdSimplexBoundary 2 :=
    fun i => (hD' i).exists_isPLHomeomorphOn_invFunOn hv (hDB i)
  choose q' hq' hq'J using hq'Exists
  obtain ⟨g, hg, hgD⟩ :=
    hA.isPLSphere_frontier.exists_isPLHomeomorphOn_disk_family
      hB.isPLSphere_frontier hq hq' hDAfr hDBfr hDAdis hDBdis i₀
  have hAfrPoly : IsPolyhedron (frontier A) := hA.isPLSphere_frontier.isPolyhedron
  have hBfrPoly : IsPolyhedron (frontier B) := hB.isPLSphere_frontier.isPolyhedron
  have huFr : IsPLHomeomorphInto 3 u (frontier A) :=
    IsPLOn.isPLHomeomorphInto
      (hu.isPLOn.mono_of_isPolyhedron hAfrPoly hAfrA)
      hAfrPoly.isCompact (hu.injOn.mono hAfrA)
  have hvFr : IsPLHomeomorphInto 3 v (frontier B) :=
    IsPLOn.isPLHomeomorphInto
      (hv.isPLOn.mono_of_isPolyhedron hBfrPoly hBfrB)
      hBfrPoly.isCompact (hv.injOn.mono hBfrB)
  let f := v ∘ g ∘ Function.invFunOn u (frontier A)
  have ⟨hf, hfimage⟩ := exists_isPLHomeomorphInto_of_isPLHomeomorphOn huFr hvFr hg
  have hDu (i : ι) : u '' DA i = D i := by
    change u '' (Function.invFunOn u A '' D i) = D i
    rw [← image_comp]
    have hleft : EqOn (u ∘ Function.invFunOn u A) id (D i) :=
      fun x hx => hu.injOn.bijOn_image.invOn_invFunOn.2 (hDA i hx)
    exact hleft.image_eq.trans (image_id _)
  have hDv (i : ι) : v '' DB i = D' i := by
    change v '' (Function.invFunOn v B '' D' i) = D' i
    rw [← image_comp]
    have hleft : EqOn (v ∘ Function.invFunOn v B) id (D' i) :=
      fun x hx => hv.injOn.bijOn_image.invOn_invFunOn.2 (hDB i hx)
    exact hleft.image_eq.trans (image_id _)
  have hfi (i : ι) : f '' D i = D' i := by
    have hfu : EqOn (f ∘ u) (v ∘ g) (DA i) := by
      intro z hz
      simp only [f, Function.comp_apply, huFr.injOn.leftInvOn_invFunOn (hDAfr i hz)]
    calc
      f '' D i = f '' (u '' DA i) := by rw [hDu i]
      _ = (f ∘ u) '' DA i := (image_comp f u (DA i)).symm
      _ = (v ∘ g) '' DA i := hfu.image_eq
      _ = v '' (g '' DA i) := image_comp v g (DA i)
      _ = v '' DB i := by rw [hgD i]
      _ = D' i := hDv i
  rw [hAfr, hBfr]
  exact ⟨f, hf, hfimage, hfi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLCellBoundaryMarkedMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ReferenceSphereMaps.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  [FiniteDimensional ℝ Ea] {M₁ M₂ : Type u}
  [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ :
    Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}

theorem exists_section34_reference_sphere_maps
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDdBd : ∀ e, Dd e ⊆ DvBd (ends e).1 ∩ DvBd (ends e).2)
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d)) :
    ∃ b : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
      (∀ w, IsPLHomeomorphInto 3 (b w) (srcBd (.vertexBall w))) ∧
      (∀ w, b w '' srcBd (.vertexBall w) = DvBd w) ∧
      ∀ w e, (w = (ends e).1 ∨ w = (ends e).2) →
        b w '' src (.splitDisk e) = Dd e := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := id hprep
  have hpoint (w : Section34VertexIndex 𝒦 𝒦') :
      ∃ b : M₁ → M₂,
        IsPLHomeomorphInto 3 b (srcBd (.vertexBall w)) ∧
        b '' srcBd (.vertexBall w) = DvBd w ∧
        ∀ e, (w = (ends e).1 ∨ w = (ends e).2) →
          b '' src (.splitDisk e) = Dd e := by
    let I := {e : Section34EdgeIndex 𝒦 𝒦' //
      w = (ends e).1 ∨ w = (ends e).2}
    have _ : Finite I := section34_incident_edges_finite (fun e => (hends e).2.1) w
    obtain ⟨e₀, he₀⟩ :=
      exists_section34Vertex_incident_edge hframe (fun e => (hends e).2.1) w
    let i₀ : I := ⟨e₀, he₀⟩
    obtain ⟨hsD, hsDB, hsdis⟩ :=
      section34_source_vertex_boundary_disks hframe (fun e => (hends e).2.2) w
    obtain ⟨htD, htDB, htdis⟩ :=
      section34_target_vertex_boundary_disks hDd hDdBd hDddisj w
    obtain ⟨b, hb, hbBd, hbD⟩ :=
      exists_isPLHomeomorphInto_boundary_disk_family
        (hframe.2.2.2.1 (.vertexBall w)) (hDv w)
        (fun i : I => hsD i) (fun i : I => htD i)
        (fun i : I => hsDB i) (fun i : I => htDB i)
        (fun i j hij => hsdis hij) (fun i j hij => htdis hij) i₀
    exact ⟨b, hb, hbBd, fun e he => hbD ⟨e, he⟩⟩
  choose b hb hbBd hbD using hpoint
  exact ⟨b, hb, hbBd, fun w e he => hbD w e he⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ReferenceSphereMaps.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ReferenceBallMaps.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  [FiniteDimensional ℝ Ea] {M₁ M₂ : Type u}
  [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Dd DdBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ :
    Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}

theorem exists_section34_reference_ball_maps
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDdBd : ∀ e, Dd e ⊆ DvBd (ends e).1 ∩ DvBd (ends e).2)
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d)) :
    ∃ R : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂,
      (∀ w, IsPLHomeomorphInto 3 (R w) (src (.vertexBall w))) ∧
      (∀ w, R w '' src (.vertexBall w) = Dv w) ∧
      (∀ w, R w '' srcBd (.vertexBall w) = DvBd w) ∧
      ∀ w e, (w = (ends e).1 ∨ w = (ends e).2) →
        R w '' src (.splitDisk e) = Dd e := by
  obtain ⟨b, hb, hbBd, hbD⟩ := exists_section34_reference_sphere_maps
    hframe hprep hDv hDd hDdBd hDddisj
  have hext (w : Section34VertexIndex 𝒦 𝒦') :
      ∃ R : M₁ → M₂, IsPLHomeomorphInto 3 R (src (.vertexBall w)) ∧
        R '' src (.vertexBall w) = Dv w ∧ EqOn R (b w) (srcBd (.vertexBall w)) := by
    obtain ⟨A, r, u, hr, hu, hS, hSB⟩ := hframe.2.2.2.1 (.vertexBall w)
    obtain ⟨B, s, v, hs, hv, hT, hTB⟩ := hDv w
    have hbw := hb w
    have hbim := hbBd w
    rw [hSB] at hbw
    rw [hSB, hTB] at hbim
    have hext := exists_isPLHomeomorphInto_extension_of_cell
      (by decide : 0 < 3) hr hs hu hv hbw Subset.rfl hbim
    simpa only [hS, hSB, hT, section34Dim] using hext
  choose R hR hRim hRb using hext
  obtain ⟨-, -, -, -, -, -, -, -, hends, -⟩ := id hprep
  refine ⟨R, hR, hRim, fun w => (hRb w).image_eq.trans (hbBd w), ?_⟩
  intro w e he
  obtain ⟨-, hDB, -⟩ := section34_source_vertex_boundary_disks
    hframe (fun e => (hends e).2.2) w
  have hDsub : src (.splitDisk e) ⊆ srcBd (.vertexBall w) := hDB ⟨e, he⟩
  exact ((hRb w).mono hDsub).image_eq.trans (hbD w e he)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ReferenceBallMaps.lean ======
