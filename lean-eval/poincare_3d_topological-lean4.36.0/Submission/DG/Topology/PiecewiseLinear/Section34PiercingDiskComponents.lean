-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostAnnulusDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskComponents.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PLCellPullback
import Submission.DG.Topology.PiecewiseLinear.Section34AnnulusCircleDichotomy
import Submission.DG.Topology.PiecewiseLinear.Section34InnermostDisk
import Submission.DG.Topology.PiecewiseLinear.PLCellOnClosure

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostAnnulusDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_innermost_boundary_disk_subset {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B : Set M}
    (hS : IsPLCellOn 3 S B) {A : Set M} (hAB : A ⊆ B)
    {ι : Type*} [Finite ι] {J : ι → Set M}
    (hJ : ∀ i, IsPolyhedralSphere (n := 3) 1 (J i)) (hJB : ∀ i, J i ⊆ B)
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (hexists : ∃ (i : ι) (D : Set M), IsPLCellOn 2 D (J i) ∧ D ⊆ A) :
    ∃ (i : ι) (D : Set M), IsPLCellOn 2 D (J i) ∧ D ⊆ A ∧
      IsConnected (D \ J i) ∧ ∀ j, j ≠ i → Disjoint D (J j) := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hAP : A ⊆ u '' P := hAB.trans (hB ▸ image_mono hfront)
  have hA'S : Function.invFunOn u P '' A ⊆ frontier P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hAB hx
    rw [hu.injOn.leftInvOn_invFunOn (hfront hz)]
    exact hz
  have hbackA : u '' (Function.invFunOn u P '' A) = A := by
    rw [image_image]
    exact (image_congr fun x hx =>
      hu.injOn.bijOn_image.invOn_invFunOn.2 (hAP hx)).trans (image_id' A)
  have hJP : ∀ i, J i ⊆ u '' P :=
    fun i => (hJB i).trans (hB ▸ image_mono hfront)
  let J' : ι → Set (EuclideanSpace ℝ (Fin 3)) := fun i => Function.invFunOn u P '' J i
  have hJ' : ∀ i, IsPLSphere 1 (J' i) :=
    fun i => hu.isPLSphere_invFunOn_image (hJ i) (hJP i)
  have hJ'S : ∀ i, J' i ⊆ frontier P := by
    rintro i _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ : x ∈ u '' frontier P := hB ▸ hJB i hx
    rw [hu.injOn.leftInvOn_invFunOn (hfront hy)]
    exact hy
  have hsec : ∀ i, u '' J' i = J i := by
    intro i
    dsimp only [J']
    rw [image_image]
    exact (image_congr fun x hx =>
      hu.injOn.bijOn_image.invOn_invFunOn.2 (hJP i hx)).trans (image_id' _)
  have hdisj' : Pairwise fun i j => Disjoint (J' i) (J' j) := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj => ?_
    exact disjoint_left.mp (hdisj hij)
      ((hsec i).subset (mem_image_of_mem u hxi))
      ((hsec j).subset (mem_image_of_mem u hxj))
  have hexists' : ∃ (i : ι) (D : Set (EuclideanSpace ℝ (Fin 3)))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
        D ⊆ Function.invFunOn u P '' A ∧ q '' stdSimplexBoundary 2 = J' i := by
    obtain ⟨i, D, hD, hDA⟩ := hexists
    obtain ⟨q, hq, hqb⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu (hDA.trans hAP)
    exact ⟨i, _, q, hq, image_mono hDA, hqb.symm⟩
  obtain ⟨i, D, q, hq, hDA, hqJ, hDj⟩ :=
    hP.isPLSphere_frontier.exists_innermost_disk_subset hA'S hJ' hJ'S hdisj' hexists'
  have hDS : D ⊆ frontier P := hDA.trans hA'S
  have hDP : D ⊆ P := hDS.trans hfront
  have hJD : J' i ⊆ D := by
    rw [← hqJ, ← hq.image_eq]
    exact image_mono fun x hx => hx.1
  have hmodel := isPLCellOn_id_of_isPLBall hq
  have hDpoly : IsPolyhedron D := IsPLBall.isPolyhedron ⟨q, hq⟩
  have huD : IsPLHomeomorphInto 3 u D :=
    (hu.isPLOn.mono_of_isPolyhedron hDpoly hDP).isPLHomeomorphInto_model
      hDpoly.isCompact (hu.injOn.mono hDP)
  have hcell : IsPLCellOn 2 (u '' D) (J i) := by
    have hcell := hmodel.image huD
    rwa [hqJ, hsec] at hcell
  have hconn : IsConnected (u '' D \ J i) := by
    have hconn : IsConnected (D \ J' i) :=
      hqJ ▸ hq.isConnected_sdiff_image_stdSimplexBoundary
    have himg := hconn.image u (hu.continuousOn.mono (sdiff_subset.trans hDP))
    rwa [(hu.injOn.mono hDP).image_sdiff_subset hJD, hsec] at himg
  refine ⟨i, u '' D, hcell, hbackA ▸ image_mono hDA, hconn, ?_⟩
  intro j hji
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ hxJ
  have hxJ' : x ∈ J' j :=
    ⟨u x, hxJ, hu.injOn.leftInvOn_invFunOn (hDP hx)⟩
  exact disjoint_left.mp (hDj j hji) hx hxJ'

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_innermost_disk_in_annulus
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    (hexists : ∃ i < cnt e, ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧
      D ⊆ G (ends e).2 '' Bb e) :
    ∃ (i : ℕ) (D : Set M₂), i < cnt e ∧ IsPLCellOn 2 D (Pg e i) ∧
      D ⊆ G (ends e).2 '' Bb e ∧
      D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i ∧ IsConnected (D \ Pg e i) ∧
      (D \ Pg e i ⊆ interior (G (ends e).1 '' Cp (ends e).1) ∨
        Disjoint (D \ Pg e i) (G (ends e).1 '' Cp (ends e).1)) := by
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, hbd, -, -, -, hGCp, -, -, -, -, -, hcnt, hPg, hPgdis, -⟩ := hpack
  have hAaBd : Aa e ⊆ CpBd (ends e).1 := by
    rw [(hAa e).1]
    exact inter_subset_left
  have hJleft : ∀ i < cnt e, Pg e i ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    fun i hi x hx => image_mono (sdiff_subset.trans hAaBd) ((hPg e i hi).2 hx).1
  have hJright : ∀ i < cnt e, Pg e i ⊆ G (ends e).2 '' CpBd (ends e).2 :=
    fun i hi x hx => image_mono (sdiff_subset.trans (hBb e).1) ((hPg e i hi).2 hx).2
  obtain ⟨i, D, hD, hDA, hconn, hDj⟩ :=
    ((hCp (ends e).2).image (hGCp (ends e).2)).exists_innermost_boundary_disk_subset
      (image_mono (hBb e).1)
      (J := fun j : Fin (cnt e) => Pg e j)
      (fun j => (hPg e j j.2).1) (fun j => hJright j j.2)
      (fun j k hjk => hPgdis e j j.2 k k.2 (fun hjk' => hjk (Fin.ext hjk')))
      (by
        obtain ⟨i, hi, D, hD, hDA⟩ := hexists
        exact ⟨⟨i, hi⟩, D, hD, hDA⟩)
  have hDB := hDA.trans (image_mono (hBb e).1)
  have hmeet : D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i := by
    apply Subset.antisymm
    · intro x hx
      have htrace : x ∈ G (ends e).1 '' Aa e ∩ G (ends e).2 '' Bb e :=
        ⟨image_mono sdiff_subset (hbd e ⟨hx.2, hDB hx.1⟩).1.1,
          image_mono sdiff_subset (hbd e ⟨hx.2, hDB hx.1⟩).1.2⟩
      rw [(hcnt e).2] at htrace
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp htrace
      by_cases hji : j = i
      · simpa only [hji] using hxj
      · exact (disjoint_left.mp (hDj ⟨j, hj⟩ (fun heq => hji (congrArg Fin.val heq)))
          hx.1 hxj).elim
    · exact fun x hx => ⟨hD.boundary_subset hx, hJleft i i.2 hx⟩
  have hA := (hCp (ends e).1).image (hGCp (ends e).1)
  have havoid : Disjoint (D \ Pg e i) (frontier (G (ends e).1 '' Cp (ends e).1)) := by
    rw [← hA.boundary_eq_frontier]
    exact disjoint_left.mpr fun x hx hxA => hx.2 (hmeet.subset ⟨hx.1, hxA⟩)
  refine ⟨i, D, i.2, hD, hDA, hmeet, hconn, ?_⟩
  by_cases hnonempty : ((D \ Pg e i) ∩ G (ends e).1 '' Cp (ends e).1).Nonempty
  · have hsub := IsPreconnected.subset_of_disjoint_frontier hconn.isPreconnected hnonempty havoid
    refine Or.inl fun x hx => by_contra fun hnot => ?_
    exact disjoint_left.mp havoid hx
      (hA.isCompact.isClosed.frontier_eq ▸ ⟨hsub hx, hnot⟩)
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnonempty))

theorem exists_section34_innermost_disk_or_separating_family
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    (∃ (i : ℕ) (D : Set M₂), i < cnt e ∧ IsPLCellOn 2 D (Pg e i) ∧
      D ⊆ G (ends e).2 '' Bb e ∧ D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i ∧
      IsConnected (D \ Pg e i) ∧
      (D \ Pg e i ⊆ interior (G (ends e).1 '' Cp (ends e).1) ∨
        Disjoint (D \ Pg e i) (G (ends e).1 '' Cp (ends e).1))) ∨
    ∀ i < cnt e, ∃ D₀ D₁ : Set M₂, D₀ ∪ D₁ = G (ends e).2 '' CpBd (ends e).2 ∧
      D₀ ∩ D₁ = Pg e i ∧ IsPLCellOn 2 D₀ (Pg e i) ∧ IsPLCellOn 2 D₁ (Pg e i) ∧
      G (ends e).2 '' Bb₀ e ⊆ D₀ ∧ G (ends e).2 '' Bb₁ e ⊆ D₁ := by
  classical
  by_cases hexists : ∃ i < cnt e, ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧
      D ⊆ G (ends e).2 '' Bb e
  · exact Or.inl (exists_section34_innermost_disk_in_annulus hprep hpack e hexists)
  · refine Or.inr fun i hi => ?_
    rcases section34_piercing_circle_disk_or_separating_ends hprep hpack e hi with
      ⟨D, hD, hDA⟩ | hsep
    · exact (hexists ⟨i, hi, D, hD, hDA⟩).elim
    · exact hsep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34InnermostAnnulusDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskComponents.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem connectedComponentIn_sdiff_eq_of_closed_partition {M : Type*} [TopologicalSpace M]
    {S A D E J T : Set M} (hD : IsClosed D) (hE : IsClosed E)
    (hcover : D ∪ E = S) (hboundary : D ∩ E = J) (hAS : A ⊆ S) (hDA : D ⊆ A)
    (htrace : D ∩ T = J) (hconn : IsPreconnected (D \ J)) {x : M} (hx : x ∈ D \ J) :
    connectedComponentIn (A \ T) x = D \ J := by
  have hJT : J ⊆ T := htrace ▸ inter_subset_right
  have hsub : D \ J ⊆ A \ T := fun y hy =>
    ⟨hDA hy.1, fun hyT => hy.2 (htrace ▸ ⟨hy.1, hyT⟩)⟩
  have hCS : connectedComponentIn (A \ T) x ⊆ S :=
    (connectedComponentIn_subset _ _).trans (sdiff_subset.trans hAS)
  have hCJ : Disjoint (connectedComponentIn (A \ T) x) J :=
    disjoint_left.mpr fun y hy hyJ => (connectedComponentIn_subset _ _ hy).2 (hJT hyJ)
  have hCD : connectedComponentIn (A \ T) x ⊆ D := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      D E hD hE (hcover ▸ hCS) (by rw [hboundary]; exact hCJ.inter_eq) with h | h
    · exact h
    · exact (hx.2 (hboundary ▸ ⟨hx.1, h (mem_connectedComponentIn (hsub hx))⟩)).elim
  apply Subset.antisymm
  · exact fun y hy => ⟨hCD hy, fun hyJ => disjoint_left.mp hCJ hy hyJ⟩
  · exact hconn.subset_connectedComponentIn hx hsub

theorem IsPLCellOn.exists_closed_boundary_disk_complement {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B D J : Set M} (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J) (hDB : D ⊆ B) :
    ∃ E : Set M, IsClosed E ∧ D ∪ E = B ∧ D ∩ E = J := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hDP : D ⊆ u '' P := hDB.trans (hB ▸ image_mono hfront)
  let δ := Function.invFunOn u P '' D
  obtain ⟨q, hq, hqb⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  have hδS : δ ⊆ frontier P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hDB hx
    rw [hu.injOn.leftInvOn_invFunOn (hfront hz)]
    exact hz
  let E := closure (frontier P \ δ)
  have hES : E ⊆ frontier P := closure_minimal sdiff_subset isClosed_frontier
  have hEcompact : IsCompact E :=
    hP.isPLSphere_frontier.isPolyhedron.isCompact.of_isClosed_subset isClosed_closure hES
  have hcover : δ ∪ E = frontier P := by
    apply Subset.antisymm (union_subset hδS hES)
    intro x hx
    by_cases hxδ : x ∈ δ
    · exact Or.inl hxδ
    · exact Or.inr (subset_closure ⟨hx, hxδ⟩)
  have hmeet : δ ∩ E = Function.invFunOn u P '' J :=
    (hP.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hδS).trans
      hqb.symm
  have hback (X : Set M) (hXP : X ⊆ u '' P) :
      u '' (Function.invFunOn u P '' X) = X := by
    rw [image_image]
    exact (image_congr fun x hx =>
      hu.injOn.bijOn_image.invOn_invFunOn.2 (hXP hx)).trans (image_id' X)
  refine ⟨u '' E,
    (hEcompact.image_of_continuousOn (hu.continuousOn.mono (hES.trans hfront))).isClosed, ?_, ?_⟩
  · rw [← hback D hDP, ← image_union, hcover, ← hB]
  · rw [← hback D hDP, ← hu.injOn.image_inter (hδS.trans hfront) (hES.trans hfront),
      hmeet, hback J (hD.boundary_subset.trans hDP)]

theorem IsPLCellOn.connectedComponentIn_sdiff_eq_disk {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A D J T : Set M} (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J)
    (hAB : A ⊆ B) (hDA : D ⊆ A) (htrace : D ∩ T = J)
    (hconn : IsPreconnected (D \ J)) {x : M} (hx : x ∈ D \ J) :
    connectedComponentIn (A \ T) x = D \ J := by
  obtain ⟨E, hE, hcover, hboundary⟩ :=
    hS.exists_closed_boundary_disk_complement hD (hDA.trans hAB)
  exact connectedComponentIn_sdiff_eq_of_closed_partition hD.isCompact.isClosed hE
    hcover hboundary hAB hDA htrace hconn hx

theorem IsPLCellOn.closure_connectedComponentIn_sdiff_eq_disk {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A D J T : Set M} (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J)
    (hAB : A ⊆ B) (hDA : D ⊆ A) (htrace : D ∩ T = J)
    (hconn : IsPreconnected (D \ J)) {x : M} (hx : x ∈ D \ J) :
    closure (connectedComponentIn (A \ T) x) = D := by
  rw [hS.connectedComponentIn_sdiff_eq_disk hD hAB hDA htrace hconn hx]
  exact hD.closure_sdiff_boundary

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_innermost_disk_component
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    (hexists : ∃ i < cnt e, ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧
      D ⊆ G (ends e).2 '' Bb e) :
    ∃ (i : ℕ) (D : Set M₂), i < cnt e ∧ IsPLCellOn 2 D (Pg e i) ∧
      D ⊆ G (ends e).2 '' Bb e ∧ D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i ∧
      IsConnected (D \ Pg e i) ∧
      (D \ Pg e i ⊆ interior (G (ends e).1 '' Cp (ends e).1) ∨
        Disjoint (D \ Pg e i) (G (ends e).1 '' Cp (ends e).1)) ∧
      ∀ x ∈ D \ Pg e i,
        connectedComponentIn (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) x =
          D \ Pg e i := by
  obtain ⟨i, D, hi, hD, hDA, hmeet, hconn, hside⟩ :=
    exists_section34_innermost_disk_in_annulus hprep hpack e hexists
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGcp, -⟩ := hpack
  refine ⟨i, D, hi, hD, hDA, hmeet, hconn, hside, ?_⟩
  intro x hx
  exact ((hCp (ends e).2).image (hGcp (ends e).2)).connectedComponentIn_sdiff_eq_disk
    hD (image_mono (hBb e).1) hDA hmeet hconn.isPreconnected hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskComponents.lean ======
