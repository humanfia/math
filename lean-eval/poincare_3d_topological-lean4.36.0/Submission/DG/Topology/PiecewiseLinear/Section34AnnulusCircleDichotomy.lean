-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingConfiguration.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusCircleDichotomy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier
import Submission.DG.Topology.PiecewiseLinear.PLCompactModelEmbedding
import Submission.DG.Topology.PiecewiseLinear.Section34CapDeletion
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.SphereInnermostDisk
import Submission.DG.Topology.PiecewiseLinear.Section34AnnulusDiskLocalization
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingConfiguration.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_innermost_boundary_disk {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B : Set M}
    (hS : IsPLCellOn 3 S B) {ι : Type*} [Finite ι] [Nonempty ι] {J : ι → Set M}
    (hJ : ∀ i, IsPolyhedralSphere (n := 3) 1 (J i)) (hJB : ∀ i, J i ⊆ B)
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j)) :
    ∃ (i : ι) (D : Set M), IsPLCellOn 2 D (J i) ∧ D ⊆ B ∧
      IsConnected (D \ J i) ∧ ∀ j, j ≠ i → Disjoint D (J j) := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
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
  obtain ⟨i, D, q, hq, hDS, hqJ, hDj⟩ :=
    hP.isPLSphere_frontier.exists_innermost_disk hJ' hJ'S hdisj'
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
  refine ⟨i, u '' D, hcell, hB ▸ image_mono hDS, hconn, ?_⟩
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

theorem exists_section34_boundary_innermost_disk
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ (i : ℕ) (D : Set M₂), i < cnt e ∧ IsPLCellOn 2 D (Pg e i) ∧
      D ⊆ G (ends e).2 '' CpBd (ends e).2 ∧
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
  let _ : Nonempty (Fin (cnt e)) := ⟨⟨0, (hcnt e).1⟩⟩
  obtain ⟨i, D, hD, hDB, hconn, hDj⟩ :=
    ((hCp (ends e).2).image (hGCp (ends e).2)).exists_innermost_boundary_disk
      (J := fun j : Fin (cnt e) => Pg e j)
      (fun j => (hPg e j j.2).1) (fun j => hJright j j.2)
      (fun j k hjk => hPgdis e j j.2 k k.2 (fun hjk' => hjk (Fin.ext hjk')))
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
  refine ⟨i, D, i.2, hD, hDB, hmeet, hconn, ?_⟩
  by_cases hnonempty : ((D \ Pg e i) ∩ G (ends e).1 '' Cp (ends e).1).Nonempty
  · have hsub := IsPreconnected.subset_of_disjoint_frontier hconn.isPreconnected hnonempty havoid
    refine Or.inl fun x hx => by_contra fun hnot => ?_
    exact disjoint_left.mp havoid hx
      (hA.isCompact.isClosed.frontier_eq ▸ ⟨hsub hx, hnot⟩)
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnonempty))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingConfiguration.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusCircleDichotomy.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_disk_in_annulus_or_separating_ends {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJA : J ⊆ A)
    (hends : Disjoint J (A₀ ∪ A₁)) :
    (∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A) ∨
    ∃ D₀ D₁ : Set M, D₀ ∪ D₁ = B ∧ D₀ ∩ D₁ = J ∧
      IsPLCellOn 2 D₀ J ∧ IsPLCellOn 2 D₁ J ∧ A₀ ⊆ D₀ ∧ A₁ ⊆ D₁ := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hAP : A ⊆ u '' P := hAB.trans (hB ▸ image_mono hfront)
  have hJP : J ⊆ u '' P := hJA.trans hAP
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτc : ContinuousOn τ (u '' P) := (hu.isPLOn_inverse hleft).continuousOn
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hA' := hA.image_of_continuousOn_injOn (hτc.mono hAP) (hτi.mono hAP)
  have hA'S : τ '' A ⊆ frontier P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hAB hx
    rw [hleft (hfront hz)]
    exact hz
  have hJ' : IsPLSphere 1 (τ '' J) := hu.isPLSphere_invFunOn_image hJ hJP
  have hends' : Disjoint (τ '' J) ((τ '' A₀) ∪ (τ '' A₁)) := by
    rw [← image_union]
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hyP := hAP ((union_subset hA.first_subset hA.second_subset) hy)
    have heq := hτi (hJP hx) hyP hxy.symm
    exact disjoint_left.mp hends hx (heq ▸ hy)
  have hback (X : Set M) (hXP : X ⊆ u '' P) : u '' (τ '' X) = X := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hXP hx)).trans (image_id' X)
  have hcell (D : Set (EuclideanSpace ℝ (Fin 3))) (q : (Fin 3 → ℝ) →
      EuclideanSpace ℝ (Fin 3)) (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
      (hDP : D ⊆ P) (hqb : q '' stdSimplexBoundary 2 = τ '' J) :
      IsPLCellOn 2 (u '' D) J := by
    have hpoly : IsPolyhedron D := IsPLBall.isPolyhedron ⟨q, hq⟩
    have huD : IsPLHomeomorphInto 3 u D :=
      (hu.isPLOn.mono_of_isPolyhedron hpoly hDP).isPLHomeomorphInto_model
        hpoly.isCompact (hu.injOn.mono hDP)
    have hc := (isPLCellOn_id_of_isPLBall hq).image huD
    rwa [hqb, hback J hJP] at hc
  rcases hP.isPLSphere_frontier.exists_disk_in_annulus_or_separating_ends hA' hA'S hJ'
      (image_mono hJA) hends' with ⟨D, q, hq, hDA, hqb⟩ |
        ⟨D₀, D₁, q₀, q₁, hU, hI, hq₀, hq₁, hb₀, hb₁, h₀, h₁⟩
  · exact Or.inl ⟨u '' D, hcell D q hq ((hDA.trans hA'S).trans hfront) hqb,
      hback A hAP ▸ image_mono hDA⟩
  · have hD₀ : D₀ ⊆ P := (hU ▸ subset_union_left).trans hfront
    have hD₁ : D₁ ⊆ P := (hU ▸ subset_union_right).trans hfront
    refine Or.inr ⟨u '' D₀, u '' D₁, ?_, ?_, hcell D₀ q₀ hq₀ hD₀ hb₀,
      hcell D₁ q₁ hq₁ hD₁ hb₁, ?_, ?_⟩
    · rw [← image_union, hU, ← hB]
    · rw [← hu.injOn.image_inter hD₀ hD₁, hI, hback J hJP]
    · exact hback A₀ (hA.first_subset.trans hAP) ▸ image_mono h₀
    · exact hback A₁ (hA.second_subset.trans hAP) ▸ image_mono h₁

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

theorem section34_piercing_circle_disk_or_separating_ends
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e) :
    (∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e) ∨
    ∃ D₀ D₁ : Set M₂, D₀ ∪ D₁ = G (ends e).2 '' CpBd (ends e).2 ∧
      D₀ ∩ D₁ = Pg e i ∧ IsPLCellOn 2 D₀ (Pg e i) ∧ IsPLCellOn 2 D₁ (Pg e i) ∧
      G (ends e).2 '' Bb₀ e ⊆ D₀ ∧ G (ends e).2 '' Bb₁ e ⊆ D₁ := by
  have hann := (section34_piercing_annuli hprep hpack e).2
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGcp, -, -, -, -, -, -, hPg, -⟩ := hpack
  have hBCp := (hBb e).1.trans (hCp (ends e).2).boundary_subset
  have hends : Disjoint (Pg e i) (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) := by
    rw [← image_union]
    refine disjoint_left.mpr ?_
    rintro y hy ⟨z, hz, hzy⟩
    obtain ⟨x, hx, hxy⟩ := ((hPg e i hi).2 hy).2
    have hzCp := hBCp ((union_subset (hBb e).2.first_subset (hBb e).2.second_subset) hz)
    have heq := (hGcp (ends e).2).injOn (hBCp hx.1) hzCp (hxy.trans hzy.symm)
    exact hx.2 (heq.symm ▸ hz)
  exact ((hCp (ends e).2).image (hGcp (ends e).2)).exists_disk_in_annulus_or_separating_ends
    hann (image_mono (hBb e).1) (hPg e i hi).1
    (fun x hx => by
      obtain ⟨z, hz, hzx⟩ := ((hPg e i hi).2 hx).2
      exact ⟨z, hz.1, hzx⟩) hends

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnulusCircleDichotomy.lean ======
