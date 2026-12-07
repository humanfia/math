-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34ModelTraceTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryDiskNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ModelBoundaryDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskTraceDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskPair.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedDiskFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskFillingTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ModelDiskFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TargetDiskCancellation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34ModelMotionTransport
import Submission.DG.Topology.PiecewiseLinear.Section34SphereDiskNeighborhood
import Submission.DG.Topology.PiecewiseLinear.PLCellPullback
import Submission.DG.Topology.PiecewiseLinear.Section34DiskTraceDeletion
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingEssentialGenerator
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingEssentialEquivalence
import Submission.DG.Topology.PiecewiseLinear.Section34SolidTorusFilling
import Submission.DG.Topology.PiecewiseLinear.Section34InnerTubeBicollar
import Submission.DG.Topology.PiecewiseLinear.Section34ProtectedCellMotion
import Submission.DG.Topology.PiecewiseLinear.Section34ModelRegionTransport
import Submission.DG.Topology.PiecewiseLinear.Section34PseudoCellCancellation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ModelTraceTransport.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.inter_image_eq_of_model_conjugacy {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ψ : M ≃ₜ M) (hφP : φ '' P = P) (hconj : ∀ x ∈ P, ψ (u x) = u (φ x))
    {A B : Set M} (hAP : A ⊆ u '' P) :
    A ∩ ψ '' B = u '' ((Function.invFunOn u P '' A) ∩ φ '' (P ∩ u ⁻¹' B)) := by
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hφmap : MapsTo φ P P := fun _ hx => hφP ▸ mem_image_of_mem φ hx
  have hψP : ψ '' (u '' P) = u '' P := by
    rw [image_image]
    calc
      (ψ ∘ u) '' P = (u ∘ φ) '' P := image_congr hconj
      _ = u '' P := by rw [image_comp, hφP]
  ext x
  constructor
  · rintro ⟨hxA, y, hyB, hyx⟩
    have hyP : y ∈ u '' P := by
      obtain ⟨z, hz, hzx⟩ := hψP.symm ▸ hAP hxA
      exact (ψ.injective (hzx.trans hyx.symm)) ▸ hz
    obtain ⟨z, hz, rfl⟩ := hyP
    have hzx : u (φ z) = x := (hconj z hz).symm.trans hyx
    refine ⟨φ z, ⟨?_, ⟨z, ⟨hz, hyB⟩, rfl⟩⟩, hzx⟩
    exact ⟨x, hxA, by rw [← hzx]; exact hleft (hφmap hz)⟩
  · rintro ⟨y, ⟨⟨a, ha, hay⟩, ⟨z, hz, hzy⟩⟩, rfl⟩
    have hya : u y = a := hay ▸ hright (hAP ha)
    refine ⟨hya.symm ▸ ha, u z, hz.2, ?_⟩
    exact (hconj z hz.1).trans (congrArg u hzy)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ModelTraceTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryDiskNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_boundary_disk_neighborhood_of_disk {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B D J Ω : Set M} (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J)
    (hDB : D ⊆ B) (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) :
    ∃ (E L : Set M) (p : M), IsPLCellOn 2 E L ∧ E ⊆ B ∩ Ω ∧
      D ⊆ E \ L ∧ p ∈ E \ L ∧ p ∉ D ∧
      ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ E ↔ y ∈ B := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hDP : D ⊆ u '' P := hDB.trans (hB ▸ image_mono hfront)
  let δ := Function.invFunOn u P '' D
  obtain ⟨q, hq, -⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  have hδ : IsPLBall 2 δ := ⟨q, hq⟩
  have hδS : δ ⊆ frontier P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hDB hx
    rw [hu.injOn.leftInvOn_invFunOn (hfront hz)]
    exact hz
  have hback : u '' δ = D := by
    rw [image_image]
    exact (image_congr fun x hx => hu.injOn.bijOn_image.invOn_invFunOn.2 (hDP hx)).trans
      (image_id' D)
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.mp hu.continuousOn Ω hΩ
  have hδV : δ ⊆ V := fun _ hx => (hVeq.subset
    ⟨hDΩ (hback ▸ mem_image_of_mem u hx), hfront (hδS hx)⟩).1
  obtain ⟨E, s, hs, hES, hδE, hgerm⟩ :=
    hP.isPLSphere_frontier.exists_disk_neighborhood_of_disk_subset hδ hδS hV hδV
  obtain ⟨p, hpE, hpδ⟩ :=
    hs.exists_interior_point_outside_closed_disk_subset hδ.isPolyhedron.isClosed hδE
  have hEP : E ⊆ P := hES.trans (inter_subset_left.trans hfront)
  have hE : IsPLBall 2 E := ⟨s, hs⟩
  have huE : IsPLHomeomorphInto 3 u E :=
    (hu.isPLOn.mono_of_isPolyhedron hE.isPolyhedron hEP).isPLHomeomorphInto_model
      hE.isPolyhedron.isCompact (hu.injOn.mono hEP)
  have hLE : s '' stdSimplexBoundary 2 ⊆ E :=
    hs.image_eq ▸ image_mono (fun _ hx => hx.1)
  have hδEL : δ ⊆ E \ s '' stdSimplexBoundary 2 := by
    rwa [← hs.image_openSimplex_stdVertices]
  have hmapInt : u '' (E \ s '' stdSimplexBoundary 2) =
      u '' E \ u '' (s '' stdSimplexBoundary 2) :=
    (hu.injOn.mono hEP).image_sdiff_subset hLE
  let W := {x | ∀ᶠ y in 𝓝 x, y ∈ E ↔ y ∈ frontier P}
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds
  have houtside : IsCompact (u '' (frontier P \ W)) :=
    (hP.isPLSphere_frontier.isPolyhedron.isCompact.diff hW).image_of_continuousOn
      (hu.continuousOn.mono (sdiff_subset.trans hfront))
  have havoid : D ⊆ (u '' (frontier P \ W))ᶜ := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hback.superset hx
    rintro ⟨z, hz, hzw⟩
    have heq := hu.injOn (hfront hz.1) (hfront (hδS hw)) hzw
    exact hz.2 (heq.symm ▸ hgerm w hw)
  refine ⟨u '' E, u '' (s '' stdSimplexBoundary 2), u p,
    (isPLCellOn_id_of_isPLBall hs).image huE, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    exact ⟨hB.symm ▸ mem_image_of_mem u (hES hz).1,
      (hVeq.superset ⟨(hES hz).2, hEP hz⟩).1⟩
  · rw [← hmapInt, ← hback]
    exact image_mono hδEL
  · exact hmapInt ▸ mem_image_of_mem u hpE
  · intro hpD
    obtain ⟨w, hw, hwp⟩ := hback.superset hpD
    exact hpδ ((hu.injOn (hfront (hδS hw)) (hEP hpE.1) hwp) ▸ hw)
  · intro x hx
    filter_upwards [houtside.isClosed.isOpen_compl.mem_nhds (havoid hx)] with y hy
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hB.symm ▸ mem_image_of_mem u (hES hz).1
    · intro hyB
      obtain ⟨z, hz, rfl⟩ := hB.subset hyB
      have hzW : z ∈ W := by
        by_contra hn
        exact hy ⟨z, ⟨hz, hn⟩, rfl⟩
      exact ⟨z, hzW.self_of_nhds.mpr hz, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryDiskNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ModelBoundaryDisk.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_pseudo_cell_boundary_chart {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {S B D J : Set M}
    (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J) (hDB : D ⊆ B)
    (hDP : D ⊆ interior (u '' P)) :
    ∃ (E Eint Ebd : Set (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3)),
      IsPseudoCell E Eint Ebd p ∧ E ⊆ P ∩ u ⁻¹' B ∧ E ⊆ interior P ∧
      Function.invFunOn u P '' D ⊆ Eint \ {p} ∧
      ∀ x ∈ Function.invFunOn u P '' D,
        ∀ᶠ y in 𝓝 x, y ∈ E ↔ y ∈ P ∩ u ⁻¹' B := by
  obtain ⟨E, L, p, hE, hEB, hDE, hpE, hpD, hgerm⟩ :=
    hS.exists_boundary_disk_neighborhood_of_disk hD hDB isOpen_interior hDP
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hτint : MapsTo τ (interior (u '' P)) (interior P) := by
    intro x hx
    rw [← hu.image_interior] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hleft (interior_subset hy)]
    exact hy
  have hEP : E ⊆ u '' P := fun _ hx => interior_subset (hEB hx).2
  have hDP' : D ⊆ u '' P := hDP.trans interior_subset
  obtain ⟨r, hr, hL⟩ := hE.exists_isPLHomeomorphOn_invFunOn hu hEP
  have hmapInt : τ '' (E \ L) = τ '' E \ r '' stdSimplexBoundary 2 := by
    rw [← hL]
    exact (hτi.mono hEP).image_sdiff_subset hE.boundary_subset
  have hpE' : τ p ∈ τ '' E \ r '' stdSimplexBoundary 2 :=
    hmapInt ▸ mem_image_of_mem τ hpE
  have hDint : τ '' D ⊆ (τ '' E \ r '' stdSimplexBoundary 2) \ {τ p} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hmapInt ▸ mem_image_of_mem τ (hDE hx), ?_⟩
    intro hxp
    exact hpD ((hτi (hDP' hx) (hEP hpE.1) hxp) ▸ hx)
  have hES : τ '' E ⊆ P ∩ u ⁻¹' B := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨interior_subset (hτint (hEB hx).2), ?_⟩
    change u (τ x) ∈ B
    rw [hright (hEP hx)]
    exact (hEB hx).1
  refine ⟨τ '' E, τ '' E \ r '' stdSimplexBoundary 2, r '' stdSimplexBoundary 2, τ p,
    hr.isPseudoCell_of_mem_interior hpE', hES, ?_, hDint, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hτint (hEB hx).2
  · rintro _ ⟨x, hx, rfl⟩
    have hxi := hτint (hDP hx)
    have hcont : ContinuousAt u (τ x) := (hu.continuousOn _ (interior_subset hxi)).continuousAt
      (mem_interior_iff_mem_nhds.mp hxi)
    have hg := hgerm x hx
    rw [← hright (hDP' hx)] at hg
    filter_upwards [hcont.eventually hg, mem_interior_iff_mem_nhds.mp hxi] with y hy hyP
    constructor
    · rintro ⟨z, hz, hzy⟩
      have huE : u y ∈ E := by rw [← hzy, hright (hEP hz)]; exact hz
      exact ⟨hyP, hy.mp huE⟩
    · intro hyB
      exact ⟨u y, hy.mpr hyB.2, hleft hyP⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ModelBoundaryDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskTraceDeletion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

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

theorem exists_section34_strict_trace_subfamily_after_disk
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {D : Set M₂} (hD : IsPLCellOn 2 D (Pg e i)) (hDA : D ⊆ G (ends e).1 '' Aa e) :
    ∃ I : Set (Fin (cnt e)), I.Nonempty ∧ Nat.card I < cnt e ∧
      ((G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2) \ D) =
        ⋃ j : I, Pg e j.1.val ∧
      (∀ j : I, Disjoint D (Pg e j.1.val)) ∧
      IsClosed ((G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2) \ D) := by
  obtain ⟨k, hk, -, hgen, -⟩ := exists_section34_piercing_circle_carrying_generators hprep hpack e
  have htor := (section34_tubes_are_topological_solid_tori hprep hpack e).2
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, hBb, -⟩ := hprep
  obtain ⟨-, -, -, htube, -, -, hbound, -, -, -, hG, -, -, -, -, -, hcount, hPg, hdis, -⟩ :=
    hpack
  have hAB : G (ends e).1 '' Aa e ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono ((hAa e).1 ▸ inter_subset_left)
  have hBB : G (ends e).2 '' Bb e ⊆ G (ends e).2 '' CpBd (ends e).2 :=
    image_mono (hBb e).1
  have hJ (j : Fin (cnt e)) : IsConnected (Pg e j.val) := by
    obtain ⟨T, hT⟩ := (hPg e j.val j.isLt).1
    exact T.piece.bijOn.image_eq ▸ hT.isConnected.image _ T.piece.continuousOn
  have hclosed (j : Fin (cnt e)) : IsClosed (Pg e j.val) := by
    obtain ⟨T, -⟩ := (hPg e j.val j.isLt).1
    exact T.piece.isCompact.isClosed
  have hJB (j : Fin (cnt e)) : Pg e j.val ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    fun _ hx => hAB (image_mono sdiff_subset ((hPg e j.val j.isLt).2 hx).1)
  have hpair : Pairwise fun j k : Fin (cnt e) => Disjoint (Pg e j.val) (Pg e k.val) :=
    fun j k hne => hdis e j.val j.isLt k.val k.isLt (fun h => hne (Fin.ext h))
  obtain ⟨I, hcard, htrace, hsep, hclose⟩ :=
    ((hCp _).image (hG _)).exists_strict_trace_subfamily_after_disk ⟨i, hi⟩ hD
      (hDA.trans hAB) hJ hJB hclosed hpair
  have hfull : (⋃ j : Fin (cnt e), Pg e j.val) =
      G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2 := by
    apply Subset.antisymm
    · rintro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact ⟨hJB j hxj, hBB (image_mono sdiff_subset ((hPg e j.val j.isLt).2 hxj).2)⟩
    · intro x hx
      have hx' := (hbound e hx).1
      have hxann : x ∈ G (ends e).1 '' Aa e ∩ G (ends e).2 '' Bb e :=
        ⟨image_mono sdiff_subset hx'.1, image_mono sdiff_subset hx'.2⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp ((hcount e).2 ▸ hxann)
      exact mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
  have hDT : D ⊆ Tp e := by
    rw [(htube e).2]
    exact hDA.trans (image_mono ((hAa e).1 ▸ inter_subset_right))
  have hnot : ¬ Pg e k ⊆ D := fun hsub =>
    htor.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD hDT
      (hJ ⟨k, hk⟩).nonempty hsub hgen
  have hne : I.Nonempty := by
    obtain ⟨x, hxJ, hxD⟩ := not_subset.mp hnot
    have hx : x ∈ (⋃ j : Fin (cnt e), Pg e j.val) \ D :=
      ⟨mem_iUnion.mpr ⟨⟨k, hk⟩, hxJ⟩, hxD⟩
    obtain ⟨j, -⟩ := mem_iUnion.mp (htrace ▸ hx)
    exact ⟨j.1, j.2⟩
  rw [hfull] at htrace hclose
  exact ⟨I, hne, by simpa only [Nat.card_fin] using hcard, htrace, hsep, hclose⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskTraceDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskPair.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_sphere_model_of_disk_pair {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B D F J : Set M} (hS : IsPLCellOn 3 S B)
    (hD : IsPLCellOn 2 D J) (hF : IsPLCellOn 2 F J)
    (hDS : D ⊆ S) (hFS : F ⊆ S) (hDF : D ∩ F = J) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (D' F' : Set (EuclideanSpace ℝ (Fin 3))),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ D' ∪ F' ⊆ P ∧
      u '' D' = D ∧ u '' F' = F ∧ IsPLSphere 2 (D' ∪ F') := by
  obtain ⟨P, r, u, hr, hu, hS, -⟩ := hS
  have hDP := hS ▸ hDS
  have hFP := hS ▸ hFS
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  obtain ⟨q, hq, hqJ⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  obtain ⟨v, hv, hvJ⟩ := hF.exists_isPLHomeomorphOn_invFunOn hu hFP
  have hDF' : (τ '' D) ∩ (τ '' F) = q '' stdSimplexBoundary 2 := by
    rw [← hτi.image_inter hDP hFP, hDF]
    exact hqJ
  have hsub (A : Set M) (hA : A ⊆ u '' P) : τ '' A ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hA hx
    rw [hleft hy]
    exact hy
  have hback (A : Set M) (hA : A ⊆ u '' P) : u '' (τ '' A) = A := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hA hx)).trans (image_id' A)
  exact ⟨P, u, τ '' D, τ '' F, ⟨r, hr⟩, hu, union_subset (hsub D hDP) (hsub F hFP),
    hback D hDP, hback F hFP,
    isPLSphere_union_of_inter_eq_image_stdSimplexBoundary hq hv hDF' (hvJ.symm.trans hqJ)⟩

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

theorem exists_section34_matching_disk_pair
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {D : Set M₂} (hD : IsPLCellOn 2 D (Pg e i))
    (hDT : D ⊆ G (ends e).2 '' Bb e ∩ Tp e)
    (htrace : D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i) :
    ∃ F : Set M₂, IsPLCellOn 2 F (Pg e i) ∧ F ⊆ G (ends e).1 '' Aa e ∧
      F ∩ D = Pg e i ∧ F ∪ D ⊆ Tp e ∧
      ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
        (F' D' : Set (EuclideanSpace ℝ (Fin 3))),
        IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ F' ∪ D' ⊆ P ∧
        u '' F' = F ∧ u '' D' = D ∧ IsPLSphere 2 (F' ∪ D') := by
  obtain ⟨F, hF, hFA⟩ := (section34_piercing_disk_annuli_iff hprep hpack e hi).mpr
    ⟨D, hD, hDT.trans inter_subset_left⟩
  obtain ⟨-, hCc, -, -, -, -, -, -, -, -, -, htor, hSnCc, -, hAa, -⟩ := hprep
  obtain ⟨hG, -, -, htube, -⟩ := hpack
  have hAT : G (ends e).1 '' Aa e ⊆ Tp e := by
    rw [(htube e).2]
    exact image_mono ((hAa e).1 ▸ inter_subset_right)
  have hAB : G (ends e).1 '' Aa e ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono ((hAa e).1 ▸ inter_subset_left)
  have hFD : F ∩ D = Pg e i := by
    apply Subset.antisymm
    · exact fun x hx => htrace.subset ⟨hx.2, hAB (hFA hx.1)⟩
    · exact fun x hx => ⟨hF.boundary_subset hx, hD.boundary_subset hx⟩
  have hTCc : Tp e ⊆ G (ends e).1 '' Cc (ends e).1 := by
    rw [(htube e).2]
    exact image_mono (((htor e).1.trans interior_subset).trans (hSnCc e _ (Or.inl rfl)))
  exact ⟨F, hF, hFA, hFD, union_subset (hFA.trans hAT) (hDT.trans inter_subset_right),
    ((hCc _).image (hG _)).exists_sphere_model_of_disk_pair hF hD
      ((hFA.trans hAT).trans hTCc) ((hDT.trans inter_subset_right).trans hTCc) hFD⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingDiskPair.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedDiskFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_filling_of_disk_pair_in_torus {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKP : K.space ⊆ P)
    (hT : IsTopologicalSolidTorus K.space) {D F J : Set M}
    (hD : IsPLCellOn 2 D J) (hF : IsPLCellOn 2 F J)
    (hDT : D ⊆ u '' K.space) (hFT : F ⊆ u '' K.space) (hDF : D ∩ F = J) :
    ∃ B : Set M, IsPLCellOn 3 B (D ∪ F) ∧ B ⊆ u '' K.space := by
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hDP := hDT.trans (image_mono hKP)
  have hFP := hFT.trans (image_mono hKP)
  obtain ⟨q, hq, hqJ⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  obtain ⟨v, hv, hvJ⟩ := hF.exists_isPLHomeomorphOn_invFunOn hu hFP
  have hDF' : (τ '' D) ∩ (τ '' F) = q '' stdSimplexBoundary 2 := by
    rw [← hτi.image_inter hDP hFP, hDF]
    exact hqJ
  have hsub (A : Set M) (hA : A ⊆ u '' K.space) : τ '' A ⊆ K.space := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hA hx
    rw [hleft (hKP hy)]
    exact hy
  have hback (A : Set M) (hA : A ⊆ u '' P) : u '' (τ '' A) = A := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hA hx)).trans (image_id' A)
  have hS := isPLSphere_union_of_inter_eq_image_stdSimplexBoundary hq hv hDF' (hvJ.symm.trans hqJ)
  obtain ⟨B, hB, hfront, hBT⟩ := hT.exists_isPLBall_subset_of_sphere hK hS
    (union_subset (hsub D hDT) (hsub F hFT))
  have huB : IsPLHomeomorphInto 3 u B :=
    (hu.isPLOn.mono_of_isPolyhedron hB.isPolyhedron (hBT.trans hKP)).isPLHomeomorphInto_model
      hB.isPolyhedron.isCompact (hu.injOn.mono (hBT.trans hKP))
  obtain ⟨r, hr⟩ := hB
  have hcell := (isPLCellOn_id_of_isPLBall hr).image huB
  rw [hr.image_stdSimplexBoundary_eq_frontier, hfront, image_union,
    hback D hDP, hback F hFP] at hcell
  exact ⟨u '' B, hcell, image_mono hBT⟩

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

theorem exists_section34_filling_of_disk_pair
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {D F J : Set M₂}
    (hD : IsPLCellOn 2 D J) (hF : IsPLCellOn 2 F J)
    (hDT : D ⊆ Tp e) (hFT : F ⊆ Tp e) (hDF : D ∩ F = J) :
    ∃ B : Set M₂, IsPLCellOn 3 B (D ∪ F) ∧ B ⊆ Tp e := by
  obtain ⟨P, u, _, _, _, hu, hCc, hN, -⟩ := exists_section34_inner_tube_bicollar hprep e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htor, hSnCc, -⟩ := hprep
  obtain ⟨hG, -, -, htube, -⟩ := hpack
  have hNP : Tn e ⊆ u '' P := by
    rw [← hCc]
    exact ((htor e).1.trans interior_subset).trans (hSnCc e _ (Or.inl rfl))
  obtain ⟨K, hKfin, hKspace, hK⟩ := hu.exists_simplicialComplex_invFunOn_image hN hNP
  let _ : Finite K.faces := hKfin.to_subtype
  have hleft := hu.injOn.leftInvOn_invFunOn
  have hright := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hKP : K.space ⊆ P := by
    rw [hKspace]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hNP hx
    rw [hleft hy]
    exact hy
  have hKtor : IsTopologicalSolidTorus K.space := by
    rw [hKspace]
    apply ((htor e).2.2.1).image_of_continuousOn_injOn
      ((hu.isPLOn_inverse hleft).continuousOn.mono hNP)
    intro x hx y hy hxy
    rw [← hright (hNP hx), ← hright (hNP hy), hxy]
  have hback : u '' K.space = Tn e := by
    rw [hKspace, image_image]
    exact (image_congr fun x hx => hright (hNP hx)).trans (image_id' _)
  let v := G (ends e).1 ∘ u
  have hv : IsPLHomeomorphInto 3 v P := hu.comp_of_image_eq (hCc ▸ hG (ends e).1)
  have hvT : v '' K.space = Tp e := by
    dsimp only [v]
    rw [image_comp, hback, ← (htube e).2]
  obtain ⟨B, hB, hBT⟩ := hv.exists_filling_of_disk_pair_in_torus K hK hKP hKtor hD hF
    (hvT.symm ▸ hDT) (hvT.symm ▸ hFT) hDF
  exact ⟨B, hB, hvT ▸ hBT⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedDiskFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskFillingTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.isConnected_boundary_sdiff_disk {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B D J : Set M} (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J) (hDB : D ⊆ B) :
    IsConnected (B \ D) := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hDP : D ⊆ u '' P := hDB.trans (hB ▸ image_mono hfront)
  let δ := Function.invFunOn u P '' D
  obtain ⟨q, hq, -⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  have hδS : δ ⊆ frontier P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hDB hx
    rw [hu.injOn.leftInvOn_invFunOn (hfront hz)]
    exact hz
  have hback : u '' δ = D := by
    rw [image_image]
    exact (image_congr fun x hx => hu.injOn.bijOn_image.invOn_invFunOn.2 (hDP hx)).trans
      (image_id' D)
  have hconn := (hP.isPLSphere_frontier.isConnected_sdiff_of_isPLBall_two ⟨q, hq⟩ hδS).image u
    (hu.continuousOn.mono (sdiff_subset.trans hfront))
  rw [(hu.injOn.mono hfront).image_sdiff_subset hδS, hback, ← hB] at hconn
  exact hconn

theorem IsPLCellOn.inter_eq_disk_of_frontier_inter_subset {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B C F J : Set M} (hS : IsPLCellOn 3 S B) (hF : IsPLCellOn 2 F J)
    (hFB : F ⊆ B) (hFC : F ⊆ C) (hfront : frontier C ∩ B ⊆ F)
    (houtside : (B \ C).Nonempty) : B ∩ C = F := by
  have hconn := (hS.isConnected_boundary_sdiff_disk hF hFB).isPreconnected
  have havoid : Disjoint (B \ F) (frontier Cᶜ) := by
    rw [frontier_compl]
    exact disjoint_left.mpr fun _ hx hxC => hx.2 (hfront ⟨hxC, hx.1⟩)
  obtain ⟨z, hzB, hzC⟩ := houtside
  have hsub : B \ F ⊆ Cᶜ := IsPreconnected.subset_of_disjoint_frontier hconn
    ⟨z, ⟨hzB, fun hzF => hzC (hFC hzF)⟩, hzC⟩ havoid
  apply Subset.antisymm
  · intro x hx
    by_contra hxF
    exact hsub ⟨hx.1, hxF⟩ hx.2
  · exact subset_inter hFB hFC

theorem IsPLCellOn.subset_or_inter_eq_of_boundary_inter_eq {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A Ab B Bb F : Set M} (hA : IsPLCellOn 3 A Ab) (hB : IsPLCellOn 3 B Bb)
    (hmeet : Ab ∩ B = F) (hFB : F ⊆ Bb) : B ⊆ A ∨ B ∩ A = F := by
  have hclosed := hA.isCompact.isClosed
  have hreg : closure (interior B) = B := by
    rw [← hB.sdiff_boundary_eq_interior]
    exact hB.closure_sdiff_boundary
  have havoid : Disjoint (interior B) Ab := by
    refine disjoint_left.mpr fun x hx hxA => ?_
    have hxBb := hFB (hmeet.subset ⟨hxA, interior_subset hx⟩)
    rw [hB.boundary_eq_frontier] at hxBb
    exact hxBb.2 hx
  have hcover : interior B ⊆ interior A ∪ Aᶜ := by
    intro x hx
    by_cases hxA : x ∈ interior A
    · exact Or.inl hxA
    · exact Or.inr fun hmem => disjoint_left.mp havoid hx
        (hA.boundary_eq_frontier.symm ▸ And.intro (subset_closure hmem) hxA)
  rcases hB.isConnected_interior.isPreconnected.subset_or_subset isOpen_interior
    hclosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hcover with hin | hout
  · exact Or.inl (hreg ▸ closure_minimal (hin.trans interior_subset) hclosed)
  · have hBC : B ⊆ closure Aᶜ := hreg ▸ closure_mono hout
    refine Or.inr (Subset.antisymm ?_ ?_)
    · intro x hx
      have hxnot : x ∉ interior A := by
        have h := hBC hx.1
        rwa [closure_compl] at h
      exact hmeet.subset ⟨
        hA.boundary_eq_frontier.symm ▸ And.intro (subset_closure hx.2) hxnot, hx.1⟩
    · intro x hx
      have h := hmeet.superset hx
      exact ⟨h.2, hA.boundary_subset h.1⟩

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

theorem exists_section34_filling_with_exact_first_trace
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    {D : Set M₂} (hD : IsPLCellOn 2 D (Pg e i))
    (hDT : D ⊆ G (ends e).2 '' Bb e ∩ Tp e)
    (htrace : D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i) :
    ∃ F B : Set M₂, IsPLCellOn 2 F (Pg e i) ∧ F ⊆ G (ends e).1 '' Aa e ∧
      IsPLCellOn 3 B (D ∪ F) ∧ B ⊆ Tp e ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ B = F ∧
      closure (frontier B \ G (ends e).1 '' CpBd (ends e).1) = D ∧
      (B ⊆ G (ends e).1 '' Cp (ends e).1 ∨ B ∩ G (ends e).1 '' Cp (ends e).1 = F) := by
  obtain ⟨F, hF, hFA, hFD, hFT, -⟩ :=
    exists_section34_matching_disk_pair hprep hpack e hi hD hDT htrace
  obtain ⟨B, hB, hBT⟩ := exists_section34_filling_of_disk_pair hprep hpack e hD hF
    (hDT.trans inter_subset_right) (subset_union_left.trans hFT) (inter_comm D F ▸ hFD)
  obtain ⟨k, hk, -, hgen, -⟩ := exists_section34_piercing_circle_carrying_generators hprep hpack e
  have htor := (section34_tubes_are_topological_solid_tori hprep hpack e).2
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, -, -, -, -, -, -, hPg, -⟩ := hpack
  have hFA' : F ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    hFA.trans (image_mono ((hAa e).1 ▸ inter_subset_left))
  have hJne : (Pg e k).Nonempty := by
    obtain ⟨T, hT⟩ := (hPg e k hk).1
    exact T.piece.bijOn.image_eq ▸ hT.nonempty.image T.piece.map
  have hnot : ¬ Pg e k ⊆ B := fun hsub =>
    htor.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hB hBT hJne hsub hgen
  obtain ⟨z, hzJ, hzB⟩ := not_subset.mp hnot
  have hzA : z ∈ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono (((hAa e).1 ▸ inter_subset_left) : Aa e ⊆ CpBd (ends e).1)
      (image_mono sdiff_subset ((hPg e k hk).2 hzJ).1)
  have hfront : frontier B ∩ G (ends e).1 '' CpBd (ends e).1 ⊆ F := by
    rw [← hB.boundary_eq_frontier]
    rintro x ⟨hxD | hxF, hxA⟩
    · exact hF.boundary_subset (htrace ▸ ⟨hxD, hxA⟩)
    · exact hxF
  have hmeet := ((hCp _).image (hG _)).inter_eq_disk_of_frontier_inter_subset hF hFA'
    (fun _ hxF => hB.boundary_subset (Or.inr hxF)) hfront ⟨z, hzA, hzB⟩
  have hside := ((hCp _).image (hG _)).subset_or_inter_eq_of_boundary_inter_eq hB hmeet
    subset_union_right
  refine ⟨F, B, hF, hFA, hB, hBT, hmeet, ?_, hside⟩
  have hdiff : frontier B \ G (ends e).1 '' CpBd (ends e).1 = D \ Pg e i := by
    rw [← hB.boundary_eq_frontier]
    ext x
    constructor
    · rintro ⟨hxD | hxF, hxA⟩
      · exact ⟨hxD, fun hxJ => hxA (htrace.superset hxJ).2⟩
      · exact (hxA (hFA' hxF)).elim
    · rintro ⟨hxD, hxJ⟩
      exact ⟨Or.inl hxD, fun hxA => hxJ (htrace ▸ ⟨hxD, hxA⟩)⟩
  rw [hdiff]
  exact hD.closure_sdiff_boundary

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DiskFillingTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ModelDiskFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.invFunOn_disk_filling_data {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {A Ab C D F J : Set M}
    (hA : IsPLCellOn 3 A Ab) (hAP : A ⊆ u '' P)
    (hC : IsPLCellOn 3 C (D ∪ F)) (hCP : C ⊆ u '' P)
    (hD : IsPLCellOn 2 D J) (hF : IsPLCellOn 2 F J)
    (hmeet : Ab ∩ C = F) (htrace : D ∩ Ab = J) :
    let τ := Function.invFunOn u P
    IsPLSphere 2 (τ '' Ab) ∧ IsPLBall 3 (τ '' C) ∧
      IsPLBall 2 ((τ '' Ab) ∩ (τ '' C)) ∧
      (τ '' Ab) ∩ (τ '' C) ⊆ frontier (τ '' C) ∧
      closure (frontier (τ '' C) \ (τ '' Ab)) = τ '' D := by
  let τ := Function.invFunOn u P
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hAbP : Ab ⊆ u '' P := hA.boundary_subset.trans hAP
  have hDP : D ⊆ u '' P := (subset_union_left.trans hC.boundary_subset).trans hCP
  have hFP : F ⊆ u '' P := (subset_union_right.trans hC.boundary_subset).trans hCP
  obtain ⟨a, ha, haB⟩ := hA.exists_isPLHomeomorphOn_invFunOn hu hAP
  obtain ⟨c, hc, hcB⟩ := hC.exists_isPLHomeomorphOn_invFunOn hu hCP
  obtain ⟨d, hd, hdB⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  obtain ⟨f, hf, -⟩ := hF.exists_isPLHomeomorphOn_invFunOn hu hFP
  have hCfront : frontier (τ '' C) = (τ '' D) ∪ (τ '' F) := by
    rw [← hc.image_stdSimplexBoundary_eq_frontier, ← hcB, image_union]
  have hmeet' : (τ '' Ab) ∩ (τ '' C) = τ '' F := by
    rw [← hτi.image_inter hAbP hCP, hmeet]
  have htrace' : (τ '' D) ∩ (τ '' Ab) = τ '' J := by
    rw [← hτi.image_inter hDP hAbP, htrace]
  have hFAb : τ '' F ⊆ τ '' Ab := image_mono (hmeet ▸ inter_subset_left)
  refine ⟨haB.symm ▸ ha.isPLSphere_image_stdSimplexBoundary, ⟨c, hc⟩,
    hmeet'.symm ▸ (show IsPLBall 2 (τ '' F) from ⟨f, hf⟩), ?_, ?_⟩
  · rw [hmeet', hCfront]
    exact subset_union_right
  · have hdiff : frontier (τ '' C) \ (τ '' Ab) = (τ '' D) \ (τ '' J) := by
      rw [hCfront]
      ext x
      constructor
      · rintro ⟨hxD | hxF, hxAb⟩
        · exact ⟨hxD, fun hxJ => hxAb (htrace'.superset hxJ).2⟩
        · exact (hxAb (hFAb hxF)).elim
      · rintro ⟨hxD, hxJ⟩
        exact ⟨Or.inl hxD, fun hxAb => hxJ (htrace'.subset ⟨hxD, hxAb⟩)⟩
    rw [hdiff, hdB]
    exact hd.closure_sdiff_image_stdSimplexBoundary

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ModelDiskFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TargetDiskCancellation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_relative_second_disk_cancellation {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsPLBall 3 P) {A Ab B Bb C D F J Ω : Set M}
    (hA : IsPLCellOn 3 A Ab) (hAP : A ⊆ u '' P) (hB : IsPLCellOn 3 B Bb)
    (hC : IsPLCellOn 3 C (D ∪ F)) (hD : IsPLCellOn 2 D J) (hF : IsPLCellOn 2 F J)
    (hmeet : Ab ∩ C = F) (htrace : D ∩ Ab = J) (hDB : D ⊆ Bb)
    (hrest : IsClosed ((Ab \ C) ∩ Bb)) (hΩ : IsOpen Ω) (hCΩ : C ⊆ Ω)
    (hΩP : Ω ⊆ interior (u '' P)) :
    ∃ (K : Set M) (ψ : M ≃ₜ M), IsCompact K ∧ K ⊆ Ω ∧ EqOn ψ id Kᶜ ∧
      IsPLOn 3 3 ψ (interior (u '' P)) ∧
      Disjoint K ((Ab \ C) ∩ Bb) ∧
      (∀ x ∈ (Ab \ C) ∩ Bb, ψ =ᶠ[𝓝 x] id) ∧ Ab ∩ ψ '' Bb = (Ab \ C) ∩ Bb := by
  let τ := Function.invFunOn u P
  let S₂ := P ∩ u ⁻¹' Bb
  let R := (Ab \ C) ∩ Bb
  have hCPint : C ⊆ interior (u '' P) := hCΩ.trans hΩP
  have hCP : C ⊆ u '' P := hCPint.trans interior_subset
  have hAbP : Ab ⊆ u '' P := hA.boundary_subset.trans hAP
  have hDP : D ⊆ interior (u '' P) :=
    (subset_union_left.trans hC.boundary_subset).trans hCPint
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτmap : MapsTo τ (u '' P) P := hu.injOn.bijOn_image.surjOn.mapsTo_invFunOn
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hτint : MapsTo τ (interior (u '' P)) (interior P) := by
    intro x hx
    rw [← hu.image_interior] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hleft (interior_subset hy)]
    exact hy
  obtain ⟨hAs, hCs, hFs, hFC, hcap⟩ :=
    hu.invFunOn_disk_filling_data hA hAP hC hCP hD hF hmeet htrace
  obtain ⟨E, Eint, Ebd, p, hpc, hE₂, -, hDE, hEg⟩ :=
    hu.exists_pseudo_cell_boundary_chart hB hD hDB hDP
  have hR : IsCompact R := hA.isCompact.of_isClosed_subset hrest
    (fun _ hx => hA.boundary_subset hx.1.1)
  have hRP : R ⊆ u '' P := fun _ hx => hAbP hx.1.1
  have hτR : IsCompact (τ '' R) := hR.image_of_continuousOn
    ((hu.isPLOn_inverse hleft).continuousOn.mono hRP)
  have hbackR : u '' (τ '' R) = R := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hRP hx)).trans (image_id' R)
  have hRmodel : ((τ '' Ab) \ (τ '' C)) ∩ S₂ = τ '' R := by
    ext x
    constructor
    · rintro ⟨⟨⟨a, ha, hax⟩, hxC⟩, hxP, hxB⟩
      have hua : u x = a := hax ▸ hright (hAbP ha)
      exact ⟨a, ⟨⟨ha, fun haC => hxC ⟨a, haC, hax⟩⟩, hua ▸ hxB⟩, hax⟩
    · rintro ⟨a, ⟨⟨ha, haC⟩, haB⟩, rfl⟩
      refine ⟨⟨⟨a, ha, rfl⟩, ?_⟩, hτmap (hAbP ha), ?_⟩
      · rintro ⟨c, hc, hca⟩
        exact haC ((hτi (hCP hc) (hAbP ha) hca) ▸ hc)
      · change u (τ a) ∈ Bb
        rw [hright (hAbP ha)]
        exact haB
  let V := interior P ∩ u ⁻¹' Ω
  have hV : IsOpen V := (hu.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior hΩ
  have hCV : τ '' C ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hτint (hCPint hx), ?_⟩
    change u (τ x) ∈ Ω
    rw [hright (hCP hx)]
    exact hCΩ hx
  have hDE' : closure (frontier (τ '' C) \ (τ '' Ab)) ⊆ Eint \ {p} := by
    rwa [hcap]
  have hEg' : ∀ x ∈ closure (frontier (τ '' C) \ (τ '' Ab)),
      ∀ᶠ y in 𝓝 x, y ∈ E ↔ y ∈ S₂ := by
    rwa [hcap]
  have hRmclosed : IsClosed (((τ '' Ab) \ (τ '' C)) ∩ S₂) := hRmodel ▸ hτR.isClosed
  obtain ⟨O, Φ, -, -, hOV, hdis, hΦ, hfix, -, hcancel⟩ :=
    hCs.exists_relative_second_disk_cancellation_of_pseudo_cell hAs hpc hE₂ hDE' hEg'
      hFs hFC hRmclosed hV hCV
  let φ := ((Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 3))).symm.trans hΦ.homeomorph).trans
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 3)))
  have hφ : IsPLHomeomorphOn φ univ univ := hΦ
  have hφfix : EqOn φ id Oᶜ := hfix
  have hOPint : closure O ⊆ interior P := hOV.trans inter_subset_left
  have hOP : closure O ⊆ P := hOPint.trans interior_subset
  have hOcompact := hP.isPolyhedron.isCompact.of_isClosed_subset isClosed_closure hOP
  obtain ⟨ψ, hoff, hconj, hψ⟩ := hu.exists_supported_model_motion hP.isPolyhedron hOcompact hOPint
    φ hφ (hφfix.mono (compl_subset_compl.mpr subset_closure))
  have hφP : φ '' P = P := image_eq_of_homeomorph_eqOn_compl_of_subset φ hφfix
    (subset_closure.trans hOP)
  have hK : IsCompact (u '' closure O) :=
    hOcompact.image_of_continuousOn (hu.continuousOn.mono hOP)
  have hKR : Disjoint (u '' closure O) R := by
    refine disjoint_left.mpr ?_
    rintro x ⟨z, hz, rfl⟩ hxR
    apply disjoint_left.mp hdis hz
    rw [hRmodel]
    exact ⟨u z, hxR, hleft (hOP hz)⟩
  refine ⟨u '' closure O, ψ, hK, ?_, hoff, hψ, hKR, ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    exact (hOV hz).2
  · intro x hx
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (disjoint_right.mp hKR hx)] with y hy
    exact hoff hy
  · rw [hu.inter_image_eq_of_model_conjugacy φ ψ hφP hconj hAbP]
    change u '' ((τ '' Ab) ∩ Φ '' S₂) = R
    rw [hcancel, hRmodel, hbackR]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TargetDiskCancellation.lean ======
