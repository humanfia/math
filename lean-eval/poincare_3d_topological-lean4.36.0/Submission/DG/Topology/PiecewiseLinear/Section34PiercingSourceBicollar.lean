-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingComponentStability.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSourceBicollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CapDeletion
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingNonempty
import Submission.DG.Topology.Connected.BicollarComplement
import Mathlib.Geometry.Manifold.Instances.Sphere
import Submission.DG.Topology.PiecewiseLinear.SphericalCircleBicollar
import Submission.DG.Topology.PiecewiseLinear.AnnulusComplement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingComponentStability.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.isConnected_interior_three {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B : Set M} (h : IsPLCellOn 3 S B) :
    IsConnected (interior S) := by
  obtain ⟨P, r, u, hr, hu, rfl, -⟩ := h
  rw [← hu.image_interior]
  exact (isConnected_interior_of_isPLBall (show IsPLBall 3 P from ⟨r, hr⟩)).image u
    (hu.continuousOn.mono interior_subset)

theorem IsPLCellOn.frontier_inter_interior_nonempty {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B C : Set M}
    (h : IsPLCellOn 3 S B) (hC : IsClosed C) (hin : (S ∩ interior C).Nonempty)
    (hout : (S \ C).Nonempty) : (frontier C ∩ interior S).Nonempty := by
  obtain ⟨x, hxS, hxC⟩ := hin
  obtain ⟨y, hyS, hyC⟩ := hout
  obtain ⟨a, haC, haS⟩ := mem_closure_iff_nhds.mp (h.subset_closure_interior hxS) _
    (isOpen_interior.mem_nhds hxC)
  obtain ⟨b, hbC, hbS⟩ := mem_closure_iff_nhds.mp (h.subset_closure_interior hyS) _
    (hC.isOpen_compl.mem_nhds hyC)
  by_contra hne
  have hcover : interior S ⊆ interior C ∪ Cᶜ := by
    intro z hzS
    by_cases hzC : z ∈ C
    · refine Or.inl ?_
      by_contra hzi
      exact hne ⟨z, by rw [hC.frontier_eq]; exact ⟨hzC, hzi⟩, hzS⟩
    · exact Or.inr hzC
  have hsub := h.isConnected_interior_three.isPreconnected.subset_left_of_subset_union
    isOpen_interior hC.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover ⟨a, haS, haC⟩
  exact hbC (interior_subset (hsub hbS))

private theorem preconnectedSide {X : Type*} [TopologicalSpace X] {S P : Set X}
    (hS : IsPreconnected S) (hP : IsClosed P) (hSP : Disjoint S (frontier P)) :
    S ⊆ interior P ∨ Disjoint S P := by
  have hcover : S ⊆ interior P ∪ Pᶜ := by
    intro z hzS
    by_cases hzP : z ∈ P
    · refine Or.inl ?_
      by_contra hzi
      exact Set.disjoint_left.mp hSP hzS (by rw [hP.frontier_eq]; exact ⟨hzP, hzi⟩)
    · exact Or.inr hzP
  rcases hS.subset_or_subset isOpen_interior hP.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover with h | h
  · exact Or.inl h
  · exact Or.inr (subset_compl_iff_disjoint_right.mp h)

theorem compact_connected_sides_of_component_pair {X : Type*} [TopologicalSpace X]
    {R P : Set X} (hR : IsCompact R) (hP : IsClosed P) (hRP : Disjoint R (frontier P))
    (hpair : ∃ a ∈ R, ∃ b ∈ R, ∀ x ∈ R,
      connectedComponentIn R x = connectedComponentIn R a ∨
      connectedComponentIn R x = connectedComponentIn R b)
    (hin : (R ∩ interior P).Nonempty) (hout : (R \ P).Nonempty) :
    ∃ K₀ K₁ : Set X, IsCompact K₀ ∧ IsConnected K₀ ∧ IsCompact K₁ ∧ IsConnected K₁ ∧
      K₀ ∪ K₁ = R ∧ K₀ ⊆ interior P ∧ Disjoint K₁ P := by
  obtain ⟨x, hxR, hxP⟩ := hin
  obtain ⟨y, hyR, hyP⟩ := hout
  have hdich (z : X) : connectedComponentIn R z ⊆ interior P ∨
      Disjoint (connectedComponentIn R z) P := by
    have hcover : connectedComponentIn R z ⊆ interior P ∪ Pᶜ := by
      intro v hv
      by_cases hvP : v ∈ P
      · refine Or.inl ?_
        by_contra hvi
        exact Set.disjoint_left.mp hRP (connectedComponentIn_subset R z hv)
          (by rw [hP.frontier_eq]; exact ⟨hvP, hvi⟩)
      · exact Or.inr hvP
    rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior
      hP.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hcover with h | h
    · exact Or.inl h
    · exact Or.inr (subset_compl_iff_disjoint_right.mp h)
  have hxside : connectedComponentIn R x ⊆ interior P :=
    (hdich x).resolve_right fun hdis =>
      Set.disjoint_left.mp hdis (mem_connectedComponentIn hxR) (interior_subset hxP)
  have hyside : Disjoint (connectedComponentIn R y) P :=
    (hdich y).resolve_left fun hsub =>
      hyP (interior_subset (hsub (mem_connectedComponentIn hyR)))
  have hne : connectedComponentIn R x ≠ connectedComponentIn R y := by
    intro heq
    exact Set.disjoint_left.mp hyside (heq ▸ mem_connectedComponentIn hxR)
      (interior_subset hxP)
  obtain ⟨a, ha, b, hb, hcomp⟩ := hpair
  have hcov : ∀ z ∈ R, connectedComponentIn R z = connectedComponentIn R x ∨
      connectedComponentIn R z = connectedComponentIn R y := by
    intro z hz
    rcases hcomp x hxR with hx | hx <;> rcases hcomp y hyR with hy | hy <;>
      rcases hcomp z hz with hz | hz <;> grind
  have hc (z : X) (hz : z ∈ R) : IsCompact (connectedComponentIn R z) := by
    let : CompactSpace R := isCompact_iff_compactSpace.mp hR
    rw [connectedComponentIn_eq_image hz]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  refine ⟨connectedComponentIn R x, connectedComponentIn R y, hc x hxR,
    isConnected_connectedComponentIn_iff.mpr hxR, hc y hyR,
    isConnected_connectedComponentIn_iff.mpr hyR, ?_, hxside, hyside⟩
  apply Subset.antisymm
    (union_subset (connectedComponentIn_subset R x) (connectedComponentIn_subset R y))
  intro z hz
  rcases hcov z hz with hzcomp | hzcomp
  · exact Or.inl (hzcomp ▸ mem_connectedComponentIn hz)
  · exact Or.inr (hzcomp ▸ mem_connectedComponentIn hz)

theorem exists_compact_connected_buffers_of_bicollar {X : Type*} [TopologicalSpace X]
    [T2Space X] {N S W R P : Set X} {ρ : X × ℝ → X} [LocallyConnectedSpace N]
    (hN : IsPreconnected N) (hS : IsConnected S) (hSc : IsCompact S) (hR : IsCompact R)
    (hRN : R ⊆ N \ S) (hcover : R ∪ W = N)
    (htrace : R ∩ W = ρ '' (S ×ˢ {(-1 : ℝ), 1})) (hW : W ∈ 𝓝ˢ[N] S)
    (hρ : ContinuousOn ρ (S ×ˢ Icc (-1 : ℝ) 1))
    (hbij : BijOn ρ (S ×ˢ Icc (-1 : ℝ) 1) W) (hzero : ∀ x ∈ S, ρ (x, 0) = x)
    (hP : IsClosed P) (hfrontier : N ∩ frontier P = S)
    (hin : (N ∩ interior P).Nonempty) (hout : (N \ P).Nonempty) :
    ∃ K₀ K₁ : Set X, IsCompact K₀ ∧ IsConnected K₀ ∧ IsCompact K₁ ∧ IsConnected K₁ ∧
      K₀ ⊆ N ∧ K₁ ⊆ N ∧ K₀ ∪ K₁ ∪ W = N ∧ K₀ ⊆ interior P ∧ Disjoint K₁ P := by
  have hSfr : S ⊆ frontier P := hfrontier.symm.subset.trans inter_subset_right
  have havoid : Disjoint (N \ S) (frontier P) :=
    Set.disjoint_left.mpr fun _ hx hxf => hx.2 (hfrontier.subset ⟨hx.1, hxf⟩)
  have hside (x : X) : connectedComponentIn (N \ S) x ⊆ interior P ∨
      Disjoint (connectedComponentIn (N \ S) x) P :=
    preconnectedSide isPreconnected_connectedComponentIn hP
      (havoid.mono_left (connectedComponentIn_subset _ _))
  have hinR : (R ∩ interior P).Nonempty := by
    obtain ⟨x, hxN, hxP⟩ := hin
    have hx : x ∈ N \ S := ⟨hxN, fun hxS => (hSfr hxS).2 hxP⟩
    obtain ⟨y, hyR, hxy⟩ :=
      Topology.exists_mem_complement_connectedComponentIn_of_bicollar
        hcover htrace hρ hbij hzero hx
    have hc : connectedComponentIn (N \ S) x ⊆ interior P :=
      (hside x).resolve_right fun hdis =>
        Set.disjoint_left.mp hdis (mem_connectedComponentIn hx) (interior_subset hxP)
    exact ⟨y, hyR, hc (hxy.symm ▸ mem_connectedComponentIn (hRN hyR))⟩
  have houtR : (R \ P).Nonempty := by
    obtain ⟨x, hxN, hxP⟩ := hout
    have hx : x ∈ N \ S := ⟨hxN, fun hxS => hxP (hP.frontier_subset (hSfr hxS))⟩
    obtain ⟨y, hyR, hxy⟩ :=
      Topology.exists_mem_complement_connectedComponentIn_of_bicollar
        hcover htrace hρ hbij hzero hx
    have hc : Disjoint (connectedComponentIn (N \ S) x) P :=
      (hside x).resolve_left fun hsub =>
        hxP (interior_subset (hsub (mem_connectedComponentIn hx)))
    exact ⟨y, hyR, Set.disjoint_left.mp hc
      (hxy.symm ▸ mem_connectedComponentIn (hRN hyR))⟩
  obtain ⟨K₀, K₁, hK₀, hc₀, hK₁, hc₁, hK, hi, ho⟩ :=
    compact_connected_sides_of_component_pair hR hP (havoid.mono_left hRN)
      (Topology.exists_connectedComponentIn_pair_complement_of_bicollar hN hS hSc
        hR.isClosed hcover htrace hW hρ hbij hzero) hinR houtR
  exact ⟨K₀, K₁, hK₀, hc₀, hK₁, hc₁,
    subset_union_left.trans (hK.subset.trans (hRN.trans sdiff_subset)),
    subset_union_right.trans (hK.subset.trans (hRN.trans sdiff_subset)),
    by rw [hK, hcover], hi, ho⟩

theorem piercing_components_of_connected_buffers {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {B K₀ K₁ R : Set X} {P T : Set Y} {G : X → Y}
    (hK₀ : IsConnected K₀) (hK₁ : IsConnected K₁) (hK₀B : K₀ ⊆ B) (hK₁B : K₁ ⊆ B)
    (hcover : B ⊆ K₀ ∪ K₁ ∪ R) (hG : ContinuousOn G B)
    (hinside : G '' K₀ ⊆ P) (houtside : Disjoint (G '' K₁) P) (hRT : G '' R ⊆ T) :
    (∃ y₀ ∈ G '' B ∩ P, ∀ z ∈ G '' B ∩ P, z ∉ T →
      z ∈ connectedComponentIn (G '' B ∩ P) y₀) ∧
    ∃ y₀ ∈ G '' B \ P, ∀ z ∈ G '' B \ P, z ∉ T →
      z ∈ connectedComponentIn (G '' B \ P) y₀ := by
  have hK₀image : G '' K₀ ⊆ G '' B ∩ P := subset_inter (image_mono hK₀B) hinside
  have hK₁image : G '' K₁ ⊆ G '' B \ P := fun y hy =>
    ⟨image_mono hK₁B hy, Set.disjoint_left.mp houtside hy⟩
  constructor
  · obtain ⟨x, hx⟩ := hK₀.nonempty
    refine ⟨G x, hK₀image (mem_image_of_mem G hx), ?_⟩
    intro z hz hzt
    obtain ⟨y, hy, rfl⟩ := hz.1
    have hyK : y ∈ K₀ := by
      rcases hcover hy with (hyK | hyK) | hyR
      · exact hyK
      · exact (Set.disjoint_left.mp houtside (mem_image_of_mem G hyK) hz.2).elim
      · exact (hzt (hRT (mem_image_of_mem G hyR))).elim
    exact ((hK₀.image G (hG.mono hK₀B)).isPreconnected.subset_connectedComponentIn
      (mem_image_of_mem G hx) hK₀image) (mem_image_of_mem G hyK)
  · obtain ⟨x, hx⟩ := hK₁.nonempty
    refine ⟨G x, hK₁image (mem_image_of_mem G hx), ?_⟩
    intro z hz hzt
    obtain ⟨y, hy, rfl⟩ := hz.1
    have hyK : y ∈ K₁ := by
      rcases hcover hy with (hyK | hyK) | hyR
      · exact (hz.2 (hinside (mem_image_of_mem G hyK))).elim
      · exact hyK
      · exact (hzt (hRT (mem_image_of_mem G hyR))).elim
    exact ((hK₁.image G (hG.mono hK₁B)).isPreconnected.subset_connectedComponentIn
      (mem_image_of_mem G hx) hK₁image) (mem_image_of_mem G hyK)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingComponentStability.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSourceBicollar.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsAnnulusOn.locallyConnectedSpace {X : Type*} [TopologicalSpace X]
    {A A₀ A₁ : Set X} (hann : IsAnnulusOn A A₀ A₁) : LocallyConnectedSpace A := by
  obtain ⟨φ, -, -⟩ := hann
  let : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  let : LocallyPathConnectedSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace A := φ.symm.isOpenEmbedding.locallyPathConnectedSpace
  infer_instance

theorem IsPolyhedralSphere.isConnected {M : Type*} [TopologicalSpace M] {n m : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {S : Set M}
    (hS : IsPolyhedralSphere (n := n) (m + 1) S) : IsConnected S := by
  obtain ⟨T, hT⟩ := hS
  rw [← T.piece.bijOn.image_eq]
  exact hT.isConnected.image T.piece.map T.piece.continuousOn

theorem IsPLCellOn.exists_piercing_bicollar {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {Y Yb J B T : Set M}
    (hY : IsPLCellOn 3 Y Yb) (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJY : J ⊆ Yb)
    (hB : IsCompact B) (hBY : B ⊆ Yb) (hT : IsOpen T) (hJT : J ⊆ T)
    (hTB : T ∩ Yb ⊆ B) :
    ∃ (W R : Set M) (ρ : M × ℝ → M), IsCompact W ∧ W ⊆ B ∩ T ∧ IsCompact R ∧
      R ⊆ B \ J ∧ R ∪ W = B ∧ R ∩ W = ρ '' (J ×ˢ {(-1 : ℝ), 1}) ∧
      W ∈ 𝓝ˢ[B] J ∧ ContinuousOn ρ (J ×ˢ Icc (-1 : ℝ) 1) ∧
      BijOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W ∧ ∀ x ∈ J, ρ (x, 0) = x := by
  classical
  obtain ⟨P, r, u, hr, hu, hYP, hYb⟩ := hY
  have hb : IsPLBall 3 P := ⟨r, hr⟩
  have hSP : frontier P ⊆ P := hb.isPolyhedron.isClosed.frontier_subset
  have hS : IsPLSphere 2 (frontier P) := hb.isPLSphere_frontier
  rw [IsPLHomeomorphOn.image_stdSimplexBoundary (n := 2) hr] at hYb
  let v := Function.invFunOn u P
  have hvu : ∀ x ∈ P, v (u x) = x := hu.injOn.leftInvOn_invFunOn
  have huv : ∀ y ∈ u '' P, u (v y) = y := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hYbP : Yb ⊆ u '' P := by rw [hYb]; exact image_mono hSP
  have hJP : J ⊆ u '' P := hJY.trans hYbP
  let L := v '' J
  have hL : IsPLSphere 1 L := hu.isPLSphere_invFunOn_image hJ hJP
  have hLS : L ⊆ frontier P := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hYb ▸ hJY hy
    rw [hvu x (hSP hx)]
    exact hx
  have huL : u '' L = J := by
    rw [show L = v '' J from rfl, image_image]
    exact (image_congr fun y hy => huv y (hJP hy)).trans (image_id' J)
  have hvS : ∀ y ∈ Yb, v y ∈ frontier P := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hYb ▸ hy
    rw [hvu x (hSP hx)]
    exact hx
  have hvcont : ContinuousOn v Yb :=
    (hu.isPLOn_inverse hu.injOn.leftInvOn_invFunOn).continuousOn.mono hYbP
  have hTU : u ⁻¹' T ∈ 𝓝ˢ[frontier P] L := by
    have hpre := (hu.continuousOn.mono hSP).preimage_mem_nhdsSetWithin_of_mem_nhdsSet
      (hT.mem_nhdsSet.mpr hJT)
    apply nhdsSetWithin_mono_left (show L ⊆ frontier P ∩ u ⁻¹' J from
      fun x hx => ⟨hLS hx, huL.subset (mem_image_of_mem u hx)⟩) hpre
  obtain ⟨V, σ, hV, hVS, hVT, hVnhds, hσ, hσzero⟩ :=
    hS.exists_bicollar_of_isPLSphere_one hL hLS hTU
  obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let : Finite K.faces := hKfin.to_subtype
  have hK : IsPLSphere 2 K.space := hKS.symm ▸ hS
  obtain ⟨A, C, -, hCfin, -, -, hAV, hCeq, -, -, hmeet, hcover⟩ :=
    hK.isCombinatorialManifold.exists_annulus_complement K hL (by norm_num : (-1 : ℝ) < 1)
      hσ (hVS.trans hKS.symm.subset)
  let : Finite C.faces := hCfin.to_subtype
  rw [hAV] at hmeet hcover
  rw [hKS] at hCeq hcover
  have hCS : C.space ⊆ frontier P :=
    subset_union_right.trans hcover.subset
  have hCL : Disjoint C.space L := by
    apply Set.disjoint_left.mpr
    intro x hxC hxL
    obtain ⟨O, hO, hLO, hOV⟩ := mem_nhdsSetWithin.mp hVnhds
    rw [hCeq] at hxC
    obtain ⟨y, hyO, hyS, hyV⟩ := mem_closure_iff.mp hxC O hO (hLO hxL)
    exact hyV (hOV ⟨hyO, hyS⟩)
  let W := u '' V
  let R := B ∩ u '' C.space
  let ρ : M × ℝ → M := fun z => u (σ (v z.1, z.2))
  have hWB : W ⊆ B := fun y hy => hTB ⟨by
    obtain ⟨x, hx, rfl⟩ := hy
    exact hVT hx, by rw [hYb]; exact image_mono hVS hy⟩
  have hWc : IsCompact W := hV.isCompact.image_of_continuousOn
    (hu.continuousOn.mono (hVS.trans hSP))
  have hRc : IsCompact R := hB.inter_right
    (((isPolyhedron_space C).isCompact.image_of_continuousOn
      (hu.continuousOn.mono (hCS.trans hSP))).isClosed)
  have hRN : R ⊆ B \ J := by
    rintro y ⟨hyB, x, hx, rfl⟩
    refine ⟨hyB, fun hyJ => ?_⟩
    apply Set.disjoint_left.mp hCL hx
    have hxv : v (u x) ∈ L := mem_image_of_mem v hyJ
    rwa [hvu x (hSP (hCS hx))] at hxv
  have hRW : R ∪ W = B := by
    apply Subset.antisymm (union_subset inter_subset_left hWB)
    intro y hyB
    obtain ⟨x, hxS, rfl⟩ := hYb ▸ hBY hyB
    rcases hcover.symm.subset hxS with hxV | hxC
    · exact Or.inr (mem_image_of_mem u hxV)
    · exact Or.inl ⟨hyB, mem_image_of_mem u hxC⟩
  have hvbij : BijOn v J L := ⟨fun x hx => mem_image_of_mem v hx,
    fun x hx y hy hxy => by rw [← huv x (hJP hx), ← huv y (hJP hy), hxy],
    fun x hx => hx⟩
  have hprod (I : Set ℝ) : BijOn (Prod.map v id) (J ×ˢ I) (L ×ˢ I) :=
    hvbij.prodMap (bijOn_id I)
  have hρbij : BijOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W :=
    ((hu.injOn.mono (hVS.trans hSP)).bijOn_image.comp hσ.bijOn).comp (hprod _)
  have hρcont : ContinuousOn ρ (J ×ˢ Icc (-1 : ℝ) 1) :=
    (hu.continuousOn.comp hσ.isPiecewiseAffineOn.continuousOn
      (fun x hx => hSP (hVS (hσ.bijOn.mapsTo hx)))).comp
      ((hvcont.mono hJY).prodMap continuousOn_id) (hprod _).mapsTo
  have hρimage (I : Set ℝ) : ρ '' (J ×ˢ I) = u '' (σ '' (L ×ˢ I)) := by
    change (u ∘ σ ∘ Prod.map v id) '' (J ×ˢ I) = _
    rw [image_comp, image_comp, (hprod I).image_eq]
  have hRWtrace : R ∩ W = ρ '' (J ×ˢ {(-1 : ℝ), 1}) := by
    rw [hρimage, ← hmeet, hu.injOn.image_inter (hVS.trans hSP) (hCS.trans hSP)]
    change (B ∩ u '' C.space) ∩ W = W ∩ u '' C.space
    ext y
    exact ⟨fun hy => ⟨hy.2, hy.1.2⟩, fun hy => ⟨⟨hWB hy.1, hy.2⟩, hy.1⟩⟩
  have hWnhds : W ∈ 𝓝ˢ[B] J := by
    have hpre := hvcont.preimage_mem_nhdsSetWithin hVnhds
    have hdom : Yb ∩ v ⁻¹' frontier P = Yb := inter_eq_left.mpr hvS
    have hbase : Yb ∩ v ⁻¹' L = J := by
      apply Subset.antisymm
      · intro y hy
        have hy' := huL.subset (mem_image_of_mem u hy.2)
        rwa [huv y (hYbP hy.1)] at hy'
      · exact fun y hy => ⟨hJY hy, mem_image_of_mem v hy⟩
    rw [hdom, hbase] at hpre
    obtain ⟨O, hO, hJO, hOV⟩ := mem_nhdsSetWithin.mp hpre
    refine mem_nhdsSetWithin.mpr ⟨O, hO, hJO, fun y hy => ?_⟩
    exact ⟨v y, hOV ⟨hy.1, hBY hy.2⟩, huv y (hYbP (hBY hy.2))⟩
  refine ⟨W, R, ρ, hWc, subset_inter hWB ?_, hRc, hRN, hRW, hRWtrace,
    hWnhds, hρcont, hρbij, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    exact hVT hx
  · intro x hx
    change u (σ (v x, 0)) = x
    rw [hσzero _ (mem_image_of_mem v hx), huv x (hJP hx)]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSourceBicollar.lean ======
