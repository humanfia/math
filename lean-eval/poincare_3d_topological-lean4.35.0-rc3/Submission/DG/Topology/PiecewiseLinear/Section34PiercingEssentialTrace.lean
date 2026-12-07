-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSeparator.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingEssentialTrace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Connected.SeparatingComponent
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.BoundaryGeneration
import Submission.DG.Topology.PiecewiseLinear.Section34AnnulusDiskLocalization
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingDiskComponents

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSeparator.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.boundary_simplyConnectedSpace {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B : Set M}
    (hS : IsPLCellOn 3 S B) : SimplyConnectedSpace B := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  let f : frontier P → M := fun x => u x.val
  have hf : Continuous f := (hu.continuousOn.mono hfront).domRestrict
  have hi : Function.Injective f := fun x y hxy =>
    Subtype.ext (hu.injOn (hfront x.property) (hfront y.property) hxy)
  let _ : CompactSpace (frontier P) :=
    isCompact_iff_compactSpace.mp hP.isPLSphere_frontier.isPolyhedron.isCompact
  have hfemb := (hf.isClosedEmbedding hi).isEmbedding
  have hrange : range f = B := by
    rw [hB]
    exact range_comp u Subtype.val |>.trans (by rw [Subtype.range_coe])
  let _ := hP.isPLSphere_frontier.twoSimplyConnectedSpace
  exact (hfemb.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.toHomotopyEquiv
    |>.simplyConnectedSpace

theorem IsPLCellOn.exists_separating_member_on_boundary {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B V H K : Set M} (hS : IsPLCellOn 3 S B) (hV : IsClosed V)
    {ι : Type*} [Finite ι] (C : ι → Set M) (hC : ∀ i, IsClosed (C i))
    (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (htrace : B ∩ frontier V = ⋃ i, C i) (hH : IsConnected H) (hK : IsConnected K)
    (hHB : H ⊆ B) (hKB : K ⊆ B) (hHV : H ⊆ interior V) (hKV : Disjoint K V) :
    ∃ i, DifferentialGeometry.Topology.Separates
      ((Subtype.val : B → M) ⁻¹' C i) (Subtype.val ⁻¹' H) (Subtype.val ⁻¹' K) := by
  obtain ⟨hchart⟩ := hS.nonempty_chartedSpace_boundary
  let _ := hchart
  let _ := hS.boundary_simplyConnectedSpace
  let _ : LocallyPathConnectedSpace B :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) B
  have hconn {A : Set M} (hA : IsConnected A) (hAB : A ⊆ B) :
      IsConnected ((Subtype.val : B → M) ⁻¹' A) := by
    have himage : Subtype.val '' ((Subtype.val : B → M) ⁻¹' A) = A := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.mpr hAB
    refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    · obtain ⟨x, hx⟩ := hA.nonempty
      exact ⟨⟨x, hAB hx⟩, hx⟩
    · simpa only [himage] using hA.isPreconnected
  apply DifferentialGeometry.Topology.exists_separates_of_finite_iUnion
    (fun W hW hc => hW.isConnected_iff_isPathConnected.mp hc)
    (fun i => (Subtype.val : B → M) ⁻¹' C i)
    (fun i => (hC i).preimage continuous_subtype_val)
    (fun i j hij => (hd hij).preimage Subtype.val) (hconn hH hHB) (hconn hK hKB)
  refine ⟨Subtype.val ⁻¹' interior V, Subtype.val ⁻¹' Vᶜ,
    isOpen_interior.preimage continuous_subtype_val,
    hV.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, fun _ hx => hHV hx, ?_⟩
  · exact disjoint_left.mpr fun x hx hy => hy (interior_subset hx)
  · ext x
    simp only [mem_union, mem_preimage, mem_compl_iff,
      mem_iUnion]
    have ht : (∃ i, ↑x ∈ C i) ↔ ↑x ∈ frontier V := by
      rw [← mem_iUnion, ← htrace]
      exact and_iff_right x.property
    rw [ht, hV.frontier_eq]
    simp only [mem_sdiff]
    tauto
  · exact fun x hx => disjoint_left.mp hKV hx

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

theorem exists_section34_piercing_circle_separating_first_ends
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ i < cnt e, DifferentialGeometry.Topology.Separates
      ((Subtype.val : (G (ends e).1 '' CpBd (ends e).1) → M₂) ⁻¹' Pg e i)
      (Subtype.val ⁻¹' (G (ends e).1 '' Ab₀ e))
      (Subtype.val ⁻¹' (G (ends e).1 '' Ab₁ e)) := by
  have hann := (section34_piercing_annuli hprep hpack e).1
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, hbound, hside, -, -, hG, -, -, -, -, -, htrace, hPg,
    hdisj, -⟩ := hpack
  have hAS : G (ends e).1 '' Aa e ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono ((hAa e).1 ▸ inter_subset_left)
  have hBS : G (ends e).2 '' Bb e ⊆ G (ends e).2 '' CpBd (ends e).2 :=
    image_mono (hBb e).1
  have htrace' : G (ends e).1 '' CpBd (ends e).1 ∩
      frontier (G (ends e).2 '' Cp (ends e).2) = ⋃ i : Fin (cnt e), Pg e i := by
    rw [← ((hCp (ends e).2).image_boundary_interior (hG (ends e).2)).1]
    ext x
    constructor
    · intro hx
      have hx' := (hbound e hx).1
      have hxA : x ∈ G (ends e).1 '' Aa e := image_mono sdiff_subset hx'.1
      have hxB : x ∈ G (ends e).2 '' Bb e := image_mono sdiff_subset hx'.2
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp ((htrace e).2.subset ⟨hxA, hxB⟩)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      have hx' := (hPg e i i.isLt).2 hxi
      exact ⟨hAS (image_mono sdiff_subset hx'.1), hBS (image_mono sdiff_subset hx'.2)⟩
  have hclosed (i : Fin (cnt e)) : IsClosed (Pg e i) := by
    obtain ⟨P, -⟩ := (hPg e i i.isLt).1
    exact P.piece.isCompact.isClosed
  have hconn₀ : IsConnected (G (ends e).1 '' Ab₀ e) :=
    ⟨hann.ends_nonempty.1, hann.isPreconnected_ends.1⟩
  have hconn₁ : IsConnected (G (ends e).1 '' Ab₁ e) :=
    ⟨hann.ends_nonempty.2, hann.isPreconnected_ends.2⟩
  obtain ⟨i, hi⟩ := IsPLCellOn.exists_separating_member_on_boundary
      ((hCp (ends e).1).image (hG (ends e).1))
      ((hCp (ends e).2).isCompact.image_of_continuousOn (hG (ends e).2).continuousOn).isClosed
      (fun i : Fin (cnt e) => Pg e i) hclosed
      (fun i j hij => hdisj e i i.isLt j j.isLt (fun h => hij (Fin.ext h)))
      htrace' hconn₀ hconn₁ (hann.first_subset.trans hAS) (hann.second_subset.trans hAS)
      (hside e).1 (hside e).2
  exact ⟨i, i.isLt, hi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingSeparator.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingEssentialTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.isConnected_sdiff_boundary {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {d : ℕ} {S B : Set M}
    (hS : IsPLCellOn (d + 1) S B) : IsConnected (S \ B) := by
  obtain ⟨P, r, u, hr, hu, rfl, rfl⟩ := hS
  have hJ : r '' stdSimplexBoundary (d + 1) ⊆ P :=
    image_subset_iff.mpr fun _ hx => hr.bijOn.mapsTo hx.1
  rw [← hu.injOn.image_sdiff_subset hJ]
  exact hr.isConnected_sdiff_image_stdSimplexBoundary.image u
    (hu.continuousOn.mono sdiff_subset)

theorem IsPLCellOn.exists_boundary_disk_complement {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B D J : Set M}
    (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J) (hDB : D ⊆ B) :
    ∃ E : Set M, IsPLCellOn 2 E J ∧ D ∪ E = B ∧ D ∩ E = J := by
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
  have hball : IsPLBall 2 E := hP.isPLSphere_frontier.isPLBall_closure_sdiff ⟨q, hq⟩ hδS
  obtain ⟨v, hv⟩ := hball
  have hcover : δ ∪ E = frontier P := by
    apply Subset.antisymm (union_subset hδS hES)
    intro x hx
    by_cases hxδ : x ∈ δ
    · exact Or.inl hxδ
    · exact Or.inr (subset_closure ⟨hx, hxδ⟩)
  have hmeet : δ ∩ E = Function.invFunOn u P '' J :=
    (hP.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hδS).trans
      hqb.symm
  have hvb : v '' stdSimplexBoundary 2 = Function.invFunOn u P '' J := by
    rw [← hP.isPLSphere_frontier.inter_closure_sdiff_eq_image_stdSimplexBoundary hv hES]
    change E ∩ closure (frontier P \ closure (frontier P \ δ)) = _
    rw [hP.isPLSphere_frontier.closure_sdiff_closure_sdiff_eq ⟨q, hq⟩ hδS,
      inter_comm, hmeet]
  have hback (X : Set M) (hXP : X ⊆ u '' P) :
      u '' (Function.invFunOn u P '' X) = X := by
    rw [image_image]
    exact (image_congr fun x hx =>
      hu.injOn.bijOn_image.invOn_invFunOn.2 (hXP hx)).trans (image_id' X)
  have hpoly : IsPolyhedron E := IsPLBall.isPolyhedron ⟨v, hv⟩
  have huE : IsPLHomeomorphInto 3 u E :=
    (hu.isPLOn.mono_of_isPolyhedron hpoly (hES.trans hfront)).isPLHomeomorphInto_model
      hpoly.isCompact (hu.injOn.mono (hES.trans hfront))
  have hcell := (isPLCellOn_id_of_isPLBall hv).image huE
  rw [hvb, hback J (hD.boundary_subset.trans hDP)] at hcell
  refine ⟨u '' E, hcell, ?_, ?_⟩
  · rw [← hback D hDP, ← image_union, hcover, ← hB]
  · rw [← hback D hDP, ← hu.injOn.image_inter (hδS.trans hfront) (hES.trans hfront),
      hmeet, hback J (hD.boundary_subset.trans hDP)]

theorem IsPLCellOn.end_subset_disk_of_separates {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B D J H K : Set M}
    (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J) (hDB : D ⊆ B)
    (hHB : H ⊆ B) (hKB : K ⊆ B)
    (hsep : DifferentialGeometry.Topology.Separates
      ((Subtype.val : B → M) ⁻¹' J) (Subtype.val ⁻¹' H) (Subtype.val ⁻¹' K)) :
    H ⊆ D ∨ K ⊆ D := by
  obtain ⟨E, hE, hcover, -⟩ := hS.exists_boundary_disk_complement hD hDB
  by_contra hn
  obtain ⟨hH, hK⟩ := not_or.mp hn
  obtain ⟨x, hxH, hxD⟩ := not_subset.mp hH
  obtain ⟨y, hyK, hyD⟩ := not_subset.mp hK
  have hEB : E ⊆ B := hcover ▸ subset_union_right
  have hconn : IsPreconnected ((Subtype.val : B → M) ⁻¹' (E \ J)) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr (sdiff_subset.trans hEB)]
    exact hE.isConnected_sdiff_boundary.isPreconnected
  have hxE : x ∈ E \ J :=
    ⟨(hcover.symm ▸ hHB hxH).resolve_left hxD, fun hxJ => hxD (hD.boundary_subset hxJ)⟩
  have hyE : y ∈ E \ J :=
    ⟨(hcover.symm ▸ hKB hyK).resolve_left hyD, fun hyJ => hyD (hD.boundary_subset hyJ)⟩
  exact hsep.not_mem_connectedComponentIn (x := ⟨x, hHB hxH⟩) (y := ⟨y, hKB hyK⟩)
    hxH hyK (hconn.subset_connectedComponentIn hxE (fun _ hz => hz.2) hyE)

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

theorem exists_section34_piercing_circle_essential_in_first_annulus
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ i < cnt e, DifferentialGeometry.Topology.Separates
      ((Subtype.val : (G (ends e).1 '' CpBd (ends e).1) → M₂) ⁻¹' Pg e i)
      (Subtype.val ⁻¹' (G (ends e).1 '' Ab₀ e))
      (Subtype.val ⁻¹' (G (ends e).1 '' Ab₁ e)) ∧
      ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).1 '' Aa e := by
  obtain ⟨i, hi, hsep⟩ := exists_section34_piercing_circle_separating_first_ends hprep hpack e
  have hann := (section34_piercing_annuli hprep hpack e).1
  have hends {D : Set M₂} (hD : IsPLCellOn 2 D (Pg e i)) (hDT : D ⊆ Tp e) :=
    section34_piercing_ends_not_in_inner_cell hprep hpack e hD hDT
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, -⟩ := hprep
  obtain ⟨-, -, -, hEq, -, -, -, -, -, -, hG, -⟩ := hpack
  have hAS : G (ends e).1 '' Aa e ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono ((hAa e).1 ▸ inter_subset_left)
  have hAT : G (ends e).1 '' Aa e ⊆ Tp e := by
    rw [(hEq e).2]
    exact image_mono ((hAa e).1 ▸ inter_subset_right)
  refine ⟨i, hi, hsep, ?_⟩
  rintro ⟨D, hD, hDA⟩
  have hno := hends hD (hDA.trans hAT)
  rcases ((hCp (ends e).1).image (hG (ends e).1)).end_subset_disk_of_separates
    hD (hDA.trans hAS) (hann.first_subset.trans hAS) (hann.second_subset.trans hAS)
    hsep with h | h
  · exact hno.1 h
  · exact hno.2 h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingEssentialTrace.lean ======
