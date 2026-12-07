-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SurfacePartialCapping.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCappingInvariants.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLHomeomorphPartition.lean, DifferentialGeometry/Topology/PiecewiseLinear/CollaredSurfaceCapPartition.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfacePairCapping.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SurfaceCircleCollar
import Submission.DG.Topology.PiecewiseLinear.ManifoldNeighborhood
import Submission.DG.Topology.PiecewiseLinear.AnnulusCapping
import Submission.DG.Topology.PiecewiseLinear.OrientableSurfaceEulerParity
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphGluing
import Submission.DG.Topology.PiecewiseLinear.CollaredTraceUnion

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfacePartialCapping.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_surface_union_disk_of_circle_collar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    {Δ : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hmeet : K.space ∩ Δ = r '' stdSimplexBoundary 2)
    (hcollar : HasPLCircleCollar K.space (r '' stdSimplexBoundary 2)) :
    ∃ (Q : Geometry.SimplicialComplex ℝ E) (hQfin : Q.faces.Finite),
      letI := hQfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 Q ∧ Q.space = K.space ∪ Δ ∧
      (boundaryComplex 2 Q).space = (boundaryComplex 2 K).space \ r '' stdSimplexBoundary 2 := by
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  let G := r '' stdSimplexBoundary 2
  have hGΔ : G ⊆ Δ := (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  obtain ⟨W, ρ, hρ, hρ0, hW, hWnear⟩ := hcollar.2 univ isOpen_univ (subset_univ _)
  have hWK : W ⊆ K.space := hW.trans inter_subset_left
  have hGW : G ⊆ W := fun x hx => hρ0 x hx ▸ hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
  have hWΔ : W ∩ Δ = G := Subset.antisymm
    (fun x hx => hmeet.subset ⟨hWK hx.1, hx.2⟩) (fun x hx => ⟨hGW hx, hGΔ hx⟩)
  obtain ⟨q, hq, -, hΔq⟩ := hr.exists_isPLHomeomorphOn_union_collar zero_lt_one hρ hρ0 hWΔ
  have hΔ : IsPLBall 2 Δ := ⟨r, hr⟩
  have hΔW : IsPLBall 2 (Δ ∪ W) := ⟨q, hq⟩
  obtain ⟨D, hDfin, hDspace⟩ := hΔ.isPolyhedron.exists_simplicialComplex
  obtain ⟨P, hPfin, hPspace⟩ := hΔW.isPolyhedron.exists_simplicialComplex
  obtain ⟨Q, hQfin, hQspace⟩ :=
    ((isPolyhedron_space K).union hΔ.isPolyhedron).exists_simplicialComplex
  let _ : Finite D.faces := hDfin.to_subtype
  let _ : Finite P.faces := hPfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  have hD : IsPLBall 2 D.space := hDspace.symm ▸ hΔ
  have hP : IsPLBall 2 P.space := hPspace.symm ▸ hΔW
  have hDb : (boundaryComplex 2 D).space = G := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex D (hDspace.symm ▸ hr),
      simplexBoundary_stdVertices_space]
  have hPb : (boundaryComplex 2 P).space = q '' stdSimplexBoundary 2 := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex P (hPspace.symm ▸ hq),
      simplexBoundary_stdVertices_space]
  have hKQ : K.space ⊆ Q.space := hQspace.symm ▸ subset_union_left
  have hDQ : D.space ⊆ Q.space := hDspace.subset.trans (hQspace.symm ▸ subset_union_right)
  have hPQ : P.space ⊆ Q.space := by
    rw [hPspace, hQspace]
    exact union_subset subset_union_right (hWK.trans subset_union_left)
  have hKnear : ∀ x ∉ Δ, K.space ∈ 𝓝[Q.space] x := by
    intro x hx
    refine mem_nhdsWithin.mpr ⟨Δᶜ, hΔ.isPolyhedron.isClosed.isOpen_compl, hx, ?_⟩
    rintro y ⟨hyΔ, hyQ⟩
    exact (hQspace.subset hyQ).resolve_right hyΔ
  have hDnear : ∀ x ∉ K.space, D.space ∈ 𝓝[Q.space] x := by
    intro x hx
    rw [hDspace]
    refine mem_nhdsWithin.mpr
      ⟨K.spaceᶜ, (isPolyhedron_space K).isClosed.isOpen_compl, hx, ?_⟩
    rintro y ⟨hyK, hyQ⟩
    exact (hQspace.subset hyQ).resolve_left hyK
  have hPnear : ∀ x ∈ G, P.space ∈ 𝓝[Q.space] x := by
    intro x hx
    obtain ⟨O, hO, hGO, hOW⟩ := mem_nhdsSetWithin.mp hWnear
    rw [hPspace]
    refine mem_nhdsWithin.mpr ⟨O, hO, hGO hx, ?_⟩
    rintro y ⟨hyO, hyQ⟩
    rcases hQspace.subset hyQ with hyK | hyΔ
    · exact Or.inr (hOW ⟨hyO, hyK⟩)
    · exact Or.inl hyΔ
  have hQ : IsCombinatorialManifoldWithBoundary 2 Q := by
    intro x hx
    by_cases hxG : x ∈ G
    · exact isPLSphere_or_isPLBall_geometricLink_of_manifold_neighborhood Q P
        hP.isCombinatorialManifoldWithBoundary hPQ hx (hPnear x hxG)
    · have hxQ := Q.subset_space hx (Finset.mem_singleton_self x)
      rcases hQspace.subset hxQ with hxK | hxΔ
      · exact isPLSphere_or_isPLBall_geometricLink_of_manifold_neighborhood Q K hK hKQ hx
          (hKnear x (fun hxΔ => hxG (hmeet.subset ⟨hxK, hxΔ⟩)))
      · exact isPLSphere_or_isPLBall_geometricLink_of_manifold_neighborhood Q D
          hD.isCombinatorialManifoldWithBoundary hDQ hx
          (hDnear x (fun hxK => hxG (hmeet.subset ⟨hxK, hxΔ⟩)))
  refine ⟨Q, hQfin, hQ, hQspace, ?_⟩
  ext x
  constructor
  · intro hxB
    have hxQ := boundaryComplex_space_subset 2 Q hxB
    have hxG : x ∉ G := by
      intro hxG
      have hxP : x ∈ P.space := hPspace.symm ▸ Or.inl (hGΔ hxG)
      have hxPB := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin (n := 1) Q P
        hQ hP.isCombinatorialManifoldWithBoundary hPQ hxP (hPnear x hxG)).mpr hxB
      exact disjoint_left.mp hΔq (hGΔ hxG) (hPb ▸ hxPB)
    rcases hQspace.subset hxQ with hxK | hxΔ
    · exact ⟨(mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin (n := 1) Q K
        hQ hK hKQ hxK (hKnear x (fun hxΔ => hxG (hmeet.subset ⟨hxK, hxΔ⟩)))).mpr hxB, hxG⟩
    · have hxD : x ∈ D.space := hDspace.symm ▸ hxΔ
      have hxDB := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin (n := 1) Q D
        hQ hD.isCombinatorialManifoldWithBoundary hDQ hxD
        (hDnear x (fun hxK => hxG (hmeet.subset ⟨hxK, hxΔ⟩)))).mpr hxB
      exact (hxG (hDb ▸ hxDB)).elim
  · rintro ⟨hxB, hxG⟩
    have hxK := boundaryComplex_space_subset 2 K hxB
    exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin (n := 1) Q K hQ hK hKQ hxK
      (hKnear x (fun hxΔ => hxG (hmeet.subset ⟨hxK, hxΔ⟩)))).mp hxB

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfacePartialCapping.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCappingInvariants.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_surface_of_isPLHomeomorphOn_union_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hKo : IsOrientable 2 K)
    {Δ : Set E} {L : Set F} {r : (Fin 3 → ℝ) → E} {f : E → F}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hmeet : K.space ∩ Δ = r '' stdSimplexBoundary 2)
    (hcollar : HasPLCircleCollar K.space (r '' stdSimplexBoundary 2))
    (hf : IsPLHomeomorphOn f (K.space ∪ Δ) L) :
    ∃ (Q : Geometry.SimplicialComplex ℝ F) (hQfin : Q.faces.Finite),
      letI := hQfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 Q ∧ IsOrientable 2 Q ∧ Q.space = L ∧
      (boundaryComplex 2 Q).space = f '' ((boundaryComplex 2 K).space \
        r '' stdSimplexBoundary 2) ∧ eulerChar Q = eulerChar K + 1 := by
  let _ : DecidableEq E := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq F := fun a b => Classical.propDecidable (a = b)
  have hΔ : IsPLBall 2 Δ := ⟨r, hr⟩
  have hJ : IsPLSphere 1 (r '' stdSimplexBoundary 2) :=
    hr.isPLSphere_image_stdSimplexBoundary
  have hL : IsPolyhedron L := hf.image_eq ▸
    ((isPolyhedron_space K).union hΔ.isPolyhedron).image_of_isPiecewiseAffineOn
      hf.isPiecewiseAffineOn hf.bijOn.injOn
  obtain ⟨C, hCfin, hC, hCspace, hCb⟩ :=
    hK.exists_surface_union_disk_of_circle_collar K hr hmeet hcollar
  obtain ⟨D, hDfin, hDspace⟩ := hΔ.isPolyhedron.exists_simplicialComplex
  obtain ⟨Q, hQfin, hQspace⟩ := hL.exists_simplicialComplex
  let _ : Finite C.faces := hCfin.to_subtype
  let _ : Finite D.faces := hDfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  have hD : IsPLBall 2 D.space := hDspace.symm ▸ hΔ
  have hCD : C.space = K.space ∪ D.space := by rw [hDspace, hCspace]
  have hmeetD : K.space ∩ D.space = r '' stdSimplexBoundary 2 := by rw [hDspace, hmeet]
  have hCo : IsOrientable 2 C := IsOrientable.of_space_eq_union hC hK
    hD.isCombinatorialManifoldWithBoundary hCD
    (hmeetD.symm ▸ hJ.isConnected.isPreconnected) hKo (isOrientable_of_isPLBall hD)
  have hfCQ : IsPLHomeomorphOn f C.space Q.space := by rw [hCspace, hQspace]; exact hf
  have hQ := hC.of_isPLHomeomorphOn hfCQ
  have hQo := (isOrientable_iff_of_isPLHomeomorphOn hC hfCQ).mp hCo
  have hχ := eulerChar_eq_add_of_space_union_of_isPLSphere_one C K D hCD (hmeetD.symm ▸ hJ)
  have hDχ := eulerChar_of_isPLBall D hD
  have hCQχ := eulerChar_eq_of_isPLHomeomorphOn C Q hfCQ
  refine ⟨Q, hQfin, hQ, hQo, hQspace, ?_, by omega⟩
  rw [boundaryComplex_space_of_isPLHomeomorphOn C Q hC hfCQ, hCb]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCappingInvariants.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLHomeomorphPartition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem image_sdiff_of_fixed_complement {α : Type*} {f : α → α} {P Q R O : Set α}
    (h : BijOn f P Q) (hRP : R ⊆ P) (hout : Q \ O = P \ O)
    (hfix : EqOn f id (P \ O)) : (f '' R) \ O = R \ O := by
  ext y
  constructor
  · rintro ⟨⟨x, hxR, rfl⟩, hfxO⟩
    have hfxP : f x ∈ P \ O := hout.subset ⟨h.mapsTo (hRP hxR), hfxO⟩
    have heq : x = f x := h.injOn (hRP hxR) hfxP.1 (hfix hfxP).symm
    exact ⟨heq ▸ hxR, hfxO⟩
  · rintro ⟨hyR, hyO⟩
    exact ⟨⟨y, hyR, hfix ⟨hRP hyR, hyO⟩⟩, hyO⟩

theorem exists_partition_of_isPLHomeomorphOn_union
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P₀ P₁ D Q O : Set E} {f : E → E}
    (hP₀ : IsPolyhedron P₀) (hP₁ : IsPolyhedron P₁) (hD : IsPolyhedron D)
    (hdis : Disjoint (P₀ ∪ D) P₁) (hDO : D ⊆ O)
    (hf : IsPLHomeomorphOn f ((P₀ ∪ P₁) ∪ D) Q)
    (hout : Q \ O = (P₀ ∪ P₁) \ O) (hfix : EqOn f id ((P₀ ∪ P₁) \ O)) :
    ∃ Q₀ Q₁ : Set E, IsPLHomeomorphOn f (P₀ ∪ D) Q₀ ∧ IsPLHomeomorphOn f P₁ Q₁ ∧
      IsPolyhedron Q₀ ∧ IsPolyhedron Q₁ ∧ Disjoint Q₀ Q₁ ∧ Q = Q₀ ∪ Q₁ ∧
      Q₀ \ O = P₀ \ O ∧ Q₁ \ O = P₁ \ O := by
  have h₀sub : P₀ ∪ D ⊆ (P₀ ∪ P₁) ∪ D := by
    rintro x (hx₀ | hxD)
    · exact Or.inl (Or.inl hx₀)
    · exact Or.inr hxD
  have h₁sub : P₁ ⊆ (P₀ ∪ P₁) ∪ D := fun x hx => Or.inl (Or.inr hx)
  have hsource : (P₀ ∪ P₁) ∪ D = (P₀ ∪ D) ∪ P₁ := by
    ext x
    simp only [mem_union]
    tauto
  have hsourceOut : ((P₀ ∪ P₁) ∪ D) \ O = (P₀ ∪ P₁) \ O := by
    rw [union_sdiff_distrib, sdiff_eq_empty.mpr hDO, union_empty]
  have hfixed : EqOn f id (((P₀ ∪ P₁) ∪ D) \ O) := by
    rw [hsourceOut]
    exact hfix
  have htarget : Q \ O = ((P₀ ∪ P₁) ∪ D) \ O := hout.trans hsourceOut.symm
  have hf₀ := hf.restrict (hP₀.union hD) h₀sub
  have hf₁ := hf.restrict hP₁ h₁sub
  refine ⟨f '' (P₀ ∪ D), f '' P₁, hf₀, hf₁,
    (hP₀.union hD).image_of_isPiecewiseAffineOn hf₀.isPiecewiseAffineOn hf₀.bijOn.injOn,
    hP₁.image_of_isPiecewiseAffineOn hf₁.isPiecewiseAffineOn hf₁.bijOn.injOn, ?_, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro y ⟨a, ha, hay⟩ ⟨b, hb, hby⟩
    have hab := hf.bijOn.injOn (h₀sub ha) (h₁sub hb) (hay.trans hby.symm)
    exact disjoint_left.mp hdis ha (hab.symm ▸ hb)
  · rw [← hf.image_eq, hsource, image_union]
  · rw [image_sdiff_of_fixed_complement hf.bijOn h₀sub htarget hfixed,
      union_sdiff_distrib, sdiff_eq_empty.mpr hDO, union_empty]
  · exact image_sdiff_of_fixed_complement hf.bijOn h₁sub htarget hfixed

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLHomeomorphPartition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CollaredSurfaceCapPartition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_collared_partition_of_circle_cap {L₀ L₁ Δ L' T O G : Set E3} {f : E3 → E3}
    (hL₀ : IsPolyhedron L₀) (hL₁ : IsPolyhedron L₁) (hΔ : IsPolyhedron Δ)
    (hdis : Disjoint L₀ L₁) (hGL₀ : G ⊆ L₀) (hmeet : (L₀ ∪ L₁) ∩ Δ = G)
    (hΔO : Δ ⊆ O) (hf : IsPLHomeomorphOn f ((L₀ ∪ L₁) ∪ Δ) L')
    (hout : L' \ O = (L₀ ∪ L₁) \ O)
    (hfix : EqOn f id (((L₀ ∪ L₁) \ O) ∪ (((L₀ ∪ L₁) ∩ T) \ G)))
    (hnew : HasFiniteCollaredTrace L' T) (htrace : L' ∩ T = ((L₀ ∪ L₁) ∩ T) \ G) :
    ∃ Q₀ Q₁ : Set E3, IsPLHomeomorphOn f (L₀ ∪ Δ) Q₀ ∧ IsPLHomeomorphOn f L₁ Q₁ ∧
      HasFiniteCollaredTrace Q₀ T ∧ HasFiniteCollaredTrace Q₁ T ∧ Disjoint Q₀ Q₁ ∧
      L' = Q₀ ∪ Q₁ ∧ Q₀ \ O = L₀ \ O ∧ Q₁ \ O = L₁ \ O ∧
      Q₀ ∩ T = (L₀ ∩ T) \ G ∧ Q₁ ∩ T = L₁ ∩ T := by
  have hΔL₁ : Disjoint Δ L₁ := disjoint_left.mpr fun x hxΔ hxL₁ =>
    disjoint_left.mp hdis (hGL₀ (hmeet.subset ⟨Or.inr hxL₁, hxΔ⟩)) hxL₁
  have hwholeDis : Disjoint (L₀ ∪ Δ) L₁ := disjoint_union_left.mpr ⟨hdis, hΔL₁⟩
  obtain ⟨Q₀, Q₁, hf₀, hf₁, hQ₀, hQ₁, hQdis, hcover, hout₀, hout₁⟩ :=
    exists_partition_of_isPLHomeomorphOn_union hL₀ hL₁ hΔ hwholeDis hΔO hf hout
      (hfix.mono subset_union_left)
  have hstate : HasFiniteCollaredTrace (Q₀ ∪ Q₁) T := hcover ▸ hnew
  have hstate₀ := hstate.of_disjoint_union_left hQ₀ hQ₁.isClosed hQdis
  have hstate₁ := hstate.of_disjoint_union_right hQ₀.isClosed hQ₁ hQdis
  have hpoint : ∀ x ∈ (L₀ ∪ L₁) ∩ T, x ∉ G → f x = x :=
    fun _ hx hxG => hfix (Or.inr ⟨hx, hxG⟩)
  have hGdis : Disjoint G L₁ := hdis.mono_left hGL₀
  have htrace₀ : Q₀ ∩ T = (L₀ ∩ T) \ G := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hxQ₀, hxT⟩
      have hx := htrace.subset ⟨hcover.symm ▸ Or.inl hxQ₀, hxT⟩
      rcases hx.1.1 with hxL₀ | hxL₁
      · exact ⟨⟨hxL₀, hxT⟩, hx.2⟩
      · have hxQ₁ : x ∈ Q₁ := hpoint x ⟨Or.inr hxL₁, hxT⟩ hx.2 ▸ hf₁.bijOn.mapsTo hxL₁
        exact (disjoint_left.mp hQdis hxQ₀ hxQ₁).elim
    · rintro x ⟨⟨hxL₀, hxT⟩, hxG⟩
      exact ⟨hpoint x ⟨Or.inl hxL₀, hxT⟩ hxG ▸ hf₀.bijOn.mapsTo (Or.inl hxL₀), hxT⟩
  have htrace₁ : Q₁ ∩ T = L₁ ∩ T := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hxQ₁, hxT⟩
      have hx := htrace.subset ⟨hcover.symm ▸ Or.inr hxQ₁, hxT⟩
      rcases hx.1.1 with hxL₀ | hxL₁
      · have hxQ₀ : x ∈ Q₀ := hpoint x ⟨Or.inl hxL₀, hxT⟩ hx.2 ▸
          hf₀.bijOn.mapsTo (Or.inl hxL₀)
        exact (disjoint_left.mp hQdis hxQ₀ hxQ₁).elim
      · exact ⟨hxL₁, hxT⟩
    · rintro x ⟨hxL₁, hxT⟩
      have hxG : x ∉ G := fun hxG => disjoint_left.mp hGdis hxG hxL₁
      exact ⟨hpoint x ⟨Or.inr hxL₁, hxT⟩ hxG ▸ hf₁.bijOn.mapsTo hxL₁, hxT⟩
  exact ⟨Q₀, Q₁, hf₀, hf₁, hstate₀, hstate₁, hQdis, hcover,
    hout₀, hout₁, htrace₀, htrace₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CollaredSurfaceCapPartition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfacePairCapping.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_orientable_surface_pair_of_circle_cap [d : DecidableEq E3]
    (X₀ X₁ : Geometry.SimplicialComplex ℝ E3) [Finite X₀.faces] [Finite X₁.faces]
    (hX₀ : IsCombinatorialManifoldWithBoundary 2 X₀) (hX₀o : IsOrientable 2 X₀)
    (hX₁ : IsCombinatorialManifoldWithBoundary 2 X₁) (hX₁o : IsOrientable 2 X₁)
    {Δ L' T O : Set E3} {r : (Fin 3 → ℝ) → E3} {f : E3 → E3}
    (htrace₀ : HasFiniteCollaredTrace X₀.space T) (hdis : Disjoint X₀.space X₁.space)
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hG₀ : r '' stdSimplexBoundary 2 ∈ traceCircles X₀.space T)
    (hmeet : (X₀.space ∪ X₁.space) ∩ Δ = r '' stdSimplexBoundary 2) (hΔO : Δ ⊆ O)
    (hf : IsPLHomeomorphOn f ((X₀.space ∪ X₁.space) ∪ Δ) L')
    (hout : L' \ O = (X₀.space ∪ X₁.space) \ O)
    (hfix : EqOn f id (((X₀.space ∪ X₁.space) \ O) ∪
      (((X₀.space ∪ X₁.space) ∩ T) \ r '' stdSimplexBoundary 2)))
    (hnew : HasFiniteCollaredTrace L' T)
    (htrace : L' ∩ T = ((X₀.space ∪ X₁.space) ∩ T) \ r '' stdSimplexBoundary 2)
    (hboundary₀ : (boundaryComplex 2 X₀).space ∩ O ⊆ T)
    (hboundary₁ : (boundaryComplex 2 X₁).space ∩ O ⊆ T) :
    ∃ (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3)
      (hQ₀fin : Q₀.faces.Finite) (hQ₁fin : Q₁.faces.Finite),
      letI := hQ₀fin.to_subtype
      letI := hQ₁fin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 Q₀ ∧ IsOrientable 2 Q₀ ∧
      IsCombinatorialManifoldWithBoundary 2 Q₁ ∧ IsOrientable 2 Q₁ ∧
      HasFiniteCollaredTrace Q₀.space T ∧ HasFiniteCollaredTrace Q₁.space T ∧
      IsPLHomeomorphOn f (X₀.space ∪ Δ) Q₀.space ∧ IsPLHomeomorphOn f X₁.space Q₁.space ∧
      Disjoint Q₀.space Q₁.space ∧ L' = Q₀.space ∪ Q₁.space ∧
      Q₀.space \ O = X₀.space \ O ∧ Q₁.space \ O = X₁.space \ O ∧
      Q₀.space ∩ T = (X₀.space ∩ T) \ r '' stdSimplexBoundary 2 ∧
      Q₁.space ∩ T = X₁.space ∩ T ∧
      (boundaryComplex 2 Q₀).space = (boundaryComplex 2 X₀).space \ r '' stdSimplexBoundary 2 ∧
      (boundaryComplex 2 Q₁).space = (boundaryComplex 2 X₁).space ∧
      eulerChar Q₀ = eulerChar X₀ + 1 ∧ eulerChar Q₁ = eulerChar X₁ := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  have hΔ : IsPLBall 2 Δ := ⟨r, hr⟩
  have hGsub : r '' stdSimplexBoundary 2 ⊆ X₀.space :=
    (traceCircles_subset hG₀).trans inter_subset_left
  have hmeet₀ : X₀.space ∩ Δ = r '' stdSimplexBoundary 2 := Subset.antisymm
    (fun x hx => hmeet.subset ⟨Or.inl hx.1, hx.2⟩)
    (fun x hx => ⟨hGsub hx, (hmeet.symm.subset hx).2⟩)
  obtain ⟨P₀, P₁, hf₀, hf₁, hstate₀, hstate₁, hPdis, hcover, hout₀, hout₁, hmeet₀T, hmeet₁T⟩ :=
    exists_collared_partition_of_circle_cap (isPolyhedron_space X₀) (isPolyhedron_space X₁)
      hΔ.isPolyhedron hdis hGsub hmeet hΔO hf hout hfix hnew htrace
  obtain ⟨Q₀, hQ₀fin, hQ₀, hQ₀o, hQ₀space, hQ₀b, hQ₀χ⟩ :=
    hX₀.exists_surface_of_isPLHomeomorphOn_union_disk X₀ hX₀o hr hmeet₀
      (htrace₀.circleCollar _ hG₀) hf₀
  obtain ⟨Q₁, hQ₁fin, hQ₁space⟩ := hstate₁.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q₀.faces := hQ₀fin.to_subtype
  let _ : Finite Q₁.faces := hQ₁fin.to_subtype
  have hfQ₀ : IsPLHomeomorphOn f (X₀.space ∪ Δ) Q₀.space := by rw [hQ₀space]; exact hf₀
  have hfQ₁ : IsPLHomeomorphOn f X₁.space Q₁.space := by rw [hQ₁space]; exact hf₁
  have hQ₁ := hX₁.of_isPLHomeomorphOn hfQ₁
  have hQ₁o := (isOrientable_iff_of_isPLHomeomorphOn hX₁ hfQ₁).mp hX₁o
  have hfix₀ : EqOn f id ((boundaryComplex 2 X₀).space \ r '' stdSimplexBoundary 2) := by
    apply hfix.mono
    intro x hx
    have hxX := boundaryComplex_space_subset 2 X₀ hx.1
    by_cases hxO : x ∈ O
    · exact Or.inr ⟨⟨Or.inl hxX, hboundary₀ ⟨hx.1, hxO⟩⟩, hx.2⟩
    · exact Or.inl ⟨Or.inl hxX, hxO⟩
  have hfix₁ : EqOn f id (boundaryComplex 2 X₁).space := by
    apply hfix.mono
    intro x hx
    have hxX := boundaryComplex_space_subset 2 X₁ hx
    have hxG : x ∉ r '' stdSimplexBoundary 2 := fun hxG =>
      disjoint_left.mp hdis (hGsub hxG) hxX
    by_cases hxO : x ∈ O
    · exact Or.inr ⟨⟨Or.inr hxX, hboundary₁ ⟨hx, hxO⟩⟩, hxG⟩
    · exact Or.inl ⟨Or.inr hxX, hxO⟩
  have hQ₀b' : (boundaryComplex 2 Q₀).space =
      (boundaryComplex 2 X₀).space \ r '' stdSimplexBoundary 2 := by
    rw [hQ₀b]
    simpa only [image_id] using hfix₀.image_eq
  have hQ₁b : (boundaryComplex 2 Q₁).space = (boundaryComplex 2 X₁).space := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn X₁ Q₁ hX₁ hfQ₁]
    simpa only [image_id] using hfix₁.image_eq
  refine ⟨Q₀, Q₁, hQ₀fin, hQ₁fin, hQ₀, hQ₀o, hQ₁, hQ₁o,
    hQ₀space.symm ▸ hstate₀, hQ₁space.symm ▸ hstate₁, hfQ₀, hfQ₁,
    ?_, ?_, ?_, ?_, ?_, ?_, hQ₀b', hQ₁b, hQ₀χ,
    (eulerChar_eq_of_isPLHomeomorphOn X₁ Q₁ hfQ₁).symm⟩
  · rwa [hQ₀space, hQ₁space]
  · rwa [hQ₀space, hQ₁space]
  · rwa [hQ₀space]
  · rwa [hQ₁space]
  · rwa [hQ₀space]
  · rwa [hQ₁space]

theorem exists_orientable_surface_pair_of_trace_cap [d : DecidableEq E3]
    (X₀ X₁ : Geometry.SimplicialComplex ℝ E3) [Finite X₀.faces] [Finite X₁.faces]
    (hX₀ : IsCombinatorialManifoldWithBoundary 2 X₀) (hX₀o : IsOrientable 2 X₀)
    (hX₁ : IsCombinatorialManifoldWithBoundary 2 X₁) (hX₁o : IsOrientable 2 X₁)
    {Δ L' T O : Set E3} {r : (Fin 3 → ℝ) → E3} {f : E3 → E3}
    (htrace₀ : HasFiniteCollaredTrace X₀.space T)
    (htrace₁ : HasFiniteCollaredTrace X₁.space T) (hdis : Disjoint X₀.space X₁.space)
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hG : r '' stdSimplexBoundary 2 ∈ traceCircles (X₀.space ∪ X₁.space) T)
    (hmeet : (X₀.space ∪ X₁.space) ∩ Δ = r '' stdSimplexBoundary 2) (hΔO : Δ ⊆ O)
    (hf : IsPLHomeomorphOn f ((X₀.space ∪ X₁.space) ∪ Δ) L')
    (hout : L' \ O = (X₀.space ∪ X₁.space) \ O)
    (hfix : EqOn f id (((X₀.space ∪ X₁.space) \ O) ∪
      (((X₀.space ∪ X₁.space) ∩ T) \ r '' stdSimplexBoundary 2)))
    (hnew : HasFiniteCollaredTrace L' T)
    (htrace : L' ∩ T = ((X₀.space ∪ X₁.space) ∩ T) \ r '' stdSimplexBoundary 2)
    (hboundary₀ : (boundaryComplex 2 X₀).space ∩ O ⊆ T)
    (hboundary₁ : (boundaryComplex 2 X₁).space ∩ O ⊆ T) :
    ∃ (Q₀ Q₁ : Geometry.SimplicialComplex ℝ E3)
      (hQ₀fin : Q₀.faces.Finite) (hQ₁fin : Q₁.faces.Finite),
      letI := hQ₀fin.to_subtype
      letI := hQ₁fin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 Q₀ ∧ IsOrientable 2 Q₀ ∧
      IsCombinatorialManifoldWithBoundary 2 Q₁ ∧ IsOrientable 2 Q₁ ∧
      HasFiniteCollaredTrace Q₀.space T ∧ HasFiniteCollaredTrace Q₁.space T ∧
      Disjoint Q₀.space Q₁.space ∧ L' = Q₀.space ∪ Q₁.space ∧
      Q₀.space \ O = X₀.space \ O ∧ Q₁.space \ O = X₁.space \ O ∧
      Q₀.space ∩ T = (X₀.space ∩ T) \ r '' stdSimplexBoundary 2 ∧
      Q₁.space ∩ T = (X₁.space ∩ T) \ r '' stdSimplexBoundary 2 ∧
      (boundaryComplex 2 Q₀).space = (boundaryComplex 2 X₀).space \ r '' stdSimplexBoundary 2 ∧
      (boundaryComplex 2 Q₁).space = (boundaryComplex 2 X₁).space \ r '' stdSimplexBoundary 2 ∧
      ((r '' stdSimplexBoundary 2 ∈ traceCircles X₀.space T ∧
        IsPLHomeomorphOn f (X₀.space ∪ Δ) Q₀.space ∧
        IsPLHomeomorphOn f X₁.space Q₁.space ∧
        eulerChar Q₀ = eulerChar X₀ + 1 ∧ eulerChar Q₁ = eulerChar X₁) ∨
        (r '' stdSimplexBoundary 2 ∈ traceCircles X₁.space T ∧
          IsPLHomeomorphOn f X₀.space Q₀.space ∧
          IsPLHomeomorphOn f (X₁.space ∪ Δ) Q₁.space ∧
          eulerChar Q₀ = eulerChar X₀ ∧ eulerChar Q₁ = eulerChar X₁ + 1)) := by
  have hd : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  have hseams := traceCircles_eq_union_of_disjoint htrace₀.finiteTrace htrace₁.finiteTrace
    htrace₀.traceCover htrace₁.traceCover hdis
  rcases hseams.subset hG with hG₀ | hG₁
  · obtain ⟨Q₀, Q₁, hQ₀fin, hQ₁fin, hQ₀, hQ₀o, hQ₁, hQ₁o, hstate₀, hstate₁,
        hf₀, hf₁, hQdis, hcover, hout₀, hout₁, hmeet₀, hmeet₁, hQ₀b, hQ₁b, hχ₀, hχ₁⟩ :=
      exists_orientable_surface_pair_of_circle_cap X₀ X₁ hX₀ hX₀o hX₁ hX₁o htrace₀ hdis
        hr hG₀ hmeet hΔO hf hout hfix hnew htrace hboundary₀ hboundary₁
    let _ : Finite Q₀.faces := hQ₀fin.to_subtype
    let _ : Finite Q₁.faces := hQ₁fin.to_subtype
    have hdiff (V : Set E3) (hV : V ⊆ X₁.space) : V \ r '' stdSimplexBoundary 2 = V :=
      Subset.antisymm sdiff_subset fun x hx => ⟨hx, fun hxG =>
        disjoint_left.mp hdis (traceCircles_subset hG₀ hxG).1 (hV hx)⟩
    exact ⟨Q₀, Q₁, hQ₀fin, hQ₁fin, hQ₀, hQ₀o, hQ₁, hQ₁o, hstate₀, hstate₁,
      hQdis, hcover, hout₀, hout₁, hmeet₀, hmeet₁.trans (hdiff _ inter_subset_left).symm,
      hQ₀b, hQ₁b.trans (hdiff _ (boundaryComplex_space_subset 2 X₁)).symm,
      Or.inl ⟨hG₀, hf₀, hf₁, hχ₀, hχ₁⟩⟩
  · obtain ⟨Q₁, Q₀, hQ₁fin, hQ₀fin, hQ₁, hQ₁o, hQ₀, hQ₀o, hstate₁, hstate₀,
        hf₁, hf₀, hQdis, hcover, hout₁, hout₀, hmeet₁, hmeet₀, hQ₁b, hQ₀b, hχ₁, hχ₀⟩ :=
      exists_orientable_surface_pair_of_circle_cap X₁ X₀ hX₁ hX₁o hX₀ hX₀o htrace₁ hdis.symm
        hr hG₁ (by rwa [union_comm X₁.space X₀.space]) hΔO
        (by rwa [union_comm X₁.space X₀.space])
        (by rwa [union_comm X₁.space X₀.space])
        (by rwa [union_comm X₁.space X₀.space]) hnew
        (by rwa [union_comm X₁.space X₀.space]) hboundary₁ hboundary₀
    let _ : Finite Q₀.faces := hQ₀fin.to_subtype
    let _ : Finite Q₁.faces := hQ₁fin.to_subtype
    have hdiff (V : Set E3) (hV : V ⊆ X₀.space) : V \ r '' stdSimplexBoundary 2 = V :=
      Subset.antisymm sdiff_subset fun x hx => ⟨hx, fun hxG =>
        disjoint_left.mp hdis.symm (traceCircles_subset hG₁ hxG).1 (hV hx)⟩
    exact ⟨Q₀, Q₁, hQ₀fin, hQ₁fin, hQ₀, hQ₀o, hQ₁, hQ₁o, hstate₀, hstate₁,
      hQdis.symm, hcover.trans (union_comm _ _), hout₀, hout₁,
      hmeet₀.trans (hdiff _ inter_subset_left).symm, hmeet₁,
      hQ₀b.trans (hdiff _ (boundaryComplex_space_subset 2 X₀)).symm, hQ₁b,
      Or.inr ⟨hG₁, hf₀, hf₁, hχ₀, hχ₁⟩⟩
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfacePairCapping.lean ======
