-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSplitAnnulus.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSplitLocalTrace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CircleIntersection
import Submission.DG.Topology.PiecewiseLinear.PrismBoundary
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskPair
import Submission.DG.Topology.PiecewiseLinear.SurfaceSplitPrismChart

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSplitAnnulus.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem IsPLSphere.isPathConnected_one {S : Set E} (hS : IsPLSphere 1 S) :
    IsPathConnected S := by
  obtain ⟨f, hf⟩ := hS
  have hpath := ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩).image'
    (hf.isPiecewiseAffineOn.continuousOn.comp continuous_stdTriangleLoop.continuousOn
      fun t ht => stdTriangleLoop_image.subset ⟨t, ht, rfl⟩)
  have himage : (f ∘ stdTriangleLoop) '' Icc (0 : ℝ) 1 = S := by
    rw [image_comp, stdTriangleLoop_image, hf.image_eq]
  exact himage ▸ hpath

open Classical in
theorem IsPLSphere.isPathConnected_sdiff_union_of_disjoint_isPLBall_two
    {S D₀ D₁ : Set E} (hS : IsPLSphere 2 S)
    (hD₀ : IsPLBall 2 D₀) (hD₀S : D₀ ⊆ S)
    (hD₁ : IsPLBall 2 D₁) (hD₁S : D₁ ⊆ S) (hdis : Disjoint D₀ D₁) :
    IsPathConnected (S \ (D₀ ∪ D₁)) := by
  let _ : DecidableEq (Fin 3 → ℝ) := Classical.decEq _
  let _ : DecidableEq ((Fin 3 → ℝ) × ℝ) := Classical.decEq _
  let P : Set (Fin 3 → ℝ) := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
  have hP : IsPLBall 2 P := isPLBall_stdSimplex 2
  obtain ⟨L, hLfin, hLspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 2 L.space := hLspace.symm ▸ hP
  have hprod : IsPLBall 3 (L.space ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hL (isPLBall_Icc zero_lt_one)
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 3 R.space := hRspace.symm ▸ hprod
  let S' : Set ((Fin 3 → ℝ) × ℝ) := (boundaryComplex 3 R).space
  let D₀' : Set ((Fin 3 → ℝ) × ℝ) := L.space ×ˢ {(0 : ℝ)}
  let D₁' : Set ((Fin 3 → ℝ) × ℝ) := L.space ×ˢ {(1 : ℝ)}
  have hboundary : S' =
      L.space ×ˢ {(0 : ℝ), 1} ∪ (boundaryComplex 2 L).space ×ˢ Icc 0 1 := by
    exact boundaryComplex_space_prism L hL zero_lt_one R hRspace
  have hS' : IsPLSphere 2 S' := isPLSphere_boundaryComplex_space_of_isPLBall R hR
  have hD₀' : IsPLBall 2 D₀' :=
    hL.of_isPLHomeomorphOn (hL.isPolyhedron.isPLHomeomorphOn_prod_const 0)
  have hD₁' : IsPLBall 2 D₁' :=
    hL.of_isPLHomeomorphOn (hL.isPolyhedron.isPLHomeomorphOn_prod_const 1)
  have hD₀'S : D₀' ⊆ S' := by
    rw [hboundary]
    rintro ⟨x, t⟩ ⟨hxL, ht⟩
    have ht : t = 0 := by simpa only [mem_singleton_iff] using ht
    subst t
    exact Or.inl ⟨hxL, Or.inl rfl⟩
  have hD₁'S : D₁' ⊆ S' := by
    rw [hboundary]
    rintro ⟨x, t⟩ ⟨hxL, ht⟩
    have ht : t = 1 := by simpa only [mem_singleton_iff] using ht
    subst t
    exact Or.inl ⟨hxL, Or.inr rfl⟩
  have hdis' : Disjoint D₀' D₁' := by
    apply disjoint_left.mpr
    rintro ⟨x, t⟩ ⟨-, ht0⟩ ⟨-, ht1⟩
    have ht0 : t = 0 := by simpa only [mem_singleton_iff] using ht0
    have ht1 : t = 1 := by simpa only [mem_singleton_iff] using ht1
    norm_num [ht0] at ht1
  obtain ⟨q, hq⟩ := hD₀
  obtain ⟨r, hr⟩ := hD₀'
  have hD₀ball : IsPLBall 2 D₀ := ⟨q, hq⟩
  let g := r ∘ Function.invFunOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hg : IsPLHomeomorphOn g D₀ D₀' := hq.symm.trans hr
  obtain ⟨G, hG, hGD₀, hGD₁⟩ := exists_isPLHomeomorphOn_map_disk_pair_eqOn_disk
    hS hS' hD₀ball hD₀S hD₁ hD₁S hdis hD₁' hD₁'S hdis' hg hD₀'S
  have hGD₀image : G '' D₀ = D₀' := hGD₀.image_eq.trans hg.image_eq
  have hGpair : G '' (D₀ ∪ D₁) = D₀' ∪ D₁' := by
    rw [image_union, hGD₀image, hGD₁]
  have htarget : S' \ (D₀' ∪ D₁') =
      (boundaryComplex 2 L).space ×ˢ Ioo (0 : ℝ) 1 := by
    rw [hboundary]
    ext z
    rcases z with ⟨x, t⟩
    constructor
    · rintro ⟨hz, hzend⟩
      rcases hz with ⟨hxL, ht⟩ | ⟨hxJ, ht⟩
      · rcases ht with rfl | rfl
        · exact (hzend (Or.inl ⟨hxL, rfl⟩)).elim
        · exact (hzend (Or.inr ⟨hxL, rfl⟩)).elim
      · have hxL : x ∈ L.space := boundaryComplex_space_subset 2 L hxJ
        have ht0 : t ≠ 0 := fun ht0 => hzend (Or.inl ⟨hxL, ht0⟩)
        have ht1 : t ≠ 1 := fun ht1 => hzend (Or.inr ⟨hxL, ht1⟩)
        exact ⟨hxJ, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    · rintro ⟨hxJ, ht⟩
      have hxL : x ∈ L.space := boundaryComplex_space_subset 2 L hxJ
      refine ⟨Or.inr ⟨hxJ, ht.1.le, ht.2.le⟩, ?_⟩
      rintro (⟨-, ht0⟩ | ⟨-, ht1⟩)
      · exact ht.1.ne ht0.symm
      · exact ht.2.ne ht1
  have htargetPath : IsPathConnected (S' \ (D₀' ∪ D₁')) := by
    rw [htarget]
    exact (isPLSphere_boundaryComplex_space_of_isPLBall L hL).isPathConnected_one.prod
      ((convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num⟩)
  have hpairSub : D₀ ∪ D₁ ⊆ S := union_subset hD₀S hD₁S
  have himage : G '' (S \ (D₀ ∪ D₁)) = S' \ (D₀' ∪ D₁') := by
    rw [hG.bijOn.injOn.image_sdiff_subset hpairSub, hG.image_eq, hGpair]
  have hinvImage : Function.invFunOn G S '' (S' \ (D₀' ∪ D₁')) =
      S \ (D₀ ∪ D₁) := by
    rw [← himage, image_image]
    have hleft : EqOn (Function.invFunOn G S ∘ G) id (S \ (D₀ ∪ D₁)) :=
      fun x hx => hG.bijOn.invOn_invFunOn.1 hx.1
    exact hleft.image_eq.trans (image_id _)
  rw [← hinvImage]
  exact htargetPath.image' (hG.symm.isPiecewiseAffineOn.continuousOn.mono sdiff_subset)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSplitAnnulus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSplitLocalTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsPLHomeomorphOn.isPathConnected_sdiff_of_isPLBall_subset_openSimplex
    {P D : Set E} {p : (Fin 3 → ℝ) → E}
    (hp : IsPLHomeomorphOn p (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hD : IsPLBall 2 D) (hDP : D ⊆ p '' openSimplex (stdVertices 1)) :
    IsPathConnected (P \ D) := by
  classical
  have hP : IsPLBall 2 P := ⟨p, hp⟩
  obtain ⟨L, hLfin, hLspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 2 L.space := hLspace.symm ▸ hP
  have hboundary : p '' stdSimplexBoundary 2 = (boundaryComplex 2 L).space :=
    hp.image_stdSimplexBoundary_eq_boundaryComplex L hLspace
  have hDP' : D ⊆ P := hDP.trans
    ((image_mono openSimplex_stdVertices_subset_stdSimplex).trans hp.image_eq.subset)
  have hDdis : Disjoint D (boundaryComplex 2 L).space := by
    rw [← hboundary, disjoint_left]
    intro x hxD hxJ
    have hx := hDP hxD
    rw [hp.image_openSimplex_stdVertices] at hx
    exact hx.2 hxJ
  have hprod : IsPLBall 3 (L.space ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hL (isPLBall_Icc zero_lt_one)
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 3 R.space := hRspace.symm ▸ hprod
  let S : Set (E × ℝ) := (boundaryComplex 3 R).space
  let D₀ : Set (E × ℝ) := D ×ˢ {(0 : ℝ)}
  let D₁ : Set (E × ℝ) := L.space ×ˢ {(1 : ℝ)}
  have hS : IsPLSphere 2 S := isPLSphere_boundaryComplex_space_of_isPLBall R hR
  have hD₀ : IsPLBall 2 D₀ :=
    hD.of_isPLHomeomorphOn (hD.isPolyhedron.isPLHomeomorphOn_prod_const 0)
  have hD₁ : IsPLBall 2 D₁ :=
    hL.of_isPLHomeomorphOn (hL.isPolyhedron.isPLHomeomorphOn_prod_const 1)
  have hSspace : S =
      L.space ×ˢ ({(0 : ℝ), 1} : Set ℝ) ∪
        (boundaryComplex 2 L).space ×ˢ Icc 0 1 :=
    boundaryComplex_space_prism L hL zero_lt_one R hRspace
  have hD₀S : D₀ ⊆ S := by
    rw [hSspace]
    rintro ⟨x, t⟩ ⟨hxD, ht⟩
    have ht : t = 0 := by simpa only [mem_singleton_iff] using ht
    subst t
    exact Or.inl ⟨hLspace.symm.subset (hDP' hxD), Or.inl rfl⟩
  have hD₁S : D₁ ⊆ S := by
    rw [hSspace]
    rintro ⟨x, t⟩ ⟨hxL, ht⟩
    have ht : t = 1 := by simpa only [mem_singleton_iff] using ht
    subst t
    exact Or.inl ⟨hxL, Or.inr rfl⟩
  have hdis : Disjoint D₀ D₁ := by
    rw [disjoint_left]
    rintro ⟨x, t⟩ ⟨-, ht₀⟩ ⟨-, ht₁⟩
    have ht₀ : t = 0 := by simpa only [mem_singleton_iff] using ht₀
    have ht₁ : t = 1 := by simpa only [mem_singleton_iff] using ht₁
    norm_num [ht₀] at ht₁
  have hpath := hS.isPathConnected_sdiff_union_of_disjoint_isPLBall_two
    hD₀ hD₀S hD₁ hD₁S hdis
  have himage : Prod.fst '' (S \ (D₀ ∪ D₁)) = L.space \ D := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases z with ⟨x, t⟩
      rw [hSspace] at hz
      change x ∈ L.space \ D
      rcases hz.1 with ⟨hxL, ht⟩ | ⟨hxJ, ht⟩
      · rcases ht with rfl | rfl
        · exact ⟨hxL, fun hxD => hz.2 (Or.inl ⟨hxD, rfl⟩)⟩
        · exact (hz.2 (Or.inr ⟨hxL, rfl⟩)).elim
      · exact ⟨boundaryComplex_space_subset 2 L hxJ,
          fun hxD => disjoint_left.mp hDdis hxD hxJ⟩
    · rintro ⟨hxL, hxD⟩
      refine ⟨(x, 0), ⟨?_, ?_⟩, rfl⟩
      · rw [hSspace]
        exact Or.inl ⟨hxL, Or.inl rfl⟩
      · rintro (⟨hxD', -⟩ | ⟨-, ht⟩)
        · exact hxD hxD'
        · norm_num at ht
  have htarget : IsPathConnected (L.space \ D) := by
    rw [← himage]
    exact hpath.image' continuous_fst.continuousOn
  simpa only [hLspace] using htarget

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem not_mem_closure_sdiff_of_mem_nhdsWithin
    {A B : Set E} {x : E} (hA : A ∈ 𝓝[B] x) : x ∉ closure (B \ A) := by
  intro hx
  obtain ⟨O, hO, hxO, hOA⟩ := mem_nhdsWithin.mp hA
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.mp hx O hO hxO
  exact hy.2 (hOA ⟨hyO, hy.1⟩)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_surface_split_local_traces_with_side_trace
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {C Δ D₁ D₂ U : Set E}
    (hΔ : IsPLBall 2 Δ)
    {r₁ r₂ : (Fin 3 → ℝ) → E}
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hr₂ : IsPLHomeomorphOn r₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂)
    (hΔintD₁ : Δ ⊆ r₁ '' openSimplex (stdVertices 1))
    (hΔintD₂ : Δ ⊆ r₂ '' openSimplex (stdVertices 1))
    (hΔD₁ : Δ ⊆ D₁) (hΔD₂ : Δ ⊆ D₂) (hD₁D₂ : D₁ ∩ D₂ = Δ)
    (hD₁K : D₁ ⊆ K.space) (hD₂K : D₂ ⊆ K.space)
    (hD₁C : D₁ ⊆ C) (hD₂C : D₂ ⊆ C)
    (hlocal : D₁ ∪ D₂ ∈ 𝓝ˢ[C] Δ) (hU : U ∈ 𝓝ˢ[K.space] Δ)
    (hUdis : Disjoint U (boundaryComplex 3 K).space) :
    ∃ (N : Set E) (B : Geometry.SimplicialComplex ℝ E)
      (g q₁ : (Fin 3 → ℝ) → E) (A₁ Δ₁ C' : Set E),
      B.faces.Finite ∧ IsPLBall 3 N ∧ IsPLBall 3 B.space ∧
      Δ ⊆ N ∧ N ⊆ K.space ∧ N ⊆ U ∧
      (∀ x ∈ Δ, N ∈ 𝓝[K.space] x) ∧ B.space ⊆ N ∧
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₂ ∩ N) ∧
      D₂ ∩ N ⊆ (boundaryComplex 3 B).space ∧
      A₁ = N ∩ closure (D₁ \ Δ) ∧ A₁ ⊆ B.space ∧
      IsPLBall 2 Δ₁ ∧ Δ₁ ⊆ (boundaryComplex 3 B).space ∧
      (boundaryComplex 3 B).space = (D₂ ∩ N) ∪ Δ₁ ∧
      (D₂ ∩ N) ∩ Δ₁ = g '' stdSimplexBoundary 2 ∧
      C' = (C \ (A₁ \ ((D₂ ∩ N) ∪ Δ₁))) ∪ Δ₁ ∧
      C ∩ B.space = (D₂ ∩ N) ∪ A₁ ∧
      C' ∩ B.space = (D₂ ∩ N) ∪ Δ₁ ∧
      C' \ B.space = C \ B.space ∧
      IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₁ ∩ N) ∧
      D₁ ∩ B.space = D₁ ∩ N ∧
       q₁ '' stdSimplexBoundary 2 ⊆ (boundaryComplex 3 B).space ∧
       Disjoint (q₁ '' stdSimplexBoundary 2) (D₂ ∩ N) ∧
       closure (D₁ \ (D₁ ∩ N)) ∩ (D₁ ∩ N) = q₁ '' stdSimplexBoundary 2 ∧
       r₁ '' stdSimplexBoundary 2 ⊆ closure (D₁ \ (D₁ ∩ N)) ∧
       A₁ ∩ (boundaryComplex 3 B).space ⊆
         (D₂ ∩ N) ∪ q₁ '' stdSimplexBoundary 2 := by
  classical
  let J₁ := r₁ '' stdSimplexBoundary 2
  have hJ₁closed : IsClosed J₁ := hr₁.isPLSphere_image_stdSimplexBoundary.isPolyhedron.isClosed
  have hΔJ₁ : Δ ⊆ J₁ᶜ := by
    intro x hx
    have hx' := hΔintD₁ hx
    rw [hr₁.image_openSimplex_stdVertices] at hx'
    exact hx'.2
  have hJ₁nhds : J₁ᶜ ∈ 𝓝ˢ Δ := mem_nhdsSet_iff_forall.mpr fun x hx =>
    hJ₁closed.isOpen_compl.mem_nhds (hΔJ₁ hx)
  obtain ⟨O, hO, hΔO, hOC⟩ := mem_nhdsSetWithin.mp hlocal
  have hOnhds : O ∈ 𝓝ˢ Δ := mem_nhdsSet_iff_forall.mpr fun x hx => hO.mem_nhds (hΔO hx)
  let V := (U ∩ O) ∩ J₁ᶜ
  have hV : V ∈ 𝓝ˢ[K.space] Δ :=
    Filter.inter_mem (Filter.inter_mem hU (Filter.mem_inf_of_left hOnhds))
      (Filter.mem_inf_of_left hJ₁nhds)
  have hVdis : Disjoint V (boundaryComplex 3 K).space :=
    hUdis.mono_left (inter_subset_left.trans inter_subset_left)
  have hD₁ : IsPLBall 2 D₁ := ⟨r₁, hr₁⟩
  obtain ⟨R, A, A₁c, A₂c, K₀, K₁, L, φ, ψ, g, ρ,
      hR, hRfin, hAR, hAfin, hAΔ, hA₁R, hA₁fin, hA₁D₁,
      hA₂R, hA₂fin, hA₂D₂, hAA₁, hAA₂, hmeet,
      hLfin, hL, hIso, hN, hΔN, hNK, hNV, hnhds, hmiddleBall, hmiddleTrace,
       hg, hgboundary, hK₀fin, hK₁fin, hK₀, hK₁, hcover, hinter,
       hmiddleK₀, hmiddleK₁, hρ, hρmid, hρ₀, hρ₁, houterK₀, houterK₁,
       hboundaryK₀, hboundaryK₁⟩ :=
    hK.exists_isSubdivision_disk_pair_with_centered_prism_and_boundary
      hΔ hD₁ hr₂ hΔintD₂
      hΔD₁ hΔD₂ hD₁D₂ hD₁K hD₂K hV hVdis
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite A₁c.faces := hA₁fin.to_subtype
  let _ : Finite A₂c.faces := hA₂fin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  let N := PiecewiseLinear.derivedNeighborhood R A
  let Q₁ := PiecewiseLinear.derivedNeighborhood A₁c A
  let _ : Finite N.faces := (derivedNeighborhood_faces_finite R A).to_subtype
  let _ : Finite Q₁.faces := (derivedNeighborhood_faces_finite A₁c A).to_subtype
  have hNU : N.space ⊆ U := hNV.trans (inter_subset_left.trans inter_subset_left)
  have hNO : N.space ⊆ O := hNV.trans (inter_subset_left.trans inter_subset_right)
  have hNJ₁ : Disjoint N.space J₁ := by
    apply disjoint_left.mpr
    intro x hxN hxJ
    exact (hNV hxN).2 hxJ
  have hQ₁space : D₁ ∩ N.space = Q₁.space := by
    rw [← hA₁D₁, inter_comm]
    exact derivedNeighborhood_space_inter_subcomplex R A₁c A hA₁R
  have hQ₁N : Q₁.space ⊆ N.space := hQ₁space.symm.subset.trans inter_subset_right
  have hA₁ball : IsPLBall 2 A₁c.space := hA₁D₁.symm ▸ hD₁
  have hQ₁ball : IsPLBall 2 Q₁.space := by
    open IsCombinatorialManifoldWithBoundary in
      exact isPLBall_derivedNeighborhood_of_isGlueIso_planar_subcomplex_in_surface
        hA₁ball.isCombinatorialManifoldWithBoundary hAA₁ hL hIso
  have hA₁boundary : J₁ = (boundaryComplex 2 A₁c).space :=
    hr₁.image_stdSimplexBoundary_eq_boundaryComplex A₁c hA₁D₁
  have hQ₁dis : Disjoint Q₁.space (boundaryComplex 2 A₁c).space := by
    rw [← hA₁boundary]
    exact hNJ₁.mono_left hQ₁N
  have hRman : IsCombinatorialManifoldWithBoundary 3 R := hK.of_isSubdivision hR
  have hRB : (boundaryComplex 3 R).space = (boundaryComplex 3 K).space :=
    boundaryComplex_space_of_isSubdivision K R hK hR
  have hNdis : Disjoint N.space (boundaryComplex 3 R).space := by
    rw [hRB]
    exact hVdis.mono_left hNV
  have hQ₁boundary :
      Q₁.space ∩ closure (A₁c.space \ Q₁.space) = (boundaryComplex 2 Q₁).space :=
    inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary A₁c Q₁
      hA₁ball.isCombinatorialManifoldWithBoundary
      hQ₁ball.isCombinatorialManifoldWithBoundary
      (derivedNeighborhood_space_subset A₁c A) hQ₁dis
  obtain ⟨q₁, hq₁⟩ := id hQ₁ball
  have hQ₁trace :
      (D₁ ∩ N.space) ∩ (boundaryComplex 3 N).space = q₁ '' stdSimplexBoundary 2 := by
    calc
      (D₁ ∩ N.space) ∩ (boundaryComplex 3 N).space =
          Q₁.space ∩ (boundaryComplex 3 N).space := by rw [hQ₁space]
      _ = (boundaryComplex 2 Q₁).space :=
        derivedNeighborhood_surface_inter_boundaryComplex R A A₁c
          hRman hA₁ball.isCombinatorialManifoldWithBoundary hA₁R hNdis hQ₁dis
      _ = q₁ '' stdSimplexBoundary 2 :=
        (hq₁.image_stdSimplexBoundary_eq_boundaryComplex Q₁ rfl).symm
  have hQ₁meet : closure (D₁ \ (D₁ ∩ N.space)) ∩ (D₁ ∩ N.space) =
      q₁ '' stdSimplexBoundary 2 := by
    rw [hQ₁space, ← hA₁D₁, inter_comm, hQ₁boundary,
      ← hq₁.image_stdSimplexBoundary_eq_boundaryComplex Q₁ rfl]
  have houterInClosure :
      r₁ '' stdSimplexBoundary 2 ⊆ closure (D₁ \ (D₁ ∩ N.space)) := by
    rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈
        (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).space := by
      rwa [simplexBoundary_stdVertices_space]
    apply subset_closure
    refine ⟨hr₁.bijOn.mapsTo (simplexBoundary_stdVertices_space_subset 1 hy'), ?_⟩
    intro hxinner
    exact disjoint_left.mp hNJ₁ hxinner.2 ⟨y, hy, rfl⟩
  have hq₁inner : IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₁ ∩ N.space) := by
    rwa [hQ₁space]
  have hΔopenQ₁ : Δ ⊆ q₁ '' openSimplex (stdVertices 1) := by
    rw [hq₁.image_openSimplex_stdVertices,
      hq₁.image_stdSimplexBoundary_eq_boundaryComplex Q₁ rfl]
    intro x hxΔ
    have hxA : x ∈ A.space := hAΔ.symm ▸ hxΔ
    have hxA₁ : x ∈ A₁c.space := space_mono_of_faces_subset hAA₁ hxA
    have hxnhds : Q₁.space ∈ 𝓝[A₁c.space] x :=
      derivedNeighborhood_mem_nhdsWithin hAA₁ hxA
    have hxQ₁ : x ∈ Q₁.space := mem_of_mem_nhdsWithin hxA₁ hxnhds
    refine ⟨hxQ₁, fun hxboundary => ?_⟩
    exact not_mem_closure_sdiff_of_mem_nhdsWithin hxnhds
      (hQ₁boundary.symm.subset hxboundary).2
  have hringPath : IsPathConnected (Q₁.space \ Δ) :=
    hq₁.isPathConnected_sdiff_of_isPLBall_subset_openSimplex hΔ hΔopenQ₁
  have hQ₁middleDisjoint : Disjoint (q₁ '' stdSimplexBoundary 2) (D₂ ∩ N.space) := by
    rw [disjoint_left]
    intro x hxboundary hxmiddle
    have hxinner := hQ₁trace.symm.subset hxboundary
    have hxΔ : x ∈ Δ := hD₁D₂.subset ⟨hxinner.1.1, hxmiddle.1⟩
    have hxopen := hΔopenQ₁ hxΔ
    rw [hq₁.image_openSimplex_stdVertices] at hxopen
    exact hxopen.2 hxboundary
  let T := Q₁.space \ Δ
  let P := Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1
  let θ := Function.invFunOn ρ P
  have hTN : T ⊆ N.space := sdiff_subset.trans hQ₁N
  have hθconn : IsConnected (θ '' T) :=
    hringPath.isConnected.image θ (hρ.isPiecewiseAffineOn_invFunOn.continuousOn.mono hTN)
  have hheightConn : IsConnected (Prod.snd '' (θ '' T)) :=
    hθconn.image Prod.snd continuous_snd.continuousOn
  have hheightCover : Prod.snd '' (θ '' T) ⊆ Iio 0 ∪ Ioi 0 := by
    rintro t ⟨z, ⟨y, hyT, hyz⟩, rfl⟩
    subst z
    have hyN : y ∈ N.space := hTN hyT
    have hzP : θ y ∈ P := hρ.bijOn.surjOn.mapsTo_invFunOn hyN
    have htnonzero : (θ y).2 ≠ 0 := by
      intro ht
      have hρinv : ρ (θ y) = y := hρ.bijOn.invOn_invFunOn.2 hyN
      have hmid : ρ (θ y) = g (θ y).1 := by
        calc
          ρ (θ y) = ρ ((θ y).1, (θ y).2) := congrArg ρ (Prod.eta (θ y)).symm
          _ = ρ ((θ y).1, 0) := by rw [ht]
          _ = g (θ y).1 := hρmid (θ y).1 hzP.1
      have hyg : y = g (θ y).1 := hρinv.symm.trans hmid
      have hymiddle : y ∈ D₂ ∩ N.space := hyg.symm ▸ hg.bijOn.mapsTo hzP.1
      have hyD₁ : y ∈ D₁ := (hQ₁space.symm.subset hyT.1).1
      exact hyT.2 (hD₁D₂.subset ⟨hyD₁, hymiddle.1⟩)
    exact lt_or_gt_of_ne htnonzero
  have hheightSide :
      Prod.snd '' (θ '' T) ⊆ Iio 0 ∨ Prod.snd '' (θ '' T) ⊆ Ioi 0 :=
    IsPreconnected.subset_or_subset isOpen_Iio isOpen_Ioi
      (disjoint_left.mpr fun x hx hy =>
        lt_asymm (show x < 0 from hx) (show 0 < x from hy))
      hheightCover hheightConn.isPreconnected
  have hTside : T ⊆ K₀.space ∨ T ⊆ K₁.space := by
    rcases hheightSide with hneg | hpos
    · left
      intro y hyT
      have hyN : y ∈ N.space := hTN hyT
      have hzP : θ y ∈ P := hρ.bijOn.surjOn.mapsTo_invFunOn hyN
      have hneg' : (θ y).2 < 0 := hneg ⟨θ y, ⟨y, hyT, rfl⟩, rfl⟩
      have hzhalf : θ y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 0 :=
        ⟨hzP.1, hzP.2.1, hneg'.le⟩
      rw [← hρ₀]
      exact ⟨θ y, hzhalf, hρ.bijOn.invOn_invFunOn.2 hyN⟩
    · right
      intro y hyT
      have hyN : y ∈ N.space := hTN hyT
      have hzP : θ y ∈ P := hρ.bijOn.surjOn.mapsTo_invFunOn hyN
      have hpos' : 0 < (θ y).2 := hpos ⟨θ y, ⟨y, hyT, rfl⟩, rfl⟩
      have hzhalf : θ y ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1 :=
        ⟨hzP.1, hpos'.le, hzP.2.2⟩
      rw [← hρ₁]
      exact ⟨θ y, hzhalf, hρ.bijOn.invOn_invFunOn.2 hyN⟩
  let A₁ : Set E := N.space ∩ closure (D₁ \ Δ)
  have hA₁closure : A₁ ⊆ closure T := by
    intro x hx
    by_cases hxΔ : x ∈ Δ
    · apply mem_closure_iff.mpr
      intro W hW hxW
      obtain ⟨O', hO', hxO', hO'N⟩ := mem_nhdsWithin.mp (hnhds x hxΔ)
      obtain ⟨y, hyWO, hyD₁⟩ :=
        mem_closure_iff.mp hx.2 (W ∩ O') (hW.inter hO') ⟨hxW, hxO'⟩
      refine ⟨y, hyWO.1, ⟨?_, hyD₁.2⟩⟩
      rw [← hQ₁space]
      exact ⟨hyD₁.1, hO'N ⟨hyWO.2, hD₁K hyD₁.1⟩⟩
    · apply subset_closure
      refine ⟨?_, hxΔ⟩
      rw [← hQ₁space]
      exact ⟨closure_minimal sdiff_subset hD₁.isPolyhedron.isClosed hx.2, hx.1⟩
  have hside : A₁ ⊆ K₀.space ∨ A₁ ⊆ K₁.space := by
    rcases hTside with hT₀ | hT₁
    · exact Or.inl (hA₁closure.trans (closure_minimal hT₀ hK₀.isPolyhedron.isClosed))
    · exact Or.inr (hA₁closure.trans (closure_minimal hT₁ hK₁.isPolyhedron.isClosed))
  have finish (B : Geometry.SimplicialComplex ℝ E) (hBfin : B.faces.Finite)
      (hB : IsPLBall 3 B.space) (hBN : B.space ⊆ N.space)
      (hmiddleB : D₂ ∩ N.space ⊆ (boundaryComplex 3 B).space)
      (houterB : B.space ∩ (boundaryComplex 3 N).space ⊆ (boundaryComplex 3 B).space)
      (hboundaryB : (boundaryComplex 3 B).space =
        (D₂ ∩ N.space) ∪ (B.space ∩ (boundaryComplex 3 N).space))
      (hA₁B : A₁ ⊆ B.space) :
      ∃ (N' : Set E) (B' : Geometry.SimplicialComplex ℝ E)
        (g' q₁' : (Fin 3 → ℝ) → E) (A₁' Δ₁ C' : Set E),
        B'.faces.Finite ∧ IsPLBall 3 N' ∧ IsPLBall 3 B'.space ∧
        Δ ⊆ N' ∧ N' ⊆ K.space ∧ N' ⊆ U ∧
        (∀ x ∈ Δ, N' ∈ 𝓝[K.space] x) ∧ B'.space ⊆ N' ∧
        IsPLHomeomorphOn g' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₂ ∩ N') ∧
        D₂ ∩ N' ⊆ (boundaryComplex 3 B').space ∧
        A₁' = N' ∩ closure (D₁ \ Δ) ∧ A₁' ⊆ B'.space ∧
        IsPLBall 2 Δ₁ ∧ Δ₁ ⊆ (boundaryComplex 3 B').space ∧
        (boundaryComplex 3 B').space = (D₂ ∩ N') ∪ Δ₁ ∧
        (D₂ ∩ N') ∩ Δ₁ = g' '' stdSimplexBoundary 2 ∧
        C' = (C \ (A₁' \ ((D₂ ∩ N') ∪ Δ₁))) ∪ Δ₁ ∧
        C ∩ B'.space = (D₂ ∩ N') ∪ A₁' ∧
        C' ∩ B'.space = (D₂ ∩ N') ∪ Δ₁ ∧
        C' \ B'.space = C \ B'.space ∧
        IsPLHomeomorphOn q₁' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₁ ∩ N') ∧
        D₁ ∩ B'.space = D₁ ∩ N' ∧
        q₁' '' stdSimplexBoundary 2 ⊆ (boundaryComplex 3 B').space ∧
         Disjoint (q₁' '' stdSimplexBoundary 2) (D₂ ∩ N') ∧
         closure (D₁ \ (D₁ ∩ N')) ∩ (D₁ ∩ N') = q₁' '' stdSimplexBoundary 2 ∧
         r₁ '' stdSimplexBoundary 2 ⊆ closure (D₁ \ (D₁ ∩ N')) ∧
         A₁' ∩ (boundaryComplex 3 B').space ⊆
           (D₂ ∩ N') ∪ q₁' '' stdSimplexBoundary 2 := by
    let _ : Finite B.faces := hBfin.to_subtype
    let Δ₁ := closure ((boundaryComplex 3 B).space \ (D₂ ∩ N.space))
    have hBboundary : IsPLSphere 2 (boundaryComplex 3 B).space :=
      isPLSphere_boundaryComplex_space_of_isPLBall B hB
    have hΔ₁ : IsPLBall 2 Δ₁ :=
      hBboundary.isPLBall_closure_sdiff hmiddleBall hmiddleB
    have hΔ₁boundary : Δ₁ ⊆ (boundaryComplex 3 B).space :=
      closure_minimal sdiff_subset hBboundary.isPolyhedron.isClosed
    have hboundaryCover : (boundaryComplex 3 B).space = (D₂ ∩ N.space) ∪ Δ₁ := by
      apply Subset.antisymm
      · intro x hx
        by_cases hxm : x ∈ D₂ ∩ N.space
        · exact Or.inl hxm
        · exact Or.inr (subset_closure ⟨hx, hxm⟩)
      · exact union_subset hmiddleB hΔ₁boundary
    have hmiddleMeet : (D₂ ∩ N.space) ∩ Δ₁ = g '' stdSimplexBoundary 2 :=
      hBboundary.inter_closure_sdiff_eq_image_stdSimplexBoundary hg hmiddleB
    have hmiddleSide : D₂ ∩ B.space = D₂ ∩ N.space := by
      apply Subset.antisymm
      · rintro x ⟨hxD₂, hxB⟩
        exact ⟨hxD₂, hBN hxB⟩
      · intro x hx
        exact ⟨hx.1, boundaryComplex_space_subset 3 B (hmiddleB hx)⟩
    have hinnerSide : D₁ ∩ B.space = D₁ ∩ N.space := by
      apply Subset.antisymm
      · rintro x ⟨hxD₁, hxB⟩
        exact ⟨hxD₁, hBN hxB⟩
      · rintro x ⟨hxD₁, hxN⟩
        by_cases hxΔ : x ∈ Δ
        · have hxmiddle : x ∈ D₂ ∩ N.space := ⟨hΔD₂ hxΔ, hxN⟩
          exact ⟨hxD₁, (hmiddleSide.symm.subset hxmiddle).2⟩
        · exact ⟨hxD₁, hA₁B ⟨hxN, subset_closure ⟨hxD₁, hxΔ⟩⟩⟩
    have hinnerBoundaryB :
        q₁ '' stdSimplexBoundary 2 ⊆ (boundaryComplex 3 B).space := by
      intro x hx
      have hxtrace := hQ₁trace.symm.subset hx
      exact houterB ⟨(hinnerSide.symm.subset hxtrace.1).2, hxtrace.2⟩
    have hD₁Side : D₁ ∩ B.space = Δ ∪ A₁ := by
      apply Subset.antisymm
      · rintro x ⟨hxD₁, hxB⟩
        by_cases hxΔ : x ∈ Δ
        · exact Or.inl hxΔ
        · exact Or.inr ⟨hBN hxB, subset_closure ⟨hxD₁, hxΔ⟩⟩
      · rintro x (hxΔ | hxA₁)
        · have hxmiddle : x ∈ D₂ ∩ N.space := ⟨hΔD₂ hxΔ, hΔN hxΔ⟩
          have hxside := hmiddleSide.symm.subset hxmiddle
          exact ⟨hΔD₁ hxΔ, hxside.2⟩
        · exact ⟨closure_minimal sdiff_subset hD₁.isPolyhedron.isClosed hxA₁.2,
            hA₁B hxA₁⟩
    have hA₁boundary : A₁ ∩ (boundaryComplex 3 B).space ⊆
        (D₂ ∩ N.space) ∪ q₁ '' stdSimplexBoundary 2 := by
      intro x hx
      rcases hboundaryB.subset hx.2 with hxmiddle | hxouter
      · exact Or.inl hxmiddle
      · right
        exact hQ₁trace.subset ⟨⟨closure_minimal sdiff_subset
          hD₁.isPolyhedron.isClosed hx.1.2, hx.1.1⟩, hxouter.2⟩
    have hCtrace : C ∩ B.space = (D₂ ∩ N.space) ∪ A₁ := by
      ext x
      constructor
      · rintro ⟨hxC, hxB⟩
        have hxO : x ∈ O := hNO (hBN hxB)
        rcases hOC ⟨hxO, hxC⟩ with hxD₁ | hxD₂
        · rcases hD₁Side.subset ⟨hxD₁, hxB⟩ with hxΔ | hxA₁
          · exact Or.inl ⟨hΔD₂ hxΔ, hBN hxB⟩
          · exact Or.inr hxA₁
        · exact Or.inl ⟨hxD₂, hBN hxB⟩
      · rintro (hxmiddle | hxA₁)
        · have hxside := hmiddleSide.symm.subset hxmiddle
          exact ⟨hD₂C hxmiddle.1, hxside.2⟩
        · exact ⟨hD₁C (closure_minimal sdiff_subset hD₁.isPolyhedron.isClosed hxA₁.2),
            hA₁B hxA₁⟩
    let C' := (C \ (A₁ \ ((D₂ ∩ N.space) ∪ Δ₁))) ∪ Δ₁
    have hC'trace : C' ∩ B.space = (D₂ ∩ N.space) ∪ Δ₁ := by
      ext x
      constructor
      · rintro ⟨hxC', hxB⟩
        rcases hxC' with hxC' | hxΔ₁
        · rcases hCtrace.subset ⟨hxC'.1, hxB⟩ with hxmiddle | hxA₁
          · exact Or.inl hxmiddle
          · by_contra hxnot
            exact hxC'.2 ⟨hxA₁, hxnot⟩
        · exact Or.inr hxΔ₁
      · rintro (hxmiddle | hxΔ₁)
        · have hxside := hmiddleSide.symm.subset hxmiddle
          refine ⟨Or.inl ⟨(hCtrace.symm.subset (Or.inl hxmiddle)).1, ?_⟩, hxside.2⟩
          rintro ⟨-, hxnot⟩
          exact hxnot (Or.inl hxmiddle)
        · exact ⟨Or.inr hxΔ₁, boundaryComplex_space_subset 3 B
            (hΔ₁boundary hxΔ₁)⟩
    have houtside : C' \ B.space = C \ B.space := by
      ext x
      constructor
      · rintro ⟨hxC', hxB⟩
        rcases hxC' with hxC' | hxΔ₁
        · exact ⟨hxC'.1, hxB⟩
        · exact (hxB (boundaryComplex_space_subset 3 B
            (hΔ₁boundary hxΔ₁))).elim
      · rintro ⟨hxC, hxB⟩
        refine ⟨Or.inl ⟨hxC, fun hx => hxB (hA₁B hx.1)⟩, hxB⟩
    exact ⟨N.space, B, g, q₁, A₁, Δ₁, C', hBfin, hN, hB, hΔN, hNK, hNU,
      hnhds, hBN, hg, hmiddleB, rfl, hA₁B, hΔ₁, hΔ₁boundary, hboundaryCover,
      hmiddleMeet, rfl, hCtrace, hC'trace, houtside, hq₁inner, hinnerSide,
      hinnerBoundaryB, hQ₁middleDisjoint, hQ₁meet, houterInClosure, hA₁boundary⟩
  rcases hside with hA₁K₀ | hA₁K₁
  · exact finish K₀ hK₀fin hK₀ (subset_union_left.trans hcover.subset) hmiddleK₀
      houterK₀ hboundaryK₀ hA₁K₀
  · exact finish K₁ hK₁fin hK₁ (subset_union_right.trans hcover.subset) hmiddleK₁
      houterK₁ hboundaryK₁ hA₁K₁

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_surface_split_local_traces_with_inner_boundary
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {C Δ D₁ D₂ U : Set E}
    (hΔ : IsPLBall 2 Δ)
    {r₁ r₂ : (Fin 3 → ℝ) → E}
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hr₂ : IsPLHomeomorphOn r₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂)
    (hΔintD₁ : Δ ⊆ r₁ '' openSimplex (stdVertices 1))
    (hΔintD₂ : Δ ⊆ r₂ '' openSimplex (stdVertices 1))
    (hΔD₁ : Δ ⊆ D₁) (hΔD₂ : Δ ⊆ D₂) (hD₁D₂ : D₁ ∩ D₂ = Δ)
    (hD₁K : D₁ ⊆ K.space) (hD₂K : D₂ ⊆ K.space)
    (hD₁C : D₁ ⊆ C) (hD₂C : D₂ ⊆ C)
    (hlocal : D₁ ∪ D₂ ∈ 𝓝ˢ[C] Δ) (hU : U ∈ 𝓝ˢ[K.space] Δ)
    (hUdis : Disjoint U (boundaryComplex 3 K).space) :
    ∃ (N : Set E) (B : Geometry.SimplicialComplex ℝ E)
      (g q₁ : (Fin 3 → ℝ) → E) (A₁ Δ₁ C' : Set E),
      B.faces.Finite ∧ IsPLBall 3 N ∧ IsPLBall 3 B.space ∧
      Δ ⊆ N ∧ N ⊆ K.space ∧ N ⊆ U ∧
      (∀ x ∈ Δ, N ∈ 𝓝[K.space] x) ∧ B.space ⊆ N ∧
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₂ ∩ N) ∧
      D₂ ∩ N ⊆ (boundaryComplex 3 B).space ∧
      A₁ = N ∩ closure (D₁ \ Δ) ∧ A₁ ⊆ B.space ∧
      IsPLBall 2 Δ₁ ∧ Δ₁ ⊆ (boundaryComplex 3 B).space ∧
      (boundaryComplex 3 B).space = (D₂ ∩ N) ∪ Δ₁ ∧
      (D₂ ∩ N) ∩ Δ₁ = g '' stdSimplexBoundary 2 ∧
      C' = (C \ (A₁ \ ((D₂ ∩ N) ∪ Δ₁))) ∪ Δ₁ ∧
      C ∩ B.space = (D₂ ∩ N) ∪ A₁ ∧
      C' ∩ B.space = (D₂ ∩ N) ∪ Δ₁ ∧
      C' \ B.space = C \ B.space ∧
      IsPLHomeomorphOn q₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₁ ∩ N) ∧
      D₁ ∩ B.space = D₁ ∩ N ∧
      q₁ '' stdSimplexBoundary 2 ⊆ (boundaryComplex 3 B).space ∧
      Disjoint (q₁ '' stdSimplexBoundary 2) (D₂ ∩ N) ∧
      closure (D₁ \ (D₁ ∩ N)) ∩ (D₁ ∩ N) = q₁ '' stdSimplexBoundary 2 ∧
      r₁ '' stdSimplexBoundary 2 ⊆ closure (D₁ \ (D₁ ∩ N)) := by
  obtain ⟨N, B, g, q₁, A₁, Δ₁, C', hBfin, hN, hB, hΔN, hNK, hNU,
      hnhds, hBN, hg, hmiddleB, hA₁, hA₁B, hΔ₁, hΔ₁B, hboundary,
      hmiddleMeet, hC', hCtrace, hC'trace, houtside, hq₁, hinnerSide,
      hinnerBoundary, hmiddleDisjoint, hinnerMeet, houterInClosure, -⟩ :=
    hK.exists_surface_split_local_traces_with_side_trace hΔ hr₁ hr₂
      hΔintD₁ hΔintD₂ hΔD₁ hΔD₂ hD₁D₂ hD₁K hD₂K hD₁C hD₂C hlocal hU hUdis
  exact ⟨N, B, g, q₁, A₁, Δ₁, C', hBfin, hN, hB, hΔN, hNK, hNU,
    hnhds, hBN, hg, hmiddleB, hA₁, hA₁B, hΔ₁, hΔ₁B, hboundary,
    hmiddleMeet, hC', hCtrace, hC'trace, houtside, hq₁, hinnerSide,
    hinnerBoundary, hmiddleDisjoint, hinnerMeet, houterInClosure⟩

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_surface_split_local_traces
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {C Δ D₁ D₂ U : Set E}
    (hΔ : IsPLBall 2 Δ)
    {r₁ r₂ : (Fin 3 → ℝ) → E}
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hr₂ : IsPLHomeomorphOn r₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂)
    (hΔintD₁ : Δ ⊆ r₁ '' openSimplex (stdVertices 1))
    (hΔintD₂ : Δ ⊆ r₂ '' openSimplex (stdVertices 1))
    (hΔD₁ : Δ ⊆ D₁) (hΔD₂ : Δ ⊆ D₂) (hD₁D₂ : D₁ ∩ D₂ = Δ)
    (hD₁K : D₁ ⊆ K.space) (hD₂K : D₂ ⊆ K.space)
    (hD₁C : D₁ ⊆ C) (hD₂C : D₂ ⊆ C)
    (hlocal : D₁ ∪ D₂ ∈ 𝓝ˢ[C] Δ) (hU : U ∈ 𝓝ˢ[K.space] Δ)
    (hUdis : Disjoint U (boundaryComplex 3 K).space) :
    ∃ (N : Set E) (B : Geometry.SimplicialComplex ℝ E)
      (g : (Fin 3 → ℝ) → E) (A₁ Δ₁ C' : Set E),
      B.faces.Finite ∧ IsPLBall 3 N ∧ IsPLBall 3 B.space ∧
      Δ ⊆ N ∧ N ⊆ K.space ∧ N ⊆ U ∧
      (∀ x ∈ Δ, N ∈ 𝓝[K.space] x) ∧ B.space ⊆ N ∧
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₂ ∩ N) ∧
      D₂ ∩ N ⊆ (boundaryComplex 3 B).space ∧
      A₁ = N ∩ closure (D₁ \ Δ) ∧ A₁ ⊆ B.space ∧
      IsPLBall 2 Δ₁ ∧ Δ₁ ⊆ (boundaryComplex 3 B).space ∧
      (boundaryComplex 3 B).space = (D₂ ∩ N) ∪ Δ₁ ∧
      (D₂ ∩ N) ∩ Δ₁ = g '' stdSimplexBoundary 2 ∧
      C' = (C \ (A₁ \ ((D₂ ∩ N) ∪ Δ₁))) ∪ Δ₁ ∧
      C ∩ B.space = (D₂ ∩ N) ∪ A₁ ∧
      C' ∩ B.space = (D₂ ∩ N) ∪ Δ₁ ∧
      C' \ B.space = C \ B.space := by
  obtain ⟨N, B, g, q₁, A₁, Δ₁, C', hBfin, hN, hB, hΔN, hNK, hNU,
      hnhds, hBN, hg, hmiddleB, hA₁, hA₁B, hΔ₁, hΔ₁B, hboundary,
      hmiddleMeet, hC', hCtrace, hC'trace, houtside, -, -, -, -, -, -⟩ :=
    hK.exists_surface_split_local_traces_with_inner_boundary hΔ hr₁ hr₂
      hΔintD₁ hΔintD₂ hΔD₁ hΔD₂ hD₁D₂ hD₁K hD₂K hD₁C hD₂C hlocal hU hUdis
  exact ⟨N, B, g, A₁, Δ₁, C', hBfin, hN, hB, hΔN, hNK, hNU, hnhds,
    hBN, hg, hmiddleB, hA₁, hA₁B, hΔ₁, hΔ₁B, hboundary, hmiddleMeet,
    hC', hCtrace, hC'trace, houtside⟩

open Classical in
theorem IsCombinatorialManifold.exists_surface_split_local_traces
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold 3 K) {C Δ D₁ D₂ U : Set E}
    (hΔ : IsPLBall 2 Δ)
    {r₁ r₂ : (Fin 3 → ℝ) → E}
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hr₂ : IsPLHomeomorphOn r₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂)
    (hΔintD₁ : Δ ⊆ r₁ '' openSimplex (stdVertices 1))
    (hΔintD₂ : Δ ⊆ r₂ '' openSimplex (stdVertices 1))
    (hΔD₁ : Δ ⊆ D₁) (hΔD₂ : Δ ⊆ D₂) (hD₁D₂ : D₁ ∩ D₂ = Δ)
    (hD₁K : D₁ ⊆ K.space) (hD₂K : D₂ ⊆ K.space)
    (hD₁C : D₁ ⊆ C) (hD₂C : D₂ ⊆ C)
    (hlocal : D₁ ∪ D₂ ∈ 𝓝ˢ[C] Δ) (hU : U ∈ 𝓝ˢ[K.space] Δ) :
    ∃ (N : Set E) (B : Geometry.SimplicialComplex ℝ E)
      (g : (Fin 3 → ℝ) → E) (A₁ Δ₁ C' : Set E),
      B.faces.Finite ∧ IsPLBall 3 N ∧ IsPLBall 3 B.space ∧
      Δ ⊆ N ∧ N ⊆ K.space ∧ N ⊆ U ∧
      (∀ x ∈ Δ, N ∈ 𝓝[K.space] x) ∧ B.space ⊆ N ∧
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D₂ ∩ N) ∧
      D₂ ∩ N ⊆ (boundaryComplex 3 B).space ∧
      A₁ = N ∩ closure (D₁ \ Δ) ∧ A₁ ⊆ B.space ∧
      IsPLBall 2 Δ₁ ∧ Δ₁ ⊆ (boundaryComplex 3 B).space ∧
      (boundaryComplex 3 B).space = (D₂ ∩ N) ∪ Δ₁ ∧
      (D₂ ∩ N) ∩ Δ₁ = g '' stdSimplexBoundary 2 ∧
      C' = (C \ (A₁ \ ((D₂ ∩ N) ∪ Δ₁))) ∪ Δ₁ ∧
      C ∩ B.space = (D₂ ∩ N) ∪ A₁ ∧
      C' ∩ B.space = (D₂ ∩ N) ∪ Δ₁ ∧
      C' \ B.space = C \ B.space := by
  classical
  have hboundary : (boundaryComplex 3 K).space = ∅ := by
    change (⋃ t ∈ (boundaryComplex 3 K).faces, convexHull ℝ (t : Set E)) = ∅
    rw [hK.boundaryComplex_faces_eq_empty]
    simp
  have hUdis : Disjoint U (boundaryComplex 3 K).space := by
    rw [hboundary]
    exact disjoint_empty U
  have hKb : IsCombinatorialManifoldWithBoundary 3 K :=
    hK.isCombinatorialManifoldWithBoundary
  exact hKb.exists_surface_split_local_traces hΔ hr₁ hr₂ hΔintD₁ hΔintD₂ hΔD₁ hΔD₂
    hD₁D₂ hD₁K hD₂K hD₁C hD₂C hlocal hU hUdis

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceSplitLocalTrace.lean ======
