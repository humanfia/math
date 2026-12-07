-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/AnnulusDiskUnion.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCapHomeomorph.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCapReplacement.lean, DifferentialGeometry/Topology/PiecewiseLinear/CollaredTraceSplit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.DiskBoundaryCollar
import Submission.DG.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.BallReplacement
import Submission.DG.Topology.PiecewiseLinear.AnnularChainLocalPolyhedral
import Submission.DG.Topology.PiecewiseLinear.SubcomplexComplement
import Submission.DG.Topology.PiecewiseLinear.FiniteCollaredTrace
import Submission.DG.Topology.PiecewiseLinear.SurfaceSeamDiskPair

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusDiskUnion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLAnnulusWithEnds.exists_disk_union {A G J D : Set E3}
    (hA : IsPLAnnulusWithEnds A G J) {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hboundary : r '' stdSimplexBoundary 2 = G) (hAD : A ∩ D = G) :
    ∃ q : (Fin 3 → ℝ) → E3, IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D ∪ A) ∧
      q '' stdSimplexBoundary 2 = J ∧ Disjoint D J := by
  obtain ⟨Q, f, hQ, hf, hG, hJ⟩ := hA
  let g : E3 → E3 := fun x => f (x, 0)
  have hg : IsPLHomeomorphOn g Q G := by
    rw [hG]
    exact (hQ.isPolyhedron.isPLHomeomorphOn_prod_const 0).trans
      (hf.restrict (hQ.isPolyhedron.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron)
        (fun z hz => ⟨hz.1, hz.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩))
  let σ := f ∘ Prod.map (Function.invFunOn g Q) (id : ℝ → ℝ)
  have hσ : IsPLHomeomorphOn σ (G ×ˢ Icc (0 : ℝ) 1) A :=
    (hg.symm.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hf
  have hσ0 : ∀ x ∈ G, σ (x, 0) = x := by
    intro x hx
    exact hg.bijOn.invOn_invFunOn.2 hx
  have hσ1 : σ '' (G ×ˢ {(1 : ℝ)}) = J := by
    rw [hJ]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact ⟨(Function.invFunOn g Q x, t),
        ⟨hg.bijOn.surjOn.mapsTo_invFunOn hx, ht⟩, rfl⟩
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨(g x, t), ⟨hg.bijOn.mapsTo hx, ht⟩, ?_⟩
      change f (Function.invFunOn g Q (g x), t) = f (x, t)
      rw [hg.bijOn.invOn_invFunOn.1 hx]
  obtain ⟨q, hq, hqb, hqD⟩ := hr.exists_isPLHomeomorphOn_union_collar zero_lt_one
    (by rwa [hboundary]) (by rwa [hboundary]) (hAD.trans hboundary.symm)
  have hqb' : q '' stdSimplexBoundary 2 = J := by
    rw [hqb, hboundary, hσ1]
  exact ⟨q, hq, hqb', hqb' ▸ hqD⟩

theorem IsPLAnnulusWithEnds.disk_union_mem_nhdsSetWithin {A G J D P : Set E3}
    (hA : IsPLAnnulusWithEnds A G J) {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hboundary : r '' stdSimplexBoundary 2 = G) (hAD : A ∩ D = G)
    (hP : IsPLBall 2 P) (hsub : D ∪ A ⊆ P) : D ∪ A ∈ 𝓝ˢ[P] D := by
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  obtain ⟨q, hq, hqb, hDJ⟩ := hA.exists_disk_union hr hboundary hAD
  have hDA : IsPLBall 2 (D ∪ A) := ⟨q, hq⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLfin, hLspace⟩ := hDA.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hK : IsPLBall 2 K.space := hKP.symm ▸ hP
  have hL : IsPLBall 2 L.space := hLspace.symm ▸ hDA
  have hLbd : (boundaryComplex 2 L).space = J := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex L (hLspace.symm ▸ hq),
      simplexBoundary_stdVertices_space, hqb]
  have hinter : (D ∪ A) ∩ closure (P \ (D ∪ A)) ⊆ J := by
    have hLK : L.space ⊆ K.space := hLspace.subset.trans (hsub.trans hKP.symm.subset)
    have h := inter_closure_sdiff_subset_boundaryComplex (n := 1) K L
      hK.isCombinatorialManifoldWithBoundary hL.isCombinatorialManifoldWithBoundary hLK
    intro x hx
    have hxL : x ∈ L.space := hLspace.symm ▸ hx.1
    have hxcl : x ∈ closure (K.space \ L.space) := by
      rw [hKP, hLspace]
      exact hx.2
    exact hLbd ▸ h ⟨hxL, hxcl⟩
  refine mem_nhdsSetWithin.mpr
    ⟨(closure (P \ (D ∪ A)))ᶜ, isClosed_closure.isOpen_compl, ?_, ?_⟩
  · intro x hxD hxcl
    exact disjoint_left.mp hDJ hxD (hinter ⟨Or.inl hxD, hxcl⟩)
  · rintro x ⟨hxcl, hxP⟩
    by_contra hxDA
    exact hxcl (subset_closure ⟨hxP, hxDA⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusDiskUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCapHomeomorph.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_isPLHomeomorphOn_cap_replacement {L L' Δ A B G J : Set E3}
    (hL : IsPolyhedron L) (hL' : IsPolyhedron L')
    {r s : (Fin 3 → ℝ) → E3} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hrG : r '' stdSimplexBoundary 2 = G) (hAnn : IsPLAnnulusWithEnds A G J)
    (hAL : A ⊆ L) (hAΔ : A ∩ Δ = G) (hLΔ : L ∩ Δ = G)
    (hs : IsPLHomeomorphOn s (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B)
    (hsJ : s '' stdSimplexBoundary 2 = J) (hBL : B ∩ L = J)
    (heq : L' = (L \ (A \ J)) ∪ B) :
    ∃ f : E3 → E3, IsPLHomeomorphOn f (L ∪ Δ) L' ∧ EqOn f id (L \ (A \ J)) := by
  classical
  let R := L \ (A \ J)
  obtain ⟨q, hq, hqJ, hΔJ⟩ := hAnn.exists_disk_union hr hrG hAΔ
  have hGA : G ⊆ A := hAΔ.symm.subset.trans inter_subset_left
  have hJDA : J ⊆ Δ ∪ A := hqJ ▸
    (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hq.image_eq.subset
  have hJA : J ⊆ A := fun x hx => (hJDA hx).resolve_left
    (fun hxΔ => disjoint_left.mp hΔJ hxΔ hx)
  have hJL : J ⊆ L := hJA.trans hAL
  have hJR : J ⊆ R := fun x hx => ⟨hJL hx, fun hcut => hcut.2 hx⟩
  have hRinter : L' ∩ L = R := by
    rw [heq]
    refine Subset.antisymm ?_ (fun x hx => ⟨Or.inl hx, hx.1⟩)
    rintro x ⟨hxR | hxB, hxL⟩
    · exact hxR
    · exact ⟨hxL, fun hcut => hcut.2 (hBL.subset ⟨hxB, hxL⟩)⟩
  have hR : IsPolyhedron R := hRinter ▸ hL'.inter hL
  have hRD : R ∩ (Δ ∪ A) = J := by
    refine Subset.antisymm ?_ (fun x hx => ⟨hJR hx, hJDA hx⟩)
    rintro x ⟨hxR, hxΔ | hxA⟩
    · by_contra hxJ
      exact hxR.2 ⟨hGA (hLΔ.subset ⟨hxR.1, hxΔ⟩), hxJ⟩
    · by_contra hxJ
      exact hxR.2 ⟨hxA, hxJ⟩
  have hRB : R ∩ B = J := Subset.antisymm
    (fun x hx => hBL.subset ⟨hx.2, hx.1.1⟩)
    (fun x hx => ⟨hJR hx, (hBL.symm.subset hx).1⟩)
  have hUnion : R ∪ (Δ ∪ A) = L ∪ Δ := by
    refine Subset.antisymm ?_ ?_
    · rintro x (hxR | hxΔ | hxA)
      · exact Or.inl hxR.1
      · exact Or.inr hxΔ
      · exact Or.inl (hAL hxA)
    · rintro x (hxL | hxΔ)
      · by_cases hxA : x ∈ A
        · exact Or.inr (Or.inr hxA)
        · exact Or.inl ⟨hxL, fun hcut => hxA hcut.1⟩
      · exact Or.inr (Or.inl hxΔ)
  obtain ⟨f, hf, hfix⟩ := exists_isPLHomeomorphOn_replace_ball hR hq hs hqJ hsJ hRD hRB
  refine ⟨f, ?_, hfix⟩
  rw [heq, ← hUnion]
  exact hf

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCapHomeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCapReplacement.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem mem_of_closure_of_relative_closed {X : Type*} [TopologicalSpace X]
    {I C Y : Set X} (hC : IsClosed (((↑) : I → X) ⁻¹' C))
    (hYI : Y ⊆ I) (hYC : Y ⊆ C) {x : X} (hxI : x ∈ I) (hx : x ∈ closure Y) : x ∈ C := by
  obtain ⟨F, hF, hFC⟩ := isClosed_induced_iff.mp hC
  have hYF : Y ⊆ F := by
    intro y hy
    have hyC : (⟨y, hYI hy⟩ : I) ∈ ((↑) : I → X) ⁻¹' C := hYC hy
    rw [← hFC] at hyC
    exact hyC
  have hxF : (⟨x, hxI⟩ : I) ∈ ((↑) : I → X) ⁻¹' F := closure_minimal hYF hF hx
  rw [hFC] at hxF
  exact hxF

theorem isPolyhedron_cap_replacement
    {I R T L L' C' Δ D₁ D₂ Ω A B G J : Set E3} {r : (Fin 3 → ℝ) → E3}
    (hL : IsPolyhedron L) (hB : IsPolyhedron B)
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ)
    (hboundary : r '' stdSimplexBoundary 2 = G) (hAnn : IsPLAnnulusWithEnds A G J)
    (hA : A ⊆ D₁ ∩ Ω) (hAΔ : A ∩ Δ = G) (hD₁ : IsPLBall 2 D₁)
    (hΔD₁ : Δ ⊆ D₁) (hΔT : Δ ⊆ T) (hD₂T : D₂ ⊆ T)
    (hnear : D₁ ∪ D₂ ∈ 𝓝ˢ[R ∪ (T ∪ L)] Δ)
    (hΩ : IsOpen Ω) (hΔΩ : Δ ⊆ Ω) (hΩI : Ω ⊆ I) (hR : Disjoint R Ω)
    (hCI : R ∪ (T ∪ L) ⊆ I) (hGL : G ⊆ L)
    (htrace : Ω ∩ L ∩ T ⊆ G) (hBΩ : B ⊆ Ω) (hBC : B ∩ (R ∪ (T ∪ L)) = J)
    (hC' : IsClosed (((↑) : I → E3) ⁻¹' C')) (hC'eq : C' = R ∪ (T ∪ L'))
    (hL'eq : L' = (L \ (A \ J)) ∪ B) (htrace' : L' ∩ T = (L ∩ T) \ G) :
    IsPolyhedron L' := by
  classical
  have hGΔ : G ⊆ Δ := hAΔ.symm.subset.trans inter_subset_right
  have hGA : G ⊆ A := hAΔ.symm.subset.trans inter_subset_left
  obtain ⟨q, hq, hqJ, hΔJ⟩ := hAnn.exists_disk_union hr hboundary hAΔ
  have hJc : IsClosed J :=
    (hqJ ▸ hq.isPLSphere_image_stdSimplexBoundary).isPolyhedron.isClosed
  have hGB : Disjoint G B := disjoint_left.mpr fun x hxG hxB =>
    disjoint_left.mp hΔJ (hGΔ hxG) (hBC.subset ⟨hxB, Or.inr (Or.inr (hGL hxG))⟩)
  have hnhds := hAnn.disk_union_mem_nhdsSetWithin hr hboundary hAΔ hD₁
    (union_subset hΔD₁ (hA.trans inter_subset_left))
  obtain ⟨O₀, hO₀, hΔO₀, hO₀D⟩ := mem_nhdsSetWithin.mp hnear
  obtain ⟨O₁, hO₁, hΔO₁, hO₁D⟩ := mem_nhdsSetWithin.mp hnhds
  let O := ((O₀ ∩ O₁) ∩ Ω) \ (J ∪ B)
  have hO : IsOpen O := ((hO₀.inter hO₁).inter hΩ).sdiff (hJc.union hB.isClosed)
  have hGO : G ⊆ O := by
    intro x hxG
    refine ⟨⟨⟨hΔO₀ (hGΔ hxG), hΔO₁ (hGΔ hxG)⟩, hΔΩ (hGΔ hxG)⟩, ?_⟩
    rintro (hxJ | hxB)
    · exact disjoint_left.mp hΔJ (hGΔ hxG) hxJ
    · exact disjoint_left.mp hGB hxG hxB
  have hOL : Disjoint O L' := by
    apply disjoint_left.mpr
    intro x hxO hxL'
    rw [hL'eq] at hxL'
    rcases hxL' with ⟨hxL, hxcut⟩ | hxB
    · have hxA : x ∈ A := by
        rcases hO₀D ⟨hxO.1.1.1, Or.inr (Or.inr hxL)⟩ with hxD₁ | hxD₂
        · rcases hO₁D ⟨hxO.1.1.2, hxD₁⟩ with hxΔ | hxA
          · exact hGA (htrace ⟨⟨hxO.1.2, hxL⟩, hΔT hxΔ⟩)
          · exact hxA
        · exact hGA (htrace ⟨⟨hxO.1.2, hxL⟩, hD₂T hxD₂⟩)
      exact hxcut ⟨hxA, fun hxJ => hxO.2 (Or.inl hxJ)⟩
    · exact hxO.2 (Or.inr hxB)
  have hGcl : Disjoint G (closure L') := (hOL.closure_right hO).mono_left hGO
  have hbound : L' ⊆ L ∪ B := by
    rw [hL'eq]
    exact union_subset_union sdiff_subset subset_rfl
  have hLI : L ⊆ I := fun x hx => hCI (Or.inr (Or.inr hx))
  have hBI : B ⊆ I := hBΩ.trans hΩI
  have hL'I : L' ⊆ I := hbound.trans (union_subset hLI hBI)
  have hL'C' : L' ⊆ C' := fun x hx => hC'eq.symm ▸ Or.inr (Or.inr hx)
  have hclosed : IsClosed L' := by
    have hcl : closure L' ⊆ L' := by
      intro x hxcl
      rcases closure_minimal hbound (hL.isClosed.union hB.isClosed) hxcl with hxL | hxB
      · have hxC' := mem_of_closure_of_relative_closed hC' hL'I hL'C' (hLI hxL) hxcl
        rw [hC'eq] at hxC'
        rcases hxC' with hxR | hxT | hxL'
        · rw [hL'eq]
          exact Or.inl ⟨hxL, fun hxcut => disjoint_left.mp hR hxR (hA hxcut.1).2⟩
        · have hxG : x ∉ G := fun hxG => disjoint_left.mp hGcl hxG hxcl
          exact (htrace'.symm.subset ⟨⟨hxL, hxT⟩, hxG⟩).1
        · exact hxL'
      · rw [hL'eq]
        exact Or.inr hxB
    exact (Subset.antisymm hcl subset_closure) ▸ isClosed_closure
  have hinter : L' ∩ L = L \ (A \ J) := by
    rw [hL'eq]
    refine Subset.antisymm ?_ (fun x hx => ⟨Or.inl hx, hx.1⟩)
    rintro x ⟨hxcut | hxB, hxL⟩
    · exact hxcut
    · have hxJ : x ∈ J := hBC.subset ⟨hxB, Or.inr (Or.inr hxL)⟩
      exact ⟨hxL, fun hxcut => hxcut.2 hxJ⟩
  have hremClosed : IsClosed (L \ (A \ J)) := hinter ▸ hclosed.inter hL.isClosed
  have hform : L \ (A \ J) = closure (L \ A) ∪ (L ∩ B) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro x ⟨hxL, hxcut⟩
      by_cases hxA : x ∈ A
      · have hxJ : x ∈ J := by_contra fun hxJ => hxcut ⟨hxA, hxJ⟩
        exact Or.inr ⟨hxL, (hBC.symm.subset hxJ).1⟩
      · exact Or.inl (subset_closure ⟨hxL, hxA⟩)
    · exact closure_minimal (fun x hx => ⟨hx.1, fun h => hx.2 h.1⟩) hremClosed
    · rintro x ⟨hxL, hxB⟩
      have hxJ : x ∈ J := hBC.subset ⟨hxB, Or.inr (Or.inr hxL)⟩
      exact ⟨hxL, fun hxcut => hxcut.2 hxJ⟩
  rw [hL'eq, hform]
  exact ((hL.closure_sdiff hAnn.isPolyhedron).union (hL.inter hB)).union hB

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCapReplacement.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CollaredTraceSplit.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem HasFiniteCollaredTrace.exists_split_reducing_nullTraceCount_with_cap
    {I H K R T L O F : Set E3} (h : HasFiniteCollaredTrace L T) (hT : IsPLTorus T)
    (h303 : Moise303) (hI : IsOpen I) (hIc : IsConnected I)
    (hHI : H ⊆ I) (hKI : K ⊆ I) (hHK : Disjoint H K)
    (hH : IsClosed (((↑) : I → E3) ⁻¹' H)) (hK : IsClosed (((↑) : I → E3) ⁻¹' K))
    (hCI : R ∪ (T ∪ L) ⊆ I) (hC : IsSeparatorIn I (R ∪ (T ∪ L)) H K)
    (hO : IsOpen O) (hTO : T ⊆ O) (hOI : O ⊆ I) (hOHK : Disjoint O (H ∪ K))
    (hRO : Disjoint R O) (hFO : Disjoint F O)
    (hnull : ∃ G ∈ traceCircles L T, boundsDiskIn G T) :
    ∃ L' : Set E3, HasFiniteCollaredTrace L' T ∧
      IsSeparatorIn I (R ∪ (T ∪ L')) H K ∧ R ∪ (T ∪ L') ⊆ I ∧
      IsProtectedReplacement (R ∪ (T ∪ L)) (R ∪ (T ∪ L')) F O ∧
      L' \ O = L \ O ∧ traceCircles L' T ⊆ traceCircles L T ∧
      nullTraceCount L' T < nullTraceCount L T ∧
      ∃ (Δ : Set E3) (r : (Fin 3 → ℝ) → E3) (f : E3 → E3),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ T ∧
        L ∩ Δ = r '' stdSimplexBoundary 2 ∧ r '' stdSimplexBoundary 2 ∈ traceCircles L T ∧
        IsPLHomeomorphOn f (L ∪ Δ) L' ∧
        EqOn f id ((L \ O) ∪ ((L ∩ T) \ r '' stdSimplexBoundary 2)) ∧
        L' ∩ T = (L ∩ T) \ r '' stdSimplexBoundary 2 := by
  obtain ⟨G, Δ, Ω, r, hG, hr, hΔT, hrG, hΩ, hΔΩ, hΩO, hΔL, hisolated, hothers⟩ :=
    h.exists_innermost_disk_neighborhood hT hO hTO hnull
  have hGr : r '' stdSimplexBoundary 2 ∈ traceCircles L T := hrG.symm ▸ hG
  obtain ⟨D₁, D₂, r₁, r₂, hr₁, hr₂, hΔ₁, hΔ₂, hpair, hD₁T, hD₂T, -, hsub, hnear⟩ :=
    exists_disk_pair_of_circle_collar hT h.isPolyhedron.isClosed hr hΔT
      (hΔL.trans hrG.symm) (hrG.symm ▸ h.circleCollar G hG) hΩ hΔΩ
      (hisolated.trans hrG.symm.subset)
  have hRΩ : Disjoint R Ω := hRO.mono_right hΩO
  have hnear' : D₁ ∪ D₂ ∈ 𝓝ˢ[R ∪ (T ∪ L)] Δ := by
    obtain ⟨U, hU, hΔU, hUD⟩ := mem_nhdsSetWithin.mp hnear
    refine mem_nhdsSetWithin.mpr ⟨U ∩ Ω, hU.inter hΩ,
      fun x hx => ⟨hΔU hx, hΔΩ hx⟩, ?_⟩
    rintro x ⟨hxU, hxR | hxTL⟩
    · exact (disjoint_left.mp hRΩ hxR hxU.2).elim
    · exact hUD ⟨hxU.1, hxTL⟩
  obtain ⟨C', L', hsep, hprot, heq, -, hseams, hcount, hout,
      A, B, J, hAnn, hA, hAΔ, hB, hBΩ, hBC, hL'eq, htrace', s, hs, hsJ⟩ :=
    exists_disk_split_reducing_seams_with_annulus h303 I H K R T L Δ D₁ D₂ Ω F r r₁ r₂
      hI hIc hHI hKI hHK hH hK hCI hC hr hΔT hr₁ hr₂ hpair hD₁T
      (hsub.trans (inter_subset_left.trans subset_union_right)) hnear' hΔ₁ hΔ₂
      hΩ hΔΩ (hΩO.trans hOI) (hOHK.mono_left hΩO) hRΩ (hFO.mono_right hΩO)
      h.finiteTrace h.traceCover hGr
  have hL'poly := isPolyhedron_cap_replacement h.isPolyhedron hB.isPolyhedron hr rfl
    hAnn hA hAΔ ⟨r₁, hr₁⟩ (hΔ₁.trans sdiff_subset) hΔT hD₂T hnear'
    hΩ hΔΩ (hΩO.trans hOI) hRΩ hCI
    ((traceCircles_subset hGr).trans inter_subset_left)
    (hisolated.trans hrG.symm.subset) hBΩ hBC hsep.1 heq hL'eq htrace'
  have houtside : L' \ (A ∪ B) = L \ (A ∪ B) := by
    rw [hL'eq]
    ext x
    simp only [mem_sdiff, mem_union]
    tauto
  have hstate : HasFiniteCollaredTrace L' T := by
    refine ⟨hL'poly, ?_, ?_, ?_⟩
    · rw [hseams]
      exact h.finiteTrace.sdiff
    · refine Subset.antisymm ?_ (iUnion₂_subset fun J hJ => traceCircles_subset hJ)
      intro x hx
      obtain ⟨hxLT, hxG⟩ := htrace'.subset hx
      obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.mp (h.traceCover.subset hxLT)
      refine mem_iUnion₂.mpr ⟨J, hseams.symm.subset ⟨hJ, ?_⟩, hxJ⟩
      exact fun he => hxG (he ▸ hxJ)
    · intro J hJ
      have hJold := hseams.subset hJ
      have hJG : J ≠ G := fun he => hJold.2 (he.trans hrG.symm)
      have hJC : Disjoint J (A ∪ B) := (hothers J hJold.1 hJG).symm.mono_right
        (union_subset (hA.trans inter_subset_right) hBΩ)
      exact (h.circleCollar J hJold.1).of_sdiff_eq
        (hAnn.isPolyhedron.isClosed.union hB.isPolyhedron.isClosed) hJC houtside
  have hL'out : L' \ O = L \ O := by
    ext x
    constructor
    · rintro ⟨hx, hxO⟩
      exact ⟨(hout.subset ⟨hx, fun hxΩ => hxO (hΩO hxΩ)⟩).1, hxO⟩
    · rintro ⟨hx, hxO⟩
      exact ⟨(hout.symm.subset ⟨hx, fun hxΩ => hxO (hΩO hxΩ)⟩).1, hxO⟩
  have hglobalOut : (R ∪ (T ∪ L')) \ O = (R ∪ (T ∪ L)) \ O := by
    simp only [union_sdiff_distrib, hL'out]
  have hC'I : R ∪ (T ∪ L') ⊆ I := by
    intro x hx
    by_cases hxO : x ∈ O
    · exact hOI hxO
    · exact hCI (hglobalOut.subset ⟨hx, hxO⟩).1
  have hAL : A ⊆ L := by
    intro x hxA
    rcases (hsub (Or.inl (hA hxA).1)).1 with hxT | hxL
    · exact (traceCircles_subset hGr
        (hAΔ.subset ⟨hxA, hD₁T.subset ⟨(hA hxA).1, hxT⟩⟩)).1
    · exact hxL
  have hJA : J ⊆ A := by
    obtain ⟨Q, ρ, -, hρ, -, hJ⟩ := hAnn
    rw [hJ]
    have h1 : Q ×ˢ {(1 : ℝ)} ⊆ Q ×ˢ Icc (0 : ℝ) 1 :=
      fun z hz => ⟨hz.1, hz.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
    exact (image_mono h1).trans hρ.image_eq.subset
  have hBL : B ∩ L = J := Subset.antisymm
    (fun x hx => hBC.subset ⟨hx.1, Or.inr (Or.inr hx.2)⟩)
    (fun x hx => ⟨(hBC.symm.subset hx).1, hAL (hJA hx)⟩)
  have hLΔ' : L ∩ Δ = r '' stdSimplexBoundary 2 := by rw [inter_comm, hΔL, hrG]
  obtain ⟨f, hf, hfix⟩ := exists_isPLHomeomorphOn_cap_replacement h.isPolyhedron
    hL'poly hr rfl hAnn hAL hAΔ hLΔ' hs hsJ hBL hL'eq
  have hfix' : EqOn f id ((L \ O) ∪ ((L ∩ T) \ r '' stdSimplexBoundary 2)) := by
    apply hfix.mono
    intro x hx
    refine ⟨hx.elim (fun hx => hx.1) (fun hx => hx.1.1), ?_⟩
    rintro ⟨hxA, -⟩
    rcases hx with hx | hx
    · exact hx.2 (hΩO (hA hxA).2)
    · exact hx.2 (hAΔ.subset ⟨hxA, hD₁T.subset ⟨(hA hxA).1, hx.1.2⟩⟩)
  refine ⟨L', hstate, heq ▸ hsep, hC'I, ⟨hglobalOut, ?_⟩, hL'out,
    hseams.subset.trans sdiff_subset, hcount, Δ, r, f, hr, hΔT, hLΔ', hGr, hf, hfix', htrace'⟩
  rw [← heq]
  exact hprot.2

theorem HasFiniteCollaredTrace.exists_split_reducing_nullTraceCount
    {I H K R T L O F : Set E3} (h : HasFiniteCollaredTrace L T) (hT : IsPLTorus T)
    (h303 : Moise303) (hI : IsOpen I) (hIc : IsConnected I)
    (hHI : H ⊆ I) (hKI : K ⊆ I) (hHK : Disjoint H K)
    (hH : IsClosed (((↑) : I → E3) ⁻¹' H)) (hK : IsClosed (((↑) : I → E3) ⁻¹' K))
    (hCI : R ∪ (T ∪ L) ⊆ I) (hC : IsSeparatorIn I (R ∪ (T ∪ L)) H K)
    (hO : IsOpen O) (hTO : T ⊆ O) (hOI : O ⊆ I) (hOHK : Disjoint O (H ∪ K))
    (hRO : Disjoint R O) (hFO : Disjoint F O)
    (hnull : ∃ G ∈ traceCircles L T, boundsDiskIn G T) :
    ∃ L' : Set E3, HasFiniteCollaredTrace L' T ∧
      IsSeparatorIn I (R ∪ (T ∪ L')) H K ∧ R ∪ (T ∪ L') ⊆ I ∧
      IsProtectedReplacement (R ∪ (T ∪ L)) (R ∪ (T ∪ L')) F O ∧
      L' \ O = L \ O ∧ traceCircles L' T ⊆ traceCircles L T ∧
      nullTraceCount L' T < nullTraceCount L T := by
  obtain ⟨L', hstate, hsep, hsub, hprot, hout, htrace, hcount, -⟩ :=
    h.exists_split_reducing_nullTraceCount_with_cap hT h303 hI hIc hHI hKI hHK hH hK hCI hC
      hO hTO hOI hOHK hRO hFO hnull
  exact ⟨L', hstate, hsep, hsub, hprot, hout, htrace, hcount⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CollaredTraceSplit.lean ======
