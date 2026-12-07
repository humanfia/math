-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34ReturningArcDisk.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CappedLateralAnnulus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscut
import Submission.DG.Topology.PiecewiseLinear.FourSpokeSphere
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscutExtension
import Submission.DG.Topology.PiecewiseLinear.PrismDisk
import Submission.DG.Topology.PiecewiseLinear.BallStarring

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ReturningArcDisk.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem exists_returning_crosscut_disk_avoiding_hole
    {D C A : Set E2} (hD : IsPLBall 2 D) (hC : IsPLBall 2 C) (hCD : C ⊆ D)
    (hA : IsPLBall 1 A) {p q : E2} (hcut : Schoenflies.IsCrosscut (frontier D) A p q)
    (hCA : Disjoint C A) :
    ∃ F B : Set E2, IsPLBall 2 F ∧ IsPLBall 1 B ∧ F ⊆ D ∧ Disjoint F C ∧
      frontier F = A ∪ B ∧ F ∩ frontier D = B := by
  obtain ⟨U, V, hU, hV, hcover, hmeet, hUF, hVF, hAU, hAV, hUB, hVB, hside⟩ :=
    exists_isPLBall_pair_with_boundary_arcs_of_isCrosscut hD hA hcut
  have hUD : U ⊆ D := subset_union_left.trans hcover.subset
  have hVD : V ⊆ D := subset_union_right.trans hcover.subset
  have hfront (F : Set E2) (hF : IsPLBall 2 F) (hFD : F ⊆ D)
      (hFA : frontier F ⊆ frontier D ∪ A) (hAF : A ⊆ frontier F) :
      frontier F = A ∪ (F ∩ frontier D) := by
    apply Subset.antisymm
    · intro x hx
      rcases hFA hx with hxD | hxA
      · exact Or.inr ⟨hF.isPolyhedron.isClosed.frontier_subset hx, hxD⟩
      · exact Or.inl hxA
    · rintro x (hxA | hxD)
      · exact hAF hxA
      · exact ⟨subset_closure hxD.1, fun hx => hxD.2.2 (interior_mono hFD hx)⟩
  rcases hside C hC hCD (hCA.mono_left interior_subset) with hCU | hCV
  · refine ⟨V, V ∩ frontier D, hV, hVB, hVD, ?_, hfront V hV hVD hVF hAV, rfl⟩
    exact disjoint_left.mpr fun x hxV hxC =>
      disjoint_left.mp hCA hxC (hmeet.subset ⟨hCU hxC, hxV⟩)
  · refine ⟨U, U ∩ frontier D, hU, hUB, hUD, ?_, hfront U hU hUD hUF hAU, rfl⟩
    exact disjoint_left.mpr fun x hxU hxC =>
      disjoint_left.mp hCA hxC (hmeet.subset ⟨hxU, hCV hxC⟩)

theorem IsPLHomeomorphOn.exists_returning_crosscut_disk_avoiding_hole
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D C A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hC : IsPLBall 2 C) (hCD : C ⊆ D) {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) (hAD : A ⊆ D)
    (hends : A ∩ r '' stdSimplexBoundary 2 = {γ 0, γ 1}) (hCA : Disjoint C A) :
    ∃ (F B : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ D ∧ Disjoint F C ∧ q '' stdSimplexBoundary 2 = A ∪ B ∧
      F ∩ r '' stdSimplexBoundary 2 = B := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  obtain ⟨J, σ, hJ, hσ⟩ := exists_planar_coordinates_of_isPLBall_two hD
  let R := closure (Schoenflies.inside J)
  have hR : IsPLBall 2 R := isPLBall_closure_inside_of_isPLSphere_one hJ
  have hrimD : r '' stdSimplexBoundary 2 ⊆ D :=
    (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hσrim : σ '' (r '' stdSimplexBoundary 2) = J := by
    rw [← image_comp]
    exact (hr.trans hσ).image_stdSimplexBoundary.trans
      (frontier_closure_inside_of_isPLSphere_one hJ)
  have hσC := hσ.restrict hC.isPolyhedron hCD
  have hσA := hσ.restrict hA.isPolyhedron hAD
  have hC' : IsPLBall 2 (σ '' C) := hC.of_isPLHomeomorphOn hσC
  have hA' : IsPLBall 1 (σ '' A) := hA.of_isPLHomeomorphOn hσA
  have hC'R : σ '' C ⊆ R := image_subset_iff.mpr (hσ.bijOn.mapsTo.mono_left hCD)
  have hdis : Disjoint (σ '' C) (σ '' A) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy := hσ.bijOn.injOn (hAD hy) (hCD hx) hyx
    exact disjoint_left.mp hCA hx (hxy ▸ hy)
  have hcut := isCrosscut_image_of_disk_arc hJ hσ hσrim hrimD hγ hAD hends
  rw [← frontier_closure_inside_of_isPLSphere_one hJ] at hcut
  obtain ⟨F, B, hF, hB, hFR, hFC, hfrontF, hFB⟩ :=
    DifferentialGeometry.Topology.PiecewiseLinear.exists_returning_crosscut_disk_avoiding_hole
      hR hC' hC'R hA' hcut hdis
  have hBR : B ⊆ R := hFB ▸ (inter_subset_left.trans hFR)
  let τ := Function.invFunOn σ D
  have hτ : IsPLHomeomorphOn τ R D := hσ.symm
  have hτF := hτ.restrict hF.isPolyhedron hFR
  have hτB := hτ.restrict hB.isPolyhedron hBR
  have hτimage (S : Set E) (hSD : S ⊆ D) : τ '' (σ '' S) = S := by
    rw [← image_comp]
    exact (show EqOn (τ ∘ σ) id S from fun _ hx =>
      hσ.bijOn.invOn_invFunOn.1 (hSD hx)).image_eq.trans (image_id S)
  have hτrim : τ '' frontier R = r '' stdSimplexBoundary 2 := by
    rw [frontier_closure_inside_of_isPLSphere_one hJ, ← hσrim]
    exact hτimage _ hrimD
  obtain ⟨q, hq⟩ := hF
  refine ⟨τ '' F, τ '' B, τ ∘ q, hq.trans hτF, hB.of_isPLHomeomorphOn hτB,
    image_subset_iff.mpr (hτ.bijOn.mapsTo.mono_left hFR), ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hxC
    have hσx := hσ.bijOn.invOn_invFunOn.2 (hFR hx)
    exact disjoint_left.mp hFC hx ⟨τ x, hxC, hσx⟩
  · rw [image_comp, hq.image_stdSimplexBoundary, hfrontF, image_union, hτimage A hAD]
  · rw [← hτrim, ← hτ.bijOn.injOn.image_inter hFR hR.isPolyhedron.isClosed.frontier_subset,
      hFB]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ReturningArcDisk.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CappedLateralAnnulus.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsPLHomeomorphOn.capped_prism_boundary
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space)
    {a b : ℝ} (hab : a < b) {q : (Fin 3 → ℝ) → E × ℝ}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      (K.space ×ˢ {a} ∪ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)) :
    q '' stdSimplexBoundary 2 = (r '' stdSimplexBoundary 2) ×ˢ {b} := by
  classical
  let J := r '' stdSimplexBoundary 2
  let S := K.space ×ˢ {a, b} ∪ J ×ˢ Icc a b
  let A := K.space ×ˢ {a} ∪ J ×ˢ Icc a b
  have hprod : IsPLBall 3 (K.space ×ˢ Icc a b) :=
    isPLBall_three_prod hK (isPLBall_Icc hab)
  obtain ⟨T, hTfin, hTspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite T.faces := hTfin.to_subtype
  have hT : IsPLBall 3 T.space := hTspace.symm ▸ hprod
  have hboundary := boundaryComplex_space_prism K hK hab T hTspace
  have hJ : J = (boundaryComplex 2 K).space :=
    hr.image_stdSimplexBoundary_eq_boundaryComplex K rfl
  rw [← hJ] at hboundary
  have hS : IsPLSphere 2 S := by
    change IsPLSphere 2 (K.space ×ˢ {a, b} ∪ J ×ˢ Icc a b)
    rw [← hboundary]
    exact isPLSphere_boundaryComplex_space_of_isPLBall T hT
  have hJK : J ⊆ K.space := (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hAS : A ⊆ S := union_subset
    (fun _ hx => Or.inl ⟨hx.1, Or.inl hx.2⟩) subset_union_right
  have hdiff : S \ A = (K.space \ J) ×ˢ {b} := by
    ext z
    constructor
    · rintro ⟨⟨hzK, hza | hzb⟩ | hzside, hzA⟩
      · exact (hzA (Or.inl ⟨hzK, hza⟩)).elim
      · refine ⟨⟨hzK, fun hzJ => hzA (Or.inr ⟨hzJ, ?_⟩)⟩, hzb⟩
        rw [show z.2 = b from hzb]
        exact ⟨hab.le, le_rfl⟩
      · exact (hzA (Or.inr hzside)).elim
    · rintro ⟨⟨hzK, hzJ⟩, hzb⟩
      refine ⟨Or.inl ⟨hzK, Or.inr hzb⟩, ?_⟩
      rintro (⟨_, hza⟩ | ⟨hzJ', _⟩)
      · exact hab.ne (hza.symm.trans hzb)
      · exact hzJ hzJ'
  have hcl : closure (S \ A) = K.space ×ˢ {b} := by
    rw [hdiff, closure_prod_eq, hr.closure_sdiff_image_stdSimplexBoundary,
      isClosed_singleton.closure_eq]
  have hmeet : A ∩ (K.space ×ˢ {b}) = J ×ˢ {b} := by
    ext z
    constructor
    · rintro ⟨hzbase | hzside, hz⟩
      · exact (hab.ne (hzbase.2.symm.trans hz.2)).elim
      · exact ⟨hzside.1, hz.2⟩
    · rintro ⟨hzJ, hzb⟩
      refine ⟨Or.inr ⟨hzJ, ?_⟩, hJK hzJ, hzb⟩
      rw [show z.2 = b from hzb]
      exact ⟨hab.le, le_rfl⟩
  have h := hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hAS
  rw [hcl, hmeet] at h
  exact h.symm

theorem exists_disk_of_lateral_returning_arc
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P) {a b : ℝ} (hab : a < b)
    {A : Set (E × ℝ)} {γ : ℝ → E × ℝ} (hγ : IsPLHomeomorphOn γ (Icc 0 1) A)
    (hAside : A ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hends : A ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = {γ 0, γ 1})
    (hbase : Disjoint A (P ×ˢ ({a} : Set ℝ))) :
    ∃ (F B : Set (E × ℝ)) (q : (Fin 3 → ℝ) → E × ℝ),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) F ∧ IsPLBall 1 B ∧
      F ⊆ (r '' stdSimplexBoundary 2) ×ˢ Ioc a b ∧
      q '' stdSimplexBoundary 2 = A ∪ B ∧
      F ∩ ((r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ)) = B := by
  classical
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKP.symm ▸ hP
  have hrK : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) K.space := hKP.symm ▸ hr
  have hJ : (boundaryComplex 2 K).space = r '' stdSimplexBoundary 2 :=
    (hr.image_stdSimplexBoundary_eq_boundaryComplex K hKP).symm
  have hD := isPLBall_prism_bottom_union_side K hK hab
  rw [hKP, hJ] at hD
  obtain ⟨d, hd⟩ := hD
  have hrim : d '' stdSimplexBoundary 2 = (r '' stdSimplexBoundary 2) ×ˢ ({b} : Set ℝ) := by
    apply IsPLHomeomorphOn.capped_prism_boundary K hK hrK hab
    rwa [hKP]
  have hAD : A ⊆ P ×ˢ ({a} : Set ℝ) ∪ (r '' stdSimplexBoundary 2) ×ˢ Icc a b :=
    hAside.trans subset_union_right
  have hC : IsPLBall 2 (P ×ˢ ({a} : Set ℝ)) :=
    hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  obtain ⟨F, B, q, hq, hB, hFD, hFC, hqbd, hFB⟩ :=
    hd.exists_returning_crosscut_disk_avoiding_hole hC subset_union_left hγ hAD
      (hrim.symm ▸ hends) hbase.symm
  refine ⟨F, B, q, hq, hB, ?_, hqbd, hrim ▸ hFB⟩
  intro z hz
  have hzC := disjoint_left.mp hFC hz
  have hzside := (hFD hz).resolve_left hzC
  refine ⟨hzside.1, lt_of_le_of_ne hzside.2.1 ?_, hzside.2.2⟩
  intro heq
  exact hzC ⟨(image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset hzside.1, heq.symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CappedLateralAnnulus.lean ======
