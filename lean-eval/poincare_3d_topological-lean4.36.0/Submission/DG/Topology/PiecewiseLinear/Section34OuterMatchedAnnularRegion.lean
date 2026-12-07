-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierBandFillingTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierAnnulusContact.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterAnnularFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterMatchedAnnularRegion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandUniqueness
import Submission.DG.Topology.PiecewiseLinear.Section34AnnulusPairModel
import Submission.DG.Topology.PiecewiseLinear.Section34RegularCircleCylinder
import Submission.DG.Topology.PiecewiseLinear.SolidTorusProduct
import Submission.DG.Topology.PiecewiseLinear.PLCompactModelEmbedding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierBandFillingTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsTopologicalSolidTorus.nonempty_cap_sdiff_of_carrier
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {T D J C : Set M} {d : ℕ}
    (hT : IsTopologicalSolidTorus T) (hD : IsPLCellOn d D J)
    (hcarry : CarriesFundamentalGroupOnto J T) (hJ : J.Nonempty) (hCT : C ⊆ T) :
    (D \ C).Nonempty := by
  by_contra hnone
  have hDC : D ⊆ C := by
    intro x hx
    by_contra hxC
    exact hnone ⟨x, hx, hxC⟩
  exact hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD
    (hDC.trans hCT) hJ hD.boundary_subset hcarry

theorem IsPLCellOn.exists_annular_band_with_carrier_trace {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J L T : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hL : IsPolyhedralSphere (n := 3) 1 L) (hJA : J ⊆ A) (hLA : L ⊆ A)
    (hJL : Disjoint J L) (hJend : Disjoint J (A₀ ∪ A₁))
    (hLend : Disjoint L (A₀ ∪ A₁))
    (hT : IsTopologicalSolidTorus T) (hAT : A ⊆ T)
    (hJcarry : CarriesFundamentalGroupOnto J T)
    (hLcarry : CarriesFundamentalGroupOnto L T) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (φ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = J ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = L ∧
      ∀ C : Set M, (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C →
        frontier C ∩ B ⊆ (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) →
        C ⊆ T →
          B ∩ C = (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  have hJne : J.Nonempty := by
    obtain ⟨p, hp⟩ := hJ
    exact p.piece.bijOn.image_eq ▸ hp.nonempty.image p.piece.map
  have hLne : L.Nonempty := by
    obtain ⟨p, hp⟩ := hL
    exact p.piece.bijOn.image_eq ▸ hp.nonempty.image p.piece.map
  have hJess : ¬ ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A := by
    rintro ⟨D, hD, hDA⟩
    exact hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD
      (hDA.trans hAT) hJne hD.boundary_subset hJcarry
  have hLess : ¬ ∃ D : Set M, IsPLCellOn 2 D L ∧ D ⊆ A := by
    rintro ⟨D, hD, hDA⟩
    exact hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD
      (hDA.trans hAT) hLne hD.boundary_subset hLcarry
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary_eq_frontier] at hB
  have hAP : A ⊆ u '' P := hAB.trans (hB ▸ image_mono hfront)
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
  have hback (X : Set M) (hXA : X ⊆ A) : u '' (τ '' X) = X := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hAP (hXA hx))).trans (image_id' X)
  have hdisj {X Y : Set M} (hXA : X ⊆ A) (hYA : Y ⊆ A) (hXY : Disjoint X Y) :
      Disjoint (τ '' X) (τ '' Y) := by
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq := hτi (hAP (hXA hx)) (hAP (hYA hy)) hxy.symm
    exact disjoint_left.mp hXY hx (heq ▸ hy)
  have hess {X : Set M} (hXA : X ⊆ A)
      (hXess : ¬ ∃ D : Set M, IsPLCellOn 2 D X ∧ D ⊆ A) :
      ¬ ∃ (D : Set (EuclideanSpace ℝ (Fin 3)))
        (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ τ '' A ∧
          q '' stdSimplexBoundary 2 = τ '' X := by
    rintro ⟨D, q, hq, hDA, hqb⟩
    have hDP := (hDA.trans hA'S).trans hfront
    have hpoly : IsPolyhedron D := IsPLBall.isPolyhedron ⟨q, hq⟩
    have huD : IsPLHomeomorphInto 3 u D :=
      (hu.isPLOn.mono_of_isPolyhedron hpoly hDP).isPLHomeomorphInto_model
        hpoly.isCompact (hu.injOn.mono hDP)
    have hc := (isPLCellOn_id_of_isPLBall hq).image huD
    rw [hqb, hback X hXA] at hc
    exact hXess ⟨u '' D, hc, hback A Subset.rfl ▸ image_mono hDA⟩
  have hendA := union_subset hA.first_subset hA.second_subset
  obtain ⟨D₀, D₁, r₀, r₁, φ, hr₀, hr₁, hb₀, hb₁, hD₀S, hD₁S, -, hends,
    hφ, hφA, hφ₀, hφ₁, hF₀, hF₁, hcover⟩ :=
    hP.isPLSphere_frontier.exists_annular_band_with_end_caps hA' hA'S
      (hu.isPLSphere_invFunOn_image hJ (hJA.trans hAP))
      (hu.isPLSphere_invFunOn_image hL (hLA.trans hAP))
      (image_mono hJA) (image_mono hLA) (hdisj hJA hLA hJL)
      (by rw [← image_union]; exact hdisj hJA hendA hJend)
      (by rw [← image_union]; exact hdisj hLA hendA hLend)
      (hess hJA hJess) (hess hLA hLess)
  have hφP := (hφA.trans hA'S).trans hfront
  have hbandA : (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A := by
    rw [image_comp]
    exact hback A Subset.rfl ▸ image_mono hφA
  refine ⟨P, u, φ, hP, hu, hφ, hφP, hbandA, ?_, ?_, ?_⟩
  · rw [image_comp, hφ₀, hback J hJA]
  · rw [image_comp, hφ₁, hback L hLA]
  intro C hFC hCfront hCT
  have hcell {D : Set (EuclideanSpace ℝ (Fin 3))} {X : Set M}
      {q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
      (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDS : D ⊆ frontier P)
      (hXA : X ⊆ A) (hqb : q '' stdSimplexBoundary 2 = τ '' X) :
      IsPLCellOn 2 (u '' D) X := by
    have hpoly : IsPolyhedron D := IsPLBall.isPolyhedron ⟨q, hq⟩
    have huD : IsPLHomeomorphInto 3 u D :=
      (hu.isPLOn.mono_of_isPolyhedron hpoly (hDS.trans hfront)).isPLHomeomorphInto_model
        hpoly.isCompact (hu.injOn.mono (hDS.trans hfront))
    have hc := (isPLCellOn_id_of_isPLBall hq).image huD
    rwa [hqb, hback X hXA] at hc
  have hD₀B : u '' D₀ ⊆ B := by rw [hB]; exact image_mono hD₀S
  have hD₁B : u '' D₁ ⊆ B := by rw [hB]; exact image_mono hD₁S
  have hcover' : B ⊆ u '' D₀ ∪ u '' D₁ ∪
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rw [hB, image_comp, ← image_union, ← image_union]
    exact image_mono hcover
  have hmeet₀ : ((u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ u '' D₀ = J := by
    rw [image_comp, ← hu.injOn.image_inter hφP (hD₀S.trans hfront), hF₀, hback J hJA]
  have hmeet₁ : ((u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ u '' D₁ = L := by
    rw [image_comp, ← hu.injOn.image_inter hφP (hD₁S.trans hfront), hF₁, hback L hLA]
  have hout : (u '' D₀ \ C).Nonempty ∧ (u '' D₁ \ C).Nonempty := by
    constructor
    · exact hT.nonempty_cap_sdiff_of_carrier (hcell hr₀ hD₀S hJA hb₀) hJcarry hJne hCT
    · exact hT.nonempty_cap_sdiff_of_carrier (hcell hr₁ hD₁S hLA hb₁) hLcarry hLne hCT
  exact inter_eq_band_of_end_caps (hbandA.trans hAB) hFC hD₀B hD₁B hcover'
    (hcell hr₀ hD₀S hJA hb₀).isConnected_sdiff_boundary.isPreconnected
    (hcell hr₁ hD₁S hLA hb₁).isConnected_sdiff_boundary.isPreconnected
    hmeet₀ hmeet₁ hout.1 hout.2 hCfront


end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierBandFillingTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierAnnulusContact.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.inter_eq_annulus_of_carrier_ends {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J L T F C : Set M} (hS : IsPLCellOn 3 S B)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hL : IsPolyhedralSphere (n := 3) 1 L)
    (hJL : Disjoint J L) (hJend : Disjoint J (A₀ ∪ A₁))
    (hLend : Disjoint L (A₀ ∪ A₁))
    (hT : IsTopologicalSolidTorus T) (hAT : A ⊆ T)
    (hJcarry : CarriesFundamentalGroupOnto J T)
    (hLcarry : CarriesFundamentalGroupOnto L T)
    (hF : IsAnnulusOn F J L) (hFA : F ⊆ A) (hFC : F ⊆ C)
    (hfront : frontier C ∩ B ⊆ F) (hCT : C ⊆ T) : B ∩ C = F := by
  have hJA : J ⊆ A := hF.first_subset.trans hFA
  have hLA : L ⊆ A := hF.second_subset.trans hFA
  have hJess : ¬ ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A := by
    rintro ⟨D, hD, hDA⟩
    exact hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD
      (hDA.trans hAT) hF.ends_nonempty.1 hD.boundary_subset hJcarry
  have hLess : ¬ ∃ D : Set M, IsPLCellOn 2 D L ∧ D ⊆ A := by
    rintro ⟨D, hD, hDA⟩
    exact hT.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD
      (hDA.trans hAT) hF.ends_nonempty.2 hD.boundary_subset hLcarry
  obtain ⟨P, u, φ, -, hu, hφ, hφP, hband, hzero, hone, hcert⟩ :=
    hS.exists_annular_band_with_carrier_trace hA hAB hJ hL hJA hLA hJL hJend hLend
      hT hAT hJcarry hLcarry
  have hmap : MapsTo φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) P :=
    fun x hx => hφP ⟨x, hx, rfl⟩
  have hann := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    (hu.continuousOn.comp hφ.isPiecewiseAffineOn.continuousOn hmap)
    (hu.injOn.comp hφ.bijOn.injOn hmap)
  rw [hzero, hone] at hann
  have heq := hS.annulus_eq_of_same_essential_ends hA hAB hJ hL hJA hLA hJL hJend hLend
    hJess hLess hF hann hFA hband
  rw [← heq] at hcert
  exact hcert C hFC hfront hCT

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierAnnulusContact.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterAnnularFilling.lean ======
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

theorem exists_section34_filling_of_annulus_pair_in_outer_interior
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {D F : Set (EuclideanSpace ℝ (Fin 3))}
    {uD uF : EuclideanSpace ℝ (Fin 3) → M₂}
    (hD : IsPLHomeomorphInto 3 uD D) (hF : IsPLHomeomorphInto 3 uF F)
    {φ ψ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D)
    (hψ : IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) F)
    (hDT : uD '' D ⊆ interior (Sp e)) (hFT : uF '' F ⊆ interior (Sp e))
    (hDF : uD '' D ∩ uF '' F = (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}))
    (hends : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) =
      (uF ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1})) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      u '' frontier R.space = uD '' D ∪ uF '' F ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧ IsConnected R.spaceᶜ ∧ R.space ⊆ P ∧
      u '' R.space ⊆ interior (Sp e) := by
  obtain ⟨P, u, K, g, hP, hu, hCc, hKfin, hKP, hKimage, hK, hg, hgends⟩ :=
    exists_section34_outer_tube_cylindrical_model hprep hpack e
  let _ : Finite K.faces := hKfin.to_subtype
  have hsolid := hg.isTopologicalSolidTorus_of_eq_ends (isPLBall_stdSimplex 2) hgends
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  obtain ⟨R, hRfin, hR, hfront, hreg, hint, hext, hRK⟩ :=
    hu.exists_manifold_filling_of_annulus_pair_in_torus hD hF K hK hKP hsolid
      hcircle hcircle hφ hψ (hKimage.symm ▸ hDT.trans interior_subset)
      (hKimage.symm ▸ hFT.trans interior_subset) hDF hends
  let _ : Finite R.faces := hRfin.to_subtype
  have hRP : R.space ⊆ P := hRK.trans hKP
  have hRpoly : IsPolyhedron R.space := isPolyhedron_space R
  have huR : IsPLHomeomorphInto 3 u R.space :=
    (hu.isPLOn.mono_of_isPolyhedron hRpoly hRP).isPLHomeomorphInto_model
      hRpoly.isCompact (hu.injOn.mono hRP)
  have hRS : u '' R.space ⊆ Sp e := hKimage ▸ image_mono hRK
  have htarget : frontier (u '' R.space) = uD '' D ∪ uF '' F := by
    rw [← huR.image_frontier_of_isCompact hRpoly.isCompact]
    exact hfront
  refine ⟨P, u, R, hP, hu, hCc, hRfin, hR, hfront, hreg, hint, hext, hRP, ?_⟩
  intro x hx
  by_contra hxS
  have hxfront : x ∈ frontier (u '' R.space) :=
    ⟨subset_closure hx, fun h => hxS (interior_mono hRS h)⟩
  rw [htarget] at hxfront
  exact hxS (union_subset hDT hFT hxfront)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterAnnularFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterMatchedAnnularRegion.lean ======
section


open Set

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


theorem exists_section34_outer_region_of_empty_second_band
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {X As A A₀ A₁ J L : Set M₂} (hX : IsPLCellOn 3 X As)
    (hA : IsAnnulusOn A A₀ A₁) (hAAs : A ⊆ As) (hAS : A ⊆ interior (Sp e))
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hL : IsPolyhedralSphere (n := 3) 1 L)
    (hJL : Disjoint J L) (hJend : Disjoint J (A₀ ∪ A₁))
    (hLend : Disjoint L (A₀ ∪ A₁))
    (hJcarry : CarriesFundamentalGroupOnto J (Sp e))
    (hLcarry : CarriesFundamentalGroupOnto L (Sp e))
    {D F : Set (EuclideanSpace ℝ (Fin 3))}
    {v w : EuclideanSpace ℝ (Fin 3) → M₂}
    (hv : IsPLHomeomorphInto 3 v D) (hw : IsPLHomeomorphInto 3 w F)
    {φ ψ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D)
    (hψ : IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) F)
    (hDS : v '' D ⊆ interior (Sp e)) (hFA : w '' F ⊆ A)
    (hφ₀ : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hφ₁ : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = L)
    (hψ₀ : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hψ₁ : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {1}) = L)
    (hempty : Disjoint ((v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) As) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      u '' frontier R.space = v '' D ∪ w '' F ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧ IsConnected R.spaceᶜ ∧ R.space ⊆ P ∧
      u '' R.space ⊆ interior (Sp e) ∧ IsCompact (u '' R.space) ∧
      closure (interior (u '' R.space)) = u '' R.space ∧
      IsConnected (interior (u '' R.space)) ∧
      frontier (u '' R.space) = v '' D ∪ w '' F ∧ As ∩ u '' R.space = w '' F ∧
      (u '' R.space ⊆ X ∨ u '' R.space ∩ X = w '' F) := by
  have hφfull : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = v '' D := by
    rw [image_comp, hφ.image_eq]
  have hψfull : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = w '' F := by
    rw [image_comp, hψ.image_eq]
  have hφmap := hφ.bijOn.mapsTo
  have hψmap := hψ.bijOn.mapsTo
  have hannD := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    (hv.continuousOn.comp hφ.isPiecewiseAffineOn.continuousOn hφmap)
    (hv.injOn.comp hφ.bijOn.injOn hφmap)
  have hannF := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    (hw.continuousOn.comp hψ.isPiecewiseAffineOn.continuousOn hψmap)
    (hw.injOn.comp hψ.bijOn.injOn hψmap)
  rw [hφfull, hφ₀, hφ₁] at hannD
  rw [hψfull, hψ₀, hψ₁] at hannF
  have hopen := image_lateral_open_eq_sdiff_ends (hv.injOn.comp hφ.bijOn.injOn hφmap)
  rw [hφfull, hφ₀, hφ₁] at hopen
  have hJF : J ∪ L ⊆ w '' F := union_subset hannF.first_subset hannF.second_subset
  have hJD : J ∪ L ⊆ v '' D := union_subset hannD.first_subset hannD.second_subset
  have htrace : v '' D ∩ As = J ∪ L := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact disjoint_left.mp hempty (hopen.symm ▸ And.intro hx.1 hn) hx.2
    · exact fun x hx => ⟨hJD hx, hAAs (hFA (hJF hx))⟩
  have hDF : v '' D ∩ w '' F = J ∪ L :=
    Subset.antisymm (fun x hx => htrace.subset ⟨hx.1, hAAs (hFA hx.2)⟩)
      (fun x hx => ⟨hJD hx, hJF hx⟩)
  have hφends : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) = J ∪ L := by
    rw [show ({(0 : ℝ), 1} : Set ℝ) = {0} ∪ {1} from rfl,
      prod_union, image_union, hφ₀, hφ₁]
  have hψends : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) = J ∪ L := by
    rw [show ({(0 : ℝ), 1} : Set ℝ) = {0} ∪ {1} from rfl,
      prod_union, image_union, hψ₀, hψ₁]
  obtain ⟨P, u, R, hP, hu, hCc, hRfin, hR, hfront, hreg, hint, hext, hRP, hRS⟩ :=
    exists_section34_filling_of_annulus_pair_in_outer_interior hprep hpack e hv hw hφ hψ
      hDS (hFA.trans hAS) (hDF.trans hφends.symm) (hφends.trans hψends.symm)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRpoly : IsPolyhedron R.space := isPolyhedron_space R
  have huR : IsPLHomeomorphInto 3 u R.space :=
    (hu.isPLOn.mono_of_isPolyhedron hRpoly hRP).isPLHomeomorphInto_model
      hRpoly.isCompact (hu.injOn.mono hRP)
  have hcompact := hRpoly.isCompact.image_of_continuousOn huR.continuousOn
  have htarget : frontier (u '' R.space) = v '' D ∪ w '' F := by
    rw [← huR.image_frontier_of_isCompact hRpoly.isCompact, hfront]
  have hreg' : closure (interior (u '' R.space)) = u '' R.space := by
    apply Subset.antisymm (closure_minimal interior_subset hcompact.isClosed)
    calc
      u '' R.space = u '' closure (interior R.space) := by rw [hreg]
      _ ⊆ closure (u '' interior R.space) :=
        ContinuousOn.image_closure (by rw [hreg]; exact huR.continuousOn)
      _ = closure (interior (u '' R.space)) := by rw [huR.image_interior]
  have hint' := hint.image u (huR.continuousOn.mono interior_subset)
  rw [huR.image_interior] at hint'
  have hFC : w '' F ⊆ u '' R.space :=
    subset_union_right.trans (htarget ▸ hcompact.isClosed.frontier_subset)
  have hfrontAs : frontier (u '' R.space) ∩ As ⊆ w '' F := by
    rw [htarget]
    rintro x ⟨hxD | hxF, hxAs⟩
    · exact hJF (htrace.subset ⟨hxD, hxAs⟩)
    · exact hxF
  have hfirst := hX.inter_eq_annulus_of_carrier_ends hA hAAs hJ hL hJL hJend hLend
    (section34_tubes_are_topological_solid_tori hprep hpack e).1
    (hAS.trans interior_subset) hJcarry hLcarry hannF hFA hFC hfrontAs
    (hRS.trans interior_subset)
  have hside := subset_or_inter_eq_of_connected_interior hX.isCompact.isClosed hreg'
    hint'.isPreconnected (hX.boundary_eq_frontier ▸ hfirst)
    (htarget.symm ▸ subset_union_right)
  exact ⟨P, u, R, hP, hu, hCc, hRfin, hR, hfront, hreg, hint, hext, hRP, hRS,
    hcompact, hreg', hint', htarget, hfirst, hside⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterMatchedAnnularRegion.lean ======
