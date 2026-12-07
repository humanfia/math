-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedAnnularFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularContactControl.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MatchingAnnularBand.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MatchedAnnularRegion.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PrescribedAnnularRegion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34AnnulusPairModel
import Submission.DG.Topology.PiecewiseLinear.Section34InnerTubeBicollar
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingGenerators
import Submission.DG.Topology.PiecewiseLinear.PLCompactModelEmbedding
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingEssentialEquivalence
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandUniqueness
import Submission.DG.Topology.PiecewiseLinear.Section34InnerTubeRims

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedAnnularFilling.lean ======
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

theorem exists_section34_filling_of_annulus_pair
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
    (hDT : uD '' D ⊆ Tp e) (hFT : uF '' F ⊆ Tp e)
    (hDF : uD '' D ∩ uF '' F = (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}))
    (hends : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) =
      (uF ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1})) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      u '' frontier R.space = uD '' D ∪ uF '' F ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧ IsConnected R.spaceᶜ ∧ R.space ⊆ P ∧
      u '' R.space ⊆ Tp e := by
  obtain ⟨P, u, _, _, hP, hu, hCc, hN, -⟩ := exists_section34_inner_tube_bicollar hprep e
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
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  obtain ⟨R, hRfin, hR, hfront, hreg, hint, hext, hRK⟩ :=
    hv.exists_manifold_filling_of_annulus_pair_in_torus hD hF K hK hKP hKtor
      hcircle hcircle hφ hψ (hvT.symm ▸ hDT) (hvT.symm ▸ hFT) hDF hends
  refine ⟨P, v, R, hP, hv, ?_, hRfin, hR, hfront, hreg, hint, hext,
    hRK.trans hKP, hvT ▸ image_mono hRK⟩
  dsimp only [v]
  rw [image_comp, ← hCc]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ProtectedAnnularFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularContactControl.lean ======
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

theorem exists_section34_annular_filling_with_interior_second_contact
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
    (hDT : uD '' D ⊆ interior (Tp e)) (hFT : uF '' F ⊆ Tp e)
    (hFA : uF '' F ⊆ G (ends e).1 '' CpBd (ends e).1)
    (hDF : uD '' D ∩ uF '' F = (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}))
    (hends : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) =
      (uF ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1})) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      u '' frontier R.space = uD '' D ∪ uF '' F ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧ IsConnected R.spaceᶜ ∧ R.space ⊆ P ∧
      u '' R.space ⊆ Tp e ∧
      (u '' R.space) ∩ frontier (Tp e) = (uF '' F) ∩ frontier (Tp e) ∧
      (u '' R.space) ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ interior (Tp e) := by
  obtain ⟨P, u, R, hP, hu, hCc, hRfin, hR, hfront, hreg, hint, hext, hRP, hRT⟩ :=
    exists_section34_filling_of_annulus_pair hprep hpack e hD hF hφ hψ
      (hDT.trans interior_subset) hFT hDF hends
  let _ : Finite R.faces := hRfin.to_subtype
  have hRpoly : IsPolyhedron R.space := isPolyhedron_space R
  have huR : IsPLHomeomorphInto 3 u R.space :=
    (hu.isPLOn.mono_of_isPolyhedron hRpoly hRP).isPLHomeomorphInto_model
      hRpoly.isCompact (hu.injOn.mono hRP)
  have htarget : frontier (u '' R.space) = uD '' D ∪ uF '' F := by
    rw [← huR.image_frontier_of_isCompact hRpoly.isCompact]
    exact hfront
  have hbound : uD '' D ∪ uF '' F ⊆ u '' R.space := by
    rw [← hfront]
    exact image_mono hRpoly.isClosed.frontier_subset
  have hFsub : uF '' F ⊆ u '' R.space := subset_union_right.trans hbound
  have hcontact {x : M₂} (hx : x ∈ u '' R.space) (hnot : x ∉ interior (Tp e)) :
      x ∈ uF '' F := by
    have hxfront : x ∈ frontier (u '' R.space) :=
      ⟨subset_closure hx, fun h => hnot (interior_mono hRT h)⟩
    rw [htarget] at hxfront
    exact hxfront.resolve_left (fun hxD => hnot (hDT hxD))
  refine ⟨P, u, R, hP, hu, hCc, hRfin, hR, hfront, hreg, hint, hext, hRP, hRT, ?_, ?_⟩
  · exact Subset.antisymm (fun x hx => ⟨hcontact hx.1 hx.2.2, hx.2⟩)
      (inter_subset_inter_left _ hFsub)
  · intro x hx
    by_contra hnot
    obtain ⟨-, -, -, -, -, -, hcross, -⟩ := hpack
    exact hnot ((hcross e ⟨hFA (hcontact hx.1 hnot), hx.2⟩).2)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularContactControl.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MatchingAnnularBand.lean ======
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

theorem exists_section34_first_annular_band_of_essential_second_pair
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (φ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).1 '' Aa e ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j ∧
      ∀ C : Set M₂, (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C →
        frontier C ∩ G (ends e).1 '' CpBd (ends e).1 ⊆
          (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) →
        Disjoint C (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) →
          G (ends e).1 '' CpBd (ends e).1 ∩ C =
            (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  have hiA := (section34_piercing_generators_of_essential_second hprep hpack e hi hiess).2.2
  have hjA := (section34_piercing_generators_of_essential_second hprep hpack e hj hjess).2.2
  have hann := (section34_piercing_annuli hprep hpack e).1
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGcp, -, -, -, -, -, -, hPg, hdisj, -⟩ := hpack
  have hAB : Aa e ⊆ CpBd (ends e).1 := (hAa e).1 ▸ inter_subset_left
  have hACp := hAB.trans (hCp (ends e).1).boundary_subset
  have hends (k : ℕ) (hk : k < cnt e) :
      Disjoint (Pg e k) (G (ends e).1 '' Ab₀ e ∪ G (ends e).1 '' Ab₁ e) := by
    rw [← image_union]
    refine disjoint_left.mpr ?_
    rintro y hy ⟨z, hz, hzy⟩
    obtain ⟨x, hx, hxy⟩ := ((hPg e k hk).2 hy).1
    have hzCp := hACp ((union_subset (hAa e).2.first_subset (hAa e).2.second_subset) hz)
    have heq := (hGcp (ends e).1).injOn (hACp hx.1) hzCp (hxy.trans hzy.symm)
    exact hx.2 (heq.symm ▸ hz)
  have hsub (k : ℕ) (hk : k < cnt e) : Pg e k ⊆ G (ends e).1 '' Aa e := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := ((hPg e k hk).2 hx).1
    exact ⟨z, hz.1, hzx⟩
  simpa only [image_union] using
    ((hCp (ends e).1).image (hGcp (ends e).1)).exists_annular_band_with_filling_trace
    hann (image_mono hAB) (hPg e i hi).1 (hPg e j hj).1 (hsub i hi) (hsub j hj)
    (hdisj e i hi j hj hij) (hends i hi) (hends j hj) hiA hjA

theorem exists_section34_matching_annular_band
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {D : Set M₂} (hDT : D ⊆ Tp e)
    (htrace : D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i ∪ Pg e j) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (φ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).1 '' Aa e ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j ∧
      D ∩ (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = Pg e i ∪ Pg e j ∧
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ D ⊆ Tp e ∧
      ∀ C : Set M₂, (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C →
        frontier C ∩ G (ends e).1 '' CpBd (ends e).1 ⊆
          (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) →
        Disjoint C (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) →
          G (ends e).1 '' CpBd (ends e).1 ∩ C =
            (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨P, u, φ, hP, hu, hφ, hφP, hband, hzero, hone, hcert⟩ :=
    exists_section34_first_annular_band_of_essential_second_pair hprep hpack e
      hi hj hij hiess hjess
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAa, -⟩ := hprep
  obtain ⟨-, -, -, htube, -⟩ := hpack
  have hAB : G (ends e).1 '' Aa e ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono ((hAa e).1 ▸ inter_subset_left)
  have hAT : G (ends e).1 '' Aa e ⊆ Tp e := by
    rw [(htube e).2]
    exact image_mono ((hAa e).1 ▸ inter_subset_right)
  have hends : Pg e i ∪ Pg e j ⊆
      (u ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hzero, ← hone]
    exact union_subset
      (image_mono (prod_mono_right (by simp)))
      (image_mono (prod_mono_right (by simp)))
  refine ⟨P, u, φ, hP, hu, hφ, hφP, hband, hzero, hone, ?_,
    union_subset (hband.trans hAT) hDT, hcert⟩
  apply Subset.antisymm
  · exact fun x hx => htrace.subset ⟨hx.1, hAB (hband hx.2)⟩
  · exact fun x hx => ⟨(htrace.superset hx).1, hends hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MatchingAnnularBand.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MatchedAnnularRegion.lean ======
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

theorem exists_section34_matched_annular_region
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {PD : Set (EuclideanSpace ℝ (Fin 3))} {uD : EuclideanSpace ℝ (Fin 3) → M₂}
    (huD : IsPLHomeomorphInto 3 uD PD)
    {φ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)))
    (hφP : φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ PD)
    (hDT : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
      G (ends e).2 '' Bb e ∩ interior (Tp e))
    (hzero : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i)
    (hone : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j)
    (hempty : Disjoint ((uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1)) :
    let D := (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
    ∃ (F : Set M₂) (P : Set (EuclideanSpace ℝ (Fin 3)))
      (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsAnnulusOn F (Pg e i) (Pg e j) ∧ F ⊆ G (ends e).1 '' Aa e ∧
      D ∩ F = Pg e i ∪ Pg e j ∧
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      u '' frontier R.space = D ∪ F ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧ IsConnected R.spaceᶜ ∧ R.space ⊆ P ∧
      u '' R.space ⊆ Tp e ∧ (u '' R.space) ∩ frontier (Tp e) = F ∩ frontier (Tp e) ∧
      (u '' R.space) ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ interior (Tp e) ∧
      Disjoint (u '' R.space) (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F ∧
      (u '' R.space ⊆ G (ends e).1 '' Cp (ends e).1 ∨
        (u '' R.space) ∩ G (ends e).1 '' Cp (ends e).1 = F) := by
  let L := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let D := (uD ∘ φ) '' L
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  have hdom : IsPolyhedron L := hcircle.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, -, -, -, -, -, -, hPg, -⟩ := id hpack
  have hAB : G (ends e).1 '' Aa e ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    image_mono ((hAa e).1 ▸ inter_subset_left)
  have hJB (k : ℕ) (hk : k < cnt e) : Pg e k ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    fun _ hx => hAB (image_mono sdiff_subset ((hPg e k hk).2 hx).1)
  have hendD : Pg e i ∪ Pg e j ⊆ D := by
    rw [← hzero, ← hone]
    exact union_subset (image_mono (prod_mono_right (by simp)))
      (image_mono (prod_mono_right (by simp)))
  have htrace : D ∩ G (ends e).1 '' CpBd (ends e).1 = Pg e i ∪ Pg e j := by
    apply Subset.antisymm
    · rintro _ ⟨⟨p, hp, rfl⟩, hxA⟩
      by_cases h0 : p.2 = 0
      · exact Or.inl (hzero.subset ⟨p, ⟨hp.1, h0⟩, rfl⟩)
      by_cases h1 : p.2 = 1
      · exact Or.inr (hone.subset ⟨p, ⟨hp.1, h1⟩, rfl⟩)
      exact (disjoint_left.mp hempty
        ⟨p, ⟨hp.1, lt_of_le_of_ne hp.2.1 (Ne.symm h0), lt_of_le_of_ne hp.2.2 h1⟩, rfl⟩
        hxA).elim
    · exact fun _ hx => ⟨hendD hx, (union_subset (hJB i hi) (hJB j hj)) hx⟩
  obtain ⟨PF, uF, ψ, -, huF, hψ, hψP, hFA, hFzero, hFone, hDF, hFT, hcert⟩ :=
    exists_section34_matching_annular_band hprep hpack e hi hj hij hiess hjess
      (hDT.trans (inter_subset_right.trans interior_subset)) htrace
  let F := (uF ∘ ψ) '' L
  have hDpoly : IsPolyhedron (φ '' L) :=
    hdom.image_of_isPiecewiseAffineOn hφ.isPiecewiseAffineOn hφ.bijOn.injOn
  have hFpoly : IsPolyhedron (ψ '' L) :=
    hdom.image_of_isPiecewiseAffineOn hψ.isPiecewiseAffineOn hψ.bijOn.injOn
  have hDu : IsPLHomeomorphInto 3 uD (φ '' L) :=
    (huD.isPLOn.mono_of_isPolyhedron hDpoly hφP).isPLHomeomorphInto_model
      hDpoly.isCompact (huD.injOn.mono hφP)
  have hFu : IsPLHomeomorphInto 3 uF (ψ '' L) :=
    (huF.isPLOn.mono_of_isPolyhedron hFpoly hψP).isPLHomeomorphInto_model
      hFpoly.isCompact (huF.injOn.mono hψP)
  have hendsD : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) = Pg e i ∪ Pg e j := by
    rw [show ({(0 : ℝ), 1} : Set ℝ) = {0} ∪ {1} from rfl, prod_union, image_union,
      hzero, hone]
  have hendsF : (uF ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) = Pg e i ∪ Pg e j := by
    rw [show ({(0 : ℝ), 1} : Set ℝ) = {0} ∪ {1} from rfl, prod_union, image_union,
      hFzero, hFone]
  have hDint : uD '' (φ '' L) ⊆ interior (Tp e) := by
    rw [← image_comp]
    exact hDT.trans inter_subset_right
  have hFT' : uF '' (ψ '' L) ⊆ Tp e := by
    rw [← image_comp]
    exact subset_union_left.trans hFT
  have hFbound : uF '' (ψ '' L) ⊆ G (ends e).1 '' CpBd (ends e).1 := by
    rw [← image_comp]
    exact hFA.trans hAB
  obtain ⟨P, u, R, hP, hu, hCc, hRfin, hR, hfront, hreg, hint, hext, hRP, hRT,
    hcontact, hsecond⟩ := exists_section34_annular_filling_with_interior_second_contact
      hprep hpack e hDu hFu hφ hψ hDint hFT' hFbound
      (by simpa only [← image_comp, hendsD] using hDF) (hendsD.trans hendsF.symm)
  have hmapψ : MapsTo ψ L PF := fun x hx => hψP ⟨x, hx, rfl⟩
  have hFann := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    (huF.continuousOn.comp hψ.isPiecewiseAffineOn.continuousOn hmapψ)
    (fun x hx y hy hxy => hψ.bijOn.injOn hx hy (huF.injOn (hmapψ hx) (hmapψ hy) hxy))
  rw [hFzero, hFone] at hFann
  have hrims := section34_first_rims_subset_inner_frontier hprep hpack e
  have hJdis : Disjoint (Pg e i ∪ Pg e j) (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) :=
    disjoint_interior_frontier.mono (hendD.trans (hDT.trans inter_subset_right)) hrims
  have hann := (section34_piercing_annuli hprep hpack e).1
  obtain ⟨hc⟩ := ((hCp (ends e).1).image (hG (ends e).1)).nonempty_chartedSpace_boundary
  let _ := hc
  rw [image_union] at hJdis
  have hFdis := hFann.disjoint_ends_of_subset_within hann hAB hFA hJdis
  rw [← image_union] at hFdis
  have hRdis : Disjoint (u '' R.space) (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) := by
    refine disjoint_left.mpr fun x hx hxR => ?_
    have hxF := (hcontact.subset ⟨hx, hrims hxR⟩).1
    rw [← image_comp] at hxF
    exact disjoint_left.mp hFdis hxF hxR
  let _ : Finite R.faces := hRfin.to_subtype
  have hRpoly : IsPolyhedron R.space := isPolyhedron_space R
  have huR : IsPLHomeomorphInto 3 u R.space :=
    (hu.isPLOn.mono_of_isPolyhedron hRpoly hRP).isPLHomeomorphInto_model
      hRpoly.isCompact (hu.injOn.mono hRP)
  have hCfront : frontier (u '' R.space) = D ∪ F := by
    rw [← huR.image_frontier_of_isCompact hRpoly.isCompact, hfront]
    simp only [D, F, L, image_comp]
  have hCF : D ∪ F ⊆ u '' R.space := hCfront ▸
    (hRpoly.isCompact.image_of_continuousOn huR.continuousOn).isClosed.frontier_subset
  have hCtrace : frontier (u '' R.space) ∩ G (ends e).1 '' CpBd (ends e).1 ⊆ F := by
    rw [hCfront]
    rintro x ⟨hxD | hxF, hxA⟩
    · exact (hDF.superset (htrace.subset ⟨hxD, hxA⟩)).2
    · exact hxF
  have hfirst := hcert (u '' R.space) (subset_union_right.trans hCF) hCtrace hRdis
  have hclosed : IsClosed (u '' R.space) :=
    (hRpoly.isCompact.image_of_continuousOn huR.continuousOn).isClosed
  have hreg' : closure (interior (u '' R.space)) = u '' R.space := by
    apply Subset.antisymm (closure_minimal interior_subset hclosed)
    calc
      u '' R.space = u '' closure (interior R.space) := by rw [hreg]
      _ ⊆ closure (u '' interior R.space) :=
        ContinuousOn.image_closure (by rw [hreg]; exact huR.continuousOn)
      _ = closure (interior (u '' R.space)) := by rw [huR.image_interior]
  have hconn := hint.isPreconnected.image u (huR.continuousOn.mono interior_subset)
  rw [huR.image_interior] at hconn
  have hcell := (hCp (ends e).1).image (hG (ends e).1)
  have hside := subset_or_inter_eq_of_connected_interior hcell.isCompact.isClosed hreg' hconn
    (by rwa [← hcell.boundary_eq_frontier]) (hCfront.symm ▸ subset_union_right)
  simp only [← image_comp] at hfront hcontact hsecond
  exact ⟨F, P, u, R, hFann, hFA, hDF, hP, hu, hCc, hRfin, hR, hfront, hreg, hint,
    hext, hRP, hRT, hcontact, hsecond, hRdis, hfirst, hside⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MatchedAnnularRegion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PrescribedAnnularRegion.lean ======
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

theorem section34_first_band_eq_of_same_essential_ends
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {D F : Set M₂} (hD : IsAnnulusOn D (Pg e i) (Pg e j))
    (hF : IsAnnulusOn F (Pg e i) (Pg e j))
    (hDA : D ⊆ G (ends e).1 '' Aa e) (hFA : F ⊆ G (ends e).1 '' Aa e) : D = F := by
  have hiA := (section34_piercing_generators_of_essential_second hprep hpack e hi hiess).2.2
  have hjA := (section34_piercing_generators_of_essential_second hprep hpack e hj hjess).2.2
  have hann := (section34_piercing_annuli hprep hpack e).1
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, hAa, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGcp, -, -, -, -, -, -, hPg, hdisj, -⟩ := id hpack
  have hAB : Aa e ⊆ CpBd (ends e).1 := (hAa e).1 ▸ inter_subset_left
  have hACp := hAB.trans (hCp (ends e).1).boundary_subset
  have hends (k : ℕ) (hk : k < cnt e) :
      Disjoint (Pg e k) (G (ends e).1 '' Ab₀ e ∪ G (ends e).1 '' Ab₁ e) := by
    rw [← image_union]
    refine disjoint_left.mpr ?_
    rintro y hy ⟨z, hz, hzy⟩
    obtain ⟨x, hx, hxy⟩ := ((hPg e k hk).2 hy).1
    have hzCp := hACp ((union_subset (hAa e).2.first_subset (hAa e).2.second_subset) hz)
    have heq := (hGcp (ends e).1).injOn (hACp hx.1) hzCp (hxy.trans hzy.symm)
    exact hx.2 (heq.symm ▸ hz)
  exact
    ((hCp (ends e).1).image (hGcp (ends e).1)).annulus_eq_of_same_essential_ends
      hann (image_mono hAB) (hPg e i hi).1 (hPg e j hj).1
      (hF.first_subset.trans hFA) (hF.second_subset.trans hFA)
      (hdisj e i hi j hj hij) (hends i hi) (hends j hj) hiA hjA hD hF hDA hFA

theorem exists_section34_annular_region_of_matching_band
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {PD : Set (EuclideanSpace ℝ (Fin 3))} {uD : EuclideanSpace ℝ (Fin 3) → M₂}
    (huD : IsPLHomeomorphInto 3 uD PD)
    {φ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
      (φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)))
    (hφP : φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ PD)
    (hDT : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
      G (ends e).2 '' Bb e ∩ interior (Tp e))
    (hzero : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i)
    (hone : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j)
    (hempty : Disjoint ((uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    {F : Set M₂} (hF : IsAnnulusOn F (Pg e i) (Pg e j))
    (hFA : F ⊆ G (ends e).1 '' Aa e) :
    let D := (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
    ∃ C : Set M₂, IsCompact C ∧ closure (interior C) = C ∧ IsConnected (interior C) ∧
      frontier C = D ∪ F ∧ C ⊆ Tp e ∧
      C ∩ frontier (Tp e) = F ∩ frontier (Tp e) ∧
      C ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ interior (Tp e) ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ C = F ∧
      (C ⊆ G (ends e).1 '' Cp (ends e).1 ∨ C ∩ G (ends e).1 '' Cp (ends e).1 = F) := by
  obtain ⟨F', P, u, R, hF', hF'A, -, -, hu, -, hRfin, -, hfront, hreg,
    hint, -, hRP, hRT, hcontact, hsecond, -, hfirst, hside⟩ :=
    exists_section34_matched_annular_region hprep hpack e hi hj hij hiess hjess
      huD hφ hφP hDT hzero hone hempty
  have hFeq := section34_first_band_eq_of_same_essential_ends hprep hpack e hi hj hij
    hiess hjess hF' hF hF'A hFA
  rw [hFeq] at hfront hcontact hfirst hside
  let _ : Finite R.faces := hRfin.to_subtype
  have hRpoly : IsPolyhedron R.space := isPolyhedron_space R
  have huR : IsPLHomeomorphInto 3 u R.space :=
    (hu.isPLOn.mono_of_isPolyhedron hRpoly hRP).isPLHomeomorphInto_model
      hRpoly.isCompact (hu.injOn.mono hRP)
  have hcompact := hRpoly.isCompact.image_of_continuousOn huR.continuousOn
  have hregular : closure (interior (u '' R.space)) = u '' R.space := by
    apply Subset.antisymm (closure_minimal interior_subset hcompact.isClosed)
    calc
      u '' R.space = u '' closure (interior R.space) := by rw [hreg]
      _ ⊆ closure (u '' interior R.space) :=
        ContinuousOn.image_closure (by rw [hreg]; exact huR.continuousOn)
      _ = closure (interior (u '' R.space)) := by rw [huR.image_interior]
  have hconnected := hint.image u (huR.continuousOn.mono interior_subset)
  rw [huR.image_interior] at hconnected
  refine ⟨u '' R.space, hcompact, hregular, hconnected, ?_, hRT, hcontact,
    hsecond, hfirst, hside⟩
  rw [← huR.image_frontier_of_isCompact hRpoly.isCompact]
  exact hfront

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PrescribedAnnularRegion.lean ======
