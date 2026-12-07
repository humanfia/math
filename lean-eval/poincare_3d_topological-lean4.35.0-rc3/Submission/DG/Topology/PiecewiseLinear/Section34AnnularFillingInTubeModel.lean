-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularRegionSecondTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34EmptyAnnularRegion.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingTorus.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingInTubeModel.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandUniqueness
import Submission.DG.Topology.PiecewiseLinear.Section34InnerTubeRims
import Submission.DG.Topology.PiecewiseLinear.Section34PrescribedAnnularRegion
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularFillingGenerators
import Submission.DG.Topology.PiecewiseLinear.Section34RegularCircleCylinder
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphTopology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularRegionSecondTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.inter_eq_lateral_band_of_essential_ends {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J L : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hJ : IsPolyhedralSphere (n := 3) 1 J)
    (hL : IsPolyhedralSphere (n := 3) 1 L) (hJA : J ⊆ A) (hLA : L ⊆ A)
    (hJL : Disjoint J L) (hJend : Disjoint J (A₀ ∪ A₁))
    (hLend : Disjoint L (A₀ ∪ A₁))
    (hJess : ¬ ∃ D : Set M, IsPLCellOn 2 D J ∧ D ⊆ A)
    (hLess : ¬ ∃ D : Set M, IsPLCellOn 2 D L ∧ D ⊆ A)
    {f : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfA : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A)
    (hf₀ : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hf₁ : f '' (stdSimplexBoundary 2 ×ˢ {1}) = L)
    {C : Set M} (hfC : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C)
    (hfront : frontier C ∩ B ⊆ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hCends : Disjoint C (A₀ ∪ A₁)) :
    B ∩ C = f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨P, u, φ, -, hu, hφ, hφP, hφA, hφ₀, hφ₁, hcert⟩ :=
    hS.exists_annular_band_with_filling_trace hA hAB hJ hL hJA hLA hJL hJend hLend
      hJess hLess
  have hmap : MapsTo φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) P :=
    fun x hx => hφP ⟨x, hx, rfl⟩
  have heq := hS.image_lateral_eq_of_same_ends hA hAB hJ hL hJA hLA hJL hJend hLend
    hJess hLess hf hfi (hu.continuousOn.comp hφ.isPiecewiseAffineOn.continuousOn hmap)
    (fun x hx y hy hxy => hφ.bijOn.injOn hx hy (hu.injOn (hmap hx) (hmap hy) hxy))
    hfA hφA hf₀ hf₁ hφ₀ hφ₁
  rw [← heq] at hcert
  exact hcert C hfC hfront hCends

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

theorem section34_annular_region_second_trace
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hf₀ : f '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i)
    (hf₁ : f '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j)
    {C F : Set M₂} (hC : IsClosed C) (hCT : C ⊆ Tp e)
    (hfront : frontier C = f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F)
    (hFtrace : F ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ Pg e i ∪ Pg e j) :
    G (ends e).2 '' CpBd (ends e).2 ∩ C =
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  have hann := (section34_piercing_annuli hprep hpack e).2
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, hTube, -, hGcp, -, -, -, -, -, -, hPg, hdisj, -⟩ := hpack
  have hBCp := (hBb e).1.trans (hCp (ends e).2).boundary_subset
  have hends (k : ℕ) (hk : k < cnt e) :
      Disjoint (Pg e k) (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) := by
    rw [← image_union]
    refine disjoint_left.mpr ?_
    rintro y hy ⟨z, hz, hzy⟩
    obtain ⟨x, hx, hxy⟩ := ((hPg e k hk).2 hy).2
    have hzCp := hBCp ((union_subset (hBb e).2.first_subset (hBb e).2.second_subset) hz)
    have heq := (hGcp (ends e).2).injOn (hBCp hx.1) hzCp (hxy.trans hzy.symm)
    exact hx.2 (heq.symm ▸ hz)
  have hsub (k : ℕ) (hk : k < cnt e) : Pg e k ⊆ G (ends e).2 '' Bb e :=
    fun _ hx => image_mono sdiff_subset ((hPg e k hk).2 hx).2
  have hfC : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C :=
    (hfront.symm ▸ subset_union_left).trans hC.frontier_subset
  have hendf : Pg e i ∪ Pg e j ⊆
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hf₀, ← hf₁]
    exact union_subset (image_mono (prod_mono_right (by simp)))
      (image_mono (prod_mono_right (by simp)))
  have hfront' : frontier C ∩ G (ends e).2 '' CpBd (ends e).2 ⊆
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rw [hfront]
    rintro x ⟨hx | hx, hxB⟩
    · exact hx
    · exact hendf (hFtrace ⟨hx, hxB⟩)
  have hCends : Disjoint C (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) := by
    rw [← image_union]
    exact (hTube e).2.symm.mono_left hCT
  exact ((hCp (ends e).2).image (hGcp (ends e).2)).inter_eq_lateral_band_of_essential_ends
    hann (image_mono (hBb e).1) (hPg e i hi).1 (hPg e j hj).1 (hsub i hi) (hsub j hj)
    (hdisj e i hi j hj hij) (hends i hi) (hends j hj) hiess hjess hf hfi hfB hf₀ hf₁
    hfC hfront' hCends

theorem section34_annular_region_second_trace_of_empty_band
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {f g : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hf₀ : f '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i)
    (hf₁ : f '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j)
    (hg₀ : g '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i)
    (hg₁ : g '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j)
    (hempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).2 '' CpBd (ends e).2))
    {C : Set M₂} (hC : IsClosed C) (hCT : C ⊆ Tp e)
    (hfront : frontier C = f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) :
    G (ends e).2 '' CpBd (ends e).2 ∩ C =
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  apply section34_annular_region_second_trace hprep hpack e hi hj hij hiess hjess
    hf hfi hfB hf₀ hf₁ hC hCT hfront
  rintro _ ⟨⟨p, hp, rfl⟩, hxB⟩
  by_cases h₀ : p.2 = 0
  · exact Or.inl (hg₀.subset ⟨p, ⟨hp.1, h₀⟩, rfl⟩)
  by_cases h₁ : p.2 = 1
  · exact Or.inr (hg₁.subset ⟨p, ⟨hp.1, h₁⟩, rfl⟩)
  exact (disjoint_left.mp hempty
    ⟨p, ⟨hp.1, lt_of_le_of_ne hp.2.1 (Ne.symm h₀), lt_of_le_of_ne hp.2.2 h₁⟩, rfl⟩
    hxB).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularRegionSecondTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34EmptyAnnularRegion.lean ======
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

theorem exists_section34_empty_annular_region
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
    (hFA : F ⊆ G (ends e).1 '' Aa e)
    (hFempty : Disjoint (F \ (Pg e i ∪ Pg e j))
      (G (ends e).2 '' CpBd (ends e).2)) :
    let D := (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3)))
      (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      D ∩ F = Pg e i ∪ Pg e j ∧
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      u '' frontier R.space = D ∪ F ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧ IsConnected R.spaceᶜ ∧ R.space ⊆ P ∧
      u '' R.space ⊆ Tp e ∧ (u '' R.space) ∩ frontier (Tp e) = F ∩ frontier (Tp e) ∧
      (u '' R.space) ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ interior (Tp e) ∧
      Disjoint (u '' R.space) (G (ends e).1 '' (Ab₀ e ∪ Ab₁ e)) ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F ∧
      G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D ∧
      (u '' R.space ⊆ G (ends e).1 '' Cp (ends e).1 ∨
        (u '' R.space) ∩ G (ends e).1 '' Cp (ends e).1 = F) := by
  obtain ⟨F', P, u, R, hF', hF'A, hDF, hP, hu, hCc, hRfin, hR, hfront, hreg,
    hint, hext, hRP, hRT, hcontact, hsecond, hRdis, hfirst, hside⟩ :=
    exists_section34_matched_annular_region hprep hpack e hi hj hij hiess hjess
      huD hφ hφP hDT hzero hone hempty
  have hFeq := section34_first_band_eq_of_same_essential_ends hprep hpack e hi hj hij
    hiess hjess hF' hF hF'A hFA
  rw [hFeq] at hDF hfront hcontact hfirst hside
  let _ : Finite R.faces := hRfin.to_subtype
  have hRpoly : IsPolyhedron R.space := isPolyhedron_space R
  have huR : IsPLHomeomorphInto 3 u R.space :=
    (hu.isPLOn.mono_of_isPolyhedron hRpoly hRP).isPLHomeomorphInto_model
      hRpoly.isCompact (hu.injOn.mono hRP)
  have hclosed : IsClosed (u '' R.space) :=
    (hRpoly.isCompact.image_of_continuousOn huR.continuousOn).isClosed
  have htarget : frontier (u '' R.space) =
      (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F := by
    rw [← huR.image_frontier_of_isCompact hRpoly.isCompact]
    exact hfront
  have hmap : MapsTo φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) PD :=
    fun x hx => hφP ⟨x, hx, rfl⟩
  have hFtrace : F ∩ G (ends e).2 '' CpBd (ends e).2 ⊆ Pg e i ∪ Pg e j := by
    intro x hx
    by_contra hn
    exact disjoint_left.mp hFempty ⟨hx.1, hn⟩ hx.2
  have hsecondEq := section34_annular_region_second_trace hprep hpack e hi hj hij hiess hjess
    (huD.continuousOn.comp hφ.isPiecewiseAffineOn.continuousOn hmap)
    (fun x hx y hy hxy => hφ.bijOn.injOn hx hy (huD.injOn (hmap hx) (hmap hy) hxy))
    (hDT.trans inter_subset_left) hzero hone hclosed hRT htarget hFtrace
  exact ⟨P, u, R, hDF, hP, hu, hCc, hRfin, hR, hfront, hreg, hint, hext, hRP, hRT,
    hcontact, hsecond, hRdis, hfirst, hsecondEq, hside⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34EmptyAnnularRegion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingTorus.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.isPLTorus_of_image_eq_annulus_pair
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C D F : Set (EuclideanSpace ℝ (Fin 3))}
    {u v w : EuclideanSpace ℝ (Fin 3) → M} (hu : IsPLHomeomorphInto 3 u P)
    (hv : IsPLHomeomorphInto 3 v D) (hw : IsPLHomeomorphInto 3 w F)
    {ρ σ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D)
    (hσ : IsPLHomeomorphOn σ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) F)
    (hCP : C ⊆ P) (himage : u '' C = v '' D ∪ w '' F)
    (hmeet : v '' D ∩ w '' F = (v ∘ ρ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}))
    (hends : (v ∘ ρ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) =
      (w ∘ σ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1})) : IsPLTorus C := by
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  have hsub : v '' D ∪ w '' F ⊆ u '' P := himage.symm ▸ image_mono hCP
  have htorus := hu.isPLTorus_invFunOn_of_annulus_pair hv hw hcircle hcircle hρ hσ
    (subset_union_left.trans hsub) (subset_union_right.trans hsub) hmeet hends
  have heq : Function.invFunOn u P '' (u '' C) = C := by
    rw [image_image]
    exact (image_congr fun x hx => hu.injOn.leftInvOn_invFunOn (hCP hx)).trans (image_id' C)
  rwa [← himage, heq] at htorus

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

theorem section34_annular_filling_frontier_isPLTorus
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
    (hzero : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i)
    (hone : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j)
    {F : Set M₂} (hF : IsAnnulusOn F (Pg e i) (Pg e j))
    (hFA : F ⊆ G (ends e).1 '' Aa e)
    (hDF : ((uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∩ F =
      Pg e i ∪ Pg e j)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hu : IsPLHomeomorphInto 3 u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hRP : R.space ⊆ P)
    (hfront : u '' frontier R.space =
      (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F) :
    IsPLTorus (frontier R.space) := by
  obtain ⟨PF, uF, ψ, -, huF, hψ, hψP, hψA, hψ₀, hψ₁, -⟩ :=
    exists_section34_first_annular_band_of_essential_second_pair hprep hpack e
      hi hj hij hiess hjess
  let L := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  have hmaps : MapsTo ψ L PF := fun x hx => hψP ⟨x, hx, rfl⟩
  have hFann := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    (huF.continuousOn.comp hψ.isPiecewiseAffineOn.continuousOn hmaps)
    (huF.injOn.comp hψ.bijOn.injOn hmaps)
  rw [hψ₀, hψ₁] at hFann
  have hFeq := section34_first_band_eq_of_same_essential_ends hprep hpack e hi hj hij
    hiess hjess hFann hF hψA hFA
  have hFimage : uF '' (ψ '' L) = F := by rw [← image_comp]; exact hFeq
  have hcircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  have hpoly : IsPolyhedron L := hcircle.isPolyhedron.prod isHPolytope_Icc.isPolyhedron
  have hDpoly := hpoly.image_of_isPiecewiseAffineOn hφ.isPiecewiseAffineOn hφ.bijOn.injOn
  have hFpoly := hpoly.image_of_isPiecewiseAffineOn hψ.isPiecewiseAffineOn hψ.bijOn.injOn
  have hDu : IsPLHomeomorphInto 3 uD (φ '' L) :=
    (huD.isPLOn.mono_of_isPolyhedron hDpoly hφP).isPLHomeomorphInto_model
      hDpoly.isCompact (huD.injOn.mono hφP)
  have hFu : IsPLHomeomorphInto 3 uF (ψ '' L) :=
    (huF.isPLOn.mono_of_isPolyhedron hFpoly hψP).isPLHomeomorphInto_model
      hFpoly.isCompact (huF.injOn.mono hψP)
  have hendsD : (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) =
      Pg e i ∪ Pg e j := by
    rw [show ({(0 : ℝ), 1} : Set ℝ) = {0} ∪ {1} from rfl, prod_union, image_union, hzero, hone]
  have hendsF : (uF ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) =
      Pg e i ∪ Pg e j := by
    rw [show ({(0 : ℝ), 1} : Set ℝ) = {0} ∪ {1} from rfl, prod_union, image_union, hψ₀, hψ₁]
  apply hu.isPLTorus_of_image_eq_annulus_pair hDu hFu hφ hψ
    ((isPolyhedron_space R).isClosed.frontier_subset.trans hRP) ?_ ?_
    (hendsD.trans hendsF.symm)
  · rw [hFimage, ← image_comp]
    exact hfront
  · rw [hFimage, ← image_comp, hendsD]
    exact hDF

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingTorus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingInTubeModel.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_recharted_manifold_interior
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (S R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite R.faces]
    {u v : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u S.space) (hv : IsPLHomeomorphInto 3 v R.space)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    (hsub : v '' R.space ⊆ interior (u '' S.space)) :
    ∃ N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      N.space ⊆ interior S.space ∧ u '' N.space = v '' R.space ∧
      u '' frontier N.space = v '' frontier R.space := by
  let τ := Function.invFunOn u S.space ∘ v
  have hτ := hv.isPLHomeomorphOn_invFunOn_comp (isPolyhedron_space R) hu
    (hsub.trans interior_subset)
  obtain ⟨N, hNfin, hNspace, hτN⟩ :=
    exists_isPLHomeomorphOn_image R hτ.isPiecewiseAffineOn hτ.bijOn.injOn
  let _ : Finite N.faces := hNfin.to_subtype
  have hNsub : N.space ⊆ interior S.space := by
    rw [hNspace]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, heq⟩ := hu.image_interior.symm.subset (hsub ⟨x, hx, rfl⟩)
    dsimp only [τ, Function.comp_apply]
    rw [← heq, hu.injOn.leftInvOn_invFunOn (interior_subset hy)]
    exact hy
  have hcomp : EqOn (u ∘ τ) v R.space := fun x hx =>
    hu.injOn.bijOn_image.invOn_invFunOn.2 (interior_subset (hsub ⟨x, hx, rfl⟩))
  have himage : u '' N.space = v '' R.space := by
    rw [hNspace, ← image_comp]
    exact image_congr hcomp
  have hfront := hτN.image_frontier rfl (isPolyhedron_space R).isClosed
    (isPolyhedron_space N).isClosed
  refine ⟨N, hNfin, hR.of_isPLHomeomorphOn hτN, hNsub, himage, ?_⟩
  rw [← hfront, ← image_comp]
  exact image_congr (hcomp.mono (isPolyhedron_space R).isClosed.frontier_subset)

theorem IsPLHomeomorphInto.carriesFundamentalGroupOnto_of_image_of_subset
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsCompact P) (hCP : C ⊆ P)
    (hgen : CarriesFundamentalGroupOnto (u '' C) (u '' P)) :
    CarriesFundamentalGroupOnto C P := by
  have hg := hu.isPLOn_inverse hu.injOn.leftInvOn_invFunOn
  have hginj : InjOn (Function.invFunOn u P) (u '' P) := by
    intro x hx y hy hxy
    rw [← hu.injOn.bijOn_image.invOn_invFunOn.2 hx,
      ← hu.injOn.bijOn_image.invOn_invFunOn.2 hy, hxy]
  have hcarry := hgen.image_of_compact (hP.image_of_continuousOn hu.continuousOn)
    (fun x hx => (hg x hx).continuousWithinAt) hginj
  have himage (A : Set (EuclideanSpace ℝ (Fin 3))) (hAP : A ⊆ P) :
      Function.invFunOn u P '' (u '' A) = A := by
    rw [image_image]
    exact (image_congr fun x hx => hu.injOn.leftInvOn_invFunOn (hAP hx)).trans (image_id' A)
  rwa [himage C hCP, himage P Subset.rfl] at hcarry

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


theorem section34_annular_filling_boundary_carries_generators
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i j : ℕ} (hi : i < cnt e)
    (hess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    {D F : Set M₂} (hF : IsAnnulusOn F (Pg e i) (Pg e j))
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hu : IsPLHomeomorphInto 3 u P)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hRP : R.space ⊆ P) (hT : IsPLTorus (frontier R.space))
    (hfront : u '' frontier R.space = D ∪ F) (hRT : u '' R.space ⊆ Tp e) :
    CarriesFundamentalGroupOnto (u '' frontier R.space) (Tp e) ∧
      CarriesFundamentalGroupOnto (u '' frontier R.space) (Sp e) := by
  have hclosed := (isPolyhedron_space R).isClosed
  have hFT : u '' frontier R.space ⊆ Tp e := (image_mono hclosed.frontier_subset).trans hRT
  have hJF : Pg e i ⊆ u '' frontier R.space := by
    rw [hfront]
    exact hF.first_subset.trans subset_union_right
  have hpath := hT.isPathConnected.image'
    (hu.continuousOn.mono (hclosed.frontier_subset.trans hRP))
  have hgen := section34_piercing_generators_of_essential_second hprep hpack e hi hess
  have hFS := hFT.trans
    ((section34_inner_tube_subset_interior_outer hprep hpack e).trans interior_subset)
  exact ⟨hgen.2.1.mono_of_isPathConnected hF.ends_nonempty.1 hJF hFT hpath,
    hgen.1.mono_of_isPathConnected hF.ends_nonempty.1 hJF hFS hpath⟩

theorem exists_section34_empty_annular_filling_in_tube_model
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
    (hFA : F ⊆ G (ends e).1 '' Aa e)
    (hFempty : Disjoint (F \ (Pg e i ∪ Pg e j))
      (G (ends e).2 '' CpBd (ends e).2)) :
    let D := (uD ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (S R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
      (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      S.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 S ∧ S.space ⊆ P ∧
      u '' S.space = Sp e ∧ IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) S.space ∧
      (∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3), f (x, 0) = f (x, 1)) ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      R.space ⊆ interior S.space ∧ IsPLTorus (frontier R.space) ∧
      CarriesFundamentalGroupOnto (frontier R.space) S.space ∧
      u '' frontier R.space = D ∪ F ∧ u '' R.space ⊆ Tp e ∧
      G (ends e).1 '' CpBd (ends e).1 ∩ u '' R.space = F ∧
      G (ends e).2 '' CpBd (ends e).2 ∩ u '' R.space = D ∧
      u '' R.space ∩ frontier (Tp e) = F ∩ frontier (Tp e) ∧
      (u '' R.space ⊆ G (ends e).1 '' Cp (ends e).1 ∨
        u '' R.space ∩ G (ends e).1 '' Cp (ends e).1 = F) := by
  obtain ⟨P₀, u₀, R₀, hDF, -, hu₀, -, hR₀fin, hR₀, hfront₀, -, -, -, hR₀P,
    hR₀T, hcontact, -, -, hfirst, hsecond, hside⟩ :=
    exists_section34_empty_annular_region hprep hpack e hi hj hij hiess hjess
      huD hφ hφP hDT hzero hone hempty hF hFA hFempty
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  obtain ⟨P, u, S, f, hP, hu, hcell, hSfin, hSP, hSimage, hS, hf, hends⟩ :=
    exists_section34_outer_tube_cylindrical_model hprep hpack e
  let _ : Finite S.faces := hSfin.to_subtype
  have huS : IsPLHomeomorphInto 3 u S.space :=
    (hu.isPLOn.mono_of_isPolyhedron (isPolyhedron_space S) hSP).isPLHomeomorphInto_model
      (isPolyhedron_space S).isCompact (hu.injOn.mono hSP)
  have huR₀ : IsPLHomeomorphInto 3 u₀ R₀.space :=
    (hu₀.isPLOn.mono_of_isPolyhedron (isPolyhedron_space R₀) hR₀P).isPLHomeomorphInto_model
      (isPolyhedron_space R₀).isCompact (hu₀.injOn.mono hR₀P)
  have hR₀S : u₀ '' R₀.space ⊆ interior (u '' S.space) := by
    rw [hSimage]
    exact hR₀T.trans (section34_inner_tube_subset_interior_outer hprep hpack e)
  obtain ⟨R, hRfin, hR, hRS, hRimage, hfrontimage⟩ :=
    huS.exists_recharted_manifold_interior S R₀ huR₀ hR₀ hR₀S
  let _ : Finite R.faces := hRfin.to_subtype
  have hRP : R.space ⊆ P := hRS.trans (interior_subset.trans hSP)
  have hfront := hfrontimage.trans hfront₀
  have hRT : u '' R.space ⊆ Tp e := hRimage ▸ hR₀T
  have htor := section34_annular_filling_frontier_isPLTorus hprep hpack e hi hj hij
    hiess hjess huD hφ hφP hzero hone hF hFA hDF hu R hRP hfront
  have hgen := (section34_annular_filling_boundary_carries_generators hprep hpack e hi
    hiess hF hu R hRP htor hfront hRT).2
  rw [← hSimage] at hgen
  have hgenmodel := huS.carriesFundamentalGroupOnto_of_image_of_subset (isPolyhedron_space S).isCompact
    ((isPolyhedron_space R).isClosed.frontier_subset.trans (hRS.trans interior_subset)) hgen
  refine ⟨P, u, S, R, f, hP, hu, hcell, hSfin, hS, hSP, hSimage, hf, hends,
    hRfin, hR, hRS, htor, hgenmodel, hfront, hRT, ?_, ?_, ?_, ?_⟩
  · rwa [hRimage]
  · rwa [hRimage]
  · rwa [hRimage]
  · rwa [hRimage]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularFillingInTubeModel.lean ======
