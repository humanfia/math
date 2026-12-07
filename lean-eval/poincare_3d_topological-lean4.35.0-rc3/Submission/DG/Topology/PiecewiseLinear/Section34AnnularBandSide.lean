-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularRegionGerms.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandSeparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularSameSideObstruction.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularNoncrossing.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandSide.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Connected.Frontier
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandComponents
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularCrossingGerms
import Submission.DG.Topology.PiecewiseLinear.Section34OrderedAnnularBands

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularRegionGerms.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

theorem inter_interior_eq_of_subset_of_local_frontier_subset
    {X : Type*} [TopologicalSpace X] {R A V : Set X} {x : X}
    (hRA : R ⊆ A) (hx : x ∈ closure (interior R)) (hV : V ∈ 𝓝 x)
    (hconn : IsPreconnected (V ∩ interior A))
    (hfront : V ∩ frontier R ⊆ frontier A) :
    V ∩ interior R = V ∩ interior A := by
  have hint := interior_mono hRA
  have hdis : Disjoint (V ∩ interior A) (frontier R) := by
    refine disjoint_left.mpr fun y hy hyR => ?_
    exact (hfront ⟨hy.1, hyR⟩).2 hy.2
  obtain ⟨y, hyV, hyR⟩ := mem_closure_iff_nhds.mp hx V hV
  have hsub := subset_interior_of_isPreconnected_of_disjoint_frontier hconn hdis
    ⟨y, ⟨hyV, hint hyR⟩, hyR⟩
  exact Subset.antisymm (inter_subset_inter_right V hint)
    (fun _ hy => ⟨hy.1, hsub hy⟩)

theorem inter_interior_eq_compl_of_local_frontier_subset
    {X : Type*} [TopologicalSpace X] {R A V : Set X} {x : X}
    (hA : closure (interior A) = A) (hRA : R ∩ A ⊆ frontier A)
    (hx : x ∈ closure (interior R)) (hV : V ∈ 𝓝 x)
    (hconn : IsPreconnected (V ∩ Aᶜ))
    (hfront : V ∩ frontier R ⊆ frontier A) :
    V ∩ interior R = V ∩ Aᶜ := by
  have hAC : IsClosed A := hA ▸ isClosed_closure
  have hsub : R ⊆ (interior A)ᶜ := fun y hy hya =>
    (hRA ⟨hy, interior_subset hya⟩).2 hya
  have hint : interior R ⊆ Aᶜ := by
    have h := interior_mono hsub
    rwa [interior_compl, hA] at h
  have hdis : Disjoint (V ∩ Aᶜ) (frontier R) := by
    refine disjoint_left.mpr fun y hy hyR => ?_
    exact hy.2 (hAC.frontier_subset (hfront ⟨hy.1, hyR⟩))
  obtain ⟨y, hyV, hyR⟩ := mem_closure_iff_nhds.mp hx V hV
  have hback := subset_interior_of_isPreconnected_of_disjoint_frontier hconn hdis
    ⟨y, ⟨hyV, hint hyR⟩, hyR⟩
  exact Subset.antisymm (inter_subset_inter_right V hint)
    (fun _ hy => ⟨hy.1, hback hy⟩)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularRegionGerms.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

theorem closure_subset_of_same_interior_side
    {X : Type*} [TopologicalSpace X] {R A O V : Set X} {x : X}
    (hR : IsClosed R) (hRA : R ⊆ A) (hxR : x ∈ closure (interior R))
    (hxO : x ∈ closure O) (hV : V ∈ 𝓝 x)
    (hVconn : IsPreconnected (V ∩ interior A))
    (hfront : V ∩ frontier R ⊆ frontier A)
    (hO : IsPreconnected O) (hOA : O ⊆ interior A) (hdis : Disjoint O (frontier R)) :
    closure O ⊆ R := by
  have hgerm := inter_interior_eq_of_subset_of_local_frontier_subset hRA hxR hV hVconn hfront
  obtain ⟨y, hyV, hyO⟩ := mem_closure_iff_nhds.mp hxO V hV
  have hyR : y ∈ interior R := (hgerm.superset ⟨hyV, hOA hyO⟩).2
  have hsub := subset_interior_of_isPreconnected_of_disjoint_frontier hO hdis ⟨y, hyO, hyR⟩
  exact closure_minimal (hsub.trans interior_subset) hR

theorem closure_subset_of_same_exterior_side
    {X : Type*} [TopologicalSpace X] {R A O V : Set X} {x : X}
    (hR : IsClosed R) (hA : closure (interior A) = A) (hRA : R ∩ A ⊆ frontier A)
    (hxR : x ∈ closure (interior R)) (hxO : x ∈ closure O) (hV : V ∈ 𝓝 x)
    (hVconn : IsPreconnected (V ∩ Aᶜ)) (hfront : V ∩ frontier R ⊆ frontier A)
    (hO : IsPreconnected O) (hOA : O ⊆ Aᶜ) (hdis : Disjoint O (frontier R)) :
    closure O ⊆ R := by
  have hgerm := inter_interior_eq_compl_of_local_frontier_subset hA hRA hxR hV hVconn hfront
  obtain ⟨y, hyV, hyO⟩ := mem_closure_iff_nhds.mp hxO V hV
  have hyR : y ∈ interior R := (hgerm.superset ⟨hyV, hOA hyO⟩).2
  have hsub := subset_interior_of_isPreconnected_of_disjoint_frontier hO hdis ⟨y, hyO, hyR⟩
  exact closure_minimal (hsub.trans interior_subset) hR

namespace PiecewiseLinear

theorem IsPLCellOn.disjoint_lateral_bands_of_disjoint_ends
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S B T : Set M}
    (hS : IsPLCellOn 3 S B) {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hgB : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hfT : f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      f '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ T)
    (hgT : g '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      g '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ T)
    (hfempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) T)
    (hgempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) T)
    (hends : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      f '' (stdSimplexBoundary 2 ×ˢ {1}))
      (g '' (stdSimplexBoundary 2 ×ˢ {0}) ∪ g '' (stdSimplexBoundary 2 ×ˢ {1}))) :
    Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
      (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) := by
  let F := f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
  let G := g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
  let O := f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
  let V := g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)
  let J := f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪ f '' (stdSimplexBoundary 2 ×ˢ {1})
  let K := g '' (stdSimplexBoundary 2 ×ˢ {0}) ∪ g '' (stdSimplexBoundary 2 ×ˢ {1})
  have hO : O = F \ J := image_lateral_open_eq_sdiff_ends hfi
  have hV : V = G \ K := image_lateral_open_eq_sdiff_ends hgi
  have hJsub : J ⊆ F := union_subset (image_mono (prod_mono_right (by simp)))
    (image_mono (prod_mono_right (by simp)))
  refine disjoint_left.mpr fun x hxF hxG => ?_
  have hxJ : x ∉ J := by
    intro hxJ
    by_cases hxK : x ∈ K
    · exact disjoint_left.mp hends hxJ hxK
    · exact disjoint_left.mp hgempty (hV.superset ⟨hxG, hxK⟩) (hfT hxJ)
  have hxK : x ∉ K := fun hxK =>
    disjoint_left.mp hfempty (hO.superset ⟨hxF, hxJ⟩) (hgT hxK)
  have hxO : x ∈ O := hO.superset ⟨hxF, hxJ⟩
  have hxV : x ∈ V := hV.superset ⟨hxG, hxK⟩
  have heq : O = V :=
    (hS.connectedComponentIn_eq_lateral_band Subset.rfl hf hfi hfB hfT hfempty hxO).1.symm.trans
      (hS.connectedComponentIn_eq_lateral_band Subset.rfl hg hgi hgB hgT hgempty hxV).1
  have hFG : F = G := (closure_image_lateral_open hf).symm.trans
    ((congrArg closure heq).trans (closure_image_lateral_open hg))
  have hJK : J ⊆ K := by
    intro y hyJ
    by_contra hyK
    have hyV : y ∈ V := hV.superset ⟨hFG.subset (hJsub hyJ), hyK⟩
    exact (hO.subset (heq.symm ▸ hyV)).2 hyJ
  obtain ⟨y, hy⟩ :=
    (isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn hf hfi).ends_nonempty.1
  exact disjoint_left.mp hends (Or.inl hy) (hJK (Or.inl hy))

theorem image_lateral_subset_of_same_side
    {M : Type*} [TopologicalSpace M] [T2Space M] {R A V : Set M} {x : M}
    {f : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hR : IsClosed R) (hA : closure (interior A) = A)
    (hxR : x ∈ closure (interior R))
    (hxf : x ∈ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hV : V ∈ 𝓝 x) (hin : IsPreconnected (V ∩ interior A))
    (hout : IsPreconnected (V ∩ Aᶜ)) (hfront : V ∩ frontier R ⊆ frontier A)
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) (frontier R))
    (hside : (R ⊆ A ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior A) ∨
      (R ∩ A ⊆ frontier A ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Aᶜ)) :
    f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ R := by
  have hclosure := closure_image_lateral_open hf
  have hconn := ((isConnected_stdSimplexBoundary 0).prod
    (isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1))).image f
      (hf.mono (prod_mono_right Ioo_subset_Icc_self))
  rw [← hclosure] at hxf ⊢
  rcases hside with ⟨hRA, hOA⟩ | ⟨hRA, hOA⟩
  · exact closure_subset_of_same_interior_side hR hRA hxR hxf hV hin hfront
      hconn.isPreconnected hOA hdis
  · exact closure_subset_of_same_exterior_side hR hA hRA hxR hxf hV hout hfront
      hconn.isPreconnected hOA hdis

end PiecewiseLinear

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularSameSideObstruction.lean ======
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


theorem section34_annular_band_subset_of_same_side
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {C D F : Set M₂} (hC : closure (interior C) = C) (hD : IsClosed D)
    (hfront : frontier C = D ∪ F)
    (hfirst : G (ends e).1 '' CpBd (ends e).1 ∩ C = F)
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) D)
    (hside : (C ⊆ G (ends e).1 '' Cp (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          interior (G (ends e).1 '' Cp (ends e).1)) ∨
      (C ∩ G (ends e).1 '' Cp (ends e).1 ⊆ G (ends e).1 '' CpBd (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          (G (ends e).1 '' Cp (ends e).1)ᶜ))
    (hmeet : (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∩ F).Nonempty) :
    f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C ∧
      G (ends e).1 '' CpBd (ends e).1 ∩
        f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ F := by
  obtain ⟨x, hxf, hxF⟩ := hmeet
  have hxfirst : x ∈ G (ends e).1 '' CpBd (ends e).1 ∩ C := hfirst.symm ▸ hxF
  have hxD : x ∉ D := fun hxD => disjoint_left.mp hdis hxf hxD
  obtain ⟨V, hV, hxV, hVD, hin, hout⟩ := section34_crossing_connected_ambient_sides
    hprep hpack e ⟨hxfirst.1, hfB hxf⟩ (hD.isOpen_compl.mem_nhds hxD)
  obtain ⟨-, -, -, -, hCp, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -⟩ := hpack
  have hcell := (hCp (ends e).1).image (hGp (ends e).1)
  have hreg : closure (interior (G (ends e).1 '' Cp (ends e).1)) =
      G (ends e).1 '' Cp (ends e).1 := by
    rw [← hcell.sdiff_boundary_eq_interior]
    exact hcell.closure_sdiff_boundary
  have hFsub : F ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    fun _ hy => (hfirst.symm ▸ hy).1
  have hlocal : V ∩ frontier C ⊆ frontier (G (ends e).1 '' Cp (ends e).1) := by
    rintro y ⟨hyV, hyC⟩
    rw [hfront] at hyC
    rcases hyC with hyD | hyF
    · exact False.elim (hVD hyV hyD)
    · exact hcell.boundary_eq_frontier ▸ hFsub hyF
  have havoid : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) (frontier C) := by
    rw [hfront]
    apply disjoint_union_right.mpr
    exact ⟨hdis.mono_left (image_mono (prod_mono_right Ioo_subset_Icc_self)),
      hempty.mono_right hFsub⟩
  have hsub : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C := by
    apply image_lateral_subset_of_same_side hf (hC ▸ isClosed_closure) hreg
      (hC.symm ▸ hxfirst.2) hxf (hV.mem_nhds hxV) hin hout hlocal havoid
    rcases hside with hside | ⟨hCA, hfA⟩
    · exact Or.inl hside
    · exact Or.inr ⟨fun y hy => hcell.boundary_eq_frontier ▸ hCA hy, hfA⟩
  exact ⟨hsub, fun _ hy => hfirst ▸ ⟨hy.1, hsub hy.2⟩⟩

theorem section34_annular_endpoints_subset_of_same_side
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {C D F : Set M₂} (hC : closure (interior C) = C) (hD : IsClosed D)
    (hfront : frontier C = D ∪ F)
    (hfirst : G (ends e).1 '' CpBd (ends e).1 ∩ C = F)
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) D)
    (hside : (C ⊆ G (ends e).1 '' Cp (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          interior (G (ends e).1 '' Cp (ends e).1)) ∨
      (C ∩ G (ends e).1 '' Cp (ends e).1 ⊆ G (ends e).1 '' CpBd (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          (G (ends e).1 '' Cp (ends e).1)ᶜ))
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e)
    (hzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i)
    (hone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j)
    (hmeet : (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∩ F).Nonempty) :
    Pg e i ∪ Pg e j ⊆ F := by
  have hsub := (section34_annular_band_subset_of_same_side hprep hpack e hC hD hfront hfirst
    hf hfB hempty hdis hside hmeet).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAa, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPg, -⟩ := hpack
  have hAaCp : Aa e ⊆ CpBd (ends e).1 := by
    rw [(hAa e).1]
    exact inter_subset_left
  have hPgCp (k : ℕ) (hk : k < cnt e) : Pg e k ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    fun _ hy => image_mono hAaCp (image_mono sdiff_subset ((hPg e k hk).2 hy).1)
  have hends : Pg e i ∪ Pg e j ⊆ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hzero, ← hone]
    exact union_subset (image_mono (prod_mono_right (by simp)))
      (image_mono (prod_mono_right (by simp)))
  exact fun _ hy => hsub ⟨(union_subset (hPgCp i hi) (hPgCp j hj)) hy, hends hy⟩

theorem section34_annular_band_disjoint_of_endpoint_outside
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {C D F : Set M₂} (hC : closure (interior C) = C) (hD : IsClosed D)
    (hfront : frontier C = D ∪ F)
    (hfirst : G (ends e).1 '' CpBd (ends e).1 ∩ C = F)
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) D)
    (hside : (C ⊆ G (ends e).1 '' Cp (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          interior (G (ends e).1 '' Cp (ends e).1)) ∨
      (C ∩ G (ends e).1 '' Cp (ends e).1 ⊆ G (ends e).1 '' CpBd (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          (G (ends e).1 '' Cp (ends e).1)ᶜ))
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e)
    (hzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e i)
    (hone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e j)
    (houtside : ¬ Pg e i ∪ Pg e j ⊆ F) :
    Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) F := by
  refine disjoint_left.mpr fun x hxf hxF => houtside ?_
  exact section34_annular_endpoints_subset_of_same_side hprep hpack e hC hD hfront hfirst
    hf hfB hempty hdis hside hi hj hzero hone ⟨x, hxf, hxF⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularSameSideObstruction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularNoncrossing.lean ======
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


theorem section34_annular_endpoints_mem_interval_iff
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {ι : Type*} [Preorder ι] {σ : ι → Fin (cnt e)} {i j k l : ι}
    {C D F : Set M₂} (hC : closure (interior C) = C) (hD : IsClosed D)
    (hfront : frontier C = D ∪ F)
    (hfirst : G (ends e).1 '' CpBd (ends e).1 ∩ C = F)
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) D)
    (hside : (C ⊆ G (ends e).1 '' Cp (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          interior (G (ends e).1 '' Cp (ends e).1)) ∨
      (C ∩ G (ends e).1 '' Cp (ends e).1 ⊆ G (ends e).1 '' CpBd (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          (G (ends e).1 '' Cp (ends e).1)ᶜ))
    (hzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e (σ k))
    (hone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e (σ l))
    (hinterval : ∀ r, Pg e (σ r) ⊆ F ↔ i ≤ r ∧ r ≤ j) :
    (i ≤ k ∧ k ≤ j) ↔ i ≤ l ∧ l ≤ j := by
  have hends : Pg e (σ k) ∪ Pg e (σ l) ⊆
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
    rw [← hzero, ← hone]
    exact union_subset (image_mono (prod_mono_right (by simp)))
      (image_mono (prod_mono_right (by simp)))
  have hkne : (Pg e (σ k)).Nonempty := by
    rw [← hzero]
    exact ((isConnected_stdSimplexBoundary 0).nonempty.prod (singleton_nonempty 0)).image f
  have hlne : (Pg e (σ l)).Nonempty := by
    rw [← hone]
    exact ((isConnected_stdSimplexBoundary 0).nonempty.prod (singleton_nonempty 1)).image f
  have hprop (hx : (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∩ F).Nonempty) :=
    section34_annular_endpoints_subset_of_same_side hprep hpack e hC hD hfront hfirst
      hf hfB hempty hdis hside (σ k).isLt (σ l).isLt hzero hone hx
  constructor
  · intro hk
    obtain ⟨x, hx⟩ := hkne
    have hall := hprop ⟨x, hends (Or.inl hx), (hinterval k).mpr hk hx⟩
    exact (hinterval l).mp (fun _ hy => hall (Or.inr hy))
  · intro hl
    obtain ⟨x, hx⟩ := hlne
    have hall := hprop ⟨x, hends (Or.inr hx), (hinterval l).mpr hl hx⟩
    exact (hinterval k).mp (fun _ hy => hall (Or.inl hy))

theorem section34_annular_not_interleaved_of_interval_trace
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {ι : Type*} [Preorder ι] {σ : ι → Fin (cnt e)} {i j k l : ι}
    {C D F : Set M₂} (hC : closure (interior C) = C) (hD : IsClosed D)
    (hfront : frontier C = D ∪ F)
    (hfirst : G (ends e).1 '' CpBd (ends e).1 ∩ C = F)
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) D)
    (hside : (C ⊆ G (ends e).1 '' Cp (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          interior (G (ends e).1 '' Cp (ends e).1)) ∨
      (C ∩ G (ends e).1 '' Cp (ends e).1 ⊆ G (ends e).1 '' CpBd (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          (G (ends e).1 '' Cp (ends e).1)ᶜ))
    (hzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e (σ k))
    (hone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e (σ l))
    (hinterval : ∀ r, Pg e (σ r) ⊆ F ↔ i ≤ r ∧ r ≤ j) :
    ¬ (i < k ∧ k < j ∧ j < l) := by
  rintro ⟨hik, hkj, hjl⟩
  have hiff := section34_annular_endpoints_mem_interval_iff hprep hpack e hC hD hfront
    hfirst hf hfB hempty hdis hside hzero hone hinterval
  exact hjl.not_ge (hiff.mp ⟨hik.le, hkj.le⟩).2

theorem section34_annular_not_interleaved_of_ordered_caps
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {ι : Type*} [Preorder ι] {σ : ι → Fin (cnt e)} {i j k l : ι}
    {D₀ D₁ : ι → Set M₂} {C D : Set M₂} (hC : closure (interior C) = C) (hD : IsClosed D)
    (hfront : frontier C = D ∪ (D₁ i ∩ D₀ j))
    (hfirst : G (ends e).1 '' CpBd (ends e).1 ∩ C = D₁ i ∩ D₀ j)
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) D)
    (hside : (C ⊆ G (ends e).1 '' Cp (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          interior (G (ends e).1 '' Cp (ends e).1)) ∨
      (C ∩ G (ends e).1 '' Cp (ends e).1 ⊆ G (ends e).1 '' CpBd (ends e).1 ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          (G (ends e).1 '' Cp (ends e).1)ᶜ))
    (hzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e (σ k))
    (hone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e (σ l))
    (hleft : ∀ r s, Pg e (σ r) ⊆ D₀ s ↔ r ≤ s)
    (hright : ∀ r s, Pg e (σ r) ⊆ D₁ s ↔ s ≤ r) :
    ¬ (i < k ∧ k < j ∧ j < l) := by
  apply section34_annular_not_interleaved_of_interval_trace hprep hpack e hC hD hfront
    hfirst hf hfB hempty hdis hside hzero hone
  exact fun r => subset_inter_of_ordered_caps_iff hleft hright i j r

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularNoncrossing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandSide.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

theorem same_side_of_nonempty_subset {X : Type*} [TopologicalSpace X] {A C O P : Set X}
    (hCside : C ⊆ A ∨ C ∩ A ⊆ frontier A) (hO : O.Nonempty) (hOC : O ⊆ C)
    (hside : (O ⊆ interior A ∧ P ⊆ interior A) ∨ (O ⊆ Aᶜ ∧ P ⊆ Aᶜ)) :
    (C ⊆ A ∧ P ⊆ interior A) ∨ (C ∩ A ⊆ frontier A ∧ P ⊆ Aᶜ) := by
  obtain ⟨x, hx⟩ := hO
  rcases hside with ⟨hOA, hPA⟩ | ⟨hOA, hPA⟩
  · rcases hCside with hCA | hCA
    · exact Or.inl ⟨hCA, hPA⟩
    · exact False.elim ((hCA ⟨hOC hx, interior_subset (hOA hx)⟩).2 (hOA hx))
  · rcases hCside with hCA | hCA
    · exact False.elim (hOA hx (hCA (hOC hx)))
    · exact Or.inr ⟨hCA, hPA⟩

namespace PiecewiseLinear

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


theorem section34_annular_not_interleaved_of_same_band_side
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {ι : Type*} [Preorder ι] {σ : ι → Fin (cnt e)} {i j k l : ι}
    {D₀ D₁ : ι → Set M₂} {C D : Set M₂} (hC : closure (interior C) = C)
    (hfront : frontier C = D ∪ (D₁ i ∩ D₀ j))
    (hfirst : G (ends e).1 '' CpBd (ends e).1 ∩ C = D₁ i ∩ D₀ j)
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) D)
    {g : (Fin 3 → ℝ) × ℝ → M₂}
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgD : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = D)
    (hCside : C ⊆ G (ends e).1 '' Cp (ends e).1 ∨
      C ∩ G (ends e).1 '' Cp (ends e).1 = D₁ i ∩ D₀ j)
    (hbands : (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          interior (G (ends e).1 '' Cp (ends e).1) ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          interior (G (ends e).1 '' Cp (ends e).1)) ∨
      (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          (G (ends e).1 '' Cp (ends e).1)ᶜ ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
          (G (ends e).1 '' Cp (ends e).1)ᶜ))
    (hzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e (σ k))
    (hone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e (σ l))
    (hleft : ∀ r s, Pg e (σ r) ⊆ D₀ s ↔ r ≤ s)
    (hright : ∀ r s, Pg e (σ r) ⊆ D₁ s ↔ s ≤ r) :
    ¬ (i < k ∧ k < j ∧ j < l) := by
  have hD : IsClosed D := hgD ▸
    (isAnnulusOn_stdSimplex_lateral.isCompact.image_of_continuousOn hg).isClosed
  have hCc : IsClosed C := hC ▸ isClosed_closure
  have hODC : g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ C := by
    intro x hx
    apply hCc.frontier_subset
    rw [hfront]
    exact Or.inl (hgD.subset (image_mono (prod_mono_right Ioo_subset_Icc_self) hx))
  have hOD : (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)).Nonempty :=
    ((isConnected_stdSimplexBoundary 0).nonempty.prod
      (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))).image g
  obtain ⟨-, -, -, -, hCp, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -⟩ := id hpack
  have hcell := (hCp (ends e).1).image (hGp (ends e).1)
  have hCside' : C ⊆ G (ends e).1 '' Cp (ends e).1 ∨
      C ∩ G (ends e).1 '' Cp (ends e).1 ⊆
        frontier (G (ends e).1 '' Cp (ends e).1) := by
    rcases hCside with hCA | hCA
    · exact Or.inl hCA
    · refine Or.inr fun x hx => ?_
      have hxF := hCA.subset hx
      exact hcell.boundary_eq_frontier ▸ (hfirst.superset hxF).1
  have hsides := same_side_of_nonempty_subset hCside' hOD hODC hbands
  apply section34_annular_not_interleaved_of_ordered_caps hprep hpack e hC hD hfront
    hfirst hf hfB hempty hdis ?_ hzero hone hleft hright
  rcases hsides with hsides | ⟨hCA, hfA⟩
  · exact Or.inl hsides
  · exact Or.inr ⟨fun x hx => hcell.boundary_eq_frontier.symm ▸ hCA hx, hfA⟩

end PiecewiseLinear

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AnnularBandSide.lean ======
