-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34InternalBandTrapping.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ConfinedOrderedBands.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AdjacentBandFamily.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34RimAnchoredTrapping
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandComponents
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingOrderedBands
import Submission.DG.Topology.PiecewiseLinear.Section34OrderedBandSideParity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34InternalBandTrapping.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem lateral_band_component_subset {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B T : Set M} (hS : IsPLCellOn 3 S B) {f : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hends : f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      f '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ T)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) T) :
    ∀ z ∈ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) \ T,
      connectedComponentIn (B \ T) z ⊆ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz
  have hzopen : z ∈ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) := by
    rw [image_lateral_open_eq_sdiff_ends hfi]
    exact ⟨hz.1, fun hx => hz.2 (hends hx)⟩
  rw [(hS.connectedComponentIn_eq_lateral_band Subset.rfl hf hfi hB hends hempty hzopen).1]
  exact image_mono (prod_mono_right Ioo_subset_Icc_self)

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

theorem section34_internal_band_subset_inner_tube
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hends : f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      f '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ G (ends e).1 '' CpBd (ends e).1)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
      (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e)) :
    f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e ∩ Tp e := by
  have hann := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn hf hfi
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -⟩ := id hpack
  have hcell := (hCp (ends e).2).image (hGp (ends e).2)
  have hBS := hB.trans (image_mono (hBb e).1)
  have hcc := lateral_band_component_subset hcell hf hfi hBS hends hempty
  obtain ⟨x, hx⟩ := hann.isConnected.nonempty
  exact section34_region_subset_inner_tube_of_rim_avoidance hprep hpack e
    hann.isCompact.isClosed hann.isConnected.isPreconnected hBS ⟨x, hx, hB hx⟩ hcc hdis

theorem section34_internal_band_subset_inner_tube_interior
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    (hanchors : ∃ a ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      ∃ b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
        (∀ y ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) ∧
        ∀ y ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e))
    {f : (Fin 3 → ℝ) × ℝ → M₂}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e)
    (hends : f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      f '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ G (ends e).1 '' CpBd (ends e).1)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
      (G (ends e).1 '' CpBd (ends e).1))
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
      (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e)) :
    f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
      G (ends e).2 '' Bb e ∩ interior (Tp e) := by
  have hann := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn hf hfi
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hGp, -⟩ := id hpack
  have hcell := (hCp (ends e).2).image (hGp (ends e).2)
  have hBS := hB.trans (image_mono (hBb e).1)
  have hcc := lateral_band_component_subset hcell hf hfi hBS hends hempty
  obtain ⟨x, hx⟩ := hann.isConnected.nonempty
  exact section34_region_subset_inner_tube_interior_of_rim_avoidance hprep hpack e hanchors
    hann.isCompact.isClosed hann.isConnected.isPreconnected hBS ⟨x, hx, hB hx⟩ hcc hdis

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34InternalBandTrapping.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ConfinedOrderedBands.lean ======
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

theorem exists_section34_piercing_second_ordered_bands_interior
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    (hanchors : ∃ a ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      ∃ b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
        (∀ y ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) ∧
        ∀ y ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e))
    (hess : ∀ i < cnt e, ¬ ∃ D : Set M₂,
      IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e) :
    ∃ (σ : Fin (cnt e) ≃ Fin (cnt e)) (D₀ D₁ : Fin (cnt e) → Set M₂),
      (∀ i, IsPLCellOn 2 (D₀ i) (Pg e (σ i).val) ∧
        IsPLCellOn 2 (D₁ i) (Pg e (σ i).val) ∧
        D₀ i ∪ D₁ i = G (ends e).2 '' CpBd (ends e).2 ∧
        D₀ i ∩ D₁ i = Pg e (σ i).val ∧
        G (ends e).2 '' Bb₀ e ⊆ D₀ i ∧ G (ends e).2 '' Bb₁ e ⊆ D₁ i) ∧
      StrictMono D₀ ∧ StrictAnti D₁ ∧
      (∀ i j, i < j → Disjoint (D₀ i) (D₁ j)) ∧
      (∀ i j, Pg e (σ i).val ⊆ D₀ j ↔ i ≤ j) ∧
      (∀ i j, Pg e (σ i).val ⊆ D₁ j ↔ j ≤ i) ∧
      ∀ i j, i < j →
        ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
          (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
        IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).2 '' Cp (ends e).2 ∧
        IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
          (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
        f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
        (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = D₁ i ∩ D₀ j ∧
        (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e ∧
        (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e (σ i).val ∧
        (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e (σ j).val ∧
        (∀ k, Pg e (σ k).val ⊆ (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ↔
          i ≤ k ∧ k ≤ j) ∧
        (j.val = i.val + 1 →
          Disjoint ((u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
            (G (ends e).1 '' CpBd (ends e).1) ∧
          (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
            G (ends e).2 '' Bb e ∩ interior (Tp e)) := by
  obtain ⟨σ, D₀, D₁, hcap, hmono, hanti, hdis, hleft, hright, hbands⟩ :=
    exists_section34_piercing_second_ordered_bands hprep hpack e hess
  have hRdis := section34_second_rims_disjoint_first_boundary hprep hpack e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAa, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPg, -⟩ := id hpack
  have hAaBd : Aa e ⊆ CpBd (ends e).1 := by
    rw [(hAa e).1]
    exact inter_subset_left
  have hPgBd (r : Fin (cnt e)) : Pg e (σ r).val ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    fun _ hx => image_mono hAaBd
      (image_mono sdiff_subset ((hPg e (σ r).val (σ r).isLt).2 hx).1)
  refine ⟨σ, D₀, D₁, hcap, hmono, hanti, hdis, hleft, hright, ?_⟩
  intro i j hij
  obtain ⟨P, u, f, hP, hu, huP, hf, hfP, himage, hsub, hzero, hone, hpos, hempty⟩ :=
    hbands i j hij
  refine ⟨P, u, f, hP, hu, huP, hf, hfP, himage, hsub, hzero, hone, hpos, ?_⟩
  intro hadj
  have hmaps : MapsTo f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) P :=
    fun x hx => hfP ⟨x, hx, rfl⟩
  have hcont := hu.continuousOn.comp hf.isPiecewiseAffineOn.continuousOn hmaps
  have hinj := hu.injOn.comp hf.bijOn.injOn hmaps
  have hends : (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ G (ends e).1 '' CpBd (ends e).1 := by
    rw [hzero, hone]
    exact union_subset (hPgBd i) (hPgBd j)
  have havoid : Disjoint ((u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
      (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) := by
    refine disjoint_left.mpr fun x hx hxrim => ?_
    have hxcap := himage.subset hx
    rcases hxrim with hx₀ | hx₁
    · have hxJ := (hcap i).2.2.2.1.subset ⟨(hcap i).2.2.2.2.1 hx₀, hxcap.1⟩
      exact disjoint_left.mp hRdis (Or.inl hx₀) (hPgBd i hxJ)
    · have hxJ := (hcap j).2.2.2.1.subset ⟨hxcap.2, (hcap j).2.2.2.2.2 hx₁⟩
      exact disjoint_left.mp hRdis (Or.inr hx₁) (hPgBd j hxJ)
  exact ⟨hempty hadj, section34_internal_band_subset_inner_tube_interior hprep hpack e
    hanchors hcont hinj hsub hends (hempty hadj) havoid⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ConfinedOrderedBands.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AdjacentBandFamily.lean ======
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

theorem exists_section34_adjacent_band_family_interior
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (hlt : 1 < cnt e)
    (hanchors : ∃ a ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      ∃ b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
        (∀ y ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) ∧
        ∀ y ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e))
    (hess : ∀ i < cnt e, ¬ ∃ D : Set M₂,
      IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e) :
    ∃ (σ : Fin (cnt e) ≃ Fin (cnt e)) (D₀ D₁ : Fin (cnt e) → Set M₂),
      (∀ i, IsPLCellOn 2 (D₀ i) (Pg e (σ i).val) ∧
        IsPLCellOn 2 (D₁ i) (Pg e (σ i).val) ∧
        D₀ i ∪ D₁ i = G (ends e).2 '' CpBd (ends e).2 ∧
        D₀ i ∩ D₁ i = Pg e (σ i).val ∧
        G (ends e).2 '' Bb₀ e ⊆ D₀ i ∧ G (ends e).2 '' Bb₁ e ⊆ D₁ i) ∧
      StrictMono D₀ ∧ StrictAnti D₁ ∧
      (∀ i j, i < j → Disjoint (D₀ i) (D₁ j)) ∧
      (∀ i j, Pg e (σ i).val ⊆ D₀ j ↔ i ≤ j) ∧
      (∀ i j, Pg e (σ i).val ⊆ D₁ j ↔ j ≤ i) ∧
      ∃ (P : ℕ → Set (EuclideanSpace ℝ (Fin 3)))
        (u : ℕ → EuclideanSpace ℝ (Fin 3) → M₂)
        (g : ℕ → (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
        (∀ r (hr : r + 1 < cnt e),
          IsPLBall 3 (P r) ∧ IsPLHomeomorphInto 3 (u r) (P r) ∧
          u r '' P r = G (ends e).2 '' Cp (ends e).2 ∧
          IsPLHomeomorphOn (g r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
            (g r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
          g r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P r ∧
          (u r ∘ g r) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
            D₁ ⟨r, by omega⟩ ∩ D₀ ⟨r + 1, hr⟩ ∧
          (u r ∘ g r) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
            G (ends e).2 '' Bb e ∧
          (u r ∘ g r) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e (σ ⟨r, by omega⟩).val ∧
          (u r ∘ g r) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e (σ ⟨r + 1, hr⟩).val ∧
          (∀ k, Pg e (σ k).val ⊆
              (u r ∘ g r) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ↔
            r ≤ k.val ∧ k.val ≤ r + 1) ∧
          Disjoint ((u r ∘ g r) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
            (G (ends e).1 '' CpBd (ends e).1) ∧
          (u r ∘ g r) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
            G (ends e).2 '' Bb e ∩ interior (Tp e)) ∧
        ∀ i j, i + 1 < cnt e → j + 1 < cnt e → i % 2 = j % 2 →
          (((u i ∘ g i) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
              interior (G (ends e).1 '' Cp (ends e).1) ∧
            (u j ∘ g j) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
              interior (G (ends e).1 '' Cp (ends e).1)) ∨
          ((u i ∘ g i) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
              (G (ends e).1 '' Cp (ends e).1)ᶜ ∧
            (u j ∘ g j) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆
              (G (ends e).1 '' Cp (ends e).1)ᶜ)) := by
  classical
  obtain ⟨σ, D₀, D₁, hcap, hmono, hanti, hdis, hleft, hright, hbands⟩ :=
    exists_section34_piercing_second_ordered_bands_interior hprep hpack e hanchors hess
  have hex (r : Fin (cnt e - 1)) :=
    hbands ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (by exact_mod_cast Nat.lt_succ_self r.val)
  choose P u g hcert using hex
  let q (r : ℕ) : Fin (cnt e - 1) :=
    if hr : r < cnt e - 1 then ⟨r, hr⟩ else ⟨0, by omega⟩
  have hq (r : ℕ) (hr : r + 1 < cnt e) : (q r).val = r := by
    simp only [q, dite_eq_left (show r < cnt e - 1 by omega)]
  let P' := fun r => P (q r)
  let u' := fun r => u (q r)
  let g' := fun r => g (q r)
  have hchosen (r : ℕ) (hr : r + 1 < cnt e) :
      IsPLBall 3 (P' r) ∧ IsPLHomeomorphInto 3 (u' r) (P' r) ∧
      u' r '' P' r = G (ends e).2 '' Cp (ends e).2 ∧
      IsPLHomeomorphOn (g' r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (g' r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      g' r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P' r ∧
      (u' r ∘ g' r) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        D₁ ⟨r, by omega⟩ ∩ D₀ ⟨r + 1, hr⟩ ∧
      (u' r ∘ g' r) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ G (ends e).2 '' Bb e ∧
      (u' r ∘ g' r) '' (stdSimplexBoundary 2 ×ˢ {0}) = Pg e (σ ⟨r, by omega⟩).val ∧
      (u' r ∘ g' r) '' (stdSimplexBoundary 2 ×ˢ {1}) = Pg e (σ ⟨r + 1, hr⟩).val ∧
      (∀ k, Pg e (σ k).val ⊆
          (u' r ∘ g' r) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ↔
        r ≤ k.val ∧ k.val ≤ r + 1) ∧
      Disjoint ((u' r ∘ g' r) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1))
        (G (ends e).1 '' CpBd (ends e).1) ∧
      (u' r ∘ g' r) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆
        G (ends e).2 '' Bb e ∩ interior (Tp e) := by
    obtain ⟨hP, hu, huP, hg, hgP, himage, hB, hzero, hone, hpos, hadj⟩ := hcert (q r)
    have hq' := hq r hr
    have hpair := hadj rfl
    refine ⟨hP, hu, huP, hg, hgP, ?_, hB, ?_, ?_, ?_, hpair⟩
    · simpa only [hq'] using himage
    · simpa only [hq'] using hzero
    · simpa only [hq'] using hone
    · intro k
      simpa only [Fin.le_iff_val_le_val, hq'] using hpos k
  refine ⟨σ, D₀, D₁, hcap, hmono, hanti, hdis, hleft, hright,
    P', u', g', hchosen, ?_⟩
  intro i j hi hj hpar
  apply section34_ordered_band_sides_eq_of_parity hprep hpack e σ.injective
    (fun r => ⟨(hcap r).1, (hcap r).2.1, (hcap r).2.2.1, (hcap r).2.2.2.1⟩)
    hmono.monotone hanti.antitone hdis ?_ hi hj hpar
  intro r hr
  obtain ⟨-, hu, -, hg, hgP, himage, hB, hzero, hone, -, hempty, -⟩ := hchosen r hr
  have hmaps : MapsTo (g' r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (P' r) :=
    fun x hx => hgP ⟨x, hx, rfl⟩
  exact ⟨hu.continuousOn.comp hg.isPiecewiseAffineOn.continuousOn hmaps,
    hu.injOn.comp hg.bijOn.injOn hmaps, himage, hzero, hone, hB, hempty⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AdjacentBandFamily.lean ======
