-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentOrientedBands.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandAlternation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandParity.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandNoncrossing.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandMatching.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentEmptyBands.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingOrderedBands
import Submission.DG.Topology.PiecewiseLinear.Section34LateralBandReversal
import Submission.DG.Topology.PiecewiseLinear.Section34OrderedBandAlternation
import Submission.DG.Topology.PiecewiseLinear.Section34OrderedBandSideParity
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandSide
import Submission.DG.Topology.PiecewiseLinear.Section34CircleOrderAdjacency
import Submission.DG.Topology.PiecewiseLinear.Section34OuterMatchedAnnularRegion
import Submission.DG.Topology.PiecewiseLinear.CellMapTriangulation
import Submission.DG.Topology.PiecewiseLinear.LoopTheoremDiskPrism

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentOrientedBands.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_oriented_lateral_band_of_ordered_caps {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ T : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) {n : ℕ} {J D₀ D₁ : Fin n → Set M}
    (hcap : ∀ i, IsPLCellOn 2 (D₀ i) (J i) ∧ IsPLCellOn 2 (D₁ i) (J i) ∧
      D₀ i ∪ D₁ i = B ∧ D₀ i ∩ D₁ i = J i ∧ A₀ ⊆ D₀ i ∧ A₁ ⊆ D₁ i)
    (hdis : ∀ i j, i < j → Disjoint (D₀ i) (D₁ j))
    (hleft : ∀ i j, J i ⊆ D₀ j ↔ i ≤ j)
    (hright : ∀ i j, J i ⊆ D₁ j ↔ j ≤ i)
    (hJA : ∀ i, J i ⊆ A) (hJend : ∀ i, Disjoint (J i) (A₀ ∪ A₁))
    (htrace : A ∩ T ⊆ ⋃ i, J i) (i j : Fin n) (hij : i ≠ j) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M)
      (f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = S ∧
      IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        D₁ (min i j) ∩ D₀ (max i j) ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {0}) = J i ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {1}) = J j ∧
      (∀ k, J k ⊆ (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ↔
        min i j ≤ k ∧ k ≤ max i j) ∧
      (i.val + 1 = j.val ∨ j.val + 1 = i.val →
        Disjoint ((u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) T) := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨P, u, f, hP, hu, hS', hf, hfP, hfc, hfA, hf₀, hf₁, hint, hempty⟩ :=
      hS.exists_lateral_bands_of_ordered_caps hA hAB hcap hdis hleft hright
        hJA hJend htrace i j hlt
    refine ⟨P, u, f, hP, hu, hS', hf, hfP, ?_, hfA, hf₀, hf₁, ?_, ?_⟩
    · simpa only [min_eq_left hlt.le, max_eq_right hlt.le] using hfc
    · simpa only [min_eq_left hlt.le, max_eq_right hlt.le] using hint
    · intro hadj
      apply hempty
      have := hlt
      omega
  · obtain ⟨P, u, f, hP, hu, hS', hf, hfP, hfc, hfA, hf₀, hf₁, hint, hempty⟩ :=
      hS.exists_lateral_bands_of_ordered_caps hA hAB hcap hdis hleft hright
        hJA hJend htrace j i hlt
    obtain ⟨g, hg, hgP, hgc, hgo, hg₀, hg₁⟩ := exists_lateral_PL_band_reversal u hf hfP
    refine ⟨P, u, g, hP, hu, hS', hg, hgP, ?_, hgc ▸ hfA,
      hg₀.trans hf₁, hg₁.trans hf₀, ?_, ?_⟩
    · simpa only [min_eq_right hlt.le, max_eq_left hlt.le] using hgc.trans hfc
    · simpa only [hgc, min_eq_right hlt.le, max_eq_left hlt.le] using hint
    · intro hadj
      rw [hgo]
      apply hempty
      have := hlt
      omega

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentOrientedBands.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandAlternation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.opposite_lateral_band_sides_of_chart_crossing
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {X S Y B : Set M}
    (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) {J L : Set M}
    (hann : IsAnnulusOn (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) J L)
    (hB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hfends : f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      f '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ S)
    (hgends : g '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      g '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ S)
    (hfempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hgempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    {x : M} (hxS : x ∈ S)
    (hx : x ∈ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) (hxend : x ∉ J ∪ L)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hxc : x ∈ c.source)
    (hcross : HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x)) :
    (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ) ∨
    (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
      g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) := by
  obtain ⟨hchart⟩ := hY.nonempty_chartedSpace_boundary
  let _ := hchart
  have hball (N : Set M) (hN : N ∈ 𝓝 x) :=
    exists_ball_chart_of_mem_nhdsWithin_surface (hB hx) self_mem_nhdsWithin hN
  have hreg : closure (interior X) = X := by
    rw [← hX.sdiff_boundary_eq_interior]
    exact hX.closure_sdiff_boundary
  have hcross' : HasPLCrossingAt (c '' (B ∩ c.source))
      (c '' (frontier X ∩ c.source)) (c x) := hX.boundary_eq_frontier ▸ hcross
  have hxF : x ∈ frontier X := hX.boundary_eq_frontier ▸ hxS
  have hxreg : x ∈ closure (interior X) := by
    rw [hreg]
    exact hX.boundary_subset hxS
  obtain ⟨V₀, -, -, -, hin⟩ := exists_connected_inside_slice_of_chart_crossing
    hX.isCompact.isClosed hxreg c hxc hcross' hball
  obtain ⟨V₁, -, -, -, hout⟩ := exists_connected_outside_slice_of_chart_crossing
    hX.isCompact.isClosed hreg c hxc hcross' hxF hball
  obtain ⟨V, hV, hcover⟩ := exists_neighborhood_lateral_pair_cover hfi hgi hann hB
    hfends hgends hx hxend
  have hconn := (isConnected_stdSimplexBoundary 0).prod
    (isConnected_Ioo (zero_lt_one : (0 : ℝ) < 1))
  rw [hX.boundary_eq_frontier] at hfempty hgempty hcover
  exact opposite_sides_of_local_two_set_cover hX.isCompact.isClosed
    (hconn.image f (hf.mono (prod_mono_right Ioo_subset_Icc_self))).isPreconnected
    (hconn.image g (hg.mono (prod_mono_right Ioo_subset_Icc_self))).isPreconnected
    hfempty hgempty (closure_mono inter_subset_left hin)
    (closure_mono inter_subset_left hout) hV hcover

theorem IsPLCellOn.opposite_ordered_band_sides_of_chart_crossings
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Preorder ι]
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    {J D₀ D₁ : ι → Set M}
    (hcap : ∀ r, IsPLCellOn 2 (D₀ r) (J r) ∧ IsPLCellOn 2 (D₁ r) (J r) ∧
      D₀ r ∪ D₁ r = B ∧ D₀ r ∩ D₁ r = J r)
    (hmono : Monotone D₀) (hanti : Antitone D₁)
    (hdis : ∀ r s, r < s → Disjoint (D₀ r) (D₁ s))
    (hJ : ∀ r, J r ⊆ S) (hJdis : Pairwise fun i j => Disjoint (J i) (J j))
    {i j k : ι} (hij : i < j) (hjk : j < k)
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (himagef : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = D₁ i ∩ D₀ j)
    (himageg : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = D₁ j ∩ D₀ k)
    (hfzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J i)
    (hfone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = J j)
    (hgzero : g '' (stdSimplexBoundary 2 ×ˢ {0}) = J j)
    (hgone : g '' (stdSimplexBoundary 2 ×ˢ {1}) = J k)
    (hfempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hgempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hcross : ∀ x ∈ J j, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x)) :
    (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ) ∨
    (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
      g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) := by
  have hann : IsAnnulusOn (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) (J i) (J k) := by
    rw [himagef, himageg]
    exact hY.isAnnulusOn_union_of_ordered_caps hcap hmono hanti hdis hij hjk
  have hB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B := by
    rw [himagef, himageg]
    exact union_subset (inter_subset_left.trans (subset_union_right.trans (hcap i).2.2.1.subset))
      (inter_subset_left.trans (subset_union_right.trans (hcap j).2.2.1.subset))
  obtain ⟨x, hx⟩ : (J j).Nonempty := hfone ▸
    ((isConnected_stdSimplexBoundary 0).nonempty.prod (singleton_nonempty (1 : ℝ))).image f
  have hxf : x ∈ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    image_mono (prod_mono_right (by simp)) (hfone.symm ▸ hx)
  have hxend : x ∉ J i ∪ J k := by
    rintro (hxi | hxk)
    · exact disjoint_left.mp (hJdis hij.ne') hx hxi
    · exact disjoint_left.mp (hJdis hjk.ne) hx hxk
  obtain ⟨c, hxc, hcross⟩ := hcross x hx
  apply hX.opposite_lateral_band_sides_of_chart_crossing hY hf hfi hg hgi hann hB
    (by rw [hfzero, hfone]; exact union_subset (hJ i) (hJ j))
    (by rw [hgzero, hgone]; exact union_subset (hJ j) (hJ k))
    hfempty hgempty (hJ j hx) (Or.inl hxf) hxend c hxc hcross

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandAlternation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandParity.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.current_band_sides_eq_of_parity
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    {J D₀ D₁ : Fin n → Set M}
    (hcap : ∀ r, IsPLCellOn 2 (D₀ r) (J r) ∧ IsPLCellOn 2 (D₁ r) (J r) ∧
      D₀ r ∪ D₁ r = B ∧ D₀ r ∩ D₁ r = J r)
    (hmono : Monotone D₀) (hanti : Antitone D₁)
    (hdis : ∀ r s, r < s → Disjoint (D₀ r) (D₁ s))
    (hJ : ∀ r, J r ⊆ S) (hJdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hcross : ∀ r, ∀ x ∈ J r,
      ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {f : ℕ → (Fin 3 → ℝ) × ℝ → M}
    (hbands : ∀ r (hr : r + 1 < n),
      ContinuousOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        D₁ ⟨r, by omega⟩ ∩ D₀ ⟨r + 1, hr⟩ ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {0}) = J ⟨r, by omega⟩ ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {1}) = J ⟨r + 1, hr⟩ ∧
      Disjoint (f r '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (hpar : i % 2 = j % 2) :
    (f i '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      f j '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
    (f i '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
      f j '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ) := by
  apply Set.same_side_of_local_alternation (n := n - 1)
    (disjoint_compl_right.mono_left interior_subset) ?_ ?_ ?_ (by omega) (by omega) hpar
  · intro r _
    exact ((isConnected_stdSimplexBoundary 0).nonempty.prod
      (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))).image (f r)
  · intro r hr
    obtain ⟨hf, -, -, -, -, hempty⟩ := hbands r (by omega)
    exact lateral_open_subset_one_side hX.isCompact.isClosed hf
      (hX.boundary_eq_frontier ▸ hempty)
  · intro r hr
    obtain ⟨hf, hfi, himagef, hfzero, hfone, hfempty⟩ := hbands r (by omega)
    obtain ⟨hg, hgi, himageg, hgzero, hgone, hgempty⟩ := hbands (r + 1) (by omega)
    exact hX.opposite_ordered_band_sides_of_chart_crossings hY hcap hmono hanti hdis hJ hJdis
      (i := ⟨r, by omega⟩) (j := ⟨r + 1, by omega⟩) (k := ⟨r + 1 + 1, by omega⟩)
      (by exact_mod_cast Nat.lt_succ_self r) (by exact_mod_cast Nat.lt_succ_self (r + 1))
      hf hfi hg hgi himagef himageg hfzero hfone hgzero hgone hfempty hgempty (hcross _)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandParity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandNoncrossing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.lateral_band_subset_of_same_side_of_chart_crossings
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {X S Y B : Set M}
    (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    (hcross : ∀ x ∈ S ∩ B, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {C D F : Set M} (hC : closure (interior C) = C) (hD : IsClosed D)
    (hfront : frontier C = D ∪ F) (hfirst : S ∩ C = F)
    {f : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hdis : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) D)
    (hside : (C ⊆ X ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
      (C ∩ X ⊆ S ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ))
    (hmeet : (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∩ F).Nonempty) :
    f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C ∧
      S ∩ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ F := by
  obtain ⟨x, hxf, hxF⟩ := hmeet
  have hxfirst : x ∈ S ∩ C := hfirst.symm ▸ hxF
  have hxD : x ∉ D := fun hxD => disjoint_left.mp hdis hxf hxD
  obtain ⟨hchart⟩ := hY.nonempty_chartedSpace_boundary
  let _ := hchart
  have hball (N : Set M) (hN : N ∈ 𝓝 x) :=
    exists_ball_chart_of_mem_nhdsWithin_surface (hfB hxf) self_mem_nhdsWithin hN
  obtain ⟨c, hxc, hcross⟩ := hcross x ⟨hxfirst.1, hfB hxf⟩
  have hcross' : HasPLCrossingAt (c '' (B ∩ c.source))
      (c '' (frontier X ∩ c.source)) (c x) := hX.boundary_eq_frontier ▸ hcross
  have hreg : closure (interior X) = X := by
    rw [← hX.sdiff_boundary_eq_interior]
    exact hX.closure_sdiff_boundary
  obtain ⟨V, hV, hxV, hVD, hin, hout⟩ := exists_connected_ambient_sides_of_chart_crossing
    hX.isCompact.isClosed (hreg.symm ▸ hX.boundary_subset hxfirst.1)
    c hxc hcross' hball (hD.isOpen_compl.mem_nhds hxD)
  have hFsub : F ⊆ S := fun _ hy => (hfirst.symm ▸ hy).1
  have hlocal : V ∩ frontier C ⊆ frontier X := by
    rintro y ⟨hyV, hyC⟩
    rw [hfront] at hyC
    rcases hyC with hyD | hyF
    · exact False.elim (hVD hyV hyD)
    · exact hX.boundary_eq_frontier ▸ hFsub hyF
  have havoid : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) (frontier C) := by
    rw [hfront]
    exact disjoint_union_right.mpr
      ⟨hdis.mono_left (image_mono (prod_mono_right Ioo_subset_Icc_self)),
        hempty.mono_right hFsub⟩
  have hsub : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ C := by
    apply image_lateral_subset_of_same_side hf (hC ▸ isClosed_closure) hreg
      (hC.symm ▸ hxfirst.2) hxf (hV.mem_nhds hxV) hin hout hlocal havoid
    rcases hside with hside | ⟨hCX, hfX⟩
    · exact Or.inl hside
    · exact Or.inr ⟨fun y hy => hX.boundary_eq_frontier ▸ hCX hy, hfX⟩
  exact ⟨hsub, fun _ hy => hfirst ▸ ⟨hy.1, hsub hy.2⟩⟩

theorem IsPLCellOn.not_interleaved_of_current_matching_bands
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Preorder ι]
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    (hcross : ∀ x ∈ S ∩ B, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {J : ι → Set M} (hJ : ∀ r, J r ⊆ S)
    (hJdis : Pairwise fun i j => Disjoint (J i) (J j)) {i j k l : ι}
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hgB : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hfzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J k)
    (hfone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = J l)
    (hgzero : g '' (stdSimplexBoundary 2 ×ˢ {0}) = J i)
    (hgone : g '' (stdSimplexBoundary 2 ×ˢ {1}) = J j)
    (hfempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hgempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    {C F : Set M} (hC : closure (interior C) = C)
    (hfront : frontier C = g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F)
    (hfirst : S ∩ C = F) (hCside : C ⊆ X ∨ C ∩ X ⊆ S)
    (hinterval : ∀ r, J r ⊆ F ↔ i ≤ r ∧ r ≤ j)
    (hbands : (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
      (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ)) :
    ¬ (i < k ∧ k < j ∧ j < l) := by
  rintro ⟨hik, hkj, hjl⟩
  have hendsF : f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      f '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ S := by
    rw [hfzero, hfone]
    exact union_subset (hJ k) (hJ l)
  have hendsG : g '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      g '' (stdSimplexBoundary 2 ×ˢ {1}) ⊆ S := by
    rw [hgzero, hgone]
    exact union_subset (hJ i) (hJ j)
  have hendsDis : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      g '' (stdSimplexBoundary 2 ×ˢ {1}))
      (f '' (stdSimplexBoundary 2 ×ˢ {0}) ∪ f '' (stdSimplexBoundary 2 ×ˢ {1})) := by
    rw [hgzero, hgone, hfzero, hfone, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    exact ⟨⟨hJdis hik.ne, hJdis ((hik.trans hkj).trans hjl).ne⟩,
      ⟨hJdis hkj.ne', hJdis hjl.ne⟩⟩
  have hdis := hY.disjoint_lateral_bands_of_disjoint_ends hg hgi hf hfi hgB hfB
    hendsG hendsF hgempty hfempty hendsDis
  have hDclosed : IsClosed (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) :=
    (isAnnulusOn_stdSimplex_lateral.isCompact.image_of_continuousOn hg).isClosed
  have hODC : g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ C := by
    intro x hx
    apply (hC ▸ isClosed_closure).frontier_subset
    rw [hfront]
    exact Or.inl (image_mono (prod_mono_right Ioo_subset_Icc_self) hx)
  have hOD := ((isConnected_stdSimplexBoundary 0).nonempty.prod
    (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))).image g
  have hside := same_side_of_nonempty_subset
    (hCside.imp id (fun h => h.trans hX.boundary_eq_frontier.subset)) hOD hODC hbands
  have hside' : (C ⊆ X ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
      (C ∩ X ⊆ S ∧ f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ) :=
    hside.imp id (fun h => ⟨h.1.trans hX.boundary_eq_frontier.symm.subset, h.2⟩)
  obtain ⟨x, hx⟩ : (J k).Nonempty := hfzero ▸
    ((isConnected_stdSimplexBoundary 0).nonempty.prod (singleton_nonempty (0 : ℝ))).image f
  have hxf : x ∈ f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    image_mono (prod_mono_right (by simp)) (hfzero.symm ▸ hx)
  have hsub := (hX.lateral_band_subset_of_same_side_of_chart_crossings hY hcross hC
    hDclosed hfront hfirst hf hfB hfempty hdis.symm hside'
      ⟨x, hxf, (hinterval k).mpr ⟨hik.le, hkj.le⟩ hx⟩).2
  have hLF : J l ⊆ F := by
    intro y hy
    exact hsub ⟨hJ l hy, image_mono (prod_mono_right (by simp)) (hfone.symm ▸ hy)⟩
  exact hjl.not_ge ((hinterval l).mp hLF).2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandNoncrossing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandMatching.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_ordered_lateral_ends {M ι : Type*} [TopologicalSpace M] [LinearOrder ι]
    {f : (Fin 3 → ℝ) × ℝ → M} {J : ι → Set M} {i j : ι}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J i)
    (hone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = J j) :
    ∃ f' : (Fin 3 → ℝ) × ℝ → M,
      ContinuousOn f' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn f' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f' '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f' '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) =
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ∧
      f' '' (stdSimplexBoundary 2 ×ˢ {0}) = J (min i j) ∧
      f' '' (stdSimplexBoundary 2 ×ˢ {1}) = J (max i j) := by
  rcases le_total i j with hij | hji
  · exact ⟨f, hf, hfi, rfl, rfl, by simpa only [min_eq_left hij] using hzero,
      by simpa only [max_eq_right hij] using hone⟩
  · obtain ⟨f', hf', hfi', hfc, hfo, hfz, hfon⟩ := exists_lateral_band_reversal hf hfi
    exact ⟨f', hf', hfi', hfc, hfo,
      by simpa only [min_eq_right hji] using hfz.trans hone,
      by simpa only [max_eq_left hji] using hfon.trans hzero⟩

theorem IsPLCellOn.not_interleaved_of_sorted_current_bands
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [LinearOrder ι]
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    (hcross : ∀ x ∈ S ∩ B, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {J : ι → Set M} (hJ : ∀ r, J r ⊆ S)
    (hJdis : Pairwise fun i j => Disjoint (J i) (J j)) {i j k l : ι}
    {f g : (Fin 3 → ℝ) × ℝ → M}
    (hf : ContinuousOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfi : InjOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hgi : InjOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1))
    (hfB : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hgB : g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B)
    (hfzero : f '' (stdSimplexBoundary 2 ×ˢ {0}) = J k)
    (hfone : f '' (stdSimplexBoundary 2 ×ˢ {1}) = J l)
    (hgzero : g '' (stdSimplexBoundary 2 ×ˢ {0}) = J i)
    (hgone : g '' (stdSimplexBoundary 2 ×ˢ {1}) = J j)
    (hfempty : Disjoint (f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hgempty : Disjoint (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    {C F : Set M} (hC : closure (interior C) = C)
    (hfront : frontier C = g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F)
    (hfirst : S ∩ C = F) (hCside : C ⊆ X ∨ C ∩ X ⊆ S)
    (hinterval : ∀ r, J r ⊆ F ↔ min i j ≤ r ∧ r ≤ max i j)
    (hbands : (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X ∧
      f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ interior X) ∨
      (g '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ ∧
        f '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1) ⊆ Xᶜ)) :
    ¬ (min i j < min k l ∧ min k l < max i j ∧ max i j < max k l) := by
  obtain ⟨f', hf', hfi', hfc, hfo, hfz, hfon⟩ := exists_ordered_lateral_ends hf hfi hfzero hfone
  obtain ⟨g', hg', hgi', hgc, hgo, hgz, hgon⟩ := exists_ordered_lateral_ends hg hgi hgzero hgone
  exact hX.not_interleaved_of_current_matching_bands hY hcross hJ hJdis hf' hfi' hg' hgi'
    (hfc.subset.trans hfB) (hgc.subset.trans hgB) hfz hfon hgz hgon
    (by rwa [hfo]) (by rwa [hgo]) hC (by rwa [hgc]) hfirst hCside hinterval
    (by rwa [hgo, hfo])

theorem IsPLCellOn.exists_common_adjacent_pair_of_current_bands
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} (hn : 1 < n)
    {X S Y B : Set M} (hX : IsPLCellOn 3 X S) (hY : IsPLCellOn 3 Y B)
    (hcross : ∀ x ∈ S ∩ B, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (B ∩ c.source)) (c '' (S ∩ c.source)) (c x))
    {J D₀ D₁ : Fin n → Set M} (p : Fin n ≃ Fin n)
    (hJ : ∀ r, J r ⊆ S) (hJdis : Pairwise fun i j => Disjoint (J i) (J j))
    (hcap : ∀ r, IsPLCellOn 2 (D₀ r) (J (p r)) ∧
      IsPLCellOn 2 (D₁ r) (J (p r)) ∧ D₀ r ∪ D₁ r = B ∧ D₀ r ∩ D₁ r = J (p r))
    (hmono : Monotone D₀) (hanti : Antitone D₁)
    (hdis : ∀ r s, r < s → Disjoint (D₀ r) (D₁ s))
    {f : ℕ → (Fin 3 → ℝ) × ℝ → M}
    (hbands : ∀ r (hr : r + 1 < n),
      ContinuousOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn (f r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      f r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        D₁ ⟨r, by omega⟩ ∩ D₀ ⟨r + 1, hr⟩ ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {0}) = J (p ⟨r, by omega⟩) ∧
      f r '' (stdSimplexBoundary 2 ×ˢ {1}) = J (p ⟨r + 1, hr⟩) ∧
      Disjoint (f r '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) S)
    (hregions : ∀ r (hr : r + 1 < n), ∃ C F : Set M,
      closure (interior C) = C ∧
      frontier C = f r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F ∧
      S ∩ C = F ∧ (C ⊆ X ∨ C ∩ X ⊆ S) ∧
      ∀ t, J t ⊆ F ↔ min (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩) ≤ t ∧
        t ≤ max (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩)) :
    ∃ i j : Fin n, i.val + 1 = j.val ∧
      ((p i).val + 1 = (p j).val ∨ (p j).val + 1 = (p i).val) := by
  apply Fin.exists_common_adjacent_pair_of_same_parity_noninterleaving hn p
  intro i j k l hij hkl hpar
  have hi : i.val + 1 < n := hij ▸ j.isLt
  have hk : k.val + 1 < n := hkl ▸ l.isLt
  obtain ⟨hfi, hfii, himagei, hfzi, hfoni, hemptyi⟩ := hbands i.val hi
  obtain ⟨hfk, hfik, himagek, hfzk, hfonk, hemptyk⟩ := hbands k.val hk
  have hji : (⟨i.val + 1, hi⟩ : Fin n) = j := Fin.ext hij
  have hlk : (⟨k.val + 1, hk⟩ : Fin n) = l := Fin.ext hkl
  obtain ⟨C, F, hC, hfront, hfirst, hside, hint⟩ := hregions i.val hi
  have hB (r : Fin n) (hr : r.val + 1 < n) :
      f r.val '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B := by
    rw [(hbands r.val hr).2.2.1]
    exact inter_subset_left.trans ((hcap r).2.2.1 ▸ subset_union_right)
  have hsame := hX.current_band_sides_eq_of_parity hY hcap hmono hanti hdis
    (fun r => hJ (p r)) (fun r s hrs => hJdis (p.injective.ne hrs))
    (fun r x hx => hcross x ⟨hJ (p r) hx,
      ((hcap r).2.2.1 ▸ subset_union_left) ((hcap r).2.2.2.superset hx).1⟩)
    hbands hi hk hpar
  simp only [Fin.eta, hji] at hfoni hint
  simp only [hlk] at hfonk
  exact hX.not_interleaved_of_sorted_current_bands hY hcross hJ hJdis
    hfk hfik hfi hfii (hB k hk) (hB i hi) hfzk hfonk hfzi hfoni
    hemptyk hemptyi hC hfront hfirst hside hint hsame

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBandMatching.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentEmptyBands.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem lateral_image_homeomorphInto {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P)
    {f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
      (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)))
    (hfP : f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P) :
    IsPLHomeomorphInto 3 u (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) := by
  have hp := hf.isPiecewiseAffineOn.isPolyhedron_image
    (isPolyhedron_stdSimplexBoundary_two.prod isHPolytope_Icc.isPolyhedron)
  exact (hu.isPLOn.mono_of_isPolyhedron hp hfP).isPLHomeomorphInto_model
    hp.isCompact (hu.injOn.mono hfP)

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

theorem exists_section34_current_simultaneous_empty_bands
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {X As Y Bs A A₀ A₁ B B₀ B₁ : Set M₂}
    (hX : IsPLCellOn 3 X As) (hY : IsPLCellOn 3 Y Bs)
    (hA : IsAnnulusOn A A₀ A₁) (hB : IsAnnulusOn B B₀ B₁)
    (hAAs : A ⊆ As) (hBBs : B ⊆ Bs)
    (hAS : A ⊆ interior (Sp e)) (hBS : B ⊆ interior (Sp e))
    {n : ℕ} (hn : 1 < n) (Γ : Fin n → Set M₂)
    (hΓ : ∀ i, IsPolyhedralSphere (n := 3) 1 (Γ i))
    (hΓA : ∀ i, Γ i ⊆ A) (hΓB : ∀ i, Γ i ⊆ B)
    (hΓAend : ∀ i, Disjoint (Γ i) (A₀ ∪ A₁))
    (hΓBend : ∀ i, Disjoint (Γ i) (B₀ ∪ B₁))
    (hΓdis : Pairwise fun i j => Disjoint (Γ i) (Γ j))
    (hcarry : ∀ i, CarriesFundamentalGroupOnto (Γ i) (Sp e))
    (htrace : As ∩ Bs = ⋃ i, Γ i)
    (hcross : ∀ x ∈ As ∩ Bs,
      ∃ c : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3)), x ∈ c.source ∧
        HasPLCrossingAt (c '' (Bs ∩ c.source)) (c '' (As ∩ c.source)) (c x)) :
    ∃ i j : Fin n, i ≠ j ∧
      ∃ (P Q' : Set (EuclideanSpace ℝ (Fin 3)))
        (u v : EuclideanSpace ℝ (Fin 3) → M₂)
        (f g : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = X ∧
      IsPLHomeomorphOn f (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ P ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ A ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {0}) = Γ i ∧
      (u ∘ f) '' (stdSimplexBoundary 2 ×ˢ {1}) = Γ j ∧
      Disjoint ((u ∘ f) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) Bs ∧
      IsPLBall 3 Q' ∧ IsPLHomeomorphInto 3 v Q' ∧ v '' Q' = Y ∧
      IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ∧
      g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ Q' ∧
      (v ∘ g) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ⊆ B ∧
      (v ∘ g) '' (stdSimplexBoundary 2 ×ˢ {0}) = Γ i ∧
      (v ∘ g) '' (stdSimplexBoundary 2 ×ˢ {1}) = Γ j ∧
      Disjoint ((v ∘ g) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) As := by
  classical
  have htor := (section34_tubes_are_topological_solid_tori hprep hpack e).1
  have hess (Z : Set M₂) (hZS : Z ⊆ Sp e) (i : Fin n) :
      ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Γ i) ∧ D ⊆ Z := by
    rintro ⟨D, hD, hDZ⟩
    obtain ⟨p, hp⟩ := hΓ i
    have hne : (Γ i).Nonempty := p.piece.bijOn.image_eq ▸ hp.nonempty.image p.piece.map
    exact htor.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hD
      (hDZ.trans hZS) hne hD.boundary_subset (hcarry i)
  obtain ⟨σA, E₀, E₁, hcapA, -, -, hdisA, hleftA, hrightA⟩ :=
    hX.exists_ordered_disk_caps_of_essential_sequence hA hAAs Γ hΓ hΓA hΓAend hΓdis
      (hess A (hAS.trans interior_subset))
  obtain ⟨σB, D₀, D₁, hcapB, hmonoB, hantiB, hdisB, hleftB, hrightB⟩ :=
    hY.exists_ordered_disk_caps_of_essential_sequence hB hBBs Γ hΓ hΓB hΓBend hΓdis
      (hess B (hBS.trans interior_subset))
  have htraceA : A ∩ Bs ⊆ ⋃ i, Γ (σA i) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (htrace.subset ⟨hAAs hx.1, hx.2⟩)
    exact mem_iUnion.mpr ⟨σA.symm i, by simpa only [σA.apply_symm_apply] using hi⟩
  have htraceB : B ∩ As ⊆ ⋃ i, Γ (σB i) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (htrace.subset ⟨hx.2, hBBs hx.1⟩)
    exact mem_iUnion.mpr ⟨σB.symm i, by simpa only [σB.apply_symm_apply] using hi⟩
  have hbandsB := hY.exists_lateral_bands_of_ordered_caps hB hBBs hcapB hdisB hleftB
    hrightB (fun i => hΓB (σB i)) (fun i => hΓBend (σB i)) htraceB
  have hex (r : Fin (n - 1)) := hbandsB ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩
    (by exact_mod_cast Nat.lt_succ_self r.val)
  choose P u g hcert using hex
  let q (r : ℕ) : Fin (n - 1) :=
    if hr : r < n - 1 then ⟨r, hr⟩ else ⟨0, by omega⟩
  have hq (r : ℕ) (hr : r + 1 < n) : (q r).val = r := by
    simp only [q, dite_eq_left (show r < n - 1 by omega)]
  let p := σB.trans σA.symm
  have hp (i : Fin n) : σA (p i) = σB i := σA.apply_symm_apply _
  let fB := fun r => u (q r) ∘ g (q r)
  have hchosen (r : ℕ) (hr : r + 1 < n) :
      ContinuousOn (fB r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      InjOn (fB r) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      fB r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        D₁ ⟨r, by omega⟩ ∩ D₀ ⟨r + 1, hr⟩ ∧
      fB r '' (stdSimplexBoundary 2 ×ˢ {0}) = Γ (σA (p ⟨r, by omega⟩)) ∧
      fB r '' (stdSimplexBoundary 2 ×ˢ {1}) = Γ (σA (p ⟨r + 1, hr⟩)) ∧
      Disjoint (fB r '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) As := by
    obtain ⟨-, hu, -, hg, hgP, himage, -, hzero, hone, -, hempty⟩ := hcert (q r)
    have hmap : MapsTo (g (q r)) (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (P (q r)) :=
      fun x hx => hgP ⟨x, hx, rfl⟩
    refine ⟨hu.continuousOn.comp hg.isPiecewiseAffineOn.continuousOn hmap,
      hu.injOn.comp hg.bijOn.injOn hmap, ?_, ?_, ?_, hempty rfl⟩
    · simpa only [hq r hr] using himage
    · simpa only [hp, hq r hr] using hzero
    · simpa only [hp, hq r hr] using hone
  have hbandsA := hX.exists_oriented_lateral_band_of_ordered_caps hA hAAs hcapA hdisA
    hleftA hrightA (fun i => hΓA (σA i)) (fun i => hΓAend (σA i)) htraceA
  have hregions (r : ℕ) (hr : r + 1 < n) : ∃ C F : Set M₂,
      closure (interior C) = C ∧
      frontier C = fB r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∪ F ∧
      As ∩ C = F ∧ (C ⊆ X ∨ C ∩ X ⊆ As) ∧
      ∀ t, Γ (σA t) ⊆ F ↔ min (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩) ≤ t ∧
        t ≤ max (p ⟨r, by omega⟩) (p ⟨r + 1, hr⟩) := by
    let i : Fin n := ⟨r, by omega⟩
    let j : Fin n := ⟨r + 1, hr⟩
    have hij : i ≠ j := by intro hh; have := congrArg Fin.val hh; dsimp [i, j] at this; omega
    obtain ⟨Q', w, f, -, hw, -, hf, hfQ, -, hfA, hfzero, hfone, hint, -⟩ :=
      hbandsA (p i) (p j) (p.injective.ne hij)
    obtain ⟨-, hu, -, hg, hgP, -, hgB, hgzero, hgone, -, hempty⟩ := hcert (q r)
    have hz : (u (q r) ∘ g (q r)) '' (stdSimplexBoundary 2 ×ˢ {0}) = Γ (σB i) := by
      simpa only [hq r hr, i] using hgzero
    have ho : (u (q r) ∘ g (q r)) '' (stdSimplexBoundary 2 ×ˢ {1}) = Γ (σB j) := by
      simpa only [hq r hr, j] using hgone
    have hfz : (w ∘ f) '' (stdSimplexBoundary 2 ×ˢ {0}) = Γ (σB i) := by
      simpa only [hp] using hfzero
    have hfo : (w ∘ f) '' (stdSimplexBoundary 2 ×ˢ {1}) = Γ (σB j) := by
      simpa only [hp] using hfone
    have hDfull : u (q r) '' (g (q r) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) =
        fB r '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := (image_comp _ _ _).symm
    have hFfull : w '' (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) =
        (w ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) := (image_comp _ _ _).symm
    obtain ⟨P', v, R, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hfront, hfirst, hside⟩ :=
      exists_section34_outer_region_of_empty_second_band hprep hpack e hX hA hAAs hAS
        (hΓ (σB i)) (hΓ (σB j)) (hΓdis (σB.injective.ne hij))
        (hΓAend (σB i)) (hΓAend (σB j)) (hcarry (σB i)) (hcarry (σB j))
        (lateral_image_homeomorphInto hu hg hgP) (lateral_image_homeomorphInto hw hf hfQ)
        hg hf (by rw [hDfull]; exact hgB.trans hBS) (by rw [hFfull]; exact hfA)
        hz ho hfz hfo (hempty rfl)
    rw [hDfull, hFfull] at hfront
    rw [hFfull] at hfirst hside
    refine ⟨v '' R.space, (w ∘ f) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1),
      hreg, hfront, hfirst, ?_, hint⟩
    exact hside.imp id fun hs => hs.subset.trans (hfA.trans hAAs)
  obtain ⟨i, j, hij, hadj⟩ := hX.exists_common_adjacent_pair_of_current_bands hn hY hcross p
    (fun r => (hΓA (σA r)).trans hAAs)
    (fun r s hrs => hΓdis (σA.injective.ne hrs))
    (fun r => by
      simpa only [hp] using
        And.intro (hcapB r).1 ⟨(hcapB r).2.1, (hcapB r).2.2.1, (hcapB r).2.2.2.1⟩)
    hmonoB.monotone hantiB.antitone hdisB hchosen hregions
  have hi : i.val + 1 < n := hij ▸ j.isLt
  have hneq : i ≠ j := by intro hh; have := congrArg Fin.val hh; omega
  obtain ⟨Q', v, f, hQ, hv, hvQ, hf, hfQ, -, hfA, hfzero, hfone, -, hfempty⟩ :=
    hbandsA (p i) (p j) (p.injective.ne hneq)
  obtain ⟨hP, hu, huP, hg, hgP, -, hgB, hgzero, hgone, -, hgempty⟩ := hcert (q i.val)
  refine ⟨σB i, σB j, σB.injective.ne hneq, Q', P (q i.val), v, u (q i.val),
    f, g (q i.val), hQ, hv, hvQ, hf, hfQ, hfA, ?_, ?_, hfempty hadj,
    hP, hu, huP, hg, hgP, hgB, ?_, ?_, hgempty rfl⟩
  · simpa only [hp] using hfzero
  · simpa only [hp] using hfone
  · simpa only [hq i.val hi, Fin.eta] using hgzero
  · simpa only [hq i.val hi, hij] using hgone

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentEmptyBands.lean ======
