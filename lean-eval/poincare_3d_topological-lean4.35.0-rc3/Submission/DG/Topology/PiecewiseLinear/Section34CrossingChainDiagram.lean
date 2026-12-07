-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCapMatching.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellCapTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PageCellGluing.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingChainDiagram.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchTubeChain
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphTopology
import Submission.DG.Topology.PiecewiseLinear.Section34UntwistedCircleCellGluing
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingCellChain
import Submission.DG.Topology.PiecewiseLinear.Section34MarkedCellPageAlignment

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCapMatching.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.fixes_model_leaves_of_spoke_images
    {u : ℝ × ℝ → ℝ × ℝ} (hu : IsPLHomeomorphOn u spliceSquare spliceSquare)
    (hspokes : ∀ i, u '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i)) :
    ∀ i, u (fourSpokeModelLeaf i) = fourSpokeModelLeaf i := by
  have hclosed := isHPolytope_spliceSquare.isPolyhedron.isClosed
  have hfront := hu.image_frontier rfl hclosed hclosed
  intro i
  have hmem : u (fourSpokeModelLeaf i) ∈
      segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ∩ frontier spliceSquare := by
    refine ⟨?_, ?_⟩
    · rw [← hspokes i]
      exact mem_image_of_mem u (right_mem_segment ℝ _ _)
    · rw [← hfront]
      exact mem_image_of_mem u (by
        rw [← spliceSquareBoundary_eq_frontier]
        exact fourSpokeModelLeaf_mem_spliceSquareBoundary i)
  exact (segment_zero_fourSpokeModelLeaf_inter_frontier i).subset hmem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_splice_square_transition_of_arms {G G' : (ℝ × ℝ) × ℝ → E} {B B' : Set E}
    (hG : IsPLHomeomorphOn G (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (hG' : IsPLHomeomorphOn G' (spliceSquare ×ˢ Icc (0 : ℝ) 1) B')
    (hcap : G '' (spliceSquare ×ˢ ({1} : Set ℝ)) = G' '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (harm : ∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
      G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ))) :
    ∃ h : ℝ × ℝ → ℝ × ℝ, IsPLHomeomorphOn h spliceSquare spliceSquare ∧
      (∀ x ∈ spliceSquare, G' (h x, 0) = G (x, 1)) ∧
      (∀ i, h '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
        segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i)) ∧
      ∀ i, h (fourSpokeModelLeaf i) = fourSpokeModelLeaf i := by
  have hsq : IsPolyhedron spliceSquare := isHPolytope_spliceSquare.isPolyhedron
  have hsub : ∀ a ∈ Icc (0 : ℝ) 1,
      spliceSquare ×ˢ ({a} : Set ℝ) ⊆ spliceSquare ×ˢ Icc (0 : ℝ) 1 :=
    fun a ha => prod_mono subset_rfl (singleton_subset_iff.mpr ha)
  have htop : IsPLHomeomorphOn G (spliceSquare ×ˢ ({1} : Set ℝ))
      (G '' (spliceSquare ×ˢ ({1} : Set ℝ))) :=
    hG.restrict (isPolyhedron_prod_singleton hsq 1) (hsub 1 ⟨zero_le_one, le_rfl⟩)
  have hbot : IsPLHomeomorphOn G' (spliceSquare ×ˢ ({0} : Set ℝ))
      (G' '' (spliceSquare ×ˢ ({0} : Set ℝ))) :=
    hG'.restrict (isPolyhedron_prod_singleton hsq 0) (hsub 0 ⟨le_rfl, zero_le_one⟩)
  have hbot' : IsPLHomeomorphOn (Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)))
      (G '' (spliceSquare ×ˢ ({1} : Set ℝ))) (spliceSquare ×ˢ ({0} : Set ℝ)) := by
    rw [hcap]
    exact hbot.symm
  obtain ⟨h, hh, hhG, hhseg⟩ : ∃ h : ℝ × ℝ → ℝ × ℝ,
      IsPLHomeomorphOn h spliceSquare spliceSquare ∧
        (∀ x ∈ spliceSquare, G' (h x, 0) = G (x, 1)) ∧
        ∀ i, h '' segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) =
          segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) := by
    refine ⟨Prod.fst ∘ Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) ∘ G ∘
      fun x => (x, (1 : ℝ)), (((hsq.isPLHomeomorphOn_prod_const 1).trans htop).trans
        hbot').trans (hsq.isPLHomeomorphOn_fst_prod_const 0), fun x hx => ?_, fun i => ?_⟩
    · have hmem : G (x, 1) ∈ G' '' (spliceSquare ×ˢ ({0} : Set ℝ)) := by
        rw [← hcap]
        exact mem_image_of_mem G ⟨hx, mem_singleton _⟩
      have hw := hbot.bijOn.invOn_invFunOn.2 hmem
      have hw2 : (Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1))).2 = 0 :=
        (hbot.symm.bijOn.mapsTo hmem).2
      have hpair : ((Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1))).1,
          (0 : ℝ)) = Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1)) :=
        Prod.ext rfl hw2.symm
      change G' ((Function.invFunOn G' (spliceSquare ×ˢ ({0} : Set ℝ)) (G (x, 1))).1, 0) =
        G (x, 1)
      rw [hpair]
      exact hw
    · rw [image_comp, image_comp, image_comp, ← prod_singleton, harm i,
        ((hbot.bijOn.invOn_invFunOn.1).mono
          (prod_mono (segment_fourSpokeModelLeaf_subset_spliceSquare i) subset_rfl)).image_image,
        fst_image_prod _ (singleton_nonempty 0)]
  exact ⟨h, hh, hhG, hhseg, hh.fixes_model_leaves_of_spoke_images hhseg⟩

theorem splice_cap_leaf_eq_of_arm_eq {G G' : (ℝ × ℝ) × ℝ → E} {B B' : Set E}
    (hG : IsPLHomeomorphOn G (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (hG' : IsPLHomeomorphOn G' (spliceSquare ×ˢ Icc (0 : ℝ) 1) B')
    (hcap : G '' (spliceSquare ×ˢ ({1} : Set ℝ)) = G' '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (harm : ∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
      G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ))) :
    ∀ i, G (fourSpokeModelLeaf i, 1) = G' (fourSpokeModelLeaf i, 0) := by
  obtain ⟨h, -, heq, -, hfix⟩ := exists_splice_square_transition_of_arms hG hG' hcap harm
  intro i
  have h := heq _ (fourSpokeModelLeaf_mem_spliceSquareBoundary i).1
  rw [hfix i] at h
  exact h.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCapMatching.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellCapTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem IsPLHomeomorphOn.cap_trace_of_spoke_ribbon
    {G : (ℝ × ℝ) × ℝ → E} {B P : Set E}
    (hG : IsPLHomeomorphOn G (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (i : Fin 4) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (hstrip : G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
      B ∩ P) :
    G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({a} : Set ℝ)) =
      (G '' (spliceSquare ×ˢ ({a} : Set ℝ))) ∩ P := by
  have hsub := segment_fourSpokeModelLeaf_subset_spliceSquare i
  have hcap : G '' (spliceSquare ×ˢ ({a} : Set ℝ)) ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact hG.bijOn.mapsTo ⟨hx.1, hx.2.symm ▸ ha⟩
  have hprod : segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({a} : Set ℝ) =
      (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) ∩
        (spliceSquare ×ˢ ({a} : Set ℝ)) := by
    rw [prod_inter_prod, inter_eq_left.mpr hsub,
      inter_eq_right.mpr (singleton_subset_iff.mpr ha)]
  rw [hprod, hG.bijOn.injOn.image_inter (prod_mono hsub Subset.rfl)
    (prod_mono Subset.rfl (singleton_subset_iff.mpr ha)), hstrip]
  ext x
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hcap h.1, h.2⟩, h.1⟩⟩

theorem splice_cap_arms_match_of_page_traces
    {G G' : (ℝ × ℝ) × ℝ → E} {B B' : Set E} {P : Fin 4 → Set E}
    (hG : IsPLHomeomorphOn G (spliceSquare ×ˢ Icc (0 : ℝ) 1) B)
    (hG' : IsPLHomeomorphOn G' (spliceSquare ×ˢ Icc (0 : ℝ) 1) B')
    (hcap : G '' (spliceSquare ×ˢ ({1} : Set ℝ)) = G' '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (hstrip : ∀ i,
      G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) = B ∩ P i)
    (hstrip' : ∀ i,
      G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) = B' ∩ P i) :
    (∀ i, G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
      G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ))) ∧
      ∀ i, G (fourSpokeModelLeaf i, 1) = G' (fourSpokeModelLeaf i, 0) := by
  have harmeq (i : Fin 4) :
      G '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({1} : Set ℝ)) =
        G' '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ ({0} : Set ℝ)) := by
    rw [hG.cap_trace_of_spoke_ribbon i 1 (by norm_num) (hstrip i),
      hG'.cap_trace_of_spoke_ribbon i 0 (by norm_num) (hstrip' i), hcap]
  exact ⟨harmeq, splice_cap_leaf_eq_of_arm_eq hG hG' hcap harmeq⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedCellCapTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PageCellGluing.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_untwisted_diagram_of_cyclic_page_cells
    {G : ℕ → (ℝ × ℝ) × ℝ → E} {B : ℕ → Set E} {P : Fin 4 → Set E} {J : Set E}
    {m : ℕ} (hm : 2 ≤ m)
    (hG : ∀ k ≤ m, IsPLHomeomorphOn (G k) (spliceSquare ×ˢ Icc (0 : ℝ) 1) (B k))
    (hcap : ∀ k < m, G k '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
      G (k + 1) '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (hadj : ∀ k < m, B k ∩ B (k + 1) = G k '' (spliceSquare ×ˢ ({1} : Set ℝ)))
    (hadjc : B m ∩ B 0 = G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) → Disjoint (B j) (B k))
    (hclose : G m '' (spliceSquare ×ˢ ({1} : Set ℝ)) =
      G 0 '' (spliceSquare ×ˢ ({0} : Set ℝ)))
    (hpages : ∀ k ≤ m, ∀ i,
      G k '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) = B k ∩ P i)
    (hcore : ∀ k ≤ m, G k '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) = B k ∩ J) :
    ∃ f : (ℝ × ℝ) × ℝ → E,
      IsCylindricalDiagram f spliceSquare (⋃ k ≤ m, B k) ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      (∀ x ∈ spliceSquare, f (x, 0) = G 0 (x, 0)) ∧
      (∀ i, f '' (segment ℝ (0 : ℝ × ℝ) (fourSpokeModelLeaf i) ×ˢ Icc (0 : ℝ) 1) =
        (⋃ k ≤ m, B k) ∩ P i) ∧
      f '' (({0} : Set (ℝ × ℝ)) ×ˢ Icc (0 : ℝ) 1) = (⋃ k ≤ m, B k) ∩ J := by
  have hadjdata (k : ℕ) (hk : k < m) :=
    splice_cap_arms_match_of_page_traces (hG k hk.le) (hG (k + 1) hk) (hcap k hk)
      (hpages k hk.le) (hpages (k + 1) hk)
  have hclosedata := splice_cap_arms_match_of_page_traces (hG m le_rfl)
    (hG 0 (Nat.zero_le m)) hclose (hpages m le_rfl) (hpages 0 (Nat.zero_le m))
  obtain ⟨f, hf, hends, hzero, hstrips, haxis⟩ :=
    exists_untwisted_diagram_of_ordered_cyclic_cells hm hG hcap
      (fun k hk => (hadjdata k hk).1) (fun k hk => (hadjdata k hk).2)
      hadj hadjc hfar hclose hclosedata.1 hclosedata.2
  refine ⟨f, hf, hends, hzero, ?_, ?_⟩
  · intro i
    rw [hstrips i]
    simp_rw [iUnion_inter]
    apply iUnion_congr
    intro k
    apply iUnion_congr
    intro hk
    exact hpages k hk i
  · rw [haxis]
    simp_rw [iUnion_inter]
    apply iUnion_congr
    intro k
    apply iUnion_congr
    intro hk
    exact hcore k hk

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PageCellGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingChainDiagram.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem inter_eq_of_subset_of_inter_eq {E : Type*} {C N A B : Set E}
    (hCN : C ⊆ N) (hN : N ∩ A = N ∩ B) : C ∩ A = C ∩ B := by
  have h := congrArg (fun S => C ∩ S) hN
  rwa [← inter_assoc, inter_eq_left.mpr hCN, ← inter_assoc, inter_eq_left.mpr hCN] at h

open Classical in
theorem Section34CrossingCellChain.exists_untwisted_page_diagram
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R Γ : Geometry.SimplicialComplex ℝ E} [Finite R.faces]
    {S₀ S₁ N X Y W₀ W₁ : Set E} {P : Fin 4 → Set E}
    (chain : Section34CrossingCellChain R Γ S₀ S₁ N)
    (hΓR : Γ.faces ⊆ R.faces) (hΓint : Γ.space ⊆ interior R.space)
    (hNX : N ∩ S₀ = N ∩ frontier X) (hNY : N ∩ S₁ = N ∩ frontier Y)
    (hNW₀ : N ∩ S₀ = N ∩ W₀) (hNW₁ : N ∩ S₁ = N ∩ W₁)
    (hP₀ : P 0 = W₀ ∩ Y) (hP₂ : P 2 = W₀ \ interior Y)
    (hP₁ : P 1 = W₁ ∩ X) (hP₃ : P 3 = W₁ \ interior X)
    (hcross : ∀ x ∈ Γ.space, HasPLCrossingAt S₀ S₁ x)
    (hball₀ : ∀ x ∈ Γ.space, ∀ O ∈ 𝓝 x,
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₀ ∩ O) ∧ g c = x)
    (hball₁ : ∀ x ∈ Γ.space, ∀ O ∈ 𝓝 x,
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (g : EuclideanSpace ℝ (Fin 2) → E),
        0 < r ∧ ContinuousOn g (Metric.ball c r) ∧ InjOn g (Metric.ball c r) ∧
          MapsTo g (Metric.ball c r) (S₁ ∩ O) ∧ g c = x)
    (hX : IsClosed X) (hY : IsClosed Y)
    (hregX : closure (interior X) = X) (hregY : closure (interior Y) = Y) :
    ∃ f : (ℝ × ℝ) × ℝ → E,
      IsCylindricalDiagram f spliceSquare (derivedNeighborhood R Γ).space ∧
      (∀ x ∈ spliceSquare, f (x, 0) = f (x, 1)) ∧
      (∀ i, f '' section34MarkedRibbon i = (derivedNeighborhood R Γ).space ∩ P i) ∧
      f '' section34MarkedAxis = Γ.space ∧
      f '' (section34MarkedRibbon 0 ∪ section34MarkedRibbon 2) =
        (derivedNeighborhood R Γ).space ∩ S₀ ∧
      f '' (section34MarkedRibbon 1 ∪ section34MarkedRibbon 3) =
        (derivedNeighborhood R Γ).space ∩ S₁ ∧
      (derivedNeighborhood R Γ).space ⊆ N ∧
      Γ.space ⊆ interior (derivedNeighborhood R Γ).space := by
  have hcenter (k : ℕ) : chain.cellMap k (0, 1 / 2) ∈ Γ.space := by
    rw [chain.centerValue]
    exact Γ.convexHull_subset_space (chain.faceMem k)
      ((chain.face k).centroid_mem_convexHull (Γ.nonempty_of_mem_faces (chain.faceMem k)))
  have hlocal (k : ℕ) : ∃ H : (ℝ × ℝ) × ℝ → E,
      IsPLHomeomorphOn H spliceCylinder (derivedNeighborhoodCell R (chain.face k)).space ∧
      (∀ t, H (0, t) = chain.cellMap k (0, t)) ∧
      (∀ T : Set ℝ, H '' (spliceSquare ×ˢ T) = chain.cellMap k '' (spliceSquare ×ˢ T)) ∧
      ∀ i, H '' section34MarkedRibbon i =
        (derivedNeighborhoodCell R (chain.face k)).space ∩ P i := by
    exact exists_marked_cell_page_alignment (chain.cellChart k)
      (chain.firstSheet k) (chain.secondSheet k)
      (inter_eq_of_subset_of_inter_eq (chain.cellInside k) hNX)
      (inter_eq_of_subset_of_inter_eq (chain.cellInside k) hNY)
      (chain.centerValue k ▸ chain.centerInterior k) (hcross _ (hcenter k))
      (hball₀ _ (hcenter k)) (hball₁ _ (hcenter k)) hX hY hregX hregY
      (chain.cellInside k) hNW₀ hNW₁ hP₀ hP₂ hP₁ hP₃
  choose H hH haxis hfaces hpages using hlocal
  have hcore (k : ℕ) : H k '' section34MarkedAxis =
      (derivedNeighborhoodCell R (chain.face k)).space ∩ Γ.space := by
    rw [← chain.coreTrace]
    apply image_congr
    rintro ⟨v, t⟩ ⟨hv, -⟩
    have hv0 : v = 0 := hv
    subst v
    exact haxis k t
  obtain ⟨f, hf, hends, -, hstrips, hcoref⟩ :=
    exists_untwisted_diagram_of_cyclic_page_cells chain.countGe
      (fun k _ => hH k)
      (fun k hk => (hfaces k {1}).trans
        ((chain.capMatch k hk).trans (hfaces (k + 1) {0}).symm))
      (fun k hk => (chain.adjacent k hk).trans (hfaces k {1}).symm)
      (chain.closing.trans (hfaces 0 {0}).symm) chain.farDisjoint
      ((hfaces chain.count {1}).trans (chain.capClose.trans (hfaces 0 {0}).symm))
      (fun k _ => hpages k) (fun k _ => hcore k)
  have hRN : (derivedNeighborhood R Γ).space ⊆ N := by
    rw [← chain.cellCover]
    exact iUnion₂_subset fun k _ => chain.cellInside k
  have hΓRN : Γ.space ⊆ interior (derivedNeighborhood R Γ).space := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have h := derivedNeighborhood_mem_nhdsWithin hΓR hx
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hΓint hx))] at h
  have hW₀ : P 0 ∪ P 2 = W₀ := by
    rw [hP₀, hP₂]
    ext x
    simp only [mem_union, mem_inter_iff, mem_sdiff]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      by_cases hxi : x ∈ interior Y
      · exact Or.inl ⟨hx, interior_subset hxi⟩
      · exact Or.inr ⟨hx, hxi⟩
  have hW₁ : P 1 ∪ P 3 = W₁ := by
    rw [hP₁, hP₃]
    ext x
    simp only [mem_union, mem_inter_iff, mem_sdiff]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      by_cases hxi : x ∈ interior X
      · exact Or.inl ⟨hx, interior_subset hxi⟩
      · exact Or.inr ⟨hx, hxi⟩
  rw [chain.cellCover] at hf hcoref
  have hstrips' (i : Fin 4) : f '' section34MarkedRibbon i =
      (derivedNeighborhood R Γ).space ∩ P i := by
    simpa only [section34MarkedRibbon, chain.cellCover] using hstrips i
  refine ⟨f, hf, hends, hstrips', ?_, ?_, ?_, hRN, hΓRN⟩
  · exact hcoref.trans (inter_eq_right.mpr (hΓRN.trans interior_subset))
  · rw [image_union, hstrips' 0, hstrips' 2, ← inter_union_distrib_left, hW₀]
    exact (inter_eq_of_subset_of_inter_eq hRN hNW₀).symm
  · rw [image_union, hstrips' 1, hstrips' 3, ← inter_union_distrib_left, hW₁]
    exact (inter_eq_of_subset_of_inter_eq hRN hNW₁).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CrossingChainDiagram.lean ======
