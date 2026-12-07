-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionBaseSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionFaceCoordinates.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34SeamCorrectionPlacement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionBaseSides.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem inter_initial_arcs_of_common_ends
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ ε : ℝ → E} {A B : Set E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1) (hAB : A ∩ B = {δ 0, δ 1}) :
    (ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4)) ∩ A =
      δ '' Icc (0 : ℝ) (1 / 4) ∧
    (ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4)) ∩ B =
      ε '' Icc (0 : ℝ) (1 / 4) ∧
    Disjoint (δ '' Icc (1 / 2 : ℝ) (3 / 4)) B := by
  have hs : Icc (0 : ℝ) (1 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hz : (0 : ℝ) ∈ Icc 0 (1 / 4) := by norm_num
  have ho : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hzI : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hδs := (image_mono hs).trans hδ.image_eq.subset
  have hεs := (image_mono hs).trans hε.image_eq.subset
  refine ⟨Subset.antisymm ?_ (fun x hx => ⟨Or.inr hx, hδs hx⟩),
    Subset.antisymm ?_ (fun x hx => ⟨Or.inl hx, hεs hx⟩), ?_⟩
  · rintro x ⟨hx | hx, hxA⟩
    · have he := hAB.subset ⟨hxA, hεs hx⟩
      rcases he with he | he
      · exact he.symm ▸ mem_image_of_mem δ hz
      · obtain ⟨t, ht, htε⟩ := hx
        have hti := hε.bijOn.injOn (hs ht) ho (htε.trans (he.trans hεone.symm))
        linarith [ht.2]
    · exact hx
  · rintro x ⟨hx | hx, hxB⟩
    · exact hx
    · have he := hAB.subset ⟨hδs hx, hxB⟩
      rcases he with he | he
      · exact (he.trans hεzero.symm).symm ▸ mem_image_of_mem ε hz
      · obtain ⟨t, ht, htδ⟩ := hx
        have hti := hδ.bijOn.injOn (hs ht) ho (htδ.trans he)
        linarith [ht.2]
  · apply disjoint_left.mpr
    rintro x ⟨t, ht, rfl⟩ hxB
    have htI : t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    have he := hAB.subset ⟨hδ.bijOn.mapsTo htI, hxB⟩
    rcases he with he | he
    · have hti := hδ.bijOn.injOn htI hzI he
      linarith [ht.1]
    · have hti := hδ.bijOn.injOn htI ho he
      linarith [ht.2]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionBaseSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionFaceCoordinates.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.seam_face_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ × ℝ → E} {P A B : Set E} {δ ε : ℝ → E}
    (hθ : IsPLHomeomorphOn θ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) P)
    (hθbd : θ '' frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = A ∪ B)
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1) (hAB : A ∩ B = {δ 0, δ 1})
    (hbottom : θ '' (Icc (0 : ℝ) 1 ×ˢ {0}) =
      ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4))
    (hleft : θ '' (Icc (0 : ℝ) (1 / 2) ×ˢ {0}) = ε '' Icc (0 : ℝ) (1 / 4))
    (hright : θ '' (Icc (1 / 2 : ℝ) 1 ×ˢ {0}) = δ '' Icc (0 : ℝ) (1 / 4))
    (htop : θ '' (Icc (0 : ℝ) 1 ×ˢ {1}) = δ '' Icc (1 / 2 : ℝ) (3 / 4)) :
    let U := frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ θ ⁻¹' A
    let V := frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ θ ⁻¹' B
    θ '' U = A ∧ θ '' V = B ∧
      U ∩ (Icc (0 : ℝ) 1 ×ˢ {0}) = Icc (1 / 2 : ℝ) 1 ×ˢ {0} ∧
      V ∩ (Icc (0 : ℝ) 1 ×ˢ {0}) = Icc (0 : ℝ) (1 / 2) ×ˢ {0} ∧
      Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)} ⊆ U ∧
      Disjoint V (Icc (0 : ℝ) 1 ×ˢ {(1 : ℝ)}) := by
  let I := Icc (0 : ℝ) 1
  let Q := I ×ˢ I
  let U := frontier Q ∩ θ ⁻¹' A
  let V := frontier Q ∩ θ ⁻¹' B
  change θ '' U = A ∧ θ '' V = B ∧
    U ∩ (I ×ˢ {0}) = Icc (1 / 2 : ℝ) 1 ×ˢ {0} ∧
    V ∩ (I ×ˢ {0}) = Icc (0 : ℝ) (1 / 2) ×ˢ {0} ∧
    I ×ˢ {(1 : ℝ)} ⊆ U ∧ Disjoint V (I ×ˢ {(1 : ℝ)})
  obtain ⟨hA, hB, hdis⟩ := inter_initial_arcs_of_common_ends hδ hε hεzero hεone hAB
  have hrim (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) : I ×ˢ {r} ⊆ frontier Q := by
    intro p hp
    change p ∈ frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    rw [frontier_prod_eq, isClosed_Icc.closure_eq, frontier_Icc (zero_le_one' ℝ)]
    exact Or.inl ⟨hp.1, hp.2.symm ▸ hr⟩
  have hfront : frontier Q ⊆ Q :=
    (isClosed_Icc.prod isClosed_Icc).frontier_subset
  have hhalf {C : Set E} {T : Set (ℝ × ℝ)} (hT : T ⊆ I ×ˢ {(0 : ℝ)})
      (himage : θ '' T = θ '' (I ×ˢ {(0 : ℝ)}) ∩ C) :
      (frontier Q ∩ θ ⁻¹' C) ∩ (I ×ˢ {(0 : ℝ)}) = T := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := himage.symm.subset ⟨⟨x, hx.2, rfl⟩, hx.1.2⟩
      have heq := hθ.bijOn.injOn (hfront (hrim 0 (by simp) (hT hy)))
        (hfront hx.1.1) hyx
      exact heq ▸ hy
    · intro x hx
      exact ⟨⟨hrim 0 (by simp) (hT hx), (himage.subset ⟨x, hx, rfl⟩).2⟩, hT hx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change θ '' (frontier Q ∩ θ ⁻¹' A) = A
    rw [image_inter_preimage, hθbd]
    exact inter_eq_right.mpr subset_union_left
  · change θ '' (frontier Q ∩ θ ⁻¹' B) = B
    rw [image_inter_preimage, hθbd]
    exact inter_eq_right.mpr subset_union_right
  · apply hhalf (prod_mono_left (Icc_subset_Icc (by norm_num) le_rfl))
    rw [hright, hbottom, hA]
  · apply hhalf (prod_mono_left (Icc_subset_Icc le_rfl (by norm_num)))
    rw [hleft, hbottom, hB]
  · intro x hx
    refine ⟨hrim 1 (by simp) hx, ?_⟩
    have hxδ := htop.subset ⟨x, hx, rfl⟩
    exact ((image_mono (Icc_subset_Icc (by norm_num) (by norm_num))).trans
      hδ.image_eq.subset) hxδ
  · apply disjoint_left.mpr
    intro x hxV hx
    exact disjoint_left.mp hdis (htop.subset ⟨x, hx, rfl⟩) hxV.2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionFaceCoordinates.lean ======
