-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/MobiusSquare.lean, DifferentialGeometry/Topology/PiecewiseLinear/OrientationParity.lean, DifferentialGeometry/Topology/PiecewiseLinear/MobiusBand.lean, DifferentialGeometry/Topology/PiecewiseLinear/MobiusManifold.lean, DifferentialGeometry/Topology/PiecewiseLinear/MobiusSquareMap.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.TriangleCoordinates
import Submission.DG.Topology.PiecewiseLinear.Orientation
import Submission.DG.Topology.PiecewiseLinear.StdSimplexCone
import Submission.DG.Topology.PiecewiseLinear.SimplexComplex
import Submission.DG.Topology.PiecewiseLinear.OneManifoldClassification
import Submission.DG.Topology.PiecewiseLinear.FiniteGluing
import Submission.DG.Topology.PiecewiseLinear.SimplexAffine

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MobiusSquare.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable section

def mobiusSquareVertex : Fin 7 → ℝ × ℝ :=
  ![(0, 0), (1, 0), (0, 1 / 4), (1, 1 / 2), (0, 3 / 4), (1, 1), (0, 1)]

def mobiusSquareTriangleVertex (i : Fin 5) (j : Fin 3) : ℝ × ℝ :=
  mobiusSquareVertex ⟨i.val + j.val, by omega⟩

def mobiusSquareTriangle (i : Fin 5) : Set (ℝ × ℝ) :=
  convexHull ℝ (range (mobiusSquareTriangleVertex i))

theorem mobiusSquareTriangleVertex_affineIndependent (i : Fin 5) :
    AffineIndependent ℝ (mobiusSquareTriangleVertex i) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum j
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
  have hx := congrArg Prod.fst hsum
  have hy := congrArg Prod.snd hsum
  fin_cases i <;>
    norm_num [mobiusSquareTriangleVertex, mobiusSquareVertex, Fin.sum_univ_succ] at hx hy hw <;>
    fin_cases j <;> dsimp <;> linarith

private def squareTriangleCoord (i : Fin 5) (x : ℝ × ℝ) : ℝ × ℝ :=
  ![(4 * x.2, x.1), ((x.1 + 4 * x.2 - 1) / 2, 1 - x.1),
    ((4 * x.2 - x.1 - 1) / 2, x.1), ((x.1 + 4 * x.2 - 3) / 2, 1 - x.1),
    (4 * x.2 - x.1 - 3, x.1)] i

private theorem squareTriangleCoord_triangleAffineMap (i : Fin 5) (z : ℝ × ℝ) :
    squareTriangleCoord i (triangleAffineMap (mobiusSquareTriangleVertex i) z) = z := by
  fin_cases i <;> ext <;>
    simp [squareTriangleCoord, triangleAffineMap_apply, mobiusSquareTriangleVertex,
      mobiusSquareVertex] <;> ring

private theorem triangleAffineMap_squareTriangleCoord (i : Fin 5) (x : ℝ × ℝ) :
    triangleAffineMap (mobiusSquareTriangleVertex i) (squareTriangleCoord i x) = x := by
  fin_cases i <;> ext <;>
    simp [squareTriangleCoord, triangleAffineMap_apply, mobiusSquareTriangleVertex,
      mobiusSquareVertex] <;> ring

private theorem mem_mobiusSquareTriangle_iff (i : Fin 5) (x : ℝ × ℝ) :
    x ∈ mobiusSquareTriangle i ↔
      0 ≤ (squareTriangleCoord i x).1 ∧ 0 ≤ (squareTriangleCoord i x).2 ∧
        (squareTriangleCoord i x).1 + (squareTriangleCoord i x).2 ≤ 1 := by
  rw [mobiusSquareTriangle, ← triangleAffineMap_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [squareTriangleCoord_triangleAffineMap, mem_ofPred_eq] using hz
  · intro hx
    exact ⟨squareTriangleCoord i x, hx, triangleAffineMap_squareTriangleCoord i x⟩

theorem mem_mobiusSquareTriangle_zero_iff (x : ℝ × ℝ) :
    x ∈ mobiusSquareTriangle 0 ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + 4 * x.2 ≤ 1 := by
  rw [mem_mobiusSquareTriangle_iff]
  dsimp [squareTriangleCoord]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem mem_mobiusSquareTriangle_one_iff (x : ℝ × ℝ) :
    x ∈ mobiusSquareTriangle 1 ↔ x.1 ≤ 1 ∧ 1 ≤ x.1 + 4 * x.2 ∧ 4 * x.2 ≤ x.1 + 1 := by
  rw [mem_mobiusSquareTriangle_iff]
  dsimp [squareTriangleCoord]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem mem_mobiusSquareTriangle_two_iff (x : ℝ × ℝ) :
    x ∈ mobiusSquareTriangle 2 ↔ 0 ≤ x.1 ∧ x.1 + 1 ≤ 4 * x.2 ∧ x.1 + 4 * x.2 ≤ 3 := by
  rw [mem_mobiusSquareTriangle_iff]
  dsimp [squareTriangleCoord]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem mem_mobiusSquareTriangle_three_iff (x : ℝ × ℝ) :
    x ∈ mobiusSquareTriangle 3 ↔ x.1 ≤ 1 ∧ 3 ≤ x.1 + 4 * x.2 ∧ 4 * x.2 ≤ x.1 + 3 := by
  rw [mem_mobiusSquareTriangle_iff]
  dsimp [squareTriangleCoord]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem mem_mobiusSquareTriangle_four_iff (x : ℝ × ℝ) :
    x ∈ mobiusSquareTriangle 4 ↔ 0 ≤ x.1 ∧ x.2 ≤ 1 ∧ x.1 + 3 ≤ 4 * x.2 := by
  rw [mem_mobiusSquareTriangle_iff]
  dsimp [squareTriangleCoord]
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem mobiusSquareTriangle_subset_square (i : Fin 5) :
    mobiusSquareTriangle i ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  intro x hx
  fin_cases i
  · obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_zero_iff x).mp hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_one_iff x).mp hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_two_iff x).mp hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_three_iff x).mp hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_four_iff x).mp hx
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem iUnion_mobiusSquareTriangle :
    (⋃ i, mobiusSquareTriangle i) = Icc 0 1 ×ˢ Icc 0 1 := by
  apply Subset.antisymm
  · exact iUnion_subset mobiusSquareTriangle_subset_square
  · rintro x ⟨⟨hx₀, hx₁⟩, ⟨hy₀, hy₁⟩⟩
    by_cases h₀ : x.1 + 4 * x.2 ≤ 1
    · exact mem_iUnion.mpr ⟨0, (mem_mobiusSquareTriangle_zero_iff x).mpr ⟨hx₀, hy₀, h₀⟩⟩
    by_cases h₁ : 4 * x.2 ≤ x.1 + 1
    · exact mem_iUnion.mpr ⟨1, (mem_mobiusSquareTriangle_one_iff x).mpr
        ⟨hx₁, le_of_not_ge h₀, h₁⟩⟩
    by_cases h₂ : x.1 + 4 * x.2 ≤ 3
    · exact mem_iUnion.mpr ⟨2, (mem_mobiusSquareTriangle_two_iff x).mpr
        ⟨hx₀, le_of_not_ge h₁, h₂⟩⟩
    by_cases h₃ : 4 * x.2 ≤ x.1 + 3
    · exact mem_iUnion.mpr ⟨3, (mem_mobiusSquareTriangle_three_iff x).mpr
        ⟨hx₁, le_of_not_ge h₂, h₃⟩⟩
    exact mem_iUnion.mpr ⟨4, (mem_mobiusSquareTriangle_four_iff x).mpr
      ⟨hx₀, hy₁, le_of_not_ge h₃⟩⟩

theorem mobiusSquareTriangle_zero_inter_one :
    mobiusSquareTriangle 0 ∩ mobiusSquareTriangle 1 =
      segment ℝ (mobiusSquareVertex 1) (mobiusSquareVertex 2) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_zero_iff x).mp hx
    obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_one_iff x).mp hy
    rw [segment_eq_image_lineMap]
    refine ⟨1 - x.1, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> dsimp [mobiusSquareVertex, AffineMap.lineMap_apply] <;> linarith
  · apply ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).segment_subset
    · change mobiusSquareVertex 1 ∈
        mobiusSquareTriangle 0 ∩ mobiusSquareTriangle 1
      simp only [mem_inter_iff, mem_mobiusSquareTriangle_zero_iff,
        mem_mobiusSquareTriangle_one_iff]
      dsimp [mobiusSquareVertex]; norm_num
    · change mobiusSquareVertex 2 ∈
        mobiusSquareTriangle 0 ∩ mobiusSquareTriangle 1
      simp only [mem_inter_iff, mem_mobiusSquareTriangle_zero_iff,
        mem_mobiusSquareTriangle_one_iff]
      dsimp [mobiusSquareVertex]; norm_num

theorem mobiusSquareTriangle_one_inter_two :
    mobiusSquareTriangle 1 ∩ mobiusSquareTriangle 2 =
      segment ℝ (mobiusSquareVertex 2) (mobiusSquareVertex 3) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_one_iff x).mp hx
    obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_two_iff x).mp hy
    rw [segment_eq_image_lineMap]
    refine ⟨x.1, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> dsimp [mobiusSquareVertex, AffineMap.lineMap_apply] <;> linarith
  · apply ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).segment_subset
    · change mobiusSquareVertex 2 ∈
        mobiusSquareTriangle 1 ∩ mobiusSquareTriangle 2
      simp only [mem_inter_iff, mem_mobiusSquareTriangle_one_iff,
        mem_mobiusSquareTriangle_two_iff]
      dsimp [mobiusSquareVertex]; norm_num
    · change mobiusSquareVertex 3 ∈
        mobiusSquareTriangle 1 ∩ mobiusSquareTriangle 2
      simp only [mem_inter_iff, mem_mobiusSquareTriangle_one_iff,
        mem_mobiusSquareTriangle_two_iff]
      dsimp [mobiusSquareVertex]; norm_num

theorem mobiusSquareTriangle_two_inter_three :
    mobiusSquareTriangle 2 ∩ mobiusSquareTriangle 3 =
      segment ℝ (mobiusSquareVertex 3) (mobiusSquareVertex 4) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_two_iff x).mp hx
    obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_three_iff x).mp hy
    rw [segment_eq_image_lineMap]
    refine ⟨1 - x.1, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> dsimp [mobiusSquareVertex, AffineMap.lineMap_apply] <;> linarith
  · apply ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).segment_subset
    · change mobiusSquareVertex 3 ∈
        mobiusSquareTriangle 2 ∩ mobiusSquareTriangle 3
      simp only [mem_inter_iff, mem_mobiusSquareTriangle_two_iff,
        mem_mobiusSquareTriangle_three_iff]
      dsimp [mobiusSquareVertex]; norm_num
    · change mobiusSquareVertex 4 ∈
        mobiusSquareTriangle 2 ∩ mobiusSquareTriangle 3
      simp only [mem_inter_iff, mem_mobiusSquareTriangle_two_iff,
        mem_mobiusSquareTriangle_three_iff]
      dsimp [mobiusSquareVertex]; norm_num

theorem mobiusSquareTriangle_three_inter_four :
    mobiusSquareTriangle 3 ∩ mobiusSquareTriangle 4 =
      segment ℝ (mobiusSquareVertex 4) (mobiusSquareVertex 5) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_three_iff x).mp hx
    obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_four_iff x).mp hy
    rw [segment_eq_image_lineMap]
    refine ⟨x.1, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> dsimp [mobiusSquareVertex, AffineMap.lineMap_apply] <;> linarith
  · apply ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).segment_subset
    · change mobiusSquareVertex 4 ∈
        mobiusSquareTriangle 3 ∩ mobiusSquareTriangle 4
      simp only [mem_inter_iff, mem_mobiusSquareTriangle_three_iff,
        mem_mobiusSquareTriangle_four_iff]
      dsimp [mobiusSquareVertex]; norm_num
    · change mobiusSquareVertex 5 ∈
        mobiusSquareTriangle 3 ∩ mobiusSquareTriangle 4
      simp only [mem_inter_iff, mem_mobiusSquareTriangle_three_iff,
        mem_mobiusSquareTriangle_four_iff]
      dsimp [mobiusSquareVertex]; norm_num

theorem mobiusSquareTriangle_zero_inter_two :
    mobiusSquareTriangle 0 ∩ mobiusSquareTriangle 2 = {mobiusSquareVertex 2} := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_zero_iff x).mp hx
    obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_two_iff x).mp hy
    apply mem_singleton_iff.mpr
    ext <;> dsimp [mobiusSquareVertex] <;> linarith
  · rintro x rfl
    simp only [mem_inter_iff, mem_mobiusSquareTriangle_zero_iff,
      mem_mobiusSquareTriangle_two_iff]
    dsimp [mobiusSquareVertex]; norm_num

theorem mobiusSquareTriangle_one_inter_three :
    mobiusSquareTriangle 1 ∩ mobiusSquareTriangle 3 = {mobiusSquareVertex 3} := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_one_iff x).mp hx
    obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_three_iff x).mp hy
    apply mem_singleton_iff.mpr
    ext <;> dsimp [mobiusSquareVertex] <;> linarith
  · rintro x rfl
    simp only [mem_inter_iff, mem_mobiusSquareTriangle_one_iff,
      mem_mobiusSquareTriangle_three_iff]
    dsimp [mobiusSquareVertex]; norm_num

theorem mobiusSquareTriangle_two_inter_four :
    mobiusSquareTriangle 2 ∩ mobiusSquareTriangle 4 = {mobiusSquareVertex 4} := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_two_iff x).mp hx
    obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_four_iff x).mp hy
    apply mem_singleton_iff.mpr
    ext <;> dsimp [mobiusSquareVertex] <;> linarith
  · rintro x rfl
    simp only [mem_inter_iff, mem_mobiusSquareTriangle_two_iff,
      mem_mobiusSquareTriangle_four_iff]
    dsimp [mobiusSquareVertex]; norm_num

theorem mobiusSquareTriangle_zero_inter_three :
    mobiusSquareTriangle 0 ∩ mobiusSquareTriangle 3 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hy⟩
  obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_zero_iff x).mp hx
  obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_three_iff x).mp hy
  linarith

theorem mobiusSquareTriangle_zero_inter_four :
    mobiusSquareTriangle 0 ∩ mobiusSquareTriangle 4 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hy⟩
  obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_zero_iff x).mp hx
  obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_four_iff x).mp hy
  linarith

theorem mobiusSquareTriangle_one_inter_four :
    mobiusSquareTriangle 1 ∩ mobiusSquareTriangle 4 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hy⟩
  obtain ⟨h₁, h₂, h₃⟩ := (mem_mobiusSquareTriangle_one_iff x).mp hx
  obtain ⟨h₄, h₅, h₆⟩ := (mem_mobiusSquareTriangle_four_iff x).mp hy
  linarith

end

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MobiusSquare.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/OrientationParity.lean ======
section


open Finset

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem incidenceIndex_max (r : LinearOrder E) {t : Finset E} {m : E}
    (hm : ∀ x ∈ t, r.lt x m) :
    incidenceIndex r (insert m t) m = t.card := by
  let _ := r
  classical
  have h : (insert m t).filter (fun w => w < m) = t := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw | hw, hlt⟩
      · exact absurd (hw ▸ hlt) (lt_irrefl m)
      · exact hw
    · exact fun hw => ⟨Or.inr hw, hm w hw⟩
  change ((insert m t).filter (fun w => w < m)).card = t.card
  rw [h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem incidenceIndex_insert_of_lt (r : LinearOrder E) {t : Finset E} {m v : E}
    (hm : ∀ x ∈ t, r.lt x m) (hv : v ∈ t) :
    incidenceIndex r (insert m t) v = incidenceIndex r t v := by
  let _ := r
  classical
  have h : (insert m t).filter (fun w => w < v) = t.filter (fun w => w < v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw | hw, hlt⟩
      · exact absurd (lt_trans (hw ▸ hlt) (hm v hv)) (lt_irrefl m)
      · exact ⟨hw, hlt⟩
    · rintro ⟨hw, hlt⟩
      exact ⟨Or.inr hw, hlt⟩
  change ((insert m t).filter (fun w => w < v)).card = (t.filter (fun w => w < v)).card
  rw [h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem prod_incidenceSign (r : LinearOrder E) (s : Finset E) :
    ∏ v ∈ s, incidenceSign r s v = (-1 : ℤ) ^ s.card.choose 2 := by
  let _ := r
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m t hm ih =>
      have hmt : m ∉ t := fun h => lt_irrefl m (hm m h)
      rw [Finset.prod_insert hmt, incidenceSign, incidenceIndex_max r hm]
      have hrest : ∏ v ∈ t, incidenceSign r (insert m t) v = ∏ v ∈ t, incidenceSign r t v :=
        Finset.prod_congr rfl fun v hv => by
          rw [incidenceSign, incidenceSign, incidenceIndex_insert_of_lt r hm hv]
      rw [hrest, ih, Finset.card_insert_of_notMem hmt, ← pow_add, Nat.choose_succ_succ,
        Nat.choose_one_right]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem prod_incidenceSign_triple (r : LinearOrder E) {a b c : E} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    incidenceSign r ({a, b, c} : Finset E) a * incidenceSign r ({a, b, c} : Finset E) b *
        incidenceSign r ({a, b, c} : Finset E) c = -1 := by
  let _ := r
  classical
  have hcard : ({a, b, c} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hprod := prod_incidenceSign r ({a, b, c} : Finset E)
  rw [hcard] at hprod
  rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton] at hprod
  rw [mul_assoc, hprod]
  norm_num

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_incidenceIndex (r : LinearOrder E) (s : Finset E) :
    ∑ v ∈ s, incidenceIndex r s v = s.card.choose 2 := by
  let _ := r
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m t hm ih =>
      have hmt : m ∉ t := fun h => lt_irrefl m (hm m h)
      rw [Finset.sum_insert hmt, incidenceIndex_max r hm]
      have hrest : ∑ v ∈ t, incidenceIndex r (insert m t) v = ∑ v ∈ t, incidenceIndex r t v :=
        Finset.sum_congr rfl fun v hv => incidenceIndex_insert_of_lt r hm hv
      rw [hrest, ih, Finset.card_insert_of_notMem hmt, Nat.choose_succ_succ, Nat.choose_one_right]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem incidenceIndex_union [DecidableEq E] (r : LinearOrder E) {s t : Finset E}
    (h : Disjoint s t) (v : E) :
    incidenceIndex r (s ∪ t) v = incidenceIndex r s v + incidenceIndex r t v := by
  simp only [incidenceIndex]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem incidenceIndex_singleton_self (r : LinearOrder E) (v : E) :
    incidenceIndex r {v} v = 0 := by
  have h := sum_incidenceIndex r ({v} : Finset E)
  rw [Finset.sum_singleton, Finset.card_singleton] at h
  simpa using h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/OrientationParity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MobiusBand.lean ======
section


open Finset Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def mobiusVertex (i : Fin 5) : Fin 5 → ℝ := Pi.single i (1 : ℝ)

theorem mobiusVertex_injective : Function.Injective mobiusVertex := stdVertex_injective 3

def mobiusTriIdx (i : Fin 5) : Finset (Fin 5) := {i, i + 1, i + 2}

def mobiusEdgeIdx (i : Fin 5) : Finset (Fin 5) := {i + 1, i + 2}

noncomputable def mobiusTri (i : Fin 5) : Finset (Fin 5 → ℝ) :=
  (mobiusTriIdx i).image mobiusVertex

noncomputable def mobiusEdge (i : Fin 5) : Finset (Fin 5 → ℝ) :=
  (mobiusEdgeIdx i).image mobiusVertex

theorem mobiusTriIdx_card (i : Fin 5) : (mobiusTriIdx i).card = 3 := by
  revert i
  decide

theorem mobiusEdgeIdx_card (i : Fin 5) : (mobiusEdgeIdx i).card = 2 := by
  revert i
  decide

theorem mobiusTri_card (i : Fin 5) : (mobiusTri i).card = 3 := by
  rw [mobiusTri, Finset.card_image_of_injective _ mobiusVertex_injective, mobiusTriIdx_card]

theorem mobiusEdge_card (i : Fin 5) : (mobiusEdge i).card = 2 := by
  rw [mobiusEdge, Finset.card_image_of_injective _ mobiusVertex_injective, mobiusEdgeIdx_card]

theorem mobiusTri_nonempty (i : Fin 5) : (mobiusTri i).Nonempty :=
  Finset.card_pos.mp (by rw [mobiusTri_card]; norm_num)

theorem mobiusTri_subset_stdVertices (i : Fin 5) : mobiusTri i ⊆ stdVertices 3 := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

noncomputable def mobiusComplex : Geometry.SimplicialComplex ℝ (Fin 5 → ℝ) where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ mobiusTri i}
  isRelLowerSet_faces := by
    rintro s ⟨hne, i, hsi⟩
    exact ⟨hne, fun t hts ht => ⟨ht, i, hts.trans hsi⟩⟩
  indep hs := affineIndependent_of_subset (stdVertices_affineIndependent 3)
    (hs.2.choose_spec.trans (mobiusTri_subset_stdVertices _))
  inter_subset_convexHull hs ht := convexHull_inter_subset_of_affineIndependent
    (stdVertices_affineIndependent 3)
    (hs.2.choose_spec.trans (mobiusTri_subset_stdVertices _))
    (ht.2.choose_spec.trans (mobiusTri_subset_stdVertices _))

theorem mem_mobiusComplex_faces_iff {s : Finset (Fin 5 → ℝ)} :
    s ∈ mobiusComplex.faces ↔ s.Nonempty ∧ ∃ i, s ⊆ mobiusTri i := Iff.rfl

theorem mobiusTri_mem_faces (i : Fin 5) : mobiusTri i ∈ mobiusComplex.faces :=
  ⟨mobiusTri_nonempty i, i, Finset.Subset.rfl⟩

theorem mobiusComplex_faces_finite : mobiusComplex.faces.Finite :=
  (Set.toFinite ((stdVertices 3).powerset : Set (Finset (Fin 5 → ℝ)))).subset fun _ hs =>
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr
      (hs.2.choose_spec.trans (mobiusTri_subset_stdVertices _)))

instance : Finite mobiusComplex.faces := mobiusComplex_faces_finite.to_subtype

theorem facesOfCard_mobiusComplex_three :
    SimplicialComplex.facesOfCard mobiusComplex.toPreAbstractSimplicialComplex 3 =
      Finset.image mobiusTri Finset.univ := by
  ext s
  rw [SimplicialComplex.mem_facesOfCard, Finset.mem_image]
  constructor
  · rintro ⟨⟨-, i, hsi⟩, hcard⟩
    exact ⟨i, Finset.mem_univ i,
      (Finset.eq_of_subset_of_card_le hsi (by rw [hcard, mobiusTri_card])).symm⟩
  · rintro ⟨i, -, rfl⟩
    exact ⟨mobiusTri_mem_faces i, mobiusTri_card i⟩

theorem mem_mobiusTriIdx_self (i : Fin 5) : i ∈ mobiusTriIdx i := by
  revert i
  decide

theorem mem_mobiusTriIdx_succ (i : Fin 5) : i + 3 ∈ mobiusTriIdx (i + 1) := by
  revert i
  decide

theorem mobiusTriIdx_erase_self (i : Fin 5) : (mobiusTriIdx i).erase i = mobiusEdgeIdx i := by
  revert i
  decide

theorem mobiusTriIdx_erase_succ (i : Fin 5) :
    (mobiusTriIdx (i + 1)).erase (i + 3) = mobiusEdgeIdx i := by
  revert i
  decide

theorem mobiusTriIdx_erase_ne (i j v : Fin 5) (hj : j ≠ i) (hj' : j ≠ i + 1) :
    (mobiusTriIdx j).erase v ≠ mobiusEdgeIdx i := by
  revert i j v
  decide

theorem mobiusEdgeIdx_subset (i : Fin 5) : mobiusEdgeIdx i ⊆ mobiusTriIdx i := by
  revert i
  decide

theorem mobiusVertex_mem_mobiusTri {i v : Fin 5} (hv : v ∈ mobiusTriIdx i) :
    mobiusVertex v ∈ mobiusTri i := Finset.mem_image.mpr ⟨v, hv, rfl⟩

theorem mem_erase_mobiusTri (d : DecidableEq (Fin 5 → ℝ)) (i v : Fin 5) (x : Fin 5 → ℝ) :
    x ∈ @Finset.erase _ d (mobiusTri i) (mobiusVertex v) ↔
      ∃ w ∈ (mobiusTriIdx i).erase v, x = mobiusVertex w := by
  simp only [Finset.mem_erase, mobiusTri, Finset.mem_image]
  constructor
  · rintro ⟨hne, w, hw, rfl⟩
    exact ⟨w, ⟨fun h => hne (congrArg mobiusVertex h), hw⟩, rfl⟩
  · rintro ⟨w, ⟨hwv, hwi⟩, rfl⟩
    exact ⟨fun h => hwv (mobiusVertex_injective h), w, hwi, rfl⟩

theorem mem_mobiusEdge (i : Fin 5) (x : Fin 5 → ℝ) :
    x ∈ mobiusEdge i ↔ ∃ w ∈ mobiusEdgeIdx i, x = mobiusVertex w := by
  simp only [mobiusEdge, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

theorem erase_mobiusTri_eq_mobiusEdge_iff (d : DecidableEq (Fin 5 → ℝ)) (i j v : Fin 5) :
    @Finset.erase _ d (mobiusTri j) (mobiusVertex v) = mobiusEdge i ↔
      (mobiusTriIdx j).erase v = mobiusEdgeIdx i := by
  rw [Finset.ext_iff, Finset.ext_iff]
  constructor
  · intro h w
    have hw := h (mobiusVertex w)
    rw [mem_erase_mobiusTri, mem_mobiusEdge] at hw
    constructor
    · intro hmem
      obtain ⟨w', hw', he⟩ := hw.mp ⟨w, hmem, rfl⟩
      rwa [mobiusVertex_injective he]
    · intro hmem
      obtain ⟨w', hw', he⟩ := hw.mpr ⟨w, hmem, rfl⟩
      rwa [mobiusVertex_injective he]
  · intro h x
    rw [mem_erase_mobiusTri, mem_mobiusEdge]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, (h w).mp hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, (h w).mpr hw, rfl⟩

theorem mobiusEdge_subset (i : Fin 5) : mobiusEdge i ⊆ mobiusTri i :=
  Finset.image_subset_image (mobiusEdgeIdx_subset i)

theorem mobiusEdge_mem_faces (i : Fin 5) : mobiusEdge i ∈ mobiusComplex.faces :=
  ⟨Finset.card_pos.mp (by rw [mobiusEdge_card]; norm_num), i, mobiusEdge_subset i⟩

theorem coef_mobius_self (r : LinearOrder (Fin 5 → ℝ)) (i : Fin 5) :
    simplexBoundaryCoefficient r (mobiusTri i) (mobiusEdge i) =
      incidenceSign r (mobiusTri i) (mobiusVertex i) := by
  have herase : @Finset.erase _ r.toDecidableEq (mobiusTri i) (mobiusVertex i) = mobiusEdge i :=
    (erase_mobiusTri_eq_mobiusEdge_iff _ i i i).mpr (mobiusTriIdx_erase_self i)
  rw [← herase, simplexBoundaryCoefficient_erase r
    (mobiusVertex_mem_mobiusTri (mem_mobiusTriIdx_self i))]

theorem coef_mobius_succ (r : LinearOrder (Fin 5 → ℝ)) (i : Fin 5) :
    simplexBoundaryCoefficient r (mobiusTri (i + 1)) (mobiusEdge i) =
      incidenceSign r (mobiusTri (i + 1)) (mobiusVertex (i + 3)) := by
  have herase : @Finset.erase _ r.toDecidableEq (mobiusTri (i + 1)) (mobiusVertex (i + 3)) =
      mobiusEdge i :=
    (erase_mobiusTri_eq_mobiusEdge_iff _ i (i + 1) (i + 3)).mpr (mobiusTriIdx_erase_succ i)
  rw [← herase, simplexBoundaryCoefficient_erase r
    (mobiusVertex_mem_mobiusTri (mem_mobiusTriIdx_succ i))]

theorem coef_mobius_zero (r : LinearOrder (Fin 5 → ℝ)) {i j : Fin 5} (hj : j ≠ i)
    (hj' : j ≠ i + 1) : simplexBoundaryCoefficient r (mobiusTri j) (mobiusEdge i) = 0 := by
  rw [simplexBoundaryCoefficient]
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
  exact ite_eq_right fun h =>
    mobiusTriIdx_erase_ne i j v hj hj' ((erase_mobiusTri_eq_mobiusEdge_iff _ i j v).mp h)

theorem fin5_ne_succ : ∀ i : Fin 5, i ≠ i + 1 := by decide

theorem fin5_ne_add_two : ∀ i : Fin 5, i ≠ i + 2 := by decide

theorem fin5_succ_ne_add_two : ∀ i : Fin 5, i + 1 ≠ i + 2 := by decide

theorem fin5_succ_succ : ∀ i : Fin 5, i + 1 + 1 = i + 2 := by decide

theorem fin5_succ_add_two : ∀ i : Fin 5, i + 1 + 2 = i + 3 := by decide

theorem mobiusTriIdx_inj : ∀ i j : Fin 5, mobiusTriIdx i = mobiusTriIdx j → i = j := by decide

theorem mobiusTri_injective : Function.Injective mobiusTri := fun i j h =>
  mobiusTriIdx_inj i j (Finset.image_injective mobiusVertex_injective h)

theorem mobiusVertex_ne {a b : Fin 5} (hab : a ≠ b) : mobiusVertex a ≠ mobiusVertex b :=
  fun h => hab (mobiusVertex_injective h)

theorem mobiusEdgeIdx_subset_succ (i : Fin 5) : mobiusEdgeIdx i ⊆ mobiusTriIdx (i + 1) := by
  revert i
  decide

theorem mobiusEdge_subset_succ (i : Fin 5) : mobiusEdge i ⊆ mobiusTri (i + 1) :=
  Finset.image_subset_image (mobiusEdgeIdx_subset_succ i)

theorem mobiusTri_eq_triple (i : Fin 5) :
    mobiusTri i = {mobiusVertex i, mobiusVertex (i + 1), mobiusVertex (i + 2)} := by
  rw [mobiusTri, mobiusTriIdx, Finset.image_insert, Finset.image_insert, Finset.image_singleton]

theorem mobiusTri_ne_succ (i : Fin 5) : mobiusTri i ≠ mobiusTri (i + 1) :=
  fun h => fin5_ne_succ i (mobiusTri_injective h)

theorem fin5_notMem_pair : ∀ i : Fin 5, i ∉ ({i + 1, i + 2} : Finset (Fin 5)) := by decide

theorem fin5_notMem_singleton : ∀ i : Fin 5, i + 1 ∉ ({i + 2} : Finset (Fin 5)) := by decide

theorem mobius_incidence_product (r : LinearOrder (Fin 5 → ℝ)) (i : Fin 5) :
    incidenceSign r (mobiusTri i) (mobiusVertex i) *
          incidenceSign r (mobiusTri i) (mobiusVertex (i + 1)) *
        incidenceSign r (mobiusTri i) (mobiusVertex (i + 2)) = -1 := by
  have hprod := prod_incidenceSign r (mobiusTri i)
  rw [mobiusTri_card] at hprod
  have himg : ∏ v ∈ mobiusTri i, incidenceSign r (mobiusTri i) v =
      ∏ w ∈ mobiusTriIdx i, incidenceSign r (mobiusTri i) (mobiusVertex w) :=
    Finset.prod_image fun a _ b _ h => mobiusVertex_injective h
  rw [himg, mobiusTriIdx, Finset.prod_insert (fin5_notMem_pair i),
    Finset.prod_insert (fin5_notMem_singleton i), Finset.prod_singleton] at hprod
  have h3 : (-1 : ℤ) ^ Nat.choose 3 2 = -1 := by norm_num
  rw [h3] at hprod
  rw [mul_assoc]
  exact hprod

theorem card_faceCofaces_mobiusEdge_ne_one (i : Fin 5) :
    (faceCofaces mobiusComplex (mobiusEdge i) 3).card ≠ 1 := by
  have h1 : mobiusTri i ∈ faceCofaces mobiusComplex (mobiusEdge i) 3 :=
    (mem_faceCofaces _).mpr ⟨mobiusTri_mem_faces i, mobiusTri_card i, mobiusEdge_subset i⟩
  have h2 : mobiusTri (i + 1) ∈ faceCofaces mobiusComplex (mobiusEdge i) 3 :=
    (mem_faceCofaces _).mpr ⟨mobiusTri_mem_faces _, mobiusTri_card _, mobiusEdge_subset_succ i⟩
  intro hcard
  have hlt := Finset.one_lt_card.mpr ⟨_, h1, _, h2, mobiusTri_ne_succ i⟩
  omega

theorem orientedBoundary_mobiusEdge (r : LinearOrder (Fin 5 → ℝ))
    (c : Finset (Fin 5 → ℝ) → ℤ) (i : Fin 5) :
    orientedBoundary r mobiusComplex 2 c (mobiusEdge i) =
      c (mobiusTri i) * incidenceSign r (mobiusTri i) (mobiusVertex i) +
        c (mobiusTri (i + 1)) * incidenceSign r (mobiusTri (i + 1)) (mobiusVertex (i + 3)) := by
  classical
  rw [orientedBoundary, facesOfCard_mobiusComplex_three,
    Finset.sum_image fun a _ b _ h => mobiusTri_injective h]
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin 5)), j ∉ ({i, i + 1} : Finset (Fin 5)) →
      c (mobiusTri j) * simplexBoundaryCoefficient r (mobiusTri j) (mobiusEdge i) = 0 := by
    intro j _ hj
    rw [coef_mobius_zero r (fun h => hj (by rw [h]; exact Finset.mem_insert_self _ _))
      (fun h => hj (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
      mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({i, i + 1} : Finset (Fin 5))) hzero,
    Finset.sum_pair (fin5_ne_succ i), coef_mobius_self, coef_mobius_succ]

theorem incidenceIndex_split (r : LinearOrder (Fin 5 → ℝ)) {a b c : Fin 5 → ℝ}
    (hac : a ≠ c) (hbc : b ≠ c) :
    incidenceIndex r ({a, b, c} : Finset (Fin 5 → ℝ)) b =
      incidenceIndex r ({a, b} : Finset (Fin 5 → ℝ)) b +
        incidenceIndex r ({b, c} : Finset (Fin 5 → ℝ)) b := by
  have h1 : ({a, b, c} : Finset (Fin 5 → ℝ)) = ({a, b} : Finset (Fin 5 → ℝ)) ∪ {c} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  have h2 : ({b, c} : Finset (Fin 5 → ℝ)) = ({b} : Finset (Fin 5 → ℝ)) ∪ {c} := by
    ext x
    simp
  have hd1 : Disjoint ({a, b} : Finset (Fin 5 → ℝ)) ({c} : Finset (Fin 5 → ℝ)) :=
    Finset.disjoint_singleton_right.mpr (by simp [Ne.symm hac, Ne.symm hbc])
  have hd2 : Disjoint ({b} : Finset (Fin 5 → ℝ)) ({c} : Finset (Fin 5 → ℝ)) :=
    Finset.disjoint_singleton_right.mpr (by simp [Ne.symm hbc])
  rw [h1, incidenceIndex_union r hd1, h2, incidenceIndex_union r hd2,
    incidenceIndex_singleton_self]
  omega

theorem incidenceIndex_pair_sum (r : LinearOrder (Fin 5 → ℝ)) {a b : Fin 5 → ℝ} (hab : a ≠ b) :
    incidenceIndex r ({a, b} : Finset (Fin 5 → ℝ)) a +
      incidenceIndex r ({a, b} : Finset (Fin 5 → ℝ)) b = 1 := by
  have h := sum_incidenceIndex r ({a, b} : Finset (Fin 5 → ℝ))
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton,
    Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton] at h
  simpa using h

noncomputable def mobiusLowPair (r : LinearOrder (Fin 5 → ℝ)) (i : Fin 5) : ℕ :=
  incidenceIndex r ({mobiusVertex i, mobiusVertex (i + 1)} : Finset (Fin 5 → ℝ))
    (mobiusVertex (i + 1))

noncomputable def mobiusHighPair (r : LinearOrder (Fin 5 → ℝ)) (i : Fin 5) : ℕ :=
  incidenceIndex r ({mobiusVertex (i + 1), mobiusVertex (i + 2)} : Finset (Fin 5 → ℝ))
    (mobiusVertex (i + 1))

theorem incidenceIndex_mobius_middle (r : LinearOrder (Fin 5 → ℝ)) (i : Fin 5) :
    incidenceIndex r (mobiusTri i) (mobiusVertex (i + 1)) =
      mobiusLowPair r i + mobiusHighPair r i := by
  rw [mobiusTri_eq_triple]
  exact incidenceIndex_split r (mobiusVertex_ne (fin5_ne_add_two i))
    (mobiusVertex_ne (fin5_succ_ne_add_two i))

theorem mobius_pair_sum (r : LinearOrder (Fin 5 → ℝ)) (i : Fin 5) :
    mobiusHighPair r i + mobiusLowPair r (i + 1) = 1 := by
  have h := incidenceIndex_pair_sum r (mobiusVertex_ne (fin5_succ_ne_add_two i))
  simp only [mobiusHighPair, mobiusLowPair, fin5_succ_succ]
  omega

theorem sum_incidenceIndex_mobius (r : LinearOrder (Fin 5 → ℝ)) :
    ∑ i : Fin 5, incidenceIndex r (mobiusTri i) (mobiusVertex (i + 1)) = 5 := by
  have hsplit : ∑ i : Fin 5, incidenceIndex r (mobiusTri i) (mobiusVertex (i + 1)) =
      (∑ i : Fin 5, mobiusLowPair r i) + ∑ i : Fin 5, mobiusHighPair r i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => incidenceIndex_mobius_middle r i
  have hsum1 : (∑ i : Fin 5, mobiusHighPair r i) + ∑ i : Fin 5, mobiusLowPair r (i + 1) = 5 := by
    rw [← Finset.sum_add_distrib]
    simp [mobius_pair_sum r]
  have hreindex : ∑ i : Fin 5, mobiusLowPair r (i + 1) = ∑ i : Fin 5, mobiusLowPair r i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin 5)) _ _ fun _ => rfl
  rw [hreindex] at hsum1
  omega

theorem prod_neg_fin_five (f : Fin 5 → ℤ) : ∏ i : Fin 5, (-(f i)) = -∏ i : Fin 5, f i := by
  have h : ∏ i : Fin 5, (-(f i)) = (∏ _i : Fin 5, (-1 : ℤ)) * ∏ i : Fin 5, f i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [h, Finset.prod_const]
  simp

theorem not_isOrientable_mobiusComplex : ¬ IsOrientable 2 mobiusComplex := by
  rintro ⟨o⟩
  set r := o.vertexOrder with hrdef
  set c := o.sign with hcdef
  set A : Fin 5 → ℤ := fun i => incidenceSign r (mobiusTri i) (mobiusVertex i) with hAdef
  set B : Fin 5 → ℤ := fun i => incidenceSign r (mobiusTri i) (mobiusVertex (i + 2)) with hBdef
  set C : Fin 5 → ℤ := fun i => incidenceSign r (mobiusTri i) (mobiusVertex (i + 1)) with hCdef
  have hsq : ∀ (s : Finset (Fin 5 → ℝ)) (v : Fin 5 → ℝ),
      incidenceSign r s v * incidenceSign r s v = 1 := fun s v => incidenceSign_mul_self r s v
  have hrel : ∀ i : Fin 5, c (mobiusTri i) * A i + c (mobiusTri (i + 1)) * B (i + 1) = 0 := by
    intro i
    have h := o.coherent (mobiusEdge i) (mobiusEdge_mem_faces i) (mobiusEdge_card i)
      (card_faceCofaces_mobiusEdge_ne_one i)
    rw [orientedBoundary_mobiusEdge] at h
    simpa only [hAdef, hBdef, fin5_succ_add_two] using h
  have hP : (∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, c (mobiusTri i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases o.sign_top (mobiusTri i) (mobiusTri_mem_faces i) (mobiusTri_card i) with h | h <;>
      rw [hcdef, h] <;> norm_num
  have hprodf : (∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, A i =
      -((∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, B i) := by
    calc (∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, A i
        = ∏ i : Fin 5, c (mobiusTri i) * A i := Finset.prod_mul_distrib.symm
      _ = ∏ i : Fin 5, -(c (mobiusTri (i + 1)) * B (i + 1)) :=
          Finset.prod_congr rfl fun i _ => by linarith [hrel i]
      _ = -∏ i : Fin 5, c (mobiusTri (i + 1)) * B (i + 1) := prod_neg_fin_five _
      _ = -∏ i : Fin 5, c (mobiusTri i) * B i := by
          congr 1
          exact Fintype.prod_equiv (Equiv.addRight (1 : Fin 5)) _ _ fun _ => rfl
      _ = -((∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, B i) := by
          rw [Finset.prod_mul_distrib]
  have hAB : (∏ i : Fin 5, A i) = -∏ i : Fin 5, B i := by
    calc (∏ i : Fin 5, A i)
        = ((∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, A i := by
          rw [hP, one_mul]
      _ = (∏ i : Fin 5, c (mobiusTri i)) *
            ((∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, A i) := by ring
      _ = (∏ i : Fin 5, c (mobiusTri i)) *
            -((∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, B i) := by rw [hprodf]
      _ = -(((∏ i : Fin 5, c (mobiusTri i)) * ∏ i : Fin 5, c (mobiusTri i)) *
            ∏ i : Fin 5, B i) := by ring
      _ = -∏ i : Fin 5, B i := by rw [hP, one_mul]
  have hBsq : (∏ i : Fin 5, B i) * ∏ i : Fin 5, B i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hsq _ _
  have hABprod : (∏ i : Fin 5, A i) * ∏ i : Fin 5, B i = -1 := by
    rw [hAB, neg_mul, hBsq]
  have hACB : ∀ i : Fin 5, A i * B i = -C i := by
    intro i
    have h := mobius_incidence_product r i
    have hC := hsq (mobiusTri i) (mobiusVertex (i + 1))
    have hstep : A i * B i = A i * C i * B i * C i := by
      simp only [hAdef, hBdef, hCdef]
      linear_combination (-(incidenceSign r (mobiusTri i) (mobiusVertex i) *
        incidenceSign r (mobiusTri i) (mobiusVertex (i + 2)))) * hC
    rw [hstep]
    simp only [hAdef, hBdef, hCdef]
    linear_combination incidenceSign r (mobiusTri i) (mobiusVertex (i + 1)) * h
  have hCprod : ∏ i : Fin 5, C i = 1 := by
    have h2 : ∏ i : Fin 5, (A i * B i) = ∏ i : Fin 5, -C i :=
      Finset.prod_congr rfl fun i _ => hACB i
    rw [Finset.prod_mul_distrib, hABprod, prod_neg_fin_five] at h2
    linarith
  have hCval : ∏ i : Fin 5, C i = -1 := by
    have h : ∏ i : Fin 5, C i =
        (-1 : ℤ) ^ ∑ i : Fin 5, incidenceIndex r (mobiusTri i) (mobiusVertex (i + 1)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun i _ => rfl
    rw [h, sum_incidenceIndex_mobius r]
    norm_num
  rw [hCval] at hCprod
  norm_num at hCprod

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MobiusBand.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MobiusManifold.lean ======
section


open Finset Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_mobiusTriIdx_pair : ∀ v c : Fin 5, v ≠ c →
    ∃ i, v ∈ mobiusTriIdx i ∧ c ∈ mobiusTriIdx i := by decide

theorem fin5_eq_shift_of_ne : ∀ v c : Fin 5, v ≠ c →
    c = v + 1 ∨ c = v + 2 ∨ c = v + 3 ∨ c = v + 4 := by decide

theorem fin5_ne_add_three : ∀ i : Fin 5, i ≠ i + 3 := by decide

theorem fin5_ne_add_four : ∀ i : Fin 5, i ≠ i + 4 := by decide

theorem fin5_add_two_ne_succ : ∀ i : Fin 5, i + 2 ≠ i + 1 := by decide

theorem fin5_add_four_ne_succ : ∀ i : Fin 5, i + 4 ≠ i + 1 := by decide

theorem fin5_add_three_ne_add_four : ∀ i : Fin 5, i + 3 ≠ i + 4 := by decide

theorem fin5_add_two_ne_add_four : ∀ i : Fin 5, i + 2 ≠ i + 4 := by decide

theorem fin5_succ_ne_add_three : ∀ i : Fin 5, i + 1 ≠ i + 3 := by decide

theorem mobiusTriIdx_triple_add_two : ∀ v : Fin 5,
    ∃ i, v ∈ mobiusTriIdx i ∧ v + 2 ∈ mobiusTriIdx i ∧ v + 1 ∈ mobiusTriIdx i := by decide

theorem mobiusTriIdx_triple_add_four : ∀ v : Fin 5,
    ∃ i, v ∈ mobiusTriIdx i ∧ v + 4 ∈ mobiusTriIdx i ∧ v + 1 ∈ mobiusTriIdx i := by decide

theorem mobiusTriIdx_triple_add_three : ∀ v : Fin 5,
    ∃ i, v ∈ mobiusTriIdx i ∧ v + 3 ∈ mobiusTriIdx i ∧ v + 4 ∈ mobiusTriIdx i := by decide

theorem mobiusLinkNbr_succ : ∀ v c : Fin 5,
    (v ≠ v + 1 ∧ v ≠ c ∧ c ≠ v + 1 ∧
      (∃ i, v ∈ mobiusTriIdx i ∧ v + 1 ∈ mobiusTriIdx i ∧ c ∈ mobiusTriIdx i)) ↔
      (c = v + 2 ∨ c = v + 4) := by decide

theorem mobiusLinkNbr_add_two : ∀ v c : Fin 5,
    (v ≠ v + 2 ∧ v ≠ c ∧ c ≠ v + 2 ∧
      (∃ i, v ∈ mobiusTriIdx i ∧ v + 2 ∈ mobiusTriIdx i ∧ c ∈ mobiusTriIdx i)) ↔
      c = v + 1 := by decide

theorem mobiusLinkNbr_add_three : ∀ v c : Fin 5,
    (v ≠ v + 3 ∧ v ≠ c ∧ c ≠ v + 3 ∧
      (∃ i, v ∈ mobiusTriIdx i ∧ v + 3 ∈ mobiusTriIdx i ∧ c ∈ mobiusTriIdx i)) ↔
      c = v + 4 := by decide

theorem mobiusLinkNbr_add_four : ∀ v c : Fin 5,
    (v ≠ v + 4 ∧ v ≠ c ∧ c ≠ v + 4 ∧
      (∃ i, v ∈ mobiusTriIdx i ∧ v + 4 ∈ mobiusTriIdx i ∧ c ∈ mobiusTriIdx i)) ↔
      (c = v + 1 ∨ c = v + 3) := by decide

theorem mobiusVertex_mem_mobiusTri_iff (i v : Fin 5) :
    mobiusVertex v ∈ mobiusTri i ↔ v ∈ mobiusTriIdx i := by
  rw [mobiusTri, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, hwv⟩
    rwa [mobiusVertex_injective hwv] at hw
  · intro hv
    exact ⟨v, hv, rfl⟩

theorem exists_eq_mobiusVertex_of_mem_mobiusTri {i : Fin 5} {x : Fin 5 → ℝ}
    (hx : x ∈ mobiusTri i) : ∃ c, c ∈ mobiusTriIdx i ∧ x = mobiusVertex c := by
  rw [mobiusTri] at hx
  obtain ⟨c, hc, hcx⟩ := Finset.mem_image.mp hx
  exact ⟨c, hc, hcx.symm⟩

attribute [local instance 10000] Classical.propDecidable

theorem singleton_mem_geometricLink_mobiusComplex_iff (v : Fin 5) (x : Fin 5 → ℝ) :
    ({x} : Finset (Fin 5 → ℝ)) ∈
        (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).faces ↔
      ∃ c, x = mobiusVertex c ∧ v ≠ c ∧ ∃ i, v ∈ mobiusTriIdx i ∧ c ∈ mobiusTriIdx i := by
  rw [SimplicialComplex.mem_geometricLink_singleton]
  constructor
  · rintro ⟨-, hnot, hface⟩
    obtain ⟨-, i, hsub⟩ := mem_mobiusComplex_faces_iff.mp hface
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
    obtain ⟨c, hc, rfl⟩ := exists_eq_mobiusVertex_of_mem_mobiusTri hsub.2
    refine ⟨c, rfl, ?_, i, (mobiusVertex_mem_mobiusTri_iff i v).mp hsub.1, hc⟩
    intro h
    exact hnot (Finset.mem_singleton.mpr (congrArg mobiusVertex h))
  · rintro ⟨c, rfl, hvc, i, hv, hc⟩
    refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
    · rw [Finset.mem_singleton]
      exact fun h => hvc (mobiusVertex_injective h)
    · refine ⟨Finset.insert_nonempty _ _, i, ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨(mobiusVertex_mem_mobiusTri_iff i v).mpr hv,
        (mobiusVertex_mem_mobiusTri_iff i c).mpr hc⟩

theorem pair_mem_geometricLink_mobiusComplex_iff (v w : Fin 5) (x : Fin 5 → ℝ) :
    ({mobiusVertex w, x} : Finset (Fin 5 → ℝ)) ∈
        (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).faces ↔
      ∃ c, x = mobiusVertex c ∧ v ≠ w ∧ v ≠ c ∧
        ∃ i, v ∈ mobiusTriIdx i ∧ w ∈ mobiusTriIdx i ∧ c ∈ mobiusTriIdx i := by
  rw [SimplicialComplex.mem_geometricLink_singleton]
  constructor
  · rintro ⟨-, hnot, hface⟩
    obtain ⟨-, i, hsub⟩ := mem_mobiusComplex_faces_iff.mp hface
    rw [Finset.insert_subset_iff, Finset.insert_subset_iff,
      Finset.singleton_subset_iff] at hsub
    obtain ⟨c, hc, rfl⟩ := exists_eq_mobiusVertex_of_mem_mobiusTri hsub.2.2
    rw [Finset.mem_insert, Finset.mem_singleton] at hnot
    push Not at hnot
    exact ⟨c, rfl, fun h => hnot.1 (congrArg mobiusVertex h),
      fun h => hnot.2 (congrArg mobiusVertex h), i,
      (mobiusVertex_mem_mobiusTri_iff i v).mp hsub.1,
      (mobiusVertex_mem_mobiusTri_iff i w).mp hsub.2.1, hc⟩
  · rintro ⟨c, rfl, hvw, hvc, i, hv, hw, hc⟩
    refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
    · rw [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨fun h => hvw (mobiusVertex_injective h), fun h => hvc (mobiusVertex_injective h)⟩
    · refine ⟨Finset.insert_nonempty _ _, i, ?_⟩
      rw [Finset.insert_subset_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨(mobiusVertex_mem_mobiusTri_iff i v).mpr hv,
        (mobiusVertex_mem_mobiusTri_iff i w).mpr hw,
        (mobiusVertex_mem_mobiusTri_iff i c).mpr hc⟩

theorem mobiusVertex_mem_geometricLink_vertices {v c : Fin 5} (h : v ≠ c) :
    mobiusVertex c ∈
      (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).vertices :=
  (singleton_mem_geometricLink_mobiusComplex_iff v (mobiusVertex c)).mpr
    ⟨c, rfl, h, exists_mobiusTriIdx_pair v c h⟩

theorem geometricLink_mobiusComplex_neighborSet_eq_singleton (v w a : Fin 5)
    (ht : ∀ c : Fin 5, (v ≠ w ∧ v ≠ c ∧ c ≠ w ∧
        (∃ i, v ∈ mobiusTriIdx i ∧ w ∈ mobiusTriIdx i ∧ c ∈ mobiusTriIdx i)) ↔ c = a) :
    {x : Fin 5 → ℝ | x ≠ mobiusVertex w ∧
        ({mobiusVertex w, x} : Finset (Fin 5 → ℝ)) ∈
          (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).faces} =
      {mobiusVertex a} := by
  ext x
  change (x ≠ mobiusVertex w ∧
      ({mobiusVertex w, x} : Finset (Fin 5 → ℝ)) ∈
        (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).faces) ↔
      x = mobiusVertex a
  rw [pair_mem_geometricLink_mobiusComplex_iff]
  constructor
  · rintro ⟨hx, c, rfl, hvw, hvc, hi⟩
    exact congrArg mobiusVertex
      ((ht c).mp ⟨hvw, hvc, fun h => hx (congrArg mobiusVertex h), hi⟩)
  · rintro rfl
    obtain ⟨hvw, hva, haw, hi⟩ := (ht a).mpr rfl
    exact ⟨fun h => haw (mobiusVertex_injective h), a, rfl, hvw, hva, hi⟩

theorem geometricLink_mobiusComplex_neighborSet_eq_pair (v w a b : Fin 5)
    (ht : ∀ c : Fin 5, (v ≠ w ∧ v ≠ c ∧ c ≠ w ∧
        (∃ i, v ∈ mobiusTriIdx i ∧ w ∈ mobiusTriIdx i ∧ c ∈ mobiusTriIdx i)) ↔
        (c = a ∨ c = b)) :
    {x : Fin 5 → ℝ | x ≠ mobiusVertex w ∧
        ({mobiusVertex w, x} : Finset (Fin 5 → ℝ)) ∈
          (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).faces} =
      {mobiusVertex a, mobiusVertex b} := by
  ext x
  change (x ≠ mobiusVertex w ∧
      ({mobiusVertex w, x} : Finset (Fin 5 → ℝ)) ∈
        (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).faces) ↔
      (x = mobiusVertex a ∨ x = mobiusVertex b)
  rw [pair_mem_geometricLink_mobiusComplex_iff]
  constructor
  · rintro ⟨hx, c, rfl, hvw, hvc, hi⟩
    exact ((ht c).mp ⟨hvw, hvc, fun h => hx (congrArg mobiusVertex h), hi⟩).imp
      (congrArg mobiusVertex) (congrArg mobiusVertex)
  · rintro (rfl | rfl)
    · obtain ⟨hvw, hva, haw, hi⟩ := (ht a).mpr (Or.inl rfl)
      exact ⟨fun h => haw (mobiusVertex_injective h), a, rfl, hvw, hva, hi⟩
    · obtain ⟨hvw, hvb, hbw, hi⟩ := (ht b).mpr (Or.inr rfl)
      exact ⟨fun h => hbw (mobiusVertex_injective h), b, rfl, hvw, hvb, hi⟩

theorem isCombinatorialManifoldWithBoundary_one_geometricLink_mobiusComplex (v : Fin 5) :
    IsCombinatorialManifoldWithBoundary 1
      (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}) := by
  refine (isCombinatorialManifoldWithBoundary_one_iff _).mpr ⟨?_, ?_⟩
  · intro s hs
    rw [SimplicialComplex.mem_geometricLink_singleton] at hs
    obtain ⟨-, i, hsub⟩ := mem_mobiusComplex_faces_iff.mp hs.2.2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hs.2.1, mobiusTri_card] at hcard
    exact Nat.le_of_succ_le_succ hcard
  · intro x hx
    rw [singleton_mem_geometricLink_mobiusComplex_iff] at hx
    obtain ⟨c, rfl, hvc, -⟩ := hx
    rcases fin5_eq_shift_of_ne v c hvc with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨mobiusVertex (v + 2), mobiusVertex (v + 4),
        mobiusVertex_ne (fin5_add_two_ne_add_four v),
        geometricLink_mobiusComplex_neighborSet_eq_pair v (v + 1) (v + 2) (v + 4)
          (mobiusLinkNbr_succ v)⟩
    · exact Or.inl ⟨mobiusVertex (v + 1),
        geometricLink_mobiusComplex_neighborSet_eq_singleton v (v + 2) (v + 1)
          (mobiusLinkNbr_add_two v)⟩
    · exact Or.inl ⟨mobiusVertex (v + 4),
        geometricLink_mobiusComplex_neighborSet_eq_singleton v (v + 3) (v + 4)
          (mobiusLinkNbr_add_three v)⟩
    · exact Or.inr ⟨mobiusVertex (v + 1), mobiusVertex (v + 3),
        mobiusVertex_ne (fin5_succ_ne_add_three v),
        geometricLink_mobiusComplex_neighborSet_eq_pair v (v + 4) (v + 1) (v + 3)
          (mobiusLinkNbr_add_four v)⟩

theorem edgeGraph_geometricLink_mobiusComplex_adj {v a b : Fin 5} (hva : v ≠ a) (hvb : v ≠ b)
    (hab : a ≠ b) (hi : ∃ i, v ∈ mobiusTriIdx i ∧ a ∈ mobiusTriIdx i ∧ b ∈ mobiusTriIdx i) :
    (SimplicialComplex.edgeGraph
        (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v})).Adj
      ⟨mobiusVertex a, mobiusVertex_mem_geometricLink_vertices hva⟩
      ⟨mobiusVertex b, mobiusVertex_mem_geometricLink_vertices hvb⟩ :=
  ⟨fun h => hab (mobiusVertex_injective (congrArg Subtype.val h)),
    (pair_mem_geometricLink_mobiusComplex_iff v a (mobiusVertex b)).mpr
      ⟨b, rfl, hva, hvb, hi⟩⟩

theorem reachable_geometricLink_mobiusComplex (v : Fin 5)
    (p : (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).vertices) :
    (SimplicialComplex.edgeGraph
        (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v})).Reachable p
      ⟨mobiusVertex (v + 1), mobiusVertex_mem_geometricLink_vertices (fin5_ne_succ v)⟩ := by
  obtain ⟨x, hx⟩ := p
  have hx' : ({x} : Finset (Fin 5 → ℝ)) ∈
      (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).faces := hx
  rw [singleton_mem_geometricLink_mobiusComplex_iff] at hx'
  obtain ⟨c, rfl, hvc, -⟩ := hx'
  rcases fin5_eq_shift_of_ne v c hvc with rfl | rfl | rfl | rfl
  · exact SimpleGraph.Reachable.rfl
  · exact (edgeGraph_geometricLink_mobiusComplex_adj (fin5_ne_add_two v) (fin5_ne_succ v)
      (fin5_add_two_ne_succ v) (mobiusTriIdx_triple_add_two v)).reachable
  · exact ((edgeGraph_geometricLink_mobiusComplex_adj (fin5_ne_add_three v) (fin5_ne_add_four v)
      (fin5_add_three_ne_add_four v) (mobiusTriIdx_triple_add_three v)).reachable).trans
      (edgeGraph_geometricLink_mobiusComplex_adj (fin5_ne_add_four v) (fin5_ne_succ v)
        (fin5_add_four_ne_succ v) (mobiusTriIdx_triple_add_four v)).reachable
  · exact (edgeGraph_geometricLink_mobiusComplex_adj (fin5_ne_add_four v) (fin5_ne_succ v)
      (fin5_add_four_ne_succ v) (mobiusTriIdx_triple_add_four v)).reachable

theorem edgeGraph_geometricLink_mobiusComplex_connected (v : Fin 5) :
    (SimplicialComplex.edgeGraph
      (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v})).Connected := by
  let _ : Nonempty (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).vertices :=
    ⟨⟨mobiusVertex (v + 1), mobiusVertex_mem_geometricLink_vertices (fin5_ne_succ v)⟩⟩
  constructor
  intro p q
  exact (reachable_geometricLink_mobiusComplex v p).trans
    (reachable_geometricLink_mobiusComplex v q).symm

theorem exists_degree_one_edgeGraph_geometricLink_mobiusComplex (v : Fin 5) :
    ∃ p, ((SimplicialComplex.edgeGraph
        (SimplicialComplex.geometricLink mobiusComplex
          {mobiusVertex v})).neighborSet p).ncard = 1 := by
  refine ⟨⟨mobiusVertex (v + 2), mobiusVertex_mem_geometricLink_vertices (fin5_ne_add_two v)⟩, ?_⟩
  rw [SimplicialComplex.ncard_neighborSet_edgeGraph]
  change {x : Fin 5 → ℝ | x ≠ mobiusVertex (v + 2) ∧
      ({mobiusVertex (v + 2), x} : Finset (Fin 5 → ℝ)) ∈
        (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).faces}.ncard = 1
  rw [geometricLink_mobiusComplex_neighborSet_eq_singleton v (v + 2) (v + 1)
    (mobiusLinkNbr_add_two v)]
  exact Set.ncard_singleton _

theorem isPLBall_one_geometricLink_mobiusComplex (v : Fin 5) :
    IsPLBall 1 (SimplicialComplex.geometricLink mobiusComplex {mobiusVertex v}).space :=
  isPLBall_one_of_edgeGraph_connected_of_exists_degree_one _
    (isCombinatorialManifoldWithBoundary_one_geometricLink_mobiusComplex v)
    (edgeGraph_geometricLink_mobiusComplex_connected v)
    (exists_degree_one_edgeGraph_geometricLink_mobiusComplex v)

theorem isCombinatorialManifoldWithBoundary_mobiusComplex :
    IsCombinatorialManifoldWithBoundary 2 mobiusComplex := by
  intro x hx
  obtain ⟨-, i, hsub⟩ := mem_mobiusComplex_faces_iff.mp hx
  rw [Finset.singleton_subset_iff] at hsub
  obtain ⟨c, -, rfl⟩ := exists_eq_mobiusVertex_of_mem_mobiusTri hsub
  exact Or.inr (isPLBall_one_geometricLink_mobiusComplex c)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MobiusManifold.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MobiusSquareMap.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable section

private theorem triangleIndex_injective (i : Fin 5) :
    Function.Injective (fun j : Fin 3 => i + j.castLE (by decide : 3 ≤ 5)) := by
  intro j k h
  have h' : j.castLE (by decide : 3 ≤ 5) = k.castLE (by decide : 3 ≤ 5) :=
    add_left_cancel h
  exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h')

private theorem triangleIndex_mem (i : Fin 5) (j : Fin 3) :
    i + j.castLE (by decide : 3 ≤ 5) ∈ mobiusTriIdx i := by
  revert i j
  decide

private theorem exists_triangleIndex (i v : Fin 5) (hv : v ∈ mobiusTriIdx i) :
    ∃ j : Fin 3, i + j.castLE (by decide : 3 ≤ 5) = v := by
  revert i v
  decide

theorem exists_isPLHomeomorphOn_mobiusSquareTriangle_affine (i : Fin 5) :
    ∃ A : (Fin 5 → ℝ) →ᵃ[ℝ] (ℝ × ℝ),
      IsPLHomeomorphOn A (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)))
        (mobiusSquareTriangle i) ∧
      ∀ j : Fin 3, A (mobiusVertex (i + j.castLE (by decide : 3 ≤ 5))) =
        mobiusSquareTriangleVertex i j := by
  classical
  let e₀ : Fin 3 ≃ mobiusTri i := Equiv.ofBijective
    (fun j => ⟨mobiusVertex (i + j.castLE (by decide : 3 ≤ 5)),
      mobiusVertex_mem_mobiusTri (triangleIndex_mem i j)⟩) (by
      constructor
      · intro j k h
        exact triangleIndex_injective i (mobiusVertex_injective (congrArg Subtype.val h))
      · rintro ⟨v, hv⟩
        obtain ⟨k, hk, rfl⟩ := exists_eq_mobiusVertex_of_mem_mobiusTri hv
        obtain ⟨j, hj⟩ := exists_triangleIndex i k hk
        exact ⟨j, Subtype.ext (congrArg mobiusVertex hj)⟩)
  let t : Finset (ℝ × ℝ) := Finset.univ.image (mobiusSquareTriangleVertex i)
  let e₁ : Fin 3 ≃ t := Equiv.ofBijective
    (fun j => ⟨mobiusSquareTriangleVertex i j,
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩) (by
      constructor
      · intro j k h
        exact (mobiusSquareTriangleVertex_affineIndependent i).injective
          (congrArg Subtype.val h)
      · rintro ⟨v, hv⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨j, rfl⟩)
  have ht : AffineIndependent ℝ ((↑) : t → ℝ × ℝ) :=
    (affineIndependent_equiv e₁).mp (mobiusSquareTriangleVertex_affineIndependent i)
  obtain ⟨A, hA, hAv⟩ := exists_isPLHomeomorphOn_affine_of_equiv
    (mobiusComplex.indep (mobiusTri_mem_faces i)) ht (e₀.symm.trans e₁)
  have htset : (t : Set (ℝ × ℝ)) = range (mobiusSquareTriangleVertex i) := by
    simp [t]
  refine ⟨A, ?_, ?_⟩
  · simpa only [htset, mobiusSquareTriangle] using hA
  · intro j
    have h := hAv (e₀ j)
    change A (mobiusVertex (i + j.castLE (by decide : 3 ≤ 5))) =
      (e₁ (e₀.symm (e₀ j)) : ℝ × ℝ) at h
    rw [Equiv.symm_apply_apply] at h
    exact h.trans (show (e₁ j : ℝ × ℝ) = mobiusSquareTriangleVertex i j from rfl)

def mobiusSquareChart (i : Fin 5) : (Fin 5 → ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  (exists_isPLHomeomorphOn_mobiusSquareTriangle_affine i).choose

theorem isPLHomeomorphOn_mobiusSquareChart (i : Fin 5) :
    IsPLHomeomorphOn (mobiusSquareChart i)
      (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ))) (mobiusSquareTriangle i) :=
  (exists_isPLHomeomorphOn_mobiusSquareTriangle_affine i).choose_spec.1

theorem mobiusSquareChart_apply (i : Fin 5) (j : Fin 3) :
    mobiusSquareChart i (mobiusVertex (i + j.castLE (by decide : 3 ≤ 5))) =
      mobiusSquareTriangleVertex i j :=
  (exists_isPLHomeomorphOn_mobiusSquareTriangle_affine i).choose_spec.2 j

private theorem affine_eqOn_mobiusTri_inter {F : Type*}
    [AddCommGroup F] [Module ℝ F] {i j : Fin 5} {A B : (Fin 5 → ℝ) →ᵃ[ℝ] F}
    (h : ∀ v ∈ mobiusTriIdx i, v ∈ mobiusTriIdx j →
      A (mobiusVertex v) = B (mobiusVertex v)) :
    EqOn A B (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
      convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) := by
  rw [mobiusComplex.convexHull_inter_convexHull
    (mobiusTri_mem_faces i) (mobiusTri_mem_faces j)]
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro x ⟨hi, hj⟩
  obtain ⟨v, hv, rfl⟩ := exists_eq_mobiusVertex_of_mem_mobiusTri hi
  exact h v hv ((mobiusVertex_mem_mobiusTri_iff j v).mp hj)

private theorem triangleIndex_near_cases (i j v : Fin 5)
    (hle : i.val ≤ j.val) (hgap : j.val ≤ i.val + 2) (hne : i ≠ j)
    (hv : v ∈ mobiusTriIdx i) (hw : v ∈ mobiusTriIdx j) :
    (i = 0 ∧ j = 1 ∧ v = 1) ∨ (i = 0 ∧ j = 1 ∧ v = 2) ∨
    (i = 0 ∧ j = 2 ∧ v = 2) ∨ (i = 1 ∧ j = 2 ∧ v = 2) ∨
    (i = 1 ∧ j = 2 ∧ v = 3) ∨ (i = 1 ∧ j = 3 ∧ v = 3) ∨
    (i = 2 ∧ j = 3 ∧ v = 3) ∨ (i = 2 ∧ j = 3 ∧ v = 4) ∨
    (i = 2 ∧ j = 4 ∧ v = 4) ∨ (i = 3 ∧ j = 4 ∧ v = 4) ∨
    (i = 3 ∧ j = 4 ∧ v = 0) := by
  revert i j v
  decide

private theorem triangleIndex_wrap_cases (i j v : Fin 5)
    (hpair : (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4))
    (hv : v ∈ mobiusTriIdx i) (hw : v ∈ mobiusTriIdx j) :
    (i = 0 ∧ j = 3 ∧ v = 0) ∨ (i = 0 ∧ j = 4 ∧ v = 0) ∨
    (i = 0 ∧ j = 4 ∧ v = 1) ∨ (i = 1 ∧ j = 4 ∧ v = 1) := by
  revert i j v
  decide
private theorem mobiusSquareChart_eqOn_inter_of_near {i j : Fin 5}
    (hle : i.val ≤ j.val) (hgap : j.val ≤ i.val + 2) :
    EqOn (mobiusSquareChart i) (mobiusSquareChart j)
      (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
        convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) := by
  by_cases heq : i = j
  · subst j
    intro x hx
    rfl
  have h01 : mobiusSquareChart 0 (mobiusVertex 1) = (1, 0) :=
    mobiusSquareChart_apply 0 1
  have h02 : mobiusSquareChart 0 (mobiusVertex 2) = (0, 1 / 4) :=
    mobiusSquareChart_apply 0 2
  have h10 : mobiusSquareChart 1 (mobiusVertex 1) = (1, 0) :=
    mobiusSquareChart_apply 1 0
  have h11 : mobiusSquareChart 1 (mobiusVertex 2) = (0, 1 / 4) :=
    mobiusSquareChart_apply 1 1
  have h12 : mobiusSquareChart 1 (mobiusVertex 3) = (1, 1 / 2) :=
    mobiusSquareChart_apply 1 2
  have h20 : mobiusSquareChart 2 (mobiusVertex 2) = (0, 1 / 4) :=
    mobiusSquareChart_apply 2 0
  have h21 : mobiusSquareChart 2 (mobiusVertex 3) = (1, 1 / 2) :=
    mobiusSquareChart_apply 2 1
  have h22 : mobiusSquareChart 2 (mobiusVertex 4) = (0, 3 / 4) :=
    mobiusSquareChart_apply 2 2
  have h30 : mobiusSquareChart 3 (mobiusVertex 3) = (1, 1 / 2) :=
    mobiusSquareChart_apply 3 0
  have h31 : mobiusSquareChart 3 (mobiusVertex 4) = (0, 3 / 4) :=
    mobiusSquareChart_apply 3 1
  have h32 : mobiusSquareChart 3 (mobiusVertex 0) = (1, 1) :=
    mobiusSquareChart_apply 3 2
  have h40 : mobiusSquareChart 4 (mobiusVertex 4) = (0, 3 / 4) :=
    mobiusSquareChart_apply 4 0
  have h41 : mobiusSquareChart 4 (mobiusVertex 0) = (1, 1) :=
    mobiusSquareChart_apply 4 1
  apply affine_eqOn_mobiusTri_inter
  intro v hv hw
  rcases triangleIndex_near_cases i j v hle hgap heq hv hw with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact h01.trans h10.symm
  · exact h02.trans h11.symm
  · exact h02.trans h20.symm
  · exact h11.trans h20.symm
  · exact h12.trans h21.symm
  · exact h12.trans h30.symm
  · exact h21.trans h30.symm
  · exact h22.trans h31.symm
  · exact h22.trans h40.symm
  · exact h31.trans h40.symm
  · exact h32.trans h41.symm

private def squareFlip : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
  AffineMap.const ℝ (ℝ × ℝ) (1, 1) - AffineMap.id ℝ (ℝ × ℝ)

private theorem mobiusSquareChart_eqOn_inter_of_wrap {i j : Fin 5}
    (hpair : (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4)) :
    EqOn (mobiusSquareChart j) (squareFlip.comp (mobiusSquareChart i))
      (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
        convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) := by
  have h00 : mobiusSquareChart 0 (mobiusVertex 0) = (0, 0) :=
    mobiusSquareChart_apply 0 0
  have h01 : mobiusSquareChart 0 (mobiusVertex 1) = (1, 0) :=
    mobiusSquareChart_apply 0 1
  have h10 : mobiusSquareChart 1 (mobiusVertex 1) = (1, 0) :=
    mobiusSquareChart_apply 1 0
  have h32 : mobiusSquareChart 3 (mobiusVertex 0) = (1, 1) :=
    mobiusSquareChart_apply 3 2
  have h41 : mobiusSquareChart 4 (mobiusVertex 0) = (1, 1) :=
    mobiusSquareChart_apply 4 1
  have h42 : mobiusSquareChart 4 (mobiusVertex 1) = (0, 1) :=
    mobiusSquareChart_apply 4 2
  apply affine_eqOn_mobiusTri_inter
  intro v hv hw
  rcases triangleIndex_wrap_cases i j v hpair hv hw with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · change mobiusSquareChart 3 (mobiusVertex 0) = squareFlip (mobiusSquareChart 0 (mobiusVertex 0))
    rw [h32, h00]
    simp [squareFlip]
  · change mobiusSquareChart 4 (mobiusVertex 0) = squareFlip (mobiusSquareChart 0 (mobiusVertex 0))
    rw [h41, h00]
    simp [squareFlip]
  · change mobiusSquareChart 4 (mobiusVertex 1) = squareFlip (mobiusSquareChart 0 (mobiusVertex 1))
    rw [h42, h01]
    simp [squareFlip]
  · change mobiusSquareChart 4 (mobiusVertex 1) = squareFlip (mobiusSquareChart 1 (mobiusVertex 1))
    rw [h42, h10]
    simp [squareFlip]

private theorem mobiusSquareChart_snd_eq_zero_of_wrap {i j : Fin 5}
    (hpair : (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4))
    {x : Fin 5 → ℝ} (hx : x ∈ convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
      convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) :
    (mobiusSquareChart i x).2 = 0 := by
  have h00 : mobiusSquareChart 0 (mobiusVertex 0) = (0, 0) :=
    mobiusSquareChart_apply 0 0
  have h01 : mobiusSquareChart 0 (mobiusVertex 1) = (1, 0) :=
    mobiusSquareChart_apply 0 1
  have h10 : mobiusSquareChart 1 (mobiusVertex 1) = (1, 0) :=
    mobiusSquareChart_apply 1 0
  have hz : EqOn ((LinearMap.snd ℝ ℝ ℝ).toAffineMap.comp (mobiusSquareChart i))
      (AffineMap.const ℝ (Fin 5 → ℝ) 0)
      (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
        convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) := by
    apply affine_eqOn_mobiusTri_inter
    intro v hv hw
    rcases triangleIndex_wrap_cases i j v hpair hv hw with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact congrArg Prod.snd h00
    · exact congrArg Prod.snd h00
    · exact congrArg Prod.snd h01
    · exact congrArg Prod.snd h10
  exact hz hx

theorem mobiusSquareChart_comp_eqOn_inter {F : Type*} (g : ℝ × ℝ → F)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, g (s, 1) = g (1 - s, 0)) (i j : Fin 5) :
    EqOn (g ∘ mobiusSquareChart i) (g ∘ mobiusSquareChart j)
      (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
        convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) := by
  wlog hij : i.val ≤ j.val generalizing i j
  · intro x hx
    exact (this j i (le_of_not_ge hij) ⟨hx.2, hx.1⟩).symm
  by_cases hnear : j.val ≤ i.val + 2
  · intro x hx
    exact congrArg g (mobiusSquareChart_eqOn_inter_of_near hij hnear hx)
  have hpair : (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 4) := by
    revert i j
    decide
  intro x hx
  have heq := mobiusSquareChart_eqOn_inter_of_wrap hpair hx
  have hy := mobiusSquareChart_snd_eq_zero_of_wrap hpair hx
  have hsq := mobiusSquareTriangle_subset_square i
    ((isPLHomeomorphOn_mobiusSquareChart i).bijOn.mapsTo hx.1)
  have hs : 1 - (mobiusSquareChart i x).1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hsq.1.2], by linarith [hsq.1.1]⟩
  have hjshape : mobiusSquareChart j x = (1 - (mobiusSquareChart i x).1, 1) := by
    rw [heq]
    change (1 - (mobiusSquareChart i x).1, 1 - (mobiusSquareChart i x).2) = _
    rw [hy, sub_zero]
  change g (mobiusSquareChart i x) = g (mobiusSquareChart j x)
  calc
    g (mobiusSquareChart i x) = g ((mobiusSquareChart i x).1, 0) :=
      congrArg g (Prod.ext rfl hy)
    _ = g (1 - (mobiusSquareChart i x).1, 1) := by
      simpa only [sub_sub_cancel] using (hseam _ hs).symm
    _ = g (mobiusSquareChart j x) := congrArg g hjshape.symm

private theorem index_le_one_of_mem_mobiusSquareTriangle_of_snd_eq_zero
    {i : Fin 5} {x : ℝ × ℝ} (hx : x ∈ mobiusSquareTriangle i) (hzero : x.2 = 0) :
    i.val ≤ 1 := by
  fin_cases i
  · decide
  · decide
  · obtain ⟨hx₀, hx₁, hx₂⟩ := (mem_mobiusSquareTriangle_two_iff x).mp hx
    linarith
  · obtain ⟨hx₀, hx₁, hx₂⟩ := (mem_mobiusSquareTriangle_three_iff x).mp hx
    linarith
  · obtain ⟨hx₀, hx₁, hx₂⟩ := (mem_mobiusSquareTriangle_four_iff x).mp hx
    linarith

private theorem three_le_index_of_mem_mobiusSquareTriangle_of_snd_eq_one
    {i : Fin 5} {x : ℝ × ℝ} (hx : x ∈ mobiusSquareTriangle i) (hone : x.2 = 1) :
    3 ≤ i.val := by
  fin_cases i
  · obtain ⟨hx₀, hx₁, hx₂⟩ := (mem_mobiusSquareTriangle_zero_iff x).mp hx
    linarith
  · obtain ⟨hx₀, hx₁, hx₂⟩ := (mem_mobiusSquareTriangle_one_iff x).mp hx
    linarith
  · obtain ⟨hx₀, hx₁, hx₂⟩ := (mem_mobiusSquareTriangle_two_iff x).mp hx
    linarith
  · decide
  · decide

theorem injOn_mobiusSquareTriangle {F : Type*} {g : ℝ × ℝ → F}
    (hfiber : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g x = g y →
        x = y ∨ (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = 1 - y.1) ∨
          (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = 1 - y.1)) (i : Fin 5) :
    InjOn g (mobiusSquareTriangle i) := by
  intro x hx y hy hxy
  rcases hfiber x (mobiusSquareTriangle_subset_square i hx)
    y (mobiusSquareTriangle_subset_square i hy) hxy with h | ⟨hx₀, hy₁, -⟩ | ⟨hx₁, hy₀, -⟩
  · exact h
  · have hi₀ := index_le_one_of_mem_mobiusSquareTriangle_of_snd_eq_zero hx hx₀
    have hi₁ := three_le_index_of_mem_mobiusSquareTriangle_of_snd_eq_one hy hy₁
    omega
  · have hi₁ := three_le_index_of_mem_mobiusSquareTriangle_of_snd_eq_one hx hx₁
    have hi₀ := index_le_one_of_mem_mobiusSquareTriangle_of_snd_eq_zero hy hy₀
    omega

theorem isPLHomeomorphOn_comp_mobiusSquareChart {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : ℝ × ℝ → F} (hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hfiber : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g x = g y →
        x = y ∨ (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = 1 - y.1) ∨
          (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = 1 - y.1)) (i : Fin 5) :
    IsPLHomeomorphOn (g ∘ mobiusSquareChart i)
      (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ))) (g '' mobiusSquareTriangle i) := by
  have hA := isPLHomeomorphOn_mobiusSquareChart i
  have hP := isPolyhedron_convexHull_of_affineIndependent (mobiusTri i)
    (mobiusComplex.indep (mobiusTri_mem_faces i))
  have hT : IsPolyhedron (mobiusSquareTriangle i) := by
    rw [← hA.image_eq]
    exact hP.image_of_isPiecewiseAffineOn hA.isPiecewiseAffineOn hA.bijOn.injOn
  exact hA.trans (isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hT
    (hg.mono_of_isPolyhedron hT (mobiusSquareTriangle_subset_square i))
    (injOn_mobiusSquareTriangle hfiber i).bijOn_image)

private theorem mobiusSquareChart_image_inter_indices (i j : Fin 5) :
    mobiusSquareChart i '' (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
      convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) =
      convexHull ℝ ((fun v => mobiusSquareChart i (mobiusVertex v)) ''
        ((mobiusTriIdx i ∩ mobiusTriIdx j : Finset (Fin 5)) : Set (Fin 5))) := by
  rw [mobiusComplex.convexHull_inter_convexHull
    (mobiusTri_mem_faces i) (mobiusTri_mem_faces j),
    (mobiusSquareChart i).image_convexHull]
  have hvertices : (mobiusTri i : Set (Fin 5 → ℝ)) ∩ (mobiusTri j : Set (Fin 5 → ℝ)) =
      mobiusVertex '' ((mobiusTriIdx i ∩ mobiusTriIdx j : Finset (Fin 5)) : Set (Fin 5)) := by
    simp only [Finset.coe_inter, image_inter mobiusVertex_injective, mobiusTri, Finset.coe_image]
  rw [hvertices, image_image]

private theorem mobiusSquareChart_image_inter_of_near {i j : Fin 5}
    (hle : i.val ≤ j.val) (hgap : j.val ≤ i.val + 2) :
    mobiusSquareChart i '' (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
      convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) =
      mobiusSquareTriangle i ∩ mobiusSquareTriangle j := by
  by_cases heq : i = j
  · subst j
    simpa only [inter_self] using (isPLHomeomorphOn_mobiusSquareChart i).image_eq
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨
      (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
    revert i j
    decide
  have h01 : mobiusSquareChart 0 (mobiusVertex 1) = mobiusSquareVertex 1 :=
    mobiusSquareChart_apply 0 1
  have h02 : mobiusSquareChart 0 (mobiusVertex 2) = mobiusSquareVertex 2 :=
    mobiusSquareChart_apply 0 2
  have h11 : mobiusSquareChart 1 (mobiusVertex 2) = mobiusSquareVertex 2 :=
    mobiusSquareChart_apply 1 1
  have h12 : mobiusSquareChart 1 (mobiusVertex 3) = mobiusSquareVertex 3 :=
    mobiusSquareChart_apply 1 2
  have h21 : mobiusSquareChart 2 (mobiusVertex 3) = mobiusSquareVertex 3 :=
    mobiusSquareChart_apply 2 1
  have h22 : mobiusSquareChart 2 (mobiusVertex 4) = mobiusSquareVertex 4 :=
    mobiusSquareChart_apply 2 2
  have h31 : mobiusSquareChart 3 (mobiusVertex 4) = mobiusSquareVertex 4 :=
    mobiusSquareChart_apply 3 1
  have h32 : mobiusSquareChart 3 (mobiusVertex 0) = mobiusSquareVertex 5 :=
    mobiusSquareChart_apply 3 2
  rw [mobiusSquareChart_image_inter_indices]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show mobiusTriIdx 0 ∩ mobiusTriIdx 1 = {1, 2} by decide]
    simp only [Finset.coe_pair, image_pair, h01, h02, convexHull_pair,
      mobiusSquareTriangle_zero_inter_one]
  · rw [show mobiusTriIdx 0 ∩ mobiusTriIdx 2 = {2} by decide]
    simp only [Finset.coe_singleton, image_singleton, h02, convexHull_singleton,
      mobiusSquareTriangle_zero_inter_two]
  · rw [show mobiusTriIdx 1 ∩ mobiusTriIdx 2 = {2, 3} by decide]
    simp only [Finset.coe_pair, image_pair, h11, h12, convexHull_pair,
      mobiusSquareTriangle_one_inter_two]
  · rw [show mobiusTriIdx 1 ∩ mobiusTriIdx 3 = {3} by decide]
    simp only [Finset.coe_singleton, image_singleton, h12, convexHull_singleton,
      mobiusSquareTriangle_one_inter_three]
  · rw [show mobiusTriIdx 2 ∩ mobiusTriIdx 3 = {3, 4} by decide]
    simp only [Finset.coe_pair, image_pair, h21, h22, convexHull_pair,
      mobiusSquareTriangle_two_inter_three]
  · rw [show mobiusTriIdx 2 ∩ mobiusTriIdx 4 = {4} by decide]
    simp only [Finset.coe_singleton, image_singleton, h22, convexHull_singleton,
      mobiusSquareTriangle_two_inter_four]
  · rw [show mobiusTriIdx 3 ∩ mobiusTriIdx 4 = {4, 0} by decide]
    simp only [Finset.coe_pair, image_pair, h31, h32, convexHull_pair,
      mobiusSquareTriangle_three_inter_four]

private theorem mobiusSquareChart_zero_image_inter_three :
    mobiusSquareChart 0 '' (convexHull ℝ (mobiusTri 0 : Set (Fin 5 → ℝ)) ∩
      convexHull ℝ (mobiusTri 3 : Set (Fin 5 → ℝ))) =
      {mobiusSquareVertex 0} := by
  have h0 : mobiusSquareChart 0 (mobiusVertex 0) = mobiusSquareVertex 0 :=
    mobiusSquareChart_apply 0 0
  rw [mobiusSquareChart_image_inter_indices,
    show mobiusTriIdx 0 ∩ mobiusTriIdx 3 = {0} by decide]
  simp only [Finset.coe_singleton, image_singleton, h0, convexHull_singleton]

private theorem mobiusSquareChart_zero_image_inter_four :
    mobiusSquareChart 0 '' (convexHull ℝ (mobiusTri 0 : Set (Fin 5 → ℝ)) ∩
      convexHull ℝ (mobiusTri 4 : Set (Fin 5 → ℝ))) =
      segment ℝ (mobiusSquareVertex 0) (mobiusSquareVertex 1) := by
  have h0 : mobiusSquareChart 0 (mobiusVertex 0) = mobiusSquareVertex 0 :=
    mobiusSquareChart_apply 0 0
  have h1 : mobiusSquareChart 0 (mobiusVertex 1) = mobiusSquareVertex 1 :=
    mobiusSquareChart_apply 0 1
  rw [mobiusSquareChart_image_inter_indices,
    show mobiusTriIdx 0 ∩ mobiusTriIdx 4 = {0, 1} by decide]
  simp only [Finset.coe_pair, image_pair, h0, h1, convexHull_pair]

private theorem mobiusSquareChart_one_image_inter_four :
    mobiusSquareChart 1 '' (convexHull ℝ (mobiusTri 1 : Set (Fin 5 → ℝ)) ∩
      convexHull ℝ (mobiusTri 4 : Set (Fin 5 → ℝ))) =
      {mobiusSquareVertex 1} := by
  have h0 : mobiusSquareChart 1 (mobiusVertex 1) = mobiusSquareVertex 1 :=
    mobiusSquareChart_apply 1 0
  rw [mobiusSquareChart_image_inter_indices,
    show mobiusTriIdx 1 ∩ mobiusTriIdx 4 = {1} by decide]
  simp only [Finset.coe_singleton, image_singleton, h0, convexHull_singleton]

private theorem mem_mobiusSquareTriangle_flip_cases {i j : Fin 5} {x y : ℝ × ℝ}
    (hx : x ∈ mobiusSquareTriangle i) (hy : y ∈ mobiusSquareTriangle j)
    (hx₀ : x.2 = 0) (hy₁ : y.2 = 1) (hxy : x.1 = 1 - y.1) :
    (i = 0 ∧ j = 3 ∧ x = mobiusSquareVertex 0) ∨
      (i = 0 ∧ j = 4 ∧ x ∈ segment ℝ (mobiusSquareVertex 0) (mobiusSquareVertex 1)) ∨
        (i = 1 ∧ j = 4 ∧ x = mobiusSquareVertex 1) := by
  have hi := index_le_one_of_mem_mobiusSquareTriangle_of_snd_eq_zero hx hx₀
  have hj := three_le_index_of_mem_mobiusSquareTriangle_of_snd_eq_one hy hy₁
  have hindices : ∀ a b : Fin 5, a.val ≤ 1 → 3 ≤ b.val →
      (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4) := by
    decide
  rcases hindices i j hi hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hy₀, hy₂, hy₃⟩ := (mem_mobiusSquareTriangle_three_iff y).mp hy
    refine Or.inl ⟨rfl, rfl, ?_⟩
    ext <;> dsimp [mobiusSquareVertex] <;> linarith
  · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    rw [segment_eq_image_lineMap]
    refine ⟨x.1, (mobiusSquareTriangle_subset_square 0 hx).1, ?_⟩
    ext <;> dsimp [mobiusSquareVertex, AffineMap.lineMap_apply] <;> linarith
  · obtain ⟨hu₀, hu₁, hu₂⟩ := (mem_mobiusSquareTriangle_one_iff x).mp hx
    obtain ⟨hv₀, hv₁, hv₂⟩ := (mem_mobiusSquareTriangle_three_iff y).mp hy
    linarith
  · obtain ⟨hu₀, hu₁, hu₂⟩ := (mem_mobiusSquareTriangle_one_iff x).mp hx
    refine Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)
    ext <;> dsimp [mobiusSquareVertex] <;> linarith

theorem mobiusSquareChart_comp_image_inter {F : Type*} (g : ℝ × ℝ → F)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, g (s, 1) = g (1 - s, 0))
    (hfiber : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g x = g y →
        x = y ∨ (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = 1 - y.1) ∨
          (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = 1 - y.1)) (i j : Fin 5) :
    (g ∘ mobiusSquareChart i) '' (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
      convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) =
      g '' mobiusSquareTriangle i ∩ g '' mobiusSquareTriangle j := by
  wlog hij : i.val ≤ j.val generalizing i j
  · calc
      (g ∘ mobiusSquareChart i) '' (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
          convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) =
          (g ∘ mobiusSquareChart j) '' (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
            convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) :=
        (mobiusSquareChart_comp_eqOn_inter g hseam i j).image_eq
      _ = (g ∘ mobiusSquareChart j) '' (convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ)) ∩
          convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ))) := by rw [inter_comm]
      _ = g '' mobiusSquareTriangle j ∩ g '' mobiusSquareTriangle i :=
        this j i (le_of_not_ge hij)
      _ = g '' mobiusSquareTriangle i ∩ g '' mobiusSquareTriangle j := inter_comm _ _
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨mobiusSquareChart i x,
      (isPLHomeomorphOn_mobiusSquareChart i).bijOn.mapsTo hx.1, rfl⟩,
      ⟨mobiusSquareChart j x,
        (isPLHomeomorphOn_mobiusSquareChart j).bijOn.mapsTo hx.2, ?_⟩⟩
    exact (mobiusSquareChart_comp_eqOn_inter g hseam i j hx).symm
  · rintro y ⟨⟨u, hu, huy⟩, ⟨v, hv, hvy⟩⟩
    have huv : g u = g v := huy.trans hvy.symm
    have huimage : u ∈ mobiusSquareChart i ''
        (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ)) ∩
          convexHull ℝ (mobiusTri j : Set (Fin 5 → ℝ))) := by
      rcases hfiber u (mobiusSquareTriangle_subset_square i hu)
        v (mobiusSquareTriangle_subset_square j hv) huv with
        heq | ⟨hu₀, hv₁, huv₁⟩ | ⟨hu₁, hv₀, -⟩
      · subst v
        by_cases hnear : j.val ≤ i.val + 2
        · rw [mobiusSquareChart_image_inter_of_near hij hnear]
          exact ⟨hu, hv⟩
        · have hindices : ∀ a b : Fin 5, a.val ≤ b.val → ¬ b.val ≤ a.val + 2 →
              (a = 0 ∧ b = 3) ∨ (a = 0 ∧ b = 4) ∨ (a = 1 ∧ b = 4) := by
            decide
          have hbad : u ∈ mobiusSquareTriangle i ∩ mobiusSquareTriangle j := ⟨hu, hv⟩
          rcases hindices i j hij hnear with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [mobiusSquareTriangle_zero_inter_three] at hbad
            exact hbad.elim
          · rw [mobiusSquareTriangle_zero_inter_four] at hbad
            exact hbad.elim
          · rw [mobiusSquareTriangle_one_inter_four] at hbad
            exact hbad.elim
      · rcases mem_mobiusSquareTriangle_flip_cases hu hv hu₀ hv₁ huv₁ with
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hsegment⟩ | ⟨rfl, rfl, rfl⟩
        · rw [mobiusSquareChart_zero_image_inter_three]
          exact mem_singleton _
        · rw [mobiusSquareChart_zero_image_inter_four]
          exact hsegment
        · rw [mobiusSquareChart_one_image_inter_four]
          exact mem_singleton _
      · have hi := three_le_index_of_mem_mobiusSquareTriangle_of_snd_eq_one hu hu₁
        have hj := index_le_one_of_mem_mobiusSquareTriangle_of_snd_eq_zero hv hv₀
        omega
    obtain ⟨x, hx, hxu⟩ := huimage
    exact ⟨x, hx, (congrArg g hxu).trans huy⟩

theorem exists_isPLHomeomorphOn_mobiusComplex_of_square {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : ℝ × ℝ → F} (hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, g (s, 1) = g (1 - s, 0))
    (hfiber : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g x = g y →
        x = y ∨ (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = 1 - y.1) ∨
          (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = 1 - y.1)) :
    ∃ f : (Fin 5 → ℝ) → F,
      IsPLHomeomorphOn f mobiusComplex.space (g '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  have hP (i : Fin 5) : IsPolyhedron (convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ))) :=
    isPolyhedron_convexHull_of_affineIndependent (mobiusTri i)
      (mobiusComplex.indep (mobiusTri_mem_faces i))
  obtain ⟨f, hf, -⟩ := exists_isPLHomeomorphOn_iUnion hP
    (isPLHomeomorphOn_comp_mobiusSquareChart hg hfiber)
    (mobiusSquareChart_comp_eqOn_inter g hseam)
    (mobiusSquareChart_comp_image_inter g hseam hfiber)
  have hspace : (⋃ i : Fin 5, convexHull ℝ (mobiusTri i : Set (Fin 5 → ℝ))) =
      mobiusComplex.space := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mobiusComplex.convexHull_subset_space (mobiusTri_mem_faces i) hi
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mobiusComplex.mem_space_iff.mp hx
      obtain ⟨-, i, hsi⟩ := mem_mobiusComplex_faces_iff.mp hs
      exact mem_iUnion.mpr ⟨i, convexHull_mono (Finset.coe_subset.mpr hsi) hxs⟩
  have htarget : (⋃ i : Fin 5, g '' mobiusSquareTriangle i) =
      g '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [← image_iUnion, iUnion_mobiusSquareTriangle]
  exact ⟨f, by simpa only [hspace, htarget] using hf⟩

end

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MobiusSquareMap.lean ======
