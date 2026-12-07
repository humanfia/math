import Submission.HyperplaneRestriction
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Euclidean.PerpBisector

open LeanEval.ConvexGeometry
open scoped Classical RealInnerProductSpace

namespace Submission

noncomputable def bisectorCoordinate {n : ℕ} (p q : E n) : E n →ᴬ[ℝ] ℝ :=
  (innerSL ℝ (q - p)).toContinuousAffineMap.comp
    (ContinuousAffineMap.id ℝ (E n) -ᵥ
      ContinuousAffineMap.const ℝ (E n) (midpoint ℝ p q))

@[simp]
theorem bisectorCoordinate_apply {n : ℕ} (p q x : E n) :
    bisectorCoordinate p q x = ⟪q - p, x - midpoint ℝ p q⟫ :=
  rfl

noncomputable def simplexBody {n : ℕ} (s : Affine.Simplex ℝ (E n) n) :
    ConvexBody (E n) where
  carrier := s.closedInterior
  convex' := by
    rw [← s.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  isCompact' := s.isCompact_closedInterior
  nonempty' := s.nonempty_closedInterior

noncomputable def simplexCutLowerSet {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : Set (E n) :=
  s.closedInterior ∩ bisectorCoordinate (s.points i) (s.points j) ⁻¹' Set.Iic 0

noncomputable def simplexCutLowerBody {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : ConvexBody (E n) where
  carrier := simplexCutLowerSet s i j
  convex' := by
    have hsimplex : Convex ℝ s.closedInterior := by
      rw [← s.convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    exact hsimplex.inter
      ((convex_Iic (0 : ℝ)).affine_preimage
        (bisectorCoordinate (s.points i) (s.points j)).toAffineMap)
  isCompact' := by
    apply s.isCompact_closedInterior.inter_right
    exact isClosed_Iic.preimage
      (bisectorCoordinate (s.points i) (s.points j)).continuous
  nonempty' := by
    refine ⟨s.points i, s.point_mem_closedInterior i, ?_⟩
    change bisectorCoordinate (s.points i) (s.points j) (s.points i) ≤ 0
    rw [bisectorCoordinate_apply]
    change ⟪s.points j -ᵥ s.points i,
      s.points i -ᵥ midpoint ℝ (s.points i) (s.points j)⟫ ≤ 0
    rw [left_vsub_midpoint, inner_smul_right]
    have hnonneg : 0 ≤ ⟪s.points j - s.points i, s.points j - s.points i⟫ :=
      real_inner_self_nonneg
    simp only [vsub_eq_sub, invOf_eq_inv]
    rw [← neg_sub, inner_neg_left]
    norm_num

noncomputable def simplexCutUpperSet {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : Set (E n) :=
  s.closedInterior ∩ bisectorCoordinate (s.points i) (s.points j) ⁻¹' Set.Ici 0

noncomputable def simplexCutUpperBody {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : ConvexBody (E n) where
  carrier := simplexCutUpperSet s i j
  convex' := by
    have hsimplex : Convex ℝ s.closedInterior := by
      rw [← s.convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    exact hsimplex.inter
      ((convex_Ici (0 : ℝ)).affine_preimage
        (bisectorCoordinate (s.points i) (s.points j)).toAffineMap)
  isCompact' := by
    apply s.isCompact_closedInterior.inter_right
    exact isClosed_Ici.preimage
      (bisectorCoordinate (s.points i) (s.points j)).continuous
  nonempty' := by
    refine ⟨s.points j, s.point_mem_closedInterior j, ?_⟩
    change 0 ≤ bisectorCoordinate (s.points i) (s.points j) (s.points j)
    rw [bisectorCoordinate_apply]
    change 0 ≤ ⟪s.points j -ᵥ s.points i,
      s.points j -ᵥ midpoint ℝ (s.points i) (s.points j)⟫
    rw [right_vsub_midpoint, inner_smul_right]
    simp only [vsub_eq_sub, invOf_eq_inv]
    exact mul_nonneg (by norm_num) real_inner_self_nonneg

noncomputable def simplexCutInterfaceBody {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) : ConvexBody (E n) where
  carrier := s.closedInterior ∩
    (AffineSubspace.perpBisector (s.points i) (s.points j) : Set (E n))
  convex' := by
    have hsimplex : Convex ℝ s.closedInterior := by
      rw [← s.convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    exact hsimplex.inter
      (AffineSubspace.perpBisector (s.points i) (s.points j)).convex
  isCompact' := s.isCompact_closedInterior.inter_right
    (AffineSubspace.perpBisector
      (s.points i) (s.points j)).closed_of_finiteDimensional
  nonempty' := by
    let midpointVertex := midpoint ℝ (s.points i) (s.points j)
    refine ⟨midpointVertex, ?_, AffineSubspace.midpoint_mem_perpBisector _ _⟩
    have hconvex : Convex ℝ s.closedInterior := by
      rw [← s.convexHull_eq_closedInterior]
      exact convex_convexHull ℝ _
    have hmem := hconvex.lineMap_mem (s.point_mem_closedInterior i)
      (s.point_mem_closedInterior j)
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    rw [lineMap_one_half] at hmem
    exact hmem

@[simp]
theorem coe_simplexBody {n : ℕ} (s : Affine.Simplex ℝ (E n) n) :
    (simplexBody s : Set (E n)) = s.closedInterior :=
  rfl

theorem simplexBody_affineSpan_eq_top {n : ℕ} (s : Affine.Simplex ℝ (E n) n) :
    affineSpan ℝ (simplexBody s : Set (E n)) = ⊤ := by
  have hrange : affineSpan ℝ (Set.range s.points) = ⊤ :=
    s.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  apply top_unique
  rw [← hrange]
  apply affineSpan_mono ℝ
  rintro x ⟨i, rfl⟩
  exact s.point_mem_closedInterior i

@[simp]
theorem coe_simplexCutLowerBody {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) :
    (simplexCutLowerBody s i j : Set (E n)) = simplexCutLowerSet s i j :=
  rfl

@[simp]
theorem coe_simplexCutUpperBody {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) :
    (simplexCutUpperBody s i j : Set (E n)) = simplexCutUpperSet s i j :=
  rfl

@[simp]
theorem coe_simplexCutInterfaceBody {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) :
    (simplexCutInterfaceBody s i j : Set (E n)) =
      s.closedInterior ∩
        (AffineSubspace.perpBisector (s.points i) (s.points j) : Set (E n)) :=
  rfl

theorem simplexCut_union {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) :
    (simplexBody s : Set (E n)) =
      (simplexCutLowerBody s i j : Set (E n)) ∪
        (simplexCutUpperBody s i j : Set (E n)) := by
  ext x
  change x ∈ s.closedInterior ↔
    (x ∈ s.closedInterior ∧ bisectorCoordinate (s.points i) (s.points j) x ≤ 0) ∨
      (x ∈ s.closedInterior ∧ 0 ≤ bisectorCoordinate (s.points i) (s.points j) x)
  constructor
  · intro hx
    rcases le_total (bisectorCoordinate (s.points i) (s.points j) x) 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (h | h) <;> exact h.1

theorem simplexCut_inter {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) :
    (simplexCutInterfaceBody s i j : Set (E n)) =
      (simplexCutLowerBody s i j : Set (E n)) ∩
        (simplexCutUpperBody s i j : Set (E n)) := by
  ext x
  change (x ∈ s.closedInterior ∧
      x ∈ AffineSubspace.perpBisector (s.points i) (s.points j)) ↔
    (x ∈ s.closedInterior ∧ bisectorCoordinate (s.points i) (s.points j) x ≤ 0) ∧
      (x ∈ s.closedInterior ∧ 0 ≤ bisectorCoordinate (s.points i) (s.points j) x)
  constructor
  · rintro ⟨hxS, hxH⟩
    have hzero : bisectorCoordinate (s.points i) (s.points j) x = 0 := by
      rw [bisectorCoordinate_apply]
      exact AffineSubspace.mem_perpBisector_iff_inner_eq_zero'.mp hxH
    exact ⟨⟨hxS, hzero.le⟩, ⟨hxS, hzero.ge⟩⟩
  · rintro ⟨⟨hxS, hxle⟩, ⟨_, hxge⟩⟩
    refine ⟨hxS, AffineSubspace.mem_perpBisector_iff_inner_eq_zero'.mpr ?_⟩
    change bisectorCoordinate (s.points i) (s.points j) x = 0
    exact le_antisymm hxle hxge

theorem simplexCutInterface_affineSpan_ne_top {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    affineSpan ℝ (simplexCutInterfaceBody s i j : Set (E n)) ≠ ⊤ := by
  have hpq : s.points i ≠ s.points j := fun hpq => hij (s.independent.injective hpq)
  have hle : affineSpan ℝ (simplexCutInterfaceBody s i j : Set (E n)) ≤
      AffineSubspace.perpBisector (s.points i) (s.points j) := by
    rw [affineSpan_le]
    intro x hx
    exact hx.2
  intro htop
  have htop_le : (⊤ : AffineSubspace ℝ (E n)) ≤
      AffineSubspace.perpBisector (s.points i) (s.points j) := by
    rw [← htop]
    exact hle
  have hperp : AffineSubspace.perpBisector (s.points i) (s.points j) = ⊤ :=
    top_unique htop_le
  exact hpq (AffineSubspace.perpBisector_eq_top.mp hperp)

theorem simpleValuation_simplexCut {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (f : ConvexBody (E n) → ℝ) (simplexBody s) =
      (f : ConvexBody (E n) → ℝ) (simplexCutLowerBody s i j) +
        (f : ConvexBody (E n) → ℝ) (simplexCutUpperBody s i j) := by
  rcases f.2 with ⟨_, hfadditive, _, _⟩
  have hadd := hfadditive (simplexBody s) (simplexCutInterfaceBody s i j)
    (simplexCutLowerBody s i j) (simplexCutUpperBody s i j)
    (simplexCut_union s i j) (simplexCut_inter s i j)
  have hinterface :
      (f : ConvexBody (E n) → ℝ) (simplexCutInterfaceBody s i j) = 0 :=
    hsimple _ (simplexCutInterface_affineSpan_ne_top s i j hij)
  linarith

end Submission
