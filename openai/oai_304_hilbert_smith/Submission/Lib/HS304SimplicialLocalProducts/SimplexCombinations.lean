-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts.Faces
import Submission.Lib.HS304SimplicialLocalProducts.Regular

/-! Finite convex combinations and support bounds in actual coefficient simplices. -/

namespace Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A finite barycentric combination with arbitrary source and target vertex types. -/
def weightedSum (w : StdSimplex ℝ A) (c : A → StdSimplex ℝ I) : StdSimplex ℝ I where
  weights := Finsupp.equivFunOnFinite.symm (fun i => ∑ a, w.weights a * (c a).weights i)
  nonneg i := Finset.sum_nonneg fun a _ => mul_nonneg (w.weights_nonneg a) ((c a).weights_nonneg i)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i, ∑ a, w.weights a * (c a).weights i) = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]
    exact w.total_of_fintype

@[simp]
theorem weightedSum_weights (w : StdSimplex ℝ A) (c : A → StdSimplex ℝ I) (i : I) :
    (weightedSum w c).weights i = ∑ a, w.weights a * (c a).weights i := rfl

/-- A finite convex combination introduces no new supported vertices. -/
theorem weightedSum_support_subset (w : StdSimplex ℝ A) (c : A → StdSimplex ℝ I) :
    (weightedSum w c).weights.support ⊆
      w.weights.support.biUnion (fun a => (c a).weights.support) := by
  classical
  intro i hi
  by_contra hnot
  have hz : (weightedSum w c).weights i = 0 := by
    rw [weightedSum_weights]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : w.weights a = 0
    · simp [ha]
    · have hi' : i ∉ (c a).weights.support := fun h =>
        hnot (Finset.mem_biUnion.mpr ⟨a, Finsupp.mem_support_iff.mpr ha, h⟩)
      simp [Finsupp.notMem_support_iff.mp hi']
  exact (Finsupp.mem_support_iff.mp hi) hz

/-- A convex combination of points in one actual simplicial fibre stays in it. -/
theorem map_weightedSum (f : I → J) (w : StdSimplex ℝ A)
    (c : A → StdSimplex ℝ I) (b : StdSimplex ℝ J) (hc : ∀ a, (c a).map f = b) :
    (weightedSum w c).map f = b := by
  classical
  ext j
  rw [map_weights]
  simp_rw [weightedSum_weights]
  rw [Finset.sum_comm]
  calc
    (∑ a, ∑ i with f i = j, w.weights a * (c a).weights i) =
        ∑ a, w.weights a * b.weights j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum, ← map_weights, hc]
    _ = b.weights j := by rw [← Finset.sum_mul, w.total_of_fintype, one_mul]

/-- The finite convex combination depends continuously on its coefficients. -/
theorem continuous_weightedSum {Z : Type*} [TopologicalSpace Z]
    (w : Z → StdSimplex ℝ A) (hw : Continuous w) (c : A → StdSimplex ℝ I) :
    Continuous (fun z => weightedSum (w z) c) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous_iff]
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun a _ =>
    ((StdSimplex.continuous_weights_apply ℝ a).comp hw).mul continuous_const

/-- Blending two supported points uses at most the union of their supports. -/
theorem blend_support_subset (x y : StdSimplex ℝ I) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (blend x y t ht₀ ht₁).weights.support ⊆ x.weights.support ∪ y.weights.support := by
  classical
  intro i hi
  by_contra hnot
  have hx : x.weights i = 0 := Finsupp.notMem_support_iff.mp (fun h => hnot (Finset.mem_union_left _ h))
  have hy : y.weights i = 0 := Finsupp.notMem_support_iff.mp (fun h => hnot (Finset.mem_union_right _ h))
  exact (Finsupp.mem_support_iff.mp hi) (by simp [hx, hy])

/-- The affine interpolation preserves the value of a vertex-map pushforward. -/
theorem map_blend (f : I → J) (x y : StdSimplex ℝ I) (b : StdSimplex ℝ J)
    (hx : x.map f = b) (hy : y.map f = b) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (blend x y t ht₀ ht₁).map f = b := by
  classical
  ext j
  rw [map_weights]
  simp_rw [blend_weights]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← map_weights,
    ← map_weights, hx, hy]
  ring

/-- The straight interpolation is continuous in its endpoints and time. -/
theorem continuous_blend {Z : Type*} [TopologicalSpace Z]
    (x y : Z → StdSimplex ℝ I) (hx : Continuous x) (hy : Continuous y)
    (t : Z → unitInterval) (ht : Continuous t) :
    Continuous (fun z => blend (x z) (y z) (t z)
      (unitInterval.nonneg (t z)) (unitInterval.le_one (t z))) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_def, blend_weights]
  exact ((continuous_const.sub (continuous_subtype_val.comp ht)).mul
    ((StdSimplex.continuous_weights_apply ℝ i).comp hx)).add
    ((continuous_subtype_val.comp ht).mul
      ((StdSimplex.continuous_weights_apply ℝ i).comp hy))

@[simp]
theorem blend_zero (x y : StdSimplex ℝ I) (h₀ : (0 : ℝ) ≤ 0) (h₁ : (0 : ℝ) ≤ 1) :
    blend x y 0 h₀ h₁ = x := by
  ext i
  simp

@[simp]
theorem blend_one (x y : StdSimplex ℝ I) (h₀ : (0 : ℝ) ≤ 1) (h₁ : (1 : ℝ) ≤ 1) :
    blend x y 1 h₀ h₁ = y := by
  ext i
  simp

end

end Submission.Lib.HS304SimplicialLocalProducts.FibreNerve
