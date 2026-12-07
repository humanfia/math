import Submission.SingularExcision.CellHomology.Sphere

/-!
# The simplex-boundary collar inclusion

The open collar obtained by removing the bottom face and the top vertex from a simplex boundary
is homotopy equivalent to the space obtained by removing only the interior of the bottom face and
the top vertex.  The inverse used here moves every point halfway towards the top vertex.
-/

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped ContinuousMap Topology

namespace Submission.SingularExcision
namespace CellHomology

/-- The smaller, open simplex-boundary collar. -/
abbrev collarInner (n : ℕ) :=
  topologicalSimplexBoundaryMinusBottomFaceMinusTopVertex (n + 1)

/-- The simplex boundary with the interior of its bottom face and its top vertex removed. -/
abbrev collarOuter (n : ℕ) :=
  topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex (n + 1)

/-- Inclusion of the open collar into the boundary with only the bottom-face interior removed. -/
def collarInclusion (n : ℕ) : C(collarInner n, collarOuter n) :=
  ContinuousMap.inclusion (by
    intro p hp
    exact
      ⟨topologicalSimplexBoundaryMinusBottomFace_subset_minusInteriorOfBottomFace
          (n + 1) hp.1,
        hp.2⟩)

private abbrev topVertexValue (n : ℕ) : Fin (n + 2) → ℝ :=
  ((vertex (n + 1) 0 : topologicalSimplex (n + 1)) : Fin (n + 2) → ℝ)

/-- The coefficient of the top vertex in the collar homotopy. -/
private def collarCoefficient (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) / 2

/-- Move a point linearly from its midpoint with the top vertex back to the point itself. -/
private def collarValue (n : ℕ) (t : unitInterval) (p : Fin (n + 2) → ℝ) :
    Fin (n + 2) → ℝ :=
  collarCoefficient t • topVertexValue n +
    (1 - collarCoefficient t) • p

private lemma collarCoefficient_nonneg (t : unitInterval) :
    0 ≤ collarCoefficient t := by
  dsimp [collarCoefficient]
  linarith [t.property.2]

private lemma one_sub_collarCoefficient_pos (t : unitInterval) :
    0 < 1 - collarCoefficient t := by
  dsimp [collarCoefficient]
  linarith [t.property.1]

private lemma one_sub_collarCoefficient_nonneg (t : unitInterval) :
    0 ≤ 1 - collarCoefficient t :=
  le_of_lt (one_sub_collarCoefficient_pos t)

private lemma collarCoefficient_add (t : unitInterval) :
    collarCoefficient t + (1 - collarCoefficient t) = 1 := by
  ring

private lemma collarValue_ne_topVertex (n : ℕ) (t : unitInterval)
    (p : Fin (n + 2) → ℝ) (hp : p ≠ topVertexValue n) :
    collarValue n t p ≠ topVertexValue n := by
  intro h
  apply hp
  funext i
  have hi := congrFun h i
  change
    collarCoefficient t * topVertexValue n i +
        (1 - collarCoefficient t) * p i =
      topVertexValue n i at hi
  have hzero :
      (1 - collarCoefficient t) * (p i - topVertexValue n i) = 0 := by
    nlinarith
  exact sub_eq_zero.mp <|
    (mul_eq_zero.mp hzero).resolve_left
      (ne_of_gt (one_sub_collarCoefficient_pos t))

private lemma collarValue_mem_inner (n : ℕ) (t : unitInterval)
    (p : collarInner n) :
    collarValue n t p.1 ∈
      topologicalSimplexBoundaryMinusBottomFaceMinusTopVertex (n + 1) := by
  have hbase :
      collarValue n t p.1 ∈
        topologicalSimplexBoundaryMinusBottomFace (n + 1) := by
    exact topologicalSimplexBoundaryMinusBottomFace_starConvex (n + 1)
      p.property.1
      (collarCoefficient_nonneg t)
      (one_sub_collarCoefficient_nonneg t)
      (collarCoefficient_add t)
  have hpne : p.1 ≠ topVertexValue n := by
    intro hp
    apply p.property.2.2
    simpa only [Set.mem_singleton_iff] using hp
  refine ⟨hbase, hbase.1, ?_⟩
  simpa only [Set.mem_singleton_iff] using
    collarValue_ne_topVertex n t p.1 hpne

private lemma collarValue_mem_outer (n : ℕ) (t : unitInterval)
    (p : collarOuter n) :
    collarValue n t p.1 ∈
      topologicalSimplexBoundaryMinusInteriorOfBottomFaceMinusTopVertex (n + 1) := by
  have hbase :
      collarValue n t p.1 ∈
        topologicalSimplexBoundaryMinusInteriorOfBottomFace (n + 1) := by
    exact topologicalSimplexBoundaryMinusInteriorOfBottomFace_starConvex (n + 1)
      p.property.1
      (collarCoefficient_nonneg t)
      (one_sub_collarCoefficient_nonneg t)
      (collarCoefficient_add t)
  have hpne : p.1 ≠ topVertexValue n := by
    intro hp
    apply p.property.2.2
    simpa only [Set.mem_singleton_iff] using hp
  refine ⟨hbase, hbase.1, ?_⟩
  simpa only [Set.mem_singleton_iff] using
    collarValue_ne_topVertex n t p.1 hpne

private lemma midpoint_mem_inner (n : ℕ) (p : collarOuter n) :
    collarValue n 0 p.1 ∈
      topologicalSimplexBoundaryMinusBottomFaceMinusTopVertex (n + 1) := by
  have houter :
      collarValue n 0 p.1 ∈
        topologicalSimplexBoundaryMinusInteriorOfBottomFace (n + 1) := by
    exact topologicalSimplexBoundaryMinusInteriorOfBottomFace_starConvex (n + 1)
      p.property.1
      (collarCoefficient_nonneg 0)
      (one_sub_collarCoefficient_nonneg 0)
      (collarCoefficient_add 0)
  have hp0 : 0 ≤ p.1 0 := p.property.1.1.1.1 0
  have hpositive : 0 < collarValue n 0 p.1 0 := by
    change
      collarCoefficient 0 * topVertexValue n 0 +
          (1 - collarCoefficient 0) * p.1 0 > 0
    rw [show topVertexValue n 0 = 1 by
      exact vertex_coord_one (n + 1) 0]
    norm_num [collarCoefficient]
    linarith
  have hbase :
      collarValue n 0 p.1 ∈
        topologicalSimplexBoundaryMinusBottomFace (n + 1) := by
    rw [topologicalSimplexBoundaryMinusBottomFace_alt_desc]
    exact ⟨houter, hpositive⟩
  have hpne : p.1 ≠ topVertexValue n := by
    intro hp
    apply p.property.2.2
    simpa only [Set.mem_singleton_iff] using hp
  refine ⟨hbase, hbase.1, ?_⟩
  simpa only [Set.mem_singleton_iff] using
    collarValue_ne_topVertex n 0 p.1 hpne

private lemma collarValue_continuous (n : ℕ) :
    Continuous (fun z : unitInterval × (Fin (n + 2) → ℝ) ↦
      collarValue n z.1 z.2) := by
  unfold collarValue collarCoefficient
  fun_prop

/-- The midpoint map from the larger collar back into the open collar. -/
def collarMidpoint (n : ℕ) : C(collarOuter n, collarInner n) where
  toFun p := ⟨collarValue n 0 p.1, midpoint_mem_inner n p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (collarValue_continuous n).comp
      (continuous_const.prodMk continuous_subtype_val)

private def collarInnerHomotopy (n : ℕ) :
    ContinuousMap.Homotopy
      ((collarMidpoint n).comp (collarInclusion n))
      (ContinuousMap.id (collarInner n)) where
  toFun z := ⟨collarValue n z.1 z.2.1, collarValue_mem_inner n z.1 z.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h1 : Continuous (fun z : unitInterval × collarInner n ↦
        (z.1, (z.2.1 : Fin (n + 2) → ℝ))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h2 := (collarValue_continuous n).comp h1
    exact h2
  map_zero_left p := by
    rfl
  map_one_left p := by
    apply Subtype.ext
    funext i
    simp [collarValue, collarCoefficient]

private def collarOuterHomotopy (n : ℕ) :
    ContinuousMap.Homotopy
      ((collarInclusion n).comp (collarMidpoint n))
      (ContinuousMap.id (collarOuter n)) where
  toFun z := ⟨collarValue n z.1 z.2.1, collarValue_mem_outer n z.1 z.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h1 : Continuous (fun z : unitInterval × collarOuter n ↦
        (z.1, (z.2.1 : Fin (n + 2) → ℝ))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h2 := (collarValue_continuous n).comp h1
    exact h2
  map_zero_left p := by
    rfl
  map_one_left p := by
    apply Subtype.ext
    funext i
    simp [collarValue, collarCoefficient]

/-- The homotopy equivalence induced by the collar inclusion. -/
def collarHomotopyEquiv (n : ℕ) : collarInner n ≃ₕ collarOuter n where
  toFun := collarInclusion n
  invFun := collarMidpoint n
  left_inv := ⟨collarInnerHomotopy n⟩
  right_inv := ⟨collarOuterHomotopy n⟩

end CellHomology
end Submission.SingularExcision
