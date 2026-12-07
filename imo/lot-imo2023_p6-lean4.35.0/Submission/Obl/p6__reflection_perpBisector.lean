import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.p6.reflection_perpBisector`

Let `p` be the perpendicular bisector of `BC` and `σ` the reflection in `p`. If `A` and
`A₁` are both equidistant from `B` and `C`, and `C₁` is equidistant from `A` and `B`, then
every point of the line `AA₁` is fixed by `σ`, `σ` swaps `B` and `C`, and `σ(C₁)` lies on
the perpendicular bisector of `AC`.

The proof follows the plan of the parent's `PROOF.md`: `mem_perpBisector_iff_dist_eq`
puts `A` and `A₁` on `p`, `affineSpan_le` puts the whole line `AA₁` in `p`, and
`reflection_eq_self_iff` turns membership into being fixed. The swap of `B` and `C` is
`reflection_perpBisector_left/right`, and the last clause follows by transporting the
distance equality `dist A C₁ = dist C₁ B` along the isometry `σ`, using `σ A = A` and
`σ B = C`.
-/

theorem Submission.p6.reflection_perpBisector : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (A B C A₁ C₁ : P), dist B A = dist A C → dist B A₁ = dist A₁ C → dist A C₁ = dist C₁ B → (∀ Y : P, Y ∈ affineSpan ℝ ({A, A₁} : Set P) → EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) Y = Y) ∧ EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) B = C ∧ EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) C = B ∧ EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) C₁ ∈ AffineSubspace.perpBisector A C := by
  intro V P _ _ _ _ A B C A₁ C₁ hA hA₁ hC₁
  -- `A` and `A₁` lie on the perpendicular bisector of `BC`.
  have hA_mem : A ∈ AffineSubspace.perpBisector B C := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq']
    exact hA.trans (dist_comm C A).symm
  have hA₁_mem : A₁ ∈ AffineSubspace.perpBisector B C := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq']
    exact hA₁.trans (dist_comm C A₁).symm
  -- `C₁` lies on the perpendicular bisector of `AB`.
  have hC₁_mem : C₁ ∈ AffineSubspace.perpBisector A B := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq']
    exact hC₁.trans (dist_comm B C₁).symm
  -- Hence the whole line `AA₁` lies in the perpendicular bisector of `BC`.
  have hspan_le : affineSpan ℝ ({A, A₁} : Set P) ≤ AffineSubspace.perpBisector B C := by
    rw [affineSpan_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hA_mem
    · exact hA₁_mem
  -- Every point of the line is fixed by the reflection.
  have hfix : ∀ Y : P, Y ∈ affineSpan ℝ ({A, A₁} : Set P) →
      EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) Y = Y := by
    intro Y hY
    rw [EuclideanGeometry.reflection_eq_self_iff]
    exact hspan_le hY
  -- The reflection swaps `B` and `C`.
  have hσB : EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) B = C :=
    EuclideanGeometry.reflection_perpBisector_left B C
  have hσC : EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) C = B :=
    EuclideanGeometry.reflection_perpBisector_right C B
  -- The reflection fixes `A`.
  have hσA : EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) A = A := by
    rw [EuclideanGeometry.reflection_eq_self_iff]
    exact hA_mem
  -- The image of `C₁` is equidistant from `A` and `C`.
  have hdist :
      dist (EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) C₁) A =
        dist (EuclideanGeometry.reflection (AffineSubspace.perpBisector B C) C₁) C := by
    have h1 := (EuclideanGeometry.reflection (AffineSubspace.perpBisector B C)).dist_map C₁ A
    rw [hσA] at h1
    have h2 := (EuclideanGeometry.reflection (AffineSubspace.perpBisector B C)).dist_map C₁ B
    rw [hσB] at h2
    rw [h1, h2, dist_comm C₁ A]
    exact hC₁
  refine ⟨hfix, hσB, hσC, ?_⟩
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
  exact hdist
