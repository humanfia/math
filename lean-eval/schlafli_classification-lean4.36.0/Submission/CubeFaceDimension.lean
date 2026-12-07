import Submission.CubeFaces

noncomputable section

namespace Submission.CubeFaceDimension

open LeanEval.Geometry.SchlafliClassification
open Submission.CubeModels
open Submission.CubeFaces

/-- Either sign lies in the coordinate interval of the cube. -/
theorem sign_mem_Icc {x : ℝ}
    (hx : x ∈ ({-1, 1} : Set ℝ)) :
    x ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx <;> rw [hx] <;> norm_num

/-- The vector span of a coordinate face consists exactly of the vectors
supported on its free coordinates. -/
theorem coordinateFace_vectorSpan {d : ℕ}
    (free : Finset (Fin d)) (base : Fin d → ℝ)
    (hbase : ∀ i, base i ∈ ({-1, 1} : Set ℝ)) :
    vectorSpan ℝ (coordinateFace free base) =
      Pi.spanSubset ℝ (free : Set (Fin d)) := by
  classical
  have hbaseIcc :
      ∀ i, base i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun i => sign_mem_Icc (hbase i)
  have hbaseBox : base ∈ functionBox d := by
    rw [functionBox, Set.mem_univ_pi]
    exact hbaseIcc
  have hbaseFace : base ∈ coordinateFace free base :=
    (mem_coordinateFace_iff hbaseIcc).2
      ⟨hbaseBox, fun _ _ => rfl⟩
  rw [vectorSpan_eq_span_vsub_set_right ℝ hbaseFace]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨x, hx, rfl⟩
    apply Pi.mem_spanSubset_iff.mpr
    intro i hi
    have hfixed : x i = base i :=
      ((mem_coordinateFace_iff hbaseIcc).1 hx).2 i
        (by simpa using hi)
    simp [hfixed]
  · rw [Pi.spanSubset, Submodule.span_le]
    rintro v ⟨i, hi, rfl⟩
    have hifree : i ∈ free := by
      simpa using hi
    have hupdatedBox :
        Function.update base i 0 ∈ functionBox d :=
      update_mem_functionBox hbaseBox i (by norm_num)
    have hupdatedFace :
        Function.update base i 0 ∈ coordinateFace free base := by
      apply (mem_coordinateFace_iff hbaseIcc).2
      refine ⟨hupdatedBox, ?_⟩
      intro j hj
      have hji : j ≠ i := by
        intro h
        subst j
        exact hj hifree
      simp [Function.update, hji]
    have hv :
        Function.update base i 0 -ᵥ base ∈
          Submodule.span ℝ
            ((fun x => x -ᵥ base) ''
              coordinateFace free base) :=
      Submodule.subset_span ⟨_, hupdatedFace, rfl⟩
    have hbi := hbase i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbi
    rcases hbi with hneg | hpos
    · have heq :
          Function.update base i 0 -ᵥ base =
            Pi.basisFun ℝ (Fin d) i := by
        ext j
        by_cases hji : j = i
        · subst j
          simp [hneg]
        · simp [Function.update, hji, Pi.basisFun_apply]
      exact heq ▸ hv
    · have heq :
          Function.update base i 0 -ᵥ base =
            -(Pi.basisFun ℝ (Fin d) i) := by
        ext j
        by_cases hji : j = i
        · subst j
          simp [hpos]
        · simp [Function.update, hji, Pi.basisFun_apply]
      have hnegBasis :
          -(Pi.basisFun ℝ (Fin d) i) ∈
            Submodule.span ℝ
              ((fun x => x -ᵥ base) ''
                coordinateFace free base) := by
        exact heq ▸ hv
      simpa using
        (Submodule.neg_mem _ hnegBasis)

/-- Transporting a coordinate face to Euclidean space preserves its
dimension, which is the number of free coordinates. -/
theorem faceDim_image_coordinateFace {d : ℕ}
    (free : Finset (Fin d)) (base : Fin d → ℝ)
    (hbase : ∀ i, base i ∈ ({-1, 1} : Set ℝ)) :
    ConvexPolytope.faceDim
        (functionToEuclidean d ''
          coordinateFace free base) =
      free.card := by
  rw [ConvexPolytope.faceDim]
  change
    Module.finrank ℝ
        (vectorSpan ℝ
          ((functionToEuclidean d).toAffineMap ''
            coordinateFace free base)) =
      free.card
  rw [
    ← (functionToEuclidean d).toAffineMap.map_vectorSpan,
    coordinateFace_vectorSpan free base hbase]
  change
    Module.finrank ℝ
        (Submodule.map
          (functionToEuclidean d).linear.toLinearMap
          (Pi.spanSubset ℝ (free : Set (Fin d)))) =
      free.card
  rw [LinearEquiv.finrank_map_eq]
  simp

end Submission.CubeFaceDimension
