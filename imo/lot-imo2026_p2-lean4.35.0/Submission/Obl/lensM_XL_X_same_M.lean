import Mathlib
import ChallengeDeps
import Submission.Obl.chi_nv
set_option linter.unusedVariables false

/-!
# `Submission.lensM_XL_X_same_M`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.lensM_XL_X_same_M`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/lensM_XL_X_same_M/`
belong to this obligation.
-/

theorem Submission.lensM_XL_X_same_M : ∀ (A B C K M X : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → InsideTriangle B M C K → Collinear ℝ ({M, K, X} : Set Plane) → dist K X = dist K M + dist M X → X ≠ K → (affineSpan ℝ ({A, K} : Set Plane)).SSameSide X M := by
  intro A B C K M X hABC hM hK hcol hbet hXK
  -- `A ≠ B`, hence `M ≠ A`.
  have hAB : A ≠ B := ne₁₂_of_not_collinear hABC
  have hMA : M ≠ A := by
    intro h
    apply hAB
    have hmid : midpoint ℝ A B = A := by rw [← hM]; exact h
    exact (midpoint_eq_left_iff ℝ).mp hmid
  -- `M` lies on the line `A B` because it is the midpoint of `A B`.
  have hMAB : M ∈ affineSpan ℝ ({A, B} : Set Plane) := by
    rw [hM, midpoint]
    exact AffineMap.lineMap_mem_affineSpan_pair _ A B
  -- `K` is not on the line `A B`.
  have hABK : ¬ Collinear ℝ ({A, B, K} : Set Plane) :=
    Submission.Obl.chi_nv.not_collinear_ABK hABC hM hK
  -- `K` lies on the line `A K`.
  have hKmem : K ∈ affineSpan ℝ ({A, K} : Set Plane) := mem_affineSpan ℝ (by simp)
  -- `M` is not on the line `A K`: otherwise `B` and `K` would both lie on the line `A M`,
  -- making `A`, `B`, `K` collinear.
  have hMnot : M ∉ affineSpan ℝ ({A, K} : Set Plane) := by
    intro hMs
    have hK' : K ∈ affineSpan ℝ ({M, A} : Set Plane) :=
      (collinear_insert_of_mem_affineSpan_pair hMs).mem_affineSpan_of_mem_of_ne
        (by simp) (by simp) (by simp) hMA
    have hB' : B ∈ affineSpan ℝ ({M, A} : Set Plane) :=
      (collinear_insert_of_mem_affineSpan_pair hMAB).mem_affineSpan_of_mem_of_ne
        (by simp) (by simp) (by simp) hMA
    have hA' : A ∈ affineSpan ℝ ({M, A} : Set Plane) := mem_affineSpan ℝ (by simp)
    exact hABK (collinear_triple_of_mem_affineSpan_pair hA' hB' hK')
  -- `X` is not on the line `A K`: it is collinear with `M` and `K`, so if it lay on the
  -- line `A K` the whole line `K X` would be the line `A K` and `M` would lie on it.
  have hXnot : X ∉ affineSpan ℝ ({A, K} : Set Plane) := by
    intro hXs
    have hKX : K ≠ X := hXK.symm
    have hM_KX : M ∈ affineSpan ℝ ({K, X} : Set Plane) :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hKX
    have hle : affineSpan ℝ ({K, X} : Set Plane) ≤ affineSpan ℝ ({A, K} : Set Plane) := by
      rw [affineSpan_le]
      intro p hp
      rcases (by simpa using hp : p = K ∨ p = X) with rfl | rfl
      · exact hKmem
      · exact hXs
    exact hMnot (hle hM_KX)
  -- The distance equality says that `M` lies (weakly) between `K` and `X`.
  have hW : Wbtw ℝ K M X := dist_add_dist_eq_iff.mp hbet.symm
  -- Two points weakly between the same pair of points, one of them on the line `A K`,
  -- are weakly on the same side of that line.
  have hWss : (affineSpan ℝ ({A, K} : Set Plane)).WSameSide X M :=
    Wbtw.wSameSide₃₂ (s := affineSpan ℝ ({A, K} : Set Plane)) hW hKmem
  exact ⟨hWss, hXnot, hMnot⟩
