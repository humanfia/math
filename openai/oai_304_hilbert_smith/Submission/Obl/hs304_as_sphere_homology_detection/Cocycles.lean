module

public import Mathlib
import all Submission.Obl.hs304_as_sphere_homology_detection.Affine
import all Submission.Obl.hs304_as_sphere_homology_detection.Singular
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

namespace Submission.Obl.hs304_as_sphere_homology_detection

open Set Mathoverflow1973

noncomputable section

variable {X : Type} [TopologicalSpace X]

def LocallyZero {k : ℕ} (c : (Fin k → X) → ℚ) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ v : Fin k → X, (∀ i, v i ∈ U) → c v = 0

def coboundary (k : ℕ) (c : (Fin k → X) → ℚ) (v : Fin (k + 1) → X) : ℚ :=
  ∑ i : Fin (k + 1), (-1 : ℚ) ^ i.val * c (v ∘ i.succAbove)

def vertexEval (n : ℕ) (c : (Fin (n + 1) → X) → ℚ) : Chains X n →ₗ[ℤ] ℚ :=
  FirstHurewicz.chainLift X n fun σ => c (fun i => σ (vertex n i))

@[simp] theorem vertexEval_simplex (n : ℕ) (c : (Fin (n + 1) → X) → ℚ)
    (σ : C(Simplex n, X)) :
    vertexEval n c (chainSimplex X n σ) = c (fun i => σ (vertex n i)) :=
  FirstHurewicz.chainLift_simplex X n _ σ

theorem vertexEval_boundary (n : ℕ) (c : (Fin (n + 1) → X) → ℚ) :
    (vertexEval n c).comp (boundary X n) = vertexEval (n + 1) (coboundary (n + 1) c) := by
  apply FirstHurewicz.chainMap_ext X (n + 1)
  intro σ
  simp only [LinearMap.comp_apply, boundary, FirstHurewicz.boundary_simplex,
    map_sum, map_zsmul, vertexEval_simplex]
  unfold coboundary
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_eq_mul]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  congr 1
  funext j
  simp only [ContinuousMap.comp_apply, Function.comp_apply, face_vertex]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate a singular cocycle on the affine simplex of a safe vertex tuple. -/
def vertexCochain (n : ℕ) (F : Chains (Punctured E) n →ₗ[ℤ] ℚ)
    (v : Fin (n + 1) → Punctured E) : ℚ := by
  classical
  exact if h : Safe (fun i => (v i : E)) then
    F (chainSimplex (Punctured E) n (puncturedAffine (fun i => (v i : E)) h)) else 0

theorem vertexCochain_of_safe (n : ℕ) (F : Chains (Punctured E) n →ₗ[ℤ] ℚ)
    (v : Fin (n + 1) → Punctured E) (hv : Safe (fun i => (v i : E))) :
    vertexCochain n F v =
      F (chainSimplex (Punctured E) n (puncturedAffine (fun i => (v i : E)) hv)) := by
  simp only [vertexCochain, dite_eq_left hv]

theorem vertexCochain_cocycle (n : ℕ) (F : Chains (Punctured E) n →ₗ[ℤ] ℚ)
    (hF : ∀ b : Chains (Punctured E) (n + 1), F (boundary (Punctured E) n b) = 0) :
    LocallyZero (coboundary (n + 1) (vertexCochain n F)) := by
  intro x
  let U : Set (Punctured E) := Subtype.val ⁻¹' Metric.ball (x : E) ‖(x : E)‖
  refine ⟨U, Metric.isOpen_ball.preimage continuous_subtype_val, ?_, ?_⟩
  · exact Metric.mem_ball_self (norm_pos_iff.mpr x.property)
  · intro v hv
    have hs : Safe (fun i => (v i : E)) := safe_of_ball x hv
    have he := hF (chainSimplex (Punctured E) (n + 1)
      (puncturedAffine (fun i => (v i : E)) hs))
    rw [boundary, chainSimplex, FirstHurewicz.boundary_simplex, map_sum] at he
    unfold coboundary
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, zsmul_eq_mul]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [vertexCochain_of_safe n F (v ∘ i.succAbove) (hs.comp i.succAbove),
      puncturedAffine_face]
    rfl

end

end Submission.Obl.hs304_as_sphere_homology_detection
