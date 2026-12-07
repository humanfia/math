import Submission.SimplexRegular
import Submission.CubeRegular
import Submission.CrossRegular

namespace Submission.Candidates

open LeanEval.Geometry.PlatonicClassification
open Submission.Helpers
open Submission.SimplexRegular
open Submission.CubeRegular
open Submission.CrossRegular

/-- The simplex, cube, and cross-polytope in a common positive
dimension. -/
noncomputable def standardCandidates (n : ℕ) :
    Fin 3 → regularPolytopes (n + 1) :=
  ![regularSimplexAsRegular (n + 1),
    regularCubeAsRegular (n + 1),
    regularCrossPolytopeAsRegular n]

@[simp]
theorem standardCandidates_zero_vertices_card (n : ℕ) :
    (standardCandidates n 0).1.vertices.card = n + 2 := by
  simp [standardCandidates]

@[simp]
theorem standardCandidates_one_vertices_card (n : ℕ) :
    (standardCandidates n 1).1.vertices.card = 2 ^ (n + 1) := by
  simp [standardCandidates]

@[simp]
theorem standardCandidates_two_vertices_card (n : ℕ) :
    (standardCandidates n 2).1.vertices.card = 2 * (n + 1) := by
  simp [standardCandidates]

theorem cross_card_lt_cube_card (n : ℕ) (hn : 2 ≤ n) :
    2 * (n + 1) < 2 ^ (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
      norm_num
  | succ n hn ih =>
      rw [pow_succ]
      omega

/-- In every dimension at least three, the three standard regular
polytopes have distinct vertex counts. -/
theorem standardCandidates_vertex_cards_injective
    (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective
      (fun i => (standardCandidates n i).1.vertices.card) := by
  have hsimplexCross : n + 2 < 2 * (n + 1) := by
    omega
  have hcrossCube : 2 * (n + 1) < 2 ^ (n + 1) :=
    cross_card_lt_cube_card n hn
  have hsimplexCube : n + 2 < 2 ^ (n + 1) :=
    hsimplexCross.trans hcrossCube
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [standardCandidates]

/-- The three standard high-dimensional models represent pairwise
distinct similarity classes. -/
theorem standardCandidates_pairwise_nonsimilar
    (n : ℕ) (hn : 2 ≤ n) (i j : Fin 3)
    (hij : regularSimilar (n + 1)
      (standardCandidates n i) (standardCandidates n j)) :
    i = j := by
  apply standardCandidates_vertex_cards_injective n hn
  exact similar_vertex_card_eq hij

theorem three_le_platonicCount (n : ℕ) (hn : 2 ≤ n) :
    3 ≤ platonicCount (n + 1) :=
  le_platonicCount_of_pairwise_nonsimilar
    (standardCandidates n)
    (standardCandidates_pairwise_nonsimilar n hn)

/-- Once exhaustive classification is supplied, the verified standard
models give the exact high-dimensional count. -/
theorem platonicCount_eq_three_of_standardCandidates_exhaustive
    (n : ℕ) (hn : 2 ≤ n)
    (hcover : ∀ P : regularPolytopes (n + 1), ∃ i,
      regularSimilar (n + 1) (standardCandidates n i) P) :
    platonicCount (n + 1) = 3 := by
  apply platonicCount_eq_of_vertex_card_representatives
    (standardCandidates n)
    (standardCandidates_vertex_cards_injective n hn)
  exact hcover

end Submission.Candidates
