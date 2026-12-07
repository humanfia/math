import Submission.Candidates
import Submission.H3Regular
import Submission.H4Cell120Regular
import Submission.TwentyFourCell

noncomputable section

namespace Submission.ExceptionalCandidates

open LeanEval.Geometry.SchlafliClassification
open Submission.Candidates
open Submission.CrossRegular
open Submission.CubeRegular
open Submission.H3Models
open Submission.H3Regular
open Submission.H4Cell120
open Submission.H4Cell120Regular
open Submission.H4Cell600Regular
open Submission.H4Models
open Submission.Helpers
open Submission.SimplexRegular
open Submission.TwentyFourCell

/-- The three standard three-polytopes together with the regular
icosahedron and dodecahedron. -/
noncomputable def threeCandidates :
    Fin 5 → regularPolytopes 3 :=
  ![standardCandidates 2 0,
    standardCandidates 2 1,
    standardCandidates 2 2,
    regularIcosahedron,
    regularDodecahedron]

@[simp]
theorem threeCandidates_vertex_cards (i : Fin 5) :
    (threeCandidates i).1.vertices.card =
      ![4, 8, 6, 12, 20] i := by
  fin_cases i
  · simp [threeCandidates]
  · simp [threeCandidates]
  · simp [threeCandidates]
  · change icosahedron.vertices.card = 12
    exact icosahedron_vertices_card
  · change dodecahedron.vertices.card = 20
    exact dodecahedron_vertices_card

theorem threeCandidates_vertex_cards_injective :
    Function.Injective
      (fun i => (threeCandidates i).1.vertices.card) := by
  intro i j hij
  simp only [threeCandidates_vertex_cards] at hij
  fin_cases i <;> fin_cases j <;>
    simp_all

/-- The five explicit regular solids have distinct similarity classes. -/
theorem five_le_platonicCount_three :
    (5 : ℕ∞) ≤ platonicCount 3 :=
  coe_le_platonicCount_of_injective_vertexCard
    threeCandidates
    threeCandidates_vertex_cards_injective

/-- The three standard four-polytopes together with the regular 24-cell. -/
noncomputable def fourBaseCandidates :
    Fin 4 → regularPolytopes 4 :=
  ![regularSimplexAsRegular 4,
    regularCubeAsRegular 4,
    regularCrossPolytopeAsRegular 3,
    regularTwentyFourCell]

@[simp]
theorem fourBaseCandidates_vertex_cards (i : Fin 4) :
    (fourBaseCandidates i).1.vertices.card =
      ![5, 16, 8, 24] i := by
  fin_cases i
  · simp [fourBaseCandidates]
  · simp [fourBaseCandidates]
  · simp [fourBaseCandidates]
  · change twentyFourCell.vertices.card = 24
    exact twentyFourCell_vertices_card

theorem fourBaseCandidates_vertex_cards_injective :
    Function.Injective
      (fun i => (fourBaseCandidates i).1.vertices.card) := by
  intro i j hij
  simp only [fourBaseCandidates_vertex_cards] at hij
  fin_cases i <;> fin_cases j <;>
    simp_all

/-- The standard models and the 24-cell already give four distinct
four-dimensional similarity classes. -/
theorem four_le_platonicCount_four :
    (4 : ℕ∞) ≤ platonicCount 4 :=
  coe_le_platonicCount_of_injective_vertexCard
    fourBaseCandidates
    fourBaseCandidates_vertex_cards_injective

/-- All six regular four-polytopes, separated by their vertex counts. -/
noncomputable def fourCandidates :
    Fin 6 → regularPolytopes 4 :=
  ![regularSimplexAsRegular 4,
    regularCubeAsRegular 4,
    regularCrossPolytopeAsRegular 3,
    regularTwentyFourCell,
    regularCell600,
    regularCell120]

@[simp]
theorem fourCandidates_vertex_cards (i : Fin 6) :
    (fourCandidates i).1.vertices.card =
      ![5, 16, 8, 24, 120, 600] i := by
  fin_cases i
  · simp [fourCandidates]
  · simp [fourCandidates]
  · simp [fourCandidates]
  · change twentyFourCell.vertices.card = 24
    exact twentyFourCell_vertices_card
  · change cell600.vertices.card = 120
    exact cell600_vertices_card
  · change cell120.vertices.card = 600
    exact cell120_vertices_card

theorem fourCandidates_vertex_cards_injective :
    Function.Injective
      (fun i => (fourCandidates i).1.vertices.card) := by
  intro i j hij
  simp only [fourCandidates_vertex_cards] at hij
  fin_cases i <;> fin_cases j <;>
    simp_all

theorem six_le_platonicCount_four :
    (6 : ℕ∞) ≤ platonicCount 4 :=
  coe_le_platonicCount_of_injective_vertexCard
    fourCandidates fourCandidates_vertex_cards_injective

end Submission.ExceptionalCandidates
