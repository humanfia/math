import Submission.Candidates
import Submission.H3Regular
import Submission.H4Cell120Regular
import Submission.H4Cell600Regular
import Submission.TwentyFourCell

namespace Submission.ExceptionalLowerBounds

open LeanEval.Geometry.PlatonicClassification
open Submission.Candidates
open Submission.H3Models
open Submission.Helpers
open Submission.H3Regular
open Submission.H4Cell120
open Submission.H4Cell120Regular
open Submission.H4Cell600Regular
open Submission.H4Models
open Submission.TwentyFourCell

/-- The three standard solids together with the coordinate icosahedron and
dodecahedron. -/
noncomputable def threeCandidates : Fin 5 → regularPolytopes 3 :=
  ![standardCandidates 2 0,
    standardCandidates 2 1,
    standardCandidates 2 2,
    regularIcosahedron,
    regularDodecahedron]

@[simp]
theorem threeCandidates_vertices_card (i : Fin 5) :
    (threeCandidates i).1.vertices.card = ![4, 8, 6, 12, 20] i := by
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
  simp only [threeCandidates_vertices_card] at hij
  fin_cases i <;> fin_cases j <;>
    simp_all

theorem threeCandidates_pairwise_nonsimilar
    (i j : Fin 5)
    (hij : regularSimilar 3
      (threeCandidates i) (threeCandidates j)) :
    i = j := by
  apply threeCandidates_vertex_cards_injective
  exact similar_vertex_card_eq hij

theorem five_le_platonicCount_three :
    5 ≤ platonicCount 3 :=
  le_platonicCount_of_pairwise_nonsimilar
    threeCandidates threeCandidates_pairwise_nonsimilar

/-- The three standard four-polytopes and the three exceptional
four-dimensional Coxeter models. -/
noncomputable def fourCandidates : Fin 6 → regularPolytopes 4 :=
  ![standardCandidates 3 0,
    standardCandidates 3 1,
    standardCandidates 3 2,
    regularTwentyFourCell,
    regularCell600,
    regularCell120]

@[simp]
theorem fourCandidates_vertices_card (i : Fin 6) :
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
  simp only [fourCandidates_vertices_card] at hij
  fin_cases i <;> fin_cases j <;>
    simp_all

theorem fourCandidates_pairwise_nonsimilar
    (i j : Fin 6)
    (hij : regularSimilar 4 (fourCandidates i) (fourCandidates j)) :
    i = j := by
  apply fourCandidates_vertex_cards_injective
  exact similar_vertex_card_eq hij

/-- The six coordinate realizations give all required distinct lower-bound
classes in dimension four. -/
theorem six_le_platonicCount_four :
    6 ≤ platonicCount 4 :=
  le_platonicCount_of_pairwise_nonsimilar
    fourCandidates fourCandidates_pairwise_nonsimilar

end Submission.ExceptionalLowerBounds
