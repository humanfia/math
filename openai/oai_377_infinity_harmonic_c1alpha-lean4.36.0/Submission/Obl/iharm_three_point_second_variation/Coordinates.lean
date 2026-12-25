import Mathlib
import Submission.Obl.iharm_semiconvex_contact_jets.Assembly

noncomputable section
open Filter
open scoped Topology

namespace Submission.Obl.iharm_three_point_second_variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coordinateMap (i : Fin 3) : (Fin 3 → E) →L[ℝ] E :=
  ContinuousLinearMap.proj i

/-- Midpoint of the two endpoints. -/
def midpointMap : (Fin 3 → E) →L[ℝ] E :=
  (1 / 2 : ℝ) • (coordinateMap 0 + coordinateMap 1)

/-- Endpoint separation. -/
def separationMap : (Fin 3 → E) →L[ℝ] E :=
  coordinateMap 0 - coordinateMap 1

/-- The third point's displacement from the midpoint. -/
def mismatchMap : (Fin 3 → E) →L[ℝ] E :=
  coordinateMap 2 - midpointMap

@[simp] lemma midpointMap_apply (z : Fin 3 → E) :
    midpointMap z = (1 / 2 : ℝ) • (z 0 + z 1) := rfl

@[simp] lemma separationMap_apply (z : Fin 3 → E) :
    separationMap z = z 0 - z 1 := rfl

@[simp] lemma mismatchMap_apply (z : Fin 3 → E) :
    mismatchMap z = z 2 - (1 / 2 : ℝ) • (z 0 + z 1) := rfl

/-- Affine part of the test. -/
def affineMap (P : E) : (Fin 3 → E) →L[ℝ] ℝ :=
  (innerSL ℝ P).comp (coordinateMap 0) +
    (innerSL ℝ P).comp (coordinateMap 1) -
    (2 : ℝ) • (innerSL ℝ P).comp (coordinateMap 2)

@[simp] lemma affineMap_apply (P : E) (z : Fin 3 → E) :
    affineMap P z = inner ℝ P (z 0) + inner ℝ P (z 1) -
      2 * inner ℝ P (z 2) := rfl

end Submission.Obl.iharm_three_point_second_variation
