import Mathlib
import ChallengeDeps
import Submission.Lib.ModularCuspChart
import Submission.Lib.PrimeChartCompactification.AffineClosure
import Submission.Lib.PrimeChartCompactification.ChartModel
import Submission.Lib.FiniteProjectiveLineFiber
open AlgebraicGeometry CategoryTheory
open Submission.Lib Submission.Lib.ModularCuspChart
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
theorem Submission.Mazur.connected_closed_fiber_of_finite_projective_line_cover
    (C : Over base) (h : C ⟶ Over.mk (structureMap BaseRing)) :
    IsFinite h.left → IsIso C.hom.appTop → Section C →
      ConnectedSpace ↥(Limits.pullback C.hom
        (Spec.map (CommRingCat.ofHom (IsLocalRing.residue BaseRing)))) := by
  intro hfin hΓ s
  have := PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have w : h.left ≫ structureMap BaseRing = C.hom := h.w
  rw [← w] at hΓ ⊢
  exact FiniteProjectiveLineFiber.connected_closed_fiber_of_pointed_cover h.left s.left
    (by rw [w]; exact s.w)
