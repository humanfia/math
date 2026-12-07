-- Adapted from: here:root
import Submission.Lib.ReebFlow.Flow
import Submission.Lib.ReebFlow.IntegralCurve
import Submission.Lib.ReebDynamics
import Submission.Lib.SmoothFlow

/-! # Reeb fields and their flows on compact contact three-manifolds -/

namespace Submission.Lib.ReebFlow

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ReebDynamics
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]
  {α : OneForm I (M := M)} {dα : TwoForm I (M := M)} {R : (x : M) → TangentSpace I x}

/-- An aperiodic Reeb flow satisfies the return-map condition in the definition
of a bumpy flow vacuously. Consequently, existence of a positive return for
all bumpy Reeb flows on the given manifold implies the full orbit theorem. -/
theorem hasClosedReebOrbit_of_bumpy_return (hα : IsContactForm3 I α dα)
    (hR : IsReebVectorField I α dα R)
    (h : ∀ b : BumpyReebFlow I M, ∃ x T, 0 < T ∧ b.flow T x = x) :
    HasClosedReebOrbit I R := by
  let X : SmoothVectorField I (M := M) := ⟨R, contMDiff_reeb hα hR⟩
  obtain ⟨φ, hφ⟩ := exists_integratingFlow (X.contMDiff.of_le (by simp))
  by_contra hno
  have hfree (x : M) (T : ℝ) (hT : 0 < T) (hx : φ T x = x) : False := by
    apply hno
    apply (hasClosedReebOrbit_iff_exists_noninjective hα hR).mpr
    refine ⟨fun t ↦ φ t x, hφ x, fun hinj ↦ hT.ne' ?_⟩
    exact hinj (hx.trans (φ.map_zero_apply x).symm)
  let b : BumpyReebFlow I M := {
    form := α
    dform := dα
    field := X
    contact := hα
    reeb := hR
    flow := φ
    smooth := SmoothFlow.contMDiff_flow X.contMDiff φ hφ
    integral := fun x ↦ integralCurve_of_isMIntegralCurve (hφ x) X.contMDiff
    nondegenerate := fun x T hT hx ↦ (hfree x T hT hx).elim }
  obtain ⟨x, T, hT, hx⟩ := h b
  exact hfree x T hT hx

end Submission.Lib.ReebFlow
