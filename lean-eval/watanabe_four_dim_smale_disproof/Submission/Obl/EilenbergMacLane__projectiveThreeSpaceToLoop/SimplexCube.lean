
module

public import Mathlib
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.HomotopyExtension
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexHomeomorphism

namespace Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
open Set Topology Metric
open scoped unitInterval

public noncomputable section

abbrev Q (n : ℕ) := Fin n → I
abbrev Bd (n : ℕ) := Cube.boundary (Fin n)

variable {X : Type*} [TopologicalSpace X]

open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open SecondHurewicz.SimplyConnected HigherHurewicz

/-- Change the boundary values of a map from the cube along a prescribed homotopy. -/
theorem cube_homotopy_extension {n : ℕ} (f : C(Q n, X))
    (h : C(I × Bd n, X)) (h0 : ∀ u : Bd n, h (0,u) = f u.val) :
    ∃ H : C(I × Q n, X), (∀ u, H (0,u) = f u) ∧
      ∀ t (u : Bd n), H (t,u.val) = h (t,u) := by
  let e := simplexCubeHomeomorph n
  let d := e.subtype (fun s ↦ (simplexCubeHomeomorph_boundary_iff n s).symm)
  let a := f.comp (ContinuousMap.ofClass e)
  let b := h.comp ((ContinuousMap.id I).prodMap (ContinuousMap.ofClass d))
  have hb (s) : b (0,s) = a s.val := h0 (d s)
  let F := extendBoundaryHomotopy a b hb
  refine ⟨F.comp ((ContinuousMap.id I).prodMap (ContinuousMap.ofClass e.symm)), fun u ↦ ?_, ?_⟩
  · exact (extendBoundaryHomotopy_bottom a b hb _).trans (congrArg f (e.apply_symm_apply u))
  · intro t u
    have hs := extendBoundaryHomotopy_side a b hb t (d.symm u)
    exact hs.trans (congrArg (fun v ↦ h (t,v)) (d.apply_symm_apply u))


end
end Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
