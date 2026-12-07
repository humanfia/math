-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/TypeIPush.lean.
-- Adapted from: here:o050
-- Model and boundary lemmas adapted from o005/x0068, 3f67366, Submission/Obl/Disk__framedTetrahedronPeriod/TypeIPush.lean.
import Submission.Lib.SurgeryVertex
import Submission.Lib.MeridianWinding
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# A point-pushing map for the type-I vertex

Work in three-space with two parallel drilled tubes and one interior marked
ball. Move the ball along the commutator of the two meridians, fixing a
neighborhood of each tube and of the outer boundary throughout.
-/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.TypeIPush

open Set Metric
open Submission.Lib.MeridianLinks.PlaneMeridians
open scoped unitInterval ContDiff Manifold

noncomputable section

abbrev V := Submission.Lib.SurgeryVertex.V
abbrev Model := Submission.Lib.SurgeryVertex.Push
abbrev word := Submission.Lib.MeridianLinks.PlaneMeridians.commutator
abbrev center := Submission.Lib.SurgeryVertex.wordCenter

@[simp] theorem center_one : Submission.Lib.SurgeryVertex.wordCenter 1 = 0 := by
  delta Submission.Lib.SurgeryVertex.wordCenter
  rw [Path.target]
  rfl

namespace Model

variable (M : Model)

/-- The drilled three-ball with the smaller marked ball removed. -/
def region : Set V := {x | ‖x‖ ≤ M.R ∧ M.r ≤ ‖x.fst-1‖ ∧ M.r ≤ ‖x.fst-(-1)‖ ∧ M.r/2 ≤ ‖x‖}

/-- The end of the push as a smooth diffeomorphism of the ambient three-space. -/
def push : V ≃ₘ[ℝ] V where
  toEquiv := M.move 1
  contMDiff_toFun := (M.smooth 1).contMDiff
  contMDiff_invFun := (M.smooth_inv 1).contMDiff

theorem push_outside : M.regionᶜ.EqOn M.push id := by
  intro x hx
  change M.move 1 x = x
  by_cases ho : M.R ≤ ‖x‖
  · exact M.exterior _ _ (by linarith [M.positive])
  by_cases hr : ‖x.fst-1‖ ≤ M.r
  · exact M.tunnels _ _ 1 (Or.inl rfl) (by linarith [M.positive])
  by_cases hl : ‖x.fst-(-1)‖ ≤ M.r
  · exact M.tunnels _ _ (-1) (Or.inr rfl) (by linarith [M.positive])
  have hm : ‖x‖ < M.r/2 := lt_of_not_ge (fun h ↦ hx ⟨(lt_of_not_ge ho).le,
    (lt_of_not_ge hr).le,(lt_of_not_ge hl).le,h⟩)
  rw [M.translate _ _ (by linarith [M.positive]),center_one,zero_add]

theorem mapsTo_push : MapsTo M.push M.region M.region := by
  intro x hx
  by_contra ho
  have eq : M.push x = x := M.push.injective (M.push_outside (x := M.push x) ho)
  exact ho (eq.symm ▸ hx)

theorem mapsTo_push_inv : MapsTo M.push.symm M.region M.region := by
  intro x hx
  by_contra ho
  have eq := M.push_outside ho
  rw [M.push.apply_symm_apply] at eq
  apply ho
  change x = M.push.symm x at eq
  rwa [← eq]

end Model
end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.TypeIPush
