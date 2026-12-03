import Submission.Lib.HS304TestTopology.BallPolyhedron
import Submission.Lib.HS304SheafWitt
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace Submission.Obl.hs304_compact_cylinder_neutral
open Set Metric
open Submission.Lib.HS304SheafWitt
noncomputable section

theorem exists_intervalClosedBallHomeomorph (n : ℕ) :
    ∃ e : unitInterval × (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∀ x, (e x).val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔
        (0 : ℝ) < x.1.val ∧ x.1.val < 1 ∧
          x.2.val ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  let a : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod, add_comm])
  let S' : Set (EuclideanSpace ℝ (Fin (n + 1))) := a '' S
  have hc : Convex ℝ S' :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).linear_image a.toLinearMap
  have hk : IsCompact S' := (isCompact_Icc.prod (isCompact_closedBall _ _)).image a.continuous
  have hS : (interior S).Nonempty := by
    refine ⟨((1 / 2 : ℝ), 0), ?_⟩
    change ((1 / 2 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈
      interior (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    rw [interior_prod_eq, interior_Icc, interior_closedBall _ one_ne_zero]
    exact ⟨⟨by norm_num, by norm_num⟩, mem_ball_self zero_lt_one⟩
  have hi : (interior S').Nonempty := by
    rw [show S' = a.toHomeomorph '' S from rfl, ← a.toHomeomorph.image_interior]
    exact hS.image a
  obtain ⟨h, hhI, hhC, hhF⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hk.isBounded
  have hhS : h '' S' = closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    simpa only [hk.isClosed.closure_eq] using hhC
  let b : unitInterval × (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ S :=
    (Homeomorph.Set.prod (Icc (0 : ℝ) 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).symm
  let e := b.trans ((a.toHomeomorph.image S).trans
    ((h.image S').trans (Homeomorph.setCongr hhS)))
  refine ⟨e, fun x => ?_⟩
  have he : (e x).val = h (a (x.1.val, x.2.val)) := rfl
  change (e x).val ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔ _
  rw [he, ← hhI, h.injective.mem_set_image]
  change a (x.1.val, x.2.val) ∈ interior (a.toHomeomorph '' S) ↔ _
  rw [← a.toHomeomorph.image_interior]
  change a.toHomeomorph (x.1.val, x.2.val) ∈ a.toHomeomorph '' interior S ↔ _
  rw [a.toHomeomorph.injective.mem_set_image]
  change (x.1.val, x.2.val) ∈
    interior (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ↔ _
  rw [interior_prod_eq, interior_Icc, interior_closedBall _ one_ne_zero]
  exact and_assoc

/-- Ball coordinates for the prism, with its full open interior retained. -/
def intervalBallHomeomorph (n : ℕ) :
    unitInterval × (TestSpace.closedBall n).top ≃ₜ (TestSpace.closedBall (n + 1)).top :=
  (exists_intervalClosedBallHomeomorph n).choose

theorem intervalBallHomeomorph_interior_iff (n : ℕ)
    (x : unitInterval × (TestSpace.closedBall n).top) :
    (intervalBallHomeomorph n x).val ∈ Metric.ball 0 1 ↔
      (0 : ℝ) < x.1.val ∧ x.1.val < 1 ∧ x.2.val ∈ Metric.ball 0 1 :=
  (exists_intervalClosedBallHomeomorph n).choose_spec x

end
end Submission.Obl.hs304_compact_cylinder_neutral
