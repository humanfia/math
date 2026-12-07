import Submission.P2M.Context_5c0d448ff19f4dbca0e219bb23ac2fac
import Submission.Theorems.Thm_Geometry_Equichordal_upperHalfPlane_crosscuts_intersect_of_alternating_endpoints
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic
                                                                                                    
                                    
                     

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_332e9949c4354eb79b3405fb3f53a028.solution (α : UpperCrosscut) (hl : α.left < 0) (hr : 0 < α.right)
    (hcenter : α.left + α.right ≠ 0) :
    ∃ s t : Ioo (0 : ℝ) 1,
      α.path ⟨s, s.2.1.le, s.2.2.le⟩ =
        -star (α.path ⟨t, t.2.1.le, t.2.2.le⟩) := by
  let β : UpperCrosscut := {
    path := ⟨fun t => -star (α.path (unitInterval.symm t)),
      (α.path.continuous.comp unitInterval.continuous_symm).star.neg⟩
    injective := by
      intro s t hst
      change -star (α.path (unitInterval.symm s)) =
        -star (α.path (unitInterval.symm t)) at hst
      have heq := congrArg (fun z : ℂ => -star z) hst
      simp only [star_neg, star_star, neg_neg] at heq
      exact unitInterval.symm_involutive.injective (α.injective heq)
    left := -α.right
    right := -α.left
    left_lt_right := neg_lt_neg α.left_lt_right
    endpoint_zero := by
      change -star (α.path (unitInterval.symm 0)) = ((-α.right : ℝ) : ℂ)
      rw [unitInterval.symm_zero]
      change -star (α.path ⟨1, by norm_num⟩) = ((-α.right : ℝ) : ℂ)
      rw [α.endpoint_one]
      simp [Complex.star_def]
    endpoint_one := by
      change -star (α.path (unitInterval.symm 1)) = ((-α.left : ℝ) : ℂ)
      rw [unitInterval.symm_one]
      change -star (α.path ⟨0, by norm_num⟩) = ((-α.left : ℝ) : ℂ)
      rw [α.endpoint_zero]
      simp [Complex.star_def]
    interior_upper := by
      intro t
      let u : Ioo (0 : ℝ) 1 := ⟨1 - t.1, by
        constructor <;> linarith [t.2.1, t.2.2]⟩
      change 0 < (-star (α.path ⟨u.1, u.2.1.le, u.2.2.le⟩)).im
      simpa [Complex.star_def] using α.interior_upper u }
  have halt :
      (α.left < β.left ∧ β.left < α.right ∧ α.right < β.right) ∨
      (β.left < α.left ∧ α.left < β.right ∧ β.right < α.right) := by
    rcases lt_or_gt_of_ne hcenter with hneg | hpos
    · left
      dsimp only [β]
      constructor
      · linarith
      constructor <;> linarith
    · right
      dsimp only [β]
      constructor
      · linarith
      constructor <;> linarith
  obtain ⟨s, t, hst⟩ :=
    upperHalfPlane_crosscuts_intersect_of_alternating_endpoints α β halt
  let u : Ioo (0 : ℝ) 1 := ⟨1 - t.1, by
    constructor <;> linarith [t.2.1, t.2.2]⟩
  exact ⟨s, u, hst⟩

