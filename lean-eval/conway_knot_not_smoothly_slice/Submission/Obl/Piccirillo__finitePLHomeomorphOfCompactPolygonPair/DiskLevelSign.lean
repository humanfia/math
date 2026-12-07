import Mathlib

open Set Function Metric Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A continuous scalar which vanishes on exactly the rim of the disk
has one strict sign throughout the interior. -/
theorem signed_disk_level (f : ↥(closedBall (0:ℂ) 1) → ℝ) (cf : Continuous f)
    (zero : ∀ z, f z = 0 ↔ ‖z.val‖ = 1) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ z, a * f z ≤ 0 := by
  let U := ball (0:ℂ) 1
  let j (x : U) : ↥(closedBall (0:ℂ) 1) := ⟨x,ball_subset_closedBall x.2⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (convex_ball (0:ℂ) (1:ℝ)).isPreconnected
  have pc := isPreconnected_range (cf.comp cj)
  have exclude : (0:ℝ) ∉ range (f ∘ j) := by
    rintro ⟨z,hz⟩
    exact (mem_ball_zero_iff.mp z.2).ne ((zero (j z)).mp hz)
  let o : U := ⟨0,by simp [U]⟩
  have mem (z : U) : f (j z) ∈ range (f ∘ j) := mem_range_self z
  by_cases neg : f (j o) ≤ 0
  · refine ⟨1,Or.inl rfl,fun z => ?_⟩
    rw [one_mul]
    by_contra! h
    have lt : ‖z.val‖ < 1 := (mem_closedBall_zero_iff.mp z.2).lt_of_ne (fun hz => h.ne' ((zero z).mpr hz))
    exact exclude (pc.Icc_subset (mem o) (mem ⟨z.val,mem_ball_zero_iff.mpr lt⟩) ⟨neg,h.le⟩)
  · refine ⟨-1,Or.inr rfl,fun z => ?_⟩
    rw [neg_one_mul,neg_nonpos]
    by_contra! h
    have lt : ‖z.val‖ < 1 := (mem_closedBall_zero_iff.mp z.2).lt_of_ne (fun hz => h.ne ((zero z).mpr hz))
    exact exclude (pc.Icc_subset (mem ⟨z.val,mem_ball_zero_iff.mpr lt⟩) (mem o)
      ⟨h.le,(lt_of_not_ge neg).le⟩)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
