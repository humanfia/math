-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/ConstantAcyclic/ConvexExhaustion.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/ConstantAcyclic/ConvexExhaustion.lean.
-- Adapted from this LOT tree, o201/session x0734, commit 2ffd69c,
-- Submission/Lib/HS304ConstantSheafAcyclic/ConvexExhaustion.lean.
-- Accepted o167 helpers are imported rather than copied.
-- Adapted from: here:o201, session x0734, commit f099211;
-- Submission/Obl/hs304_local_point_normalization/ConvexExhaustion.lean.
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic

open TopologicalSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inner parallel set of a convex set is convex. -/
theorem convex_infDist_compl_superlevel {U : Set E} (hU : Convex ℝ U)
    (hUc : Uᶜ.Nonempty) (r : ℝ) : Convex ℝ {x | r ≤ Metric.infDist x Uᶜ} := by
  have iff_ball (x : E) : r ≤ Metric.infDist x Uᶜ ↔ Metric.ball x r ⊆ U := by
    rw [Metric.le_infDist hUc]
    constructor
    · intro h y hy
      by_contra hyU
      exact not_le_of_gt (by simpa only [Metric.mem_ball, dist_comm] using hy) (h hyU)
    · intro h y hy
      by_contra hdist
      exact hy (h (show y ∈ Metric.ball x r from by simpa only [Metric.mem_ball, dist_comm] using lt_of_not_ge hdist))
  intro x hx y hy a b ha hb hab
  apply (iff_ball _).mpr
  intro z hz
  let c : E := a • x + b • y
  let v : E := z - c
  have hxv : x + v ∈ U := (iff_ball x).mp hx (by
    change dist (x + v) x < r
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, v, c] using hz)
  have hyv : y + v ∈ U := (iff_ball y).mp hy (by
    change dist (y + v) y < r
    simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, v, c] using hz)
  have he : a • (x + v) + b • (y + v) = z := by
    calc
      a • (x + v) + b • (y + v) = a • x + b • y + (a + b) • v := by
        simp only [smul_add, add_smul]
        abel
      _ = z := by rw [hab, one_smul]; dsimp [v, c]; abel
  exact he ▸ hU hxv hyv ha hb hab

/-- Every convex open subset of a proper real normed vector space admits
a monotone compact convex exhaustion with an open cover inside its stages. -/
theorem convexOpen_compact_exhaustion [ProperSpace E]
    (U : Opens E) (hUc : Convex ℝ (U : Set E)) :
    ∃ (K : ℕ → Set E) (V : ℕ → Opens E),
      Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, Convex ℝ (K n)) ∧
      (∀ n, K n ⊆ U) ∧ (∀ n, (V n : Set E) ⊆ K n) ∧ U ≤ iSup V := by
  classical
  by_cases hne : (U : Set E)ᶜ.Nonempty
  · let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
    let K (n : ℕ) : Set E := Metric.closedBall 0 (n + 1 : ℝ) ∩
      {x | r n ≤ Metric.infDist x (U : Set E)ᶜ}
    let V (n : ℕ) : Opens E :=
      ⟨Metric.ball 0 (n + 1 : ℝ) ∩ {x | r n < Metric.infDist x (U : Set E)ᶜ},
        Metric.isOpen_ball.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))⟩
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hrmono {n m : ℕ} (hnm : n ≤ m) : r m ≤ r n := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hnm 1
    refine ⟨K, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n m hnm x hx
      exact ⟨Metric.closedBall_subset_closedBall
        (by exact_mod_cast Nat.add_le_add_right hnm 1) hx.1, (hrmono hnm).trans hx.2⟩
    · intro n
      exact (isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    · intro n
      exact (convex_closedBall 0 _).inter (convex_infDist_compl_superlevel hUc hne (r n))
    · intro n x hx
      by_contra hxU
      have hz : Metric.infDist x (U : Set E)ᶜ = 0 := Metric.infDist_zero_of_mem hxU
      exact not_le_of_gt (hr n) (hz ▸ hx.2)
    · intro n x hx
      exact ⟨Metric.ball_subset_closedBall hx.1, (show r n < Metric.infDist x (U : Set E)ᶜ from hx.2).le⟩
    · intro x hx
      have hδ : 0 < Metric.infDist x (U : Set E)ᶜ :=
        (U.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx)
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ‖x‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt hδ
      let n : ℕ := max n₁ n₂
      refine Opens.mem_iSup.mpr ⟨n, ?_⟩
      change x ∈ Metric.ball 0 (n + 1 : ℝ) ∩ {x | r n < Metric.infDist x (U : Set E)ᶜ}
      constructor
      · rw [Metric.mem_ball, dist_zero_right]
        have hn : (n₁ : ℝ) ≤ n := by exact_mod_cast Nat.le_max_left n₁ n₂
        linarith
      · exact lt_of_le_of_lt (hrmono (Nat.le_max_right n₁ n₂)) hn₂
  · have hUtop : U = ⊤ := by
      apply top_unique
      intro x hx
      by_contra hxU
      exact hne ⟨x, hxU⟩
    subst U
    let K : ℕ → Set E := fun n => Metric.closedBall 0 (n + 1 : ℝ)
    let V : ℕ → Opens E := fun n => ⟨Metric.ball 0 (n + 1 : ℝ), Metric.isOpen_ball⟩
    refine ⟨K, V, ?_, fun n => isCompact_closedBall _ _, fun n => convex_closedBall _ _,
      fun n => Set.subset_univ _, fun n => Metric.ball_subset_closedBall, ?_⟩
    · intro n m hnm
      exact Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hnm 1)
    · intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      refine Opens.mem_iSup.mpr ⟨n, ?_⟩
      change dist x 0 < n + 1
      rw [dist_zero_right]
      linarith

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic
