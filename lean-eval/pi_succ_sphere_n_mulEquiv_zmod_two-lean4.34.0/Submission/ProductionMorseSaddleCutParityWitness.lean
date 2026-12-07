import Submission.ProductionMorseSaddleCutParityDescent
import Submission.ProductionMorseSaddleOrientedCutParityMain

/-!
# Auxiliary lemmas for flip-second arc recovery

Generic helpers prepared for the orientation core of the saddle cut parity:
directed cut-end memberships, small-time injectivity of the intrinsic flow,
sign propagation on preconnected sets, and finite selectors.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

open Set Function Metric Filter
open scoped RealInnerProductSpace ContDiff Topology unitInterval

namespace Submission

variable {n : ℕ}

/-! ## Generic helpers -/

theorem exists_fin_four_ne_ne : ∀ i j : Fin 4, ∃ r : Fin 4, r ≠ i ∧ r ≠ j := by
  decide

/-- Two values of a nonvanishing continuous function on a preconnected set
have positive product. -/
theorem mul_pos_of_preconnected_ne_zero {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : IsPreconnected s) {f : α → ℝ}
    (hf : ContinuousOn f s) (hne : ∀ x ∈ s, f x ≠ 0)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) : 0 < f x * f y := by
  rcases lt_or_gt_of_ne (hne x hx) with hxneg | hxpos
  · rcases lt_or_gt_of_ne (hne y hy) with hyneg | hypos
    · exact mul_pos_of_neg_of_neg hxneg hyneg
    · exfalso
      obtain ⟨z, hz, hz0⟩ := hs.intermediate_value₂ hx hy hf
        continuousOn_const (le_of_lt hxneg) (le_of_lt hypos)
      exact hne z hz hz0
  · rcases lt_or_gt_of_ne (hne y hy) with hyneg | hypos
    · exfalso
      obtain ⟨z, hz, hz0⟩ := hs.intermediate_value₂ hy hx hf
        continuousOn_const (le_of_lt hyneg) (le_of_lt hxpos)
      exact hne z hz hz0
    · exact mul_pos hxpos hypos

namespace SimpleClosedOrbitParam.CyclicMarking

variable {X : FramedLevelSet n} {V : TamedField X}
variable {P : SimpleClosedOrbitParam X V} {k : ℕ}

theorem point_sourceLabel_mem_cyclicCutRange (A : P.CyclicMarking k)
    (i : Fin (k + 1)) :
    A.point (A.cyclicCutSourceLabel i) ∈ A.cyclicCutRange i := by
  rw [← A.range_cyclicCutPath i]
  exact ⟨0, (A.cyclicCutPath i).source⟩

theorem point_targetLabel_mem_cyclicCutRange (A : P.CyclicMarking k)
    (i : Fin (k + 1)) :
    A.point (A.cyclicCutTargetLabel i) ∈ A.cyclicCutRange i := by
  rw [← A.range_cyclicCutPath i]
  exact ⟨1, (A.cyclicCutPath i).target⟩

end SimpleClosedOrbitParam.CyclicMarking

namespace TamedField

variable {X : FramedLevelSet n} (V : TamedField X)

/-- Small flow times are uniquely determined by their flow points. -/
theorem flow_time_eq_of_small {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ X.fiber) {τ d : ℝ}
    (hτ : |τ| < V.fundamentalPeriod hp / 2)
    (hd : |d| < V.fundamentalPeriod hp / 2)
    (heq : V.flow p τ = V.flow p d) : τ = d := by
  have hmem := (V.flow_eq_iff_sub_mem_zmultiples hp τ d).mp heq
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hper : 0 < V.fundamentalPeriod hp := V.fundamentalPeriod_pos hp
  have habs : |τ - d| < V.fundamentalPeriod hp := by
    calc
      |τ - d| ≤ |τ| + |d| := abs_sub _ _
      _ < V.fundamentalPeriod hp := by linarith
  have hz' : (z : ℝ) * V.fundamentalPeriod hp = τ - d := by
    rw [← hz]
    simp [zsmul_eq_mul]
  by_cases hz0 : z = 0
  · rw [hz0] at hz'
    simp at hz'
    linarith [hz'.symm]
  · exfalso
    have hzabs : (1 : ℝ) ≤ |(z : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
      calc
        (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast h1
        _ = |(z : ℝ)| := by
          rw [Int.cast_abs]
    have h2 : V.fundamentalPeriod hp ≤ |τ - d| := by
      rw [← hz', abs_mul]
      calc
        V.fundamentalPeriod hp = 1 * V.fundamentalPeriod hp := by ring
        _ ≤ |(z : ℝ)| * |V.fundamentalPeriod hp| := by
          rw [abs_of_pos hper]
          exact mul_le_mul_of_nonneg_right hzabs hper.le
    linarith

end TamedField

end Submission
