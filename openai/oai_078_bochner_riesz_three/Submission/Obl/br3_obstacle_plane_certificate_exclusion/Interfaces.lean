import Mathlib
import ChallengeDeps

namespace Submission.Obl.br3_obstacle_plane_certificate_exclusion

open MeasureTheory Filter
open scoped Topology

/-- Strong one-sided mean trace on the tangent half-ball. -/
def MeanTrace := fun (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) => Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧ (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))

/-- All transverse rate traces and the two horizontal-BV deficit traces. -/
def CurveTraces (c : Fin 4 → ℝ) (a : Fin 4 → (ℝ × ℝ) → ℝ)
    (D : (ℝ × ℝ) → ℝ) (b : ℝ → ℝ) (u : ℝ)
    (A : Fin 2 → Fin 4 → ℝ) (d : Fin 2 → ℝ) : Prop :=
  ∀ k : Fin 2, MeanTrace D (b u) u (-deriv b u) (d k) k ∧
    ∀ j : Fin 4, c j ≠ -deriv b u →
      MeanTrace (a j) (b u) u (-deriv b u) (A k j) k

/-- The robust generic laws, including coordinate bounds. -/
def RobustLaw (L m : ℝ) (c : Fin 4 → ℝ) := fun (s : ℝ) (r : Fin 4 → ℝ) => (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧ (let B := (∑ j, r j)-2; let F := (∑ j, c j*r j)-m; (0 < r 0 → r 3 < 1 → 1+s ≤ F-L/2*B) ∧ (0 < r 0 → 1+s ≤ F+L*(1-r 3)) ∧ (r 3 < 1 → 1+s ≤ F-L*B+L*r 0) ∧ (0 < r 0 → r 3 < 1 → ∀ v : ℝ, 0 ≤ v → v ≤ L/2 → 1+s ≤ F-v*B+(L-v)*(1-r 3)))

/-- Characteristic components have zero coefficient in the contact score. -/
theorem contact_score_of_matching (c r A : Fin 4 → ℝ)
    {p s γ β m e d : ℝ} (he : e = d)
    (hr : ∀ j, c j ≠ p → r j = A j)
    (htrace : (∑ j, (c j-p)*A j)+d = -2*p+(1-γ)*m+2*s-β) :
    (∑ j, c j*r j)-m-p*((∑ j, r j)-2)+e = 2*s-β-γ*m := by
  have hsum : (∑ j, (c j-p)*r j) = ∑ j, (c j-p)*A j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : c j = p
    · simp only [hj, sub_self, zero_mul]
    · rw [hr j hj]
  have hexpand : (∑ j, (c j-p)*r j) = (∑ j, c j*r j)-p*(∑ j, r j) := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hid : (∑ j, c j*r j)-p*(∑ j, r j)+e = -2*p+(1-γ)*m+2*s-β := by
    calc
      (∑ j, c j*r j)-p*(∑ j, r j)+e = (∑ j, (c j-p)*r j)+e := by rw [hexpand]
      _ = (∑ j, (c j-p)*A j)+d := by rw [hsum, he]
      _ = _ := htrace
  nlinarith [hid]

end Submission.Obl.br3_obstacle_plane_certificate_exclusion
