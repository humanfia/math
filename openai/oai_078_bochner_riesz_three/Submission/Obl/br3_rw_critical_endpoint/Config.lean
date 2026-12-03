import Mathlib
import Submission.Lib.BR3Incidence

/-!
# The configurations of the frozen statement, and the endpoint bound `Bound s α`

`Cfg ρ η s P m T` collects the hypotheses of the frozen statement at scale `ρ`
with input loss `η` and exponents `(s, 2 - s)`. `Bound s α` is the frozen
conclusion with output exponent `-1 + α`, in the same quantifier shape.
-/

namespace Submission.Obl.br3_rw_critical_endpoint.Boot

open Submission.Lib.BR3Incidence (Plane)

/-- The hypotheses of the frozen statement at scale `ρ` with loss `η`. -/
structure Cfg (ρ η s : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop where
  nonempty : P.Nonempty
  box : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y
  frost : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ (2 - s) * P.card
  mpos : 0 < m
  fiber : ∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
    (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧
    (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)

/-- The endpoint bound with output exponent `-1 + α`. -/
def Bound (s α : ℝ) : Prop :=
  ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), Cfg ρ η s P m T →
      c * ρ ^ (-1 + α) * m ≤ ((P.biUnion T).card : ℝ)

/-- Every configuration has at least `m` lines. -/
theorem Cfg.m_le_card {ρ η s : ℝ} {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (h : Cfg ρ η s P m T) : (m : ℝ) ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨x, hx⟩ := h.nonempty
  have hsub : T x ⊆ P.biUnion T := Finset.subset_biUnion_of_mem T hx
  rw [← (h.fiber x hx).1]
  exact_mod_cast Finset.card_le_card hsub

/-- The trivial bound: exponent `-1 + 1 = 0`. -/
theorem bound_one (s : ℝ) : Bound s 1 := by
  refine ⟨1, 1, 1, one_pos, one_pos, one_pos, ?_⟩
  intro ρ hρ _ P m T h
  have : ρ ^ (-1 + 1 : ℝ) = 1 := by norm_num
  rw [this, one_mul, one_mul]
  exact h.m_le_card

/-- A larger output exponent is weaker. -/
theorem Bound.mono {s α α' : ℝ} (h : Bound s α) (hα : α ≤ α') : Bound s α' := by
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, hb⟩ := h
  refine ⟨η, min ρ₀ 1, c, hη, lt_min hρ₀ one_pos, hc, ?_⟩
  intro ρ hρ hρ₁ P m T hcfg
  have hρ1 : ρ ≤ 1 := (lt_min_iff.mp hρ₁).2.le
  have hpow : ρ ^ (-1 + α') ≤ ρ ^ (-1 + α) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  calc
    c * ρ ^ (-1 + α') * m ≤ c * ρ ^ (-1 + α) * m := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg m)
      exact mul_le_mul_of_nonneg_left hpow hc.le
    _ ≤ _ := hb ρ hρ (lt_min_iff.mp hρ₁).1 P m T hcfg

end Submission.Obl.br3_rw_critical_endpoint.Boot
