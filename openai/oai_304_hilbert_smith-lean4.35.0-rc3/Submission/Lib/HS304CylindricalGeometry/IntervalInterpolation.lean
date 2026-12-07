-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

/-- When two intervals are ordered and disjoint apart from possible common
endpoints, interpolation can agree only at the touching endpoints. Degenerate
intervals are included. -/
theorem intervalInterpolation_eq_iff_of_separated
    {a b c d s t : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    a + s * (b - a) = c + t * (d - c) ↔
      (s = 1 ∨ a = b) ∧ b = c ∧ (t = 0 ∨ c = d) := by
  constructor
  · intro h
    have hleft : a + s * (b - a) ≤ b := by nlinarith
    have hright : c ≤ c + t * (d - c) := by nlinarith
    have heq : b = c := by linarith
    have hmul : (1 - s) * (b - a) = 0 := by nlinarith
    have hmul' : t * (d - c) = 0 := by linarith
    refine ⟨?_, heq, ?_⟩
    · rcases mul_eq_zero.mp hmul with hs | hb
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases mul_eq_zero.mp hmul' with ht | hd
      · exact Or.inl ht
      · exact Or.inr (by linarith)
  · rintro ⟨hs | hs, hbc, ht | ht⟩ <;> nlinarith

/-- For one interval, only its collapse can identify two parameters. -/
theorem intervalInterpolation_eq_iff {a b s t : ℝ} :
    a + s * (b - a) = a + t * (b - a) ↔ s = t ∨ a = b := by
  rw [add_right_inj, mul_eq_mul_right_iff]
  simp only [sub_eq_zero, eq_comm]

/-- The kernel of ordered interval interpolation is completely determined by
which endpoints coincide. This remains true where several consecutive intervals
collapse, and the coincidence pattern may vary with an external parameter. -/
theorem orderedIntervalInterpolation_eq_iff {n : ℕ}
    (r v : Fin (n + 2) → ℝ) (hr : Monotone r) (hv : Monotone v)
    (heq : ∀ i j, r i = r j ↔ v i = v j)
    (i j : Fin (n + 1)) (a b : unitInterval) :
    r i.castSucc + a.val * (r i.succ - r i.castSucc) =
        r j.castSucc + b.val * (r j.succ - r j.castSucc) ↔
      v i.castSucc + a.val * (v i.succ - v i.castSucc) =
        v j.castSucc + b.val * (v j.succ - v j.castSucc) := by
  have hordered (i j : Fin (n + 1)) (hij : i < j) (a b : unitInterval) :
      r i.castSucc + a.val * (r i.succ - r i.castSucc) =
          r j.castSucc + b.val * (r j.succ - r j.castSucc) ↔
        v i.castSucc + a.val * (v i.succ - v i.castSucc) =
          v j.castSucc + b.val * (v j.succ - v j.castSucc) := by
    have hi : i.castSucc ≤ i.succ := by change i.val ≤ i.val + 1; omega
    have hj : j.castSucc ≤ j.succ := by change j.val ≤ j.val + 1; omega
    have hij' : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    rw [intervalInterpolation_eq_iff_of_separated (hr hi) (hr hij') (hr hj)
      a.property.1 a.property.2 b.property.1 b.property.2,
      intervalInterpolation_eq_iff_of_separated (hv hi) (hv hij') (hv hj)
      a.property.1 a.property.2 b.property.1 b.property.2,
      heq, heq, heq]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hordered i j hij a b
  · rw [intervalInterpolation_eq_iff, intervalInterpolation_eq_iff, heq]
  · exact (eq_comm.trans (hordered j i hji b a)).trans eq_comm

/-- For two weakly ordered finite lists, preserving adjacent coincidences
already preserves the entire equality pattern. -/
theorem monotone_fin_coincidences_of_adjacent {k : ℕ}
    (r s : Fin (k + 1) → ℝ) (hr : Monotone r) (hs : Monotone s)
    (hadj : ∀ j : Fin k, r j.castSucc = r j.succ ↔ s j.castSucc = s j.succ) :
    ∀ i j, r i = r j ↔ s i = s j := by
  have hmain : ∀ j i : Fin (k + 1), i ≤ j → (r i = r j ↔ s i = s j) := by
    intro j
    induction j using Fin.induction with
    | zero =>
        intro i hi
        have hi' : i = 0 := by apply Fin.ext; change i.val = 0; have hh : i.val ≤ 0 := hi; omega
        subst i
        simp
    | succ j ih =>
        intro i hij
        by_cases heq : i = j.succ
        · subst i
          simp
        have hi : i ≤ j.castSucc := by
          change i.val ≤ j.val
          change i.val ≤ j.val + 1 at hij
          have hn : i.val ≠ j.val + 1 := fun h => heq (Fin.ext h)
          omega
        have hj : j.castSucc ≤ j.succ := by change j.val ≤ j.val + 1; omega
        have hsplit_r : r i = r j.succ ↔ r i = r j.castSucc ∧ r j.castSucc = r j.succ := by
          have h₀ := hr hi
          have h₁ := hr hj
          constructor
          · intro h
            constructor <;> linarith
          · rintro ⟨h₀, h₁⟩
            exact h₀.trans h₁
        have hsplit_s : s i = s j.succ ↔ s i = s j.castSucc ∧ s j.castSucc = s j.succ := by
          have h₀ := hs hi
          have h₁ := hs hj
          constructor
          · intro h
            constructor <;> linarith
          · rintro ⟨h₀, h₁⟩
            exact h₀.trans h₁
        rw [hsplit_r, hsplit_s, ih i hi, hadj j]
  intro i j
  rcases le_total i j with hij | hji
  · exact hmain j i hij
  · exact (eq_comm.trans (hmain i j hji)).trans eq_comm

end Submission.Lib.HS304CylindricalGeometry
