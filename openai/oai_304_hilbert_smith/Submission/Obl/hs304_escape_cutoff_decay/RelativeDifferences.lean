import Mathlib

/-!
Taken from x0264's branch of o068 (commit 3b41be0). The telescoping argument is adapted from x0169's
Submission/Obl/hs304_escape_products/SecondDifference.lean, kept on the
parent branch refs/merged/o051/x0169. Here the translating element is fixed,
and the reverse comparison may have an arbitrary positive constant.
-/

namespace Submission.Obl.hs304_escape_cutoff_decay

variable {G : Type*} [Group G]

/-- Relative stability of one translation difference gives reciprocal decay
along a finite power string, with a reverse-comparison constant. -/
theorem decay_of_relative_stability
    (V : Set G) (F : G → ℝ) (g : G) (p C M : ℝ) (hC : 0 < C)
    (hbound : ∀ z, |F z| ≤ M)
    (hmajor : ∀ y, |F (g * y) - F y| ≤ p)
    (hwitness : ∃ z, p ≤ C * |F (g * z) - F z|)
    (hsecond : ∀ h, h ∈ V → ∀ y,
      |(F (g * (h * y)) - F (h * y)) - (F (g * y) - F y)| ≤ p / (2 * C))
    (n : ℕ) (hwindow : ∀ i : ℕ, i ≤ n → g ^ i ∈ V) :
    ∀ y, ((n : ℝ) + 1) * |F (g * y) - F y| ≤ 4 * C * M := by
  obtain ⟨z, hz⟩ := hwitness
  let a := F (g * z) - F z
  have hhalf : p / (2 * C) ≤ |a| / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * C)).mpr
    dsimp [a]
    nlinarith
  have herror : ∀ m : ℕ, m ≤ n + 1 →
      |F (g ^ m * z) - F z - (m : ℝ) * a| ≤ (m : ℝ) * (|a| / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hi := ih (by omega)
      have hs : |F (g ^ (m + 1) * z) - F (g ^ m * z) - a| ≤ |a| / 2 := by
        have hh := (hsecond (g ^ m) (hwindow m (by omega)) z).trans hhalf
        simpa only [a, pow_succ', mul_assoc] using hh
      calc
        |F (g ^ (m + 1) * z) - F z - ((m + 1 : ℕ) : ℝ) * a| =
            |(F (g ^ m * z) - F z - (m : ℝ) * a) +
              (F (g ^ (m + 1) * z) - F (g ^ m * z) - a)| := by
          congr 1
          push_cast
          ring
        _ ≤ |F (g ^ m * z) - F z - (m : ℝ) * a| +
              |F (g ^ (m + 1) * z) - F (g ^ m * z) - a| := abs_add_le _ _
        _ ≤ (m : ℝ) * (|a| / 2) + |a| / 2 := add_le_add hi hs
        _ = ((m + 1 : ℕ) : ℝ) * (|a| / 2) := by push_cast; ring
  let m := n + 1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmain : (m : ℝ) * |a| ≤ 2 * M + (m : ℝ) * (|a| / 2) := by
    calc
      (m : ℝ) * |a| = |(m : ℝ) * a| := by rw [abs_mul, abs_of_nonneg hm0]
      _ = |(F (g ^ m * z) - F z) -
            (F (g ^ m * z) - F z - (m : ℝ) * a)| := by congr 1; ring
      _ ≤ |F (g ^ m * z) - F z| +
            |F (g ^ m * z) - F z - (m : ℝ) * a| := abs_sub _ _
      _ ≤ (|F (g ^ m * z)| + |F z|) + (m : ℝ) * (|a| / 2) :=
        add_le_add (abs_sub _ _) (herror m le_rfl)
      _ ≤ (M + M) + (m : ℝ) * (|a| / 2) :=
        add_le_add (add_le_add (hbound _) (hbound _)) le_rfl
      _ = 2 * M + (m : ℝ) * (|a| / 2) := by ring
  have hma : (m : ℝ) * |a| ≤ 4 * M := by linarith
  have hmp : (m : ℝ) * p ≤ 4 * C * M := by
    calc
      (m : ℝ) * p ≤ (m : ℝ) * (C * |a|) :=
        mul_le_mul_of_nonneg_left hz hm0
      _ = C * ((m : ℝ) * |a|) := by ring
      _ ≤ C * (4 * M) := mul_le_mul_of_nonneg_left hma hC.le
      _ = 4 * C * M := by ring
  intro y
  have hy := mul_le_mul_of_nonneg_left (hmajor y) hm0
  simpa only [m, Nat.cast_add, Nat.cast_one] using hy.trans hmp

end Submission.Obl.hs304_escape_cutoff_decay
