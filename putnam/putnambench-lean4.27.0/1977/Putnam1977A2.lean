import Mathlib

abbrev putnam_1977_a2_solution : ℝ → ℝ → ℝ → ℝ → Prop :=
  fun a b c d ↦ (d = a ∧ b = -c) ∨ (d = b ∧ a = -c) ∨ (d = c ∧ a = -b)
/--
Find all real solutions $(a, b, c, d)$ to the equations $a + b + c = d$, $\frac{1}{a} + \frac{1}{b} + \frac{1}{c} = \frac{1}{d}$.
-/
theorem putnam_1977_a2 :
    ∀ a b c d : ℝ,
      a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
        (putnam_1977_a2_solution a b c d ↔
          (a + b + c = d ∧ 1 / a + 1 / b + 1 / c = 1 / d)) :=
by
  intro a b c d ha hb hc hd
  constructor
  · intro hsol
    rcases hsol with hsol | hsol | hsol
    · rcases hsol with ⟨hd_eq, hb_eq⟩
      subst d
      subst b
      constructor
      · ring
      · field_simp [ha, hc]
        ring
    · rcases hsol with ⟨hd_eq, ha_eq⟩
      subst d
      subst a
      constructor
      · ring
      · field_simp [hb, hc]
        ring
    · rcases hsol with ⟨hd_eq, ha_eq⟩
      subst d
      subst a
      constructor
      · ring
      · field_simp [hb, hc]
        ring
  · rintro ⟨hsum, hrecip⟩
    have hprod : (a + b) * (a + c) * (b + c) = 0 := by
      have hsym : d * (a * b + a * c + b * c) = a * b * c := by
        field_simp [ha, hb, hc, hd] at hrecip
        nlinarith
      rw [← hsum] at hsym
      nlinarith [hsym]
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hprod with hleft | hbc
    · rcases eq_zero_or_eq_zero_of_mul_eq_zero hleft with hab | hac
      · right
        right
        exact ⟨by nlinarith, by nlinarith⟩
      · right
        left
        exact ⟨by nlinarith, by nlinarith⟩
    · left
      exact ⟨by nlinarith, by nlinarith⟩
