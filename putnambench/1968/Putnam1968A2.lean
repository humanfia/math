import Mathlib

/--
For all integers $a$, $b$, $c$, $d$, $e$, and $f$ such that $ad \neq bc$ and any real number $\epsilon > 0$, prove that there exist rational numbers $r$ and $s$ such that $$0 < |ra + sb - e| < \varepsilon$$ and $$0 < |rc + sd - f| < \varepsilon.$$
-/
theorem putnam_1968_a2
(a b c d e f : ℤ)
(ε : ℝ)
(hne : a * d ≠ b * c)
(hε : ε > 0)
: ∃ r s : ℚ, (|r * a + s * b - e| : ℝ) ∈ Set.Ioo 0 ε ∧ (|r * c + s * d - f| : ℝ) ∈ Set.Ioo 0 ε :=
by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let q : ℚ := 1 / (n + 1 : ℚ)
  have hqpos : 0 < q := by
    positivity
  have hqlt : (q : ℝ) < ε := by
    simpa [q] using hn
  let D : ℚ := ((a * d - b * c : ℤ) : ℚ)
  have hD : D ≠ 0 := by
    have hDint : a * d - b * c ≠ 0 := sub_ne_zero.mpr hne
    exact Int.cast_ne_zero.mpr hDint
  let r : ℚ := ((e * d - b * f : ℤ) : ℚ) / D + q * ((d - b : ℤ) : ℚ) / D
  let s : ℚ := ((a * f - e * c : ℤ) : ℚ) / D + q * ((a - c : ℤ) : ℚ) / D
  refine ⟨r, s, ?_, ?_⟩
  · have hlin : r * (a : ℚ) + s * (b : ℚ) - (e : ℚ) = q := by
      simp only [r, s]
      field_simp [D, hD]
      norm_num [D]
      ring_nf
    have hlinR : r * (a : ℝ) + s * (b : ℝ) - (e : ℝ) = (q : ℝ) := by
      exact_mod_cast hlin
    have hqposR : 0 < (q : ℝ) := by
      exact_mod_cast hqpos
    rw [Set.mem_Ioo]
    constructor
    · rw [hlinR]
      simpa [abs_of_pos hqposR] using hqposR
    · rw [hlinR]
      simpa [abs_of_pos hqposR] using hqlt
  · have hlin : r * (c : ℚ) + s * (d : ℚ) - (f : ℚ) = q := by
      simp only [r, s]
      field_simp [D, hD]
      norm_num [D]
      ring_nf
    have hlinR : r * (c : ℝ) + s * (d : ℝ) - (f : ℝ) = (q : ℝ) := by
      exact_mod_cast hlin
    have hqposR : 0 < (q : ℝ) := by
      exact_mod_cast hqpos
    rw [Set.mem_Ioo]
    constructor
    · rw [hlinR]
      simpa [abs_of_pos hqposR] using hqposR
    · rw [hlinR]
      simpa [abs_of_pos hqposR] using hqlt
