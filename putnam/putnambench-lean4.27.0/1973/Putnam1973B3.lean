import Mathlib

open Nat Set MeasureTheory Topology Filter

/--
Let $p > 1$ be an integer with the property that $x^2 - x + p$ is prime for all $x$ in the range $0 < x < p$. Show there exists exactly one triple of integers $a,b,c$ satisfying $b^2 - 4ac = 1 - 4p$, $0 < a \leq c$, and $-a \leq b < a$.
-/
theorem putnam_1973_b3
(p : ℕ)
(pgt1 : p > 1)
(hprime : ∀ x ∈ Set.Ico 0 p, Nat.Prime (x^2 - x + p))
: ∃! triple : ℤ × ℤ × ℤ, let (a,b,c) := triple; b^2 - 4*a*c = 1 - 4*p ∧ 0 < a ∧ a ≤ c ∧ -a ≤ b ∧ b < a :=
by
  refine ⟨(1, -1, (p : ℤ)), ?_, ?_⟩
  · dsimp
    constructor
    · ring
    · constructor
      · norm_num
      · constructor
        · exact_mod_cast (le_of_lt pgt1)
        · constructor <;> norm_num
  · intro triple htriple
    rcases triple with ⟨a, b, c⟩
    dsimp at htriple ⊢
    rcases htriple with ⟨hdisc, ha_pos, hac, hb_low, hb_high⟩
    have ha_lt_p : a < (p : ℤ) := by
      have hp_int : (1 : ℤ) < (p : ℤ) := by exact_mod_cast pgt1
      have hb_sq_le : b^2 ≤ a^2 := by
        have h1 : 0 ≤ a + b := by linarith
        have h2 : 0 ≤ a - b := by linarith
        nlinarith [mul_nonneg h1 h2]
      have ha2_le_ac : a^2 ≤ a*c := by
        have h1 : 0 ≤ a := le_of_lt ha_pos
        have h2 : 0 ≤ c - a := by linarith
        nlinarith [mul_nonneg h1 h2]
      have hmain : 3 * a^2 ≤ 4*(p : ℤ) - 1 := by
        nlinarith
      by_contra hnot
      have hpa : (p : ℤ) ≤ a := by linarith
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by omega
      nlinarith
    have hb_odd : Odd b := by
      rw [← Int.not_even_iff_odd]
      intro hb_even
      rcases hb_even with ⟨k, hk⟩
      subst b
      ring_nf at hdisc
      omega
    obtain ⟨u, hu_b⟩ : ∃ u : ℤ, b = 2*u - 1 := by
      rw [odd_iff_exists_bit1] at hb_odd
      rcases hb_odd with ⟨k, hk⟩
      use k + 1
      omega
    have hu_poly : u^2 - u + (p : ℤ) = a*c := by
      subst b
      nlinarith
    let A : ℕ := a.toNat
    have hA_cast : (A : ℤ) = a := by
      simpa [A] using Int.toNat_of_nonneg (le_of_lt ha_pos)
    have hA_lt_p : A < p := by
      exact_mod_cast (show (A : ℤ) < (p : ℤ) by simpa [hA_cast] using ha_lt_p)
    let x : ℕ := (u % a).toNat
    have hx_nonneg : 0 ≤ u % a := Int.emod_nonneg u (ne_of_gt ha_pos)
    have hx_cast : (x : ℤ) = u % a := by
      simpa [x] using Int.toNat_of_nonneg hx_nonneg
    have hx_lt_A : x < A := by
      exact_mod_cast (show (x : ℤ) < (A : ℤ) by
        rw [hx_cast, hA_cast]
        exact Int.emod_lt_of_pos u ha_pos)
    have hx_mem : x ∈ Set.Ico 0 p := by
      exact ⟨Nat.zero_le x, lt_trans hx_lt_A hA_lt_p⟩
    have hprime_x := hprime x hx_mem
    have hdiv_nat : A ∣ x^2 - x + p := by
      have hx_mod : (x : ℤ) ≡ u [ZMOD a] := by
        rw [hx_cast]
        rw [Int.modEq_iff_dvd]
        use u / a
        have h := Int.mul_ediv_add_emod u a
        omega
      have hpoly_cong : ((x : ℤ)^2 - (x : ℤ) + (p : ℤ)) ≡ (u^2 - u + (p : ℤ)) [ZMOD a] := by
        exact ((hx_mod.pow 2).sub hx_mod).add (Int.ModEq.refl (p : ℤ))
      have hzero_u : (0 : ℤ) ≡ u^2 - u + (p : ℤ) [ZMOD a] := by
        rw [Int.modEq_iff_dvd]
        use c
        nlinarith
      have hzero_x : (0 : ℤ) ≡ (x : ℤ)^2 - (x : ℤ) + (p : ℤ) [ZMOD a] :=
        hzero_u.trans hpoly_cong.symm
      have hdiv_int : a ∣ (x : ℤ)^2 - (x : ℤ) + (p : ℤ) := by
        simpa using (Int.modEq_iff_dvd.mp hzero_x)
      rw [← Int.natCast_dvd_natCast]
      have hxle : x ≤ x^2 := by
        simpa using (Nat.le_self_pow (a := x) (n := 2) (by norm_num : 2 ≠ 0))
      have hcast_poly : ((x^2 - x + p : ℕ) : ℤ) = (x:ℤ)^2 - (x:ℤ) + (p:ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub hxle, Nat.cast_pow]
      rw [hcast_poly, hA_cast]
      exact hdiv_int
    have hA_eq_one : A = 1 := by
      rcases hprime_x.eq_one_or_self_of_dvd A hdiv_nat with hA1 | hAN
      · exact hA1
      · exfalso
        have hN_ge_p : p ≤ x^2 - x + p := by
          have hxle : x ≤ x^2 := by
            simpa using (Nat.le_self_pow (a := x) (n := 2) (by norm_num : 2 ≠ 0))
          omega
        omega
    have ha_eq_one : a = 1 := by
      rw [← hA_cast]
      exact_mod_cast hA_eq_one
    have hb_eq : b = -1 := by
      have hb_cases : b = -1 ∨ b = 0 := by omega
      rcases hb_cases with hb | hb
      · exact hb
      · have hdisc' := hdisc
        rw [ha_eq_one, hb] at hdisc'
        ring_nf at hdisc'
        omega
    have hc_eq : c = (p : ℤ) := by
      have hdisc' := hdisc
      rw [ha_eq_one, hb_eq] at hdisc'
      ring_nf at hdisc'
      omega
    simp [ha_eq_one, hb_eq, hc_eq]
