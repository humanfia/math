import Mathlib

open Polynomial

-- (fun (a, b) => a + b + 1, fun (a, b) => a - b)
/--
If an integer $n$ can be written as the sum of two triangular numbers (that is, $n = \frac{a^2 + a}{2} + \frac{b^2 + b}{2}$ for some integers $a$ and $b$), express $4n + 1$ as the sum of the squares of two integers $x$ and $y$, giving $x$ and $y$ in terms of $a$ and $b$. Also, show that if $4n + 1 = x^2 + y^2$ for some integers $x$ and $y$, then $n$ can be written as the sum of two triangular numbers.
-/
theorem putnam_1975_a1
(nab nxy : (ℤ × ℤ × ℤ) → Prop)
(hnab : nab = fun (n, a, b) => n = (a^2 + (a : ℚ))/2 + (b^2 + (b : ℚ))/2)
(hnxy : nxy = fun (n, x, y) => 4*n + 1 = x^2 + y^2)
: (∀ n a b : ℤ, nab (n, a, b) → nxy (n, ((fun (a, b) => a + b + 1, fun (a, b) => a - b) : ((ℤ × ℤ) → ℤ) × ((ℤ × ℤ) → ℤ) ).1 (a, b), ((fun (a, b) => a + b + 1, fun (a, b) => a - b) : ((ℤ × ℤ) → ℤ) × ((ℤ × ℤ) → ℤ) ).2 (a, b))) ∧
∀ n : ℤ, (∃ x y : ℤ, nxy (n, x, y)) → ∃ a b : ℤ, nab (n, a, b) := by
  constructor
  · intro n a b hn
    rw [hnxy]
    rw [hnab] at hn
    change 4 * n + 1 = (a + b + 1)^2 + (a - b)^2
    apply (Int.cast_inj (α := ℚ)).mp
    norm_num
    ring_nf at hn ⊢
    linarith
  · intro n hn
    rcases hn with ⟨x, y, hxy⟩
    rw [hnxy] at hxy
    have hpar : (Odd x ∧ Even y) ∨ (Even x ∧ Odd y) := by
      have hodd_sum : Odd (x^2 + y^2) := by
        rw [← hxy]
        exact ⟨2 * n, by ring⟩
      grind [Int.odd_pow']
    rcases hpar with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases Odd.exists_bit1 hx with ⟨u, hxeq⟩
      rcases even_iff_exists_two_mul.mp hy with ⟨v, hyeq⟩
      use u + v, u - v
      rw [hnab]
      subst x
      subst y
      have hxyq : (4 * (n : ℚ) + 1 = (2 * (u : ℚ) + 1)^2 + (2 * (v : ℚ))^2) := by
        exact_mod_cast hxy
      norm_num at hxyq ⊢
      ring_nf at hxyq ⊢
      linarith
    · rcases even_iff_exists_two_mul.mp hx with ⟨v, hxeq⟩
      rcases Odd.exists_bit1 hy with ⟨u, hyeq⟩
      use u + v, u - v
      rw [hnab]
      subst x
      subst y
      have hxyq : (4 * (n : ℚ) + 1 = (2 * (v : ℚ))^2 + (2 * (u : ℚ) + 1)^2) := by
        exact_mod_cast hxy
      norm_num at hxyq ⊢
      ring_nf at hxyq ⊢
      linarith
