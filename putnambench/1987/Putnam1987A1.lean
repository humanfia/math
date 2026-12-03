import Mathlib

/--
Curves $A$, $B$, $C$, and $D$ are defined in the plane as follows:
\begin{align*}
A&=\left\{ (x,y):x^2-y^2=\frac{x}{x^2+y^2} \right\}, \\
B&=\left\{ (x,y):2xy+\frac{y}{x^2+y^2}=3 \right\}, \\
C&=\left\{ (x,y):x^3-3xy^2+3y=1 \right\}, \\
D&=\left\{ (x,y):3x^2y-3x-y^3=0 \right\}.
\end{align*}
Prove that $A \cap B=C \cap D$.
-/
theorem putnam_1987_a1
(A B C D : Set (ℝ × ℝ))
(hA : A = {(x, y) : ℝ × ℝ | x ^ 2 + y ^ 2 ≠ 0 ∧ x ^ 2 - y ^ 2 = x / (x ^ 2 + y ^ 2)})
(hB : B = {(x, y) : ℝ × ℝ | x ^ 2 + y ^ 2 ≠ 0 ∧ 2 * x * y + y / (x ^ 2 + y ^ 2) = 3})
(hC : C = {(x, y) : ℝ × ℝ | x ^ 3 - 3 * x * y ^ 2 + 3 * y = 1})
(hD : D = {(x, y) : ℝ × ℝ | 3 * x ^ 2 * y - 3 * x - y ^ 3 = 0})
: A ∩ B = C ∩ D := by
  rw [hA, hB, hC, hD]
  ext p
  rcases p with ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hr, hAeq⟩, ⟨_, hBeq⟩⟩
    have hAclear : (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) - x = 0 := by
      field_simp [hr] at hAeq
      nlinarith
    have hBclear : (2 * x * y - 3) * (x ^ 2 + y ^ 2) + y = 0 := by
      field_simp [hr] at hBeq
      nlinarith
    have hCzero : x ^ 3 - 3 * x * y ^ 2 + 3 * y - 1 = 0 := by
      have hmul :
          (x ^ 2 + y ^ 2) * (x ^ 3 - 3 * x * y ^ 2 + 3 * y - 1) = 0 := by
        calc
          (x ^ 2 + y ^ 2) * (x ^ 3 - 3 * x * y ^ 2 + 3 * y - 1)
              = x * ((x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) - x)
                - y * ((2 * x * y - 3) * (x ^ 2 + y ^ 2) + y) := by
                  ring
          _ = 0 := by
            rw [hAclear, hBclear]
            ring
      exact (mul_eq_zero.mp hmul).resolve_left hr
    have hDzero : 3 * x ^ 2 * y - 3 * x - y ^ 3 = 0 := by
      have hmul :
          (x ^ 2 + y ^ 2) * (3 * x ^ 2 * y - 3 * x - y ^ 3) = 0 := by
        calc
          (x ^ 2 + y ^ 2) * (3 * x ^ 2 * y - 3 * x - y ^ 3)
              = y * ((x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) - x)
                + x * ((2 * x * y - 3) * (x ^ 2 + y ^ 2) + y) := by
                  ring
          _ = 0 := by
            rw [hAclear, hBclear]
            ring
      exact (mul_eq_zero.mp hmul).resolve_left hr
    constructor
    · linarith
    · exact hDzero
  · rintro ⟨hCeq, hDeq⟩
    have hCzero : x ^ 3 - 3 * x * y ^ 2 + 3 * y - 1 = 0 := by
      linarith
    have hr : x ^ 2 + y ^ 2 ≠ 0 := by
      intro hzero
      have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hx : x = 0 := sq_eq_zero_iff.mp hx2
      have hy : y = 0 := sq_eq_zero_iff.mp hy2
      norm_num [hx, hy] at hCeq
    let a : ℝ := (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) - x
    let b : ℝ := (2 * x * y - 3) * (x ^ 2 + y ^ 2) + y
    have hreal : x * a - y * b = 0 := by
      dsimp [a, b]
      nlinarith [hCzero]
    have himag : y * a + x * b = 0 := by
      dsimp [a, b]
      nlinarith [hDeq]
    have ha : a = 0 := by
      have hmul : (x ^ 2 + y ^ 2) * a = 0 := by
        calc
          (x ^ 2 + y ^ 2) * a = x * (x * a - y * b) + y * (y * a + x * b) := by
            ring
          _ = 0 := by
            rw [hreal, himag]
            ring
      exact (mul_eq_zero.mp hmul).resolve_left hr
    have hb : b = 0 := by
      have hmul : (x ^ 2 + y ^ 2) * b = 0 := by
        calc
          (x ^ 2 + y ^ 2) * b = -y * (x * a - y * b) + x * (y * a + x * b) := by
            ring
          _ = 0 := by
            rw [hreal, himag]
            ring
      exact (mul_eq_zero.mp hmul).resolve_left hr
    constructor
    · constructor
      · exact hr
      · dsimp [a] at ha
        field_simp [hr]
        nlinarith
    · constructor
      · exact hr
      · dsimp [b] at hb
        field_simp [hr]
        nlinarith
