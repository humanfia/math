import Mathlib

open Set MvPolynomial

/--
Let $S$ be a set and let $\cdot$ be a binary operation on $S$ satisfying the two following laws: (1) for all $x$ in $S$, $x = x \cdot x$, (2) for all $x,y,z$ in $S$, $(x \cdot y) \cdot z) = (y \cdot z) \cdot x$. Show that $\cdot$ is associative and commutative.
-/
theorem putnam_1971_b1
(S : Type*) [Mul S]
(hself : ∀ x : S, x * x = x)
(h2 : ∀ x y z : S, (x * y) * z = (y * z) * x)
: (∀ x y z : S, (x * y) * z = x * (y * z)) ∧ (∀ x y : S, x * y = y * x) :=
by
  have hright : ∀ x y : S, (x * y) * x = x * y := by
    intro x y
    calc
      (x * y) * x = (y * x) * x := h2 x y x
      _ = (x * x) * y := h2 y x x
      _ = x * y := by rw [hself x]
  have hcomm : ∀ x y : S, x * y = y * x := by
    intro x y
    calc
      x * y = (x * y) * (x * y) := (hself (x * y)).symm
      _ = (y * (x * y)) * x := h2 x y (x * y)
      _ = ((x * y) * x) * y := h2 y (x * y) x
      _ = (x * y) * y := by rw [hright x y]
      _ = (y * y) * x := h2 x y y
      _ = y * x := by rw [hself y]
  constructor
  · intro x y z
    calc
      (x * y) * z = (y * z) * x := h2 x y z
      _ = x * (y * z) := hcomm (y * z) x
  · exact hcomm
