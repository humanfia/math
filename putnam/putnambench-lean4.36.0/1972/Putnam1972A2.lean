import Mathlib

open EuclideanGeometry Filter Topology Set

namespace Putnam1972A2

private inductive S where
  | a
  | b
  | c
deriving DecidableEq

private def mul : S → S → S
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | .a, .b => .c
  | .b, .a => .c
  | .a, .c => .b
  | .c, .a => .b
  | .b, .c => .a
  | .c, .b => .a

private instance instMul : Mul S := ⟨mul⟩

private theorem identities : ∀ x y : S, x * (x * y) = y ∧ ((y * x) * x) = y := by
  intro x y
  cases x <;> cases y <;> decide

private theorem not_assoc : ¬(∀ x y z : S, x * (y * z) = (x * y) * z) := by
  intro h
  have hbad := h S.a S.a S.b
  change S.b = S.c at hbad
  cases hbad

private instance instMulULift : Mul (ULift S) where
  mul x y := ULift.up (x.down * y.down)

private theorem ulift_identities :
    ∀ x y : ULift S, x * (x * y) = y ∧ ((y * x) * x) = y := by
  rintro ⟨x⟩ ⟨y⟩
  constructor <;> apply ULift.ext <;> simp [instMulULift, identities]

private theorem ulift_not_assoc :
    ¬(∀ x y z : ULift S, x * (y * z) = (x * y) * z) := by
  intro h
  exact not_assoc fun x y z =>
    congrArg ULift.down (h (ULift.up x) (ULift.up y) (ULift.up z))

end Putnam1972A2

/--
Let $S$ be a set and $\cdot$ be a binary operation on $S$ satisfying: (1) for all $x,y$ in $S$, $x \cdot (x \cdot y) = y$ (2) for all $x,y$ in $S$, $(y \cdot x) \cdot x = y$. Show that $\cdot$ is commutative but not necessarily associative.
-/
theorem putnam_1972_a2
: (∀ (S : Type*) (_ : Mul S), (∀ x y : S, x * (x * y) = y ∧ ((y * x) * x) = y) → (∀ x y : S, x * y = y * x)) ∧ ∃ (S : Type*) (_ : Mul S), (∀ x y : S, x * (x * y) = y ∧ ((y * x) * x) = y) ∧ ¬(∀ x y z : S, x * (y * z) = (x * y) * z) :=
by
  constructor
  · intro S inst h x y
    letI := inst
    have hyx_x : (y * x) * x = y := (h x y).2
    have hxy_y : (x * y) * y = x := (h y x).2
    have hxy_x : (x * y) * x = y := by
      have hmain : (x * y) * ((x * y) * y) = y := (h (x * y) y).1
      simpa [hxy_y] using hmain
    calc
      x * y = ((x * y) * x) * x := ((h x (x * y)).2).symm
      _ = ((y * x) * x) * x := by rw [hxy_x, hyx_x]
      _ = y * x := (h x (y * x)).2
  · refine ⟨ULift Putnam1972A2.S, inferInstance, Putnam1972A2.ulift_identities, ?_⟩
    exact Putnam1972A2.ulift_not_assoc
