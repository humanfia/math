import Mathlib

open Topology MvPolynomial Filter

abbrev putnam_2009_a1_solution : Prop := True
-- True
/--
Let $f$ be a real-valued function on the plane such that for every square $ABCD$ in the plane, $f(A)+f(B)+f(C)+f(D)=0$. Does it follow that $f(P)=0$ for all points $P$ in the plane?
-/
theorem putnam_2009_a1
: ((∀ f : (ℝ × ℝ) → ℝ, (∀ O v : ℝ × ℝ, v ≠ (0, 0) → f (O.1, O.2) + f (O.1 + v.1, O.2 + v.2) + f (O.1 + v.1 - v.2, O.2 + v.2 + v.1) + f (O.1 - v.2, O.2 + v.1) = 0) → ∀ P : ℝ × ℝ, f P = 0) ↔ putnam_2009_a1_solution) :=
by
  rw [putnam_2009_a1_solution]
  constructor
  · intro _
    trivial
  · intro _ f hf P
    rcases P with ⟨x, y⟩
    have h10 : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by norm_num
    have h20 : ((2 : ℝ), (0 : ℝ)) ≠ (0, 0) := by norm_num
    have h11 : ((1 : ℝ), (1 : ℝ)) ≠ (0, 0) := by norm_num
    have h1 := hf (x, y) ((1 : ℝ), (0 : ℝ)) h10
    have h2 := hf (x - 1, y) ((1 : ℝ), (0 : ℝ)) h10
    have h3 := hf (x - 1, y - 1) ((1 : ℝ), (0 : ℝ)) h10
    have h4 := hf (x, y - 1) ((1 : ℝ), (0 : ℝ)) h10
    have hbig := hf (x - 1, y - 1) ((2 : ℝ), (0 : ℝ)) h20
    have hdiamond := hf (x, y - 1) ((1 : ℝ), (1 : ℝ)) h11
    norm_num at h1 h2 h3 h4 hbig hdiamond
    ring_nf at h1 h2 h3 h4 hbig hdiamond ⊢
    linarith
