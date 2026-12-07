import Mathlib
import ChallengeDeps
import Submission.Obl.IMO2026P2__antiparallel_lagrange
import Submission.Obl.IMO2026P2__antiparallel_sine_sq
import Submission.Obl.IMO2026P2__antiparallel_flip

/-!
# `Submission.IMO2026P2.antiparallel_core`

Glue for the split of o008 (PROOF.md in the session notes). With
`a = cr(u,v)`, `b = cr(w,z)`, `p = ip(u,v)`, `q = ip(w,z)`, `U = ‖u‖`, `V = ‖v‖`,
`W = ‖w‖`, `Z = ‖z‖` (so the hypotheses are `a·b < 0` and `p·W·Z = q·U·V`, and the
goal is `a·q + p·b = 0`):

1. `a ≠ 0`, `b ≠ 0` from the strict sign hypothesis;
2. `U·V ≠ 0`, `W·Z ≠ 0` from the Lagrange identity
   (`IMO2026P2.antiparallel_lagrange`, child `lagrange`):
   `(U·V)² = p² + a² > 0`, `(W·Z)² = q² + b² > 0`;
3. the squared equality `(a·W·Z)² = (b·U·V)²` from the cosine hypothesis, by
   `IMO2026P2.antiparallel_sine_sq` (child `sine_sq`);
4. the sign resolution `a·W·Z = -(b·U·V)` from the sign hypothesis and (3), by
   `IMO2026P2.antiparallel_flip` (child `flip`);
5. multiply the goal by `(W·Z)·(U·V)`, rewrite the two factors with (4) and the
   cosine hypothesis, `ring`, and cancel the non-zero factor.

Every child is used; nothing unproved is used.
-/

theorem Submission.IMO2026P2.antiparallel_core : ∀ (u v w z : IMO2026P2.Plane), (u 0 * v 1 - u 1 * v 0) * (w 0 * z 1 - w 1 * z 0) < 0 → inner ℝ u v * ‖w‖ * ‖z‖ = inner ℝ w z * ‖u‖ * ‖v‖ → (u 0 * v 1 - u 1 * v 0) * inner ℝ w z + inner ℝ u v * (w 0 * z 1 - w 1 * z 0) = 0 := by
  intro u v w z hsign hcos
  -- The strict sign hypothesis makes both cross products non-zero.
  have hcruv : (u 0 * v 1 - u 1 * v 0) ≠ 0 := by
    by_contra h
    rw [h] at hsign
    simp at hsign
  have hcrwz : (w 0 * z 1 - w 1 * z 0) ≠ 0 := by
    by_contra h
    rw [h] at hsign
    simp at hsign
  -- Non-degeneracy of the norm products, via the Lagrange identity (child `lagrange`):
  -- (U·V)² = p² + a² ≥ a² > 0, and likewise for (W·Z).
  have hlaguv := IMO2026P2.antiparallel_lagrange u v
  have hlagwz := IMO2026P2.antiparallel_lagrange w z
  have hnuv0 : ‖u‖ * ‖v‖ ≠ 0 := by
    have h : 0 < (‖u‖ * ‖v‖) ^ 2 := by
      calc (‖u‖ * ‖v‖) ^ 2
          = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ = (u 0 * v 1 - u 1 * v 0) ^ 2 + (inner ℝ u v) ^ 2 := by rw [← hlaguv]
        _ ≥ (u 0 * v 1 - u 1 * v 0) ^ 2 := by nlinarith
        _ > 0 := (sq_pos_iff).mpr hcruv
    exact (sq_pos_iff).mp h
  have hwz0 : ‖w‖ * ‖z‖ ≠ 0 := by
    have h : 0 < (‖w‖ * ‖z‖) ^ 2 := by
      calc (‖w‖ * ‖z‖) ^ 2
          = ‖w‖ ^ 2 * ‖z‖ ^ 2 := by ring
        _ = (w 0 * z 1 - w 1 * z 0) ^ 2 + (inner ℝ w z) ^ 2 := by rw [← hlagwz]
        _ ≥ (w 0 * z 1 - w 1 * z 0) ^ 2 := by nlinarith
        _ > 0 := (sq_pos_iff).mpr hcrwz
    exact (sq_pos_iff).mp h
  -- Child `sine_sq`: equal cosines give the squared equality.
  have hsq := IMO2026P2.antiparallel_sine_sq u v w z hcos
  -- Child `flip`: opposite signs resolve the squared equality into the flip.
  have hflip := IMO2026P2.antiparallel_flip u v w z hsign hsq
  -- Final step: multiply the goal by (W·Z)·(U·V) and cancel it.
  have H : ((u 0 * v 1 - u 1 * v 0) * inner ℝ w z + inner ℝ u v * (w 0 * z 1 - w 1 * z 0)) *
        (‖w‖ * ‖z‖) * (‖u‖ * ‖v‖) = 0 := by
    calc
      _ = ((u 0 * v 1 - u 1 * v 0) * ‖w‖ * ‖z‖) * (inner ℝ w z * ‖u‖ * ‖v‖) +
          (inner ℝ u v * ‖w‖ * ‖z‖) * ((w 0 * z 1 - w 1 * z 0) * ‖u‖ * ‖v‖) := by ring
      _ = -((w 0 * z 1 - w 1 * z 0) * ‖u‖ * ‖v‖) * (inner ℝ w z * ‖u‖ * ‖v‖) +
          (inner ℝ w z * ‖u‖ * ‖v‖) * ((w 0 * z 1 - w 1 * z 0) * ‖u‖ * ‖v‖) := by
        rw [hflip, hcos]
      _ = 0 := by ring
  rcases mul_eq_zero.mp H with H1 | hnorms
  · rcases mul_eq_zero.mp H1 with hgoal | hwz0'
    · exact hgoal
    · exact (hwz0 hwz0').elim
  · exact (hnuv0 hnorms).elim
