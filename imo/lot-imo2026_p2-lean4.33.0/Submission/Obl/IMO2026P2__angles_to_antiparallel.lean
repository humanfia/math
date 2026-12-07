import Mathlib
import ChallengeDeps
import Submission.Obl.IMO2026P2__antiparallel_core
import Submission.Obl.IMO2026P2__antiparallel_R1
import Submission.Obl.IMO2026P2__antiparallel_R2
import Submission.Obl.IMO2026P2__antiparallel_R3
set_option linter.unusedVariables false

/-!
# `Submission.IMO2026P2.angles_to_antiparallel` (glue for the split of o004)

The three antiparallel relations follow by applying the algebraic engine
`antiparallel_core` to the three `(sign, cosine)` pairs produced by
`antiparallel_R1/R2/R3`:

- `R1'` from `core (K-B) (A-B) (L-C) (A-C)` fed by `antiparallel_R1`,
- `R2'` from `core (K-B) (L-B) (L-N) (C-N)` fed by `antiparallel_R2`,
- `R3'` from `core (K-C) (L-C) (B-M) (K-M)` fed by `antiparallel_R3`.

Every child is used and nothing unproved is used.
-/

theorem Submission.IMO2026P2.angles_to_antiparallel : ∀ (A B C K L M N : IMO2026P2.Plane) (hABC : ¬ Collinear ℝ ({A, B, C} : Set IMO2026P2.Plane)) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C) (hK : IMO2026P2.InsideTriangle B M C K) (hL : IMO2026P2.InsideTriangle B N C L) (hKangle : IMO2026P2.InsideAngle L B A K) (hLangle : IMO2026P2.InsideAngle A C K L) (h1 : EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L) (h2 : EuclideanGeometry.angle L B K = EuclideanGeometry.angle L N C) (h3 : EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K), ((K - B) 0 * (A - B) 1 - (K - B) 1 * (A - B) 0) * inner ℝ (L - C) (A - C) + inner ℝ (K - B) (A - B) * ((L - C) 0 * (A - C) 1 - (L - C) 1 * (A - C) 0) = 0 ∧ ((K - B) 0 * (L - B) 1 - (K - B) 1 * (L - B) 0) * inner ℝ (L - N) (C - N) + inner ℝ (K - B) (L - B) * ((L - N) 0 * (C - N) 1 - (L - N) 1 * (C - N) 0) = 0 ∧ ((K - C) 0 * (L - C) 1 - (K - C) 1 * (L - C) 0) * inner ℝ (B - M) (K - M) + inner ℝ (K - C) (L - C) * ((B - M) 0 * (K - M) 1 - (B - M) 1 * (K - M) 0) = 0 := by
  intro A B C K L M N hABC hM hN hK hL hKangle hLangle h1 h2 h3
  -- the three (sign, cosine) pairs, one per relation
  have h1f := Submission.IMO2026P2.antiparallel_R1 A B C K L M N hABC hM hN hK hL hKangle hLangle h1 h2 h3
  have h2f := Submission.IMO2026P2.antiparallel_R2 A B C K L M N hABC hM hN hK hL hKangle hLangle h1 h2 h3
  have h3f := Submission.IMO2026P2.antiparallel_R3 A B C K L M N hABC hM hN hK hL hKangle hLangle h1 h2 h3
  -- the algebraic engine, applied to each pair, gives the corresponding Ri'
  have hR1 := Submission.IMO2026P2.antiparallel_core (K - B) (A - B) (L - C) (A - C) h1f.1 h1f.2
  have hR2 := Submission.IMO2026P2.antiparallel_core (K - B) (L - B) (L - N) (C - N) h2f.1 h2f.2
  have hR3 := Submission.IMO2026P2.antiparallel_core (K - C) (L - C) (B - M) (K - M) h3f.1 h3f.2
  exact ⟨hR1, hR2, hR3⟩
