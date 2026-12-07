import Mathlib
import ChallengeDeps
import Submission.Obl.IMO2026P2__akl_pairwise_ne
import Submission.Obl.IMO2026P2__circumcentre_noncollinear
set_option linter.unusedVariables false

/-!
# `Submission.IMO2026P2.akl_nondegenerate`

Glue for the split of o005 into two children:

- `Submission.IMO2026P2.akl_pairwise_ne`: the position hypotheses give
  `A ≠ K ∧ A ≠ L ∧ K ≠ L` (needs only `hKangle` among the angle hypotheses);
- `Submission.IMO2026P2.circumcentre_noncollinear`: a circumcentre of three pairwise
  distinct points forces them to be non-collinear.

`hLangle` is unused: child 1 needs only `hKangle`, and child 2 no position data.
See `.lot/notes/x0015.md` (PROOF.md at submission time) for the full prose proof.
-/

theorem Submission.IMO2026P2.akl_nondegenerate : ∀ (A B C K L O M N : IMO2026P2.Plane) (hABC : ¬ Collinear ℝ ({A, B, C} : Set IMO2026P2.Plane)) (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C) (hK : IMO2026P2.InsideTriangle B M C K) (hL : IMO2026P2.InsideTriangle B N C L) (hKangle : IMO2026P2.InsideAngle L B A K) (hLangle : IMO2026P2.InsideAngle A C K L) (hO : IMO2026P2.IsCircumcentre A K L O), ¬ Collinear ℝ ({A, K, L} : Set IMO2026P2.Plane) := by
  intro A B C K L O M N hABC hM hN hK hL hKangle _ hO
  have hne := Submission.IMO2026P2.akl_pairwise_ne A B C K L M N hABC hM hN hK hL hKangle
  exact Submission.IMO2026P2.circumcentre_noncollinear A K L O hO hne
