import Submission.Obl.Mazur__x13_reduced_ideal_half.HalfIdeal
open Polynomial Submission.Lib.LevelThirteenDescent
theorem Submission.Mazur.x13_reduced_ideal_half :
    ∀ u v : Polynomial ℚ, u.Monic → u.natDegree ≤ 2 → u ∣ curvePolynomial-v^2 →
      ∀ (c : ℚ) (a : Polynomial ℚ), c ≠ 0 → curvePolynomial ∣ a^2-C c*u →
        ∃ J : Ideal AffineRing, J ≠ ⊥ ∧ SameIdealClass (pairIdeal u v) (J^2) :=
  Submission.Obl.Mazur__x13_reduced_ideal_half.reduced_ideal_half
