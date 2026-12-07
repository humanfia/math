import Mathlib
import ChallengeDeps
import Submission.Lib.LevelThirteenDescent
import Submission.Obl.Mazur__x13_affine_reduced_ideal.Triangular
import Submission.Obl.Mazur__x13_affine_reduced_ideal.Reduction
open Submission.Obl.Mazur__x13_affine_reduced_ideal
theorem Submission.Mazur.x13_affine_reduced_ideal : ∀ I : Ideal Submission.Lib.LevelThirteenDescent.AffineRing, I ≠ ⊥ → ∃ u v : Polynomial ℚ, u.Monic ∧ u.natDegree ≤ 2 ∧ u ∣ Submission.Lib.LevelThirteenDescent.curvePolynomial - v ^ 2 ∧ Submission.Lib.LevelThirteenDescent.SameIdealClass I (Submission.Lib.LevelThirteenDescent.pairIdeal u v) := by
  intro I hI
  obtain ⟨J, v, hIJ, hv⟩ := primitive_factor I hI
  obtain ⟨u, hdiv, rfl⟩ := pair_of_ySub_mem J v hv
  obtain ⟨t, s, hmonic, hdeg, ht, hc⟩ := reduce_pair hdiv
  exact ⟨t, s, hmonic, hdeg, ht, class_trans hIJ hc⟩
