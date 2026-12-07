import Submission.IdealClass

/-!
# Arithmetic-family interface

This file assembles the checked ideal-class construction and canonical
Minkowski lattice.  The remaining tower construction must provide a fixed
number of split primes, a fixed denominator, a uniform class-number base, and
admissible fields of unbounded degree satisfying the displayed exponential
thresholds.
-/

open scoped Classical

namespace Submission.ArithmeticInterface

open Submission.IdealClass

/-- The exact challenge follows from an unbounded family of admissible
quadratic extensions with a uniform exponential class-number bound. -/
theorem erdos_unit_distance_of_admissible_data
    (t D : ℕ) (hD : 0 < D) (H : ℝ) (hH : 0 < H)
    (hγ : 0 < (t : ℝ) * Real.log 2 - Real.log H)
    (hdata : ∀ N : ℕ,
      ∃ (d : ℕ) (A : AdmissibleDatum),
        A.t = t ∧ A.denom = D ∧ A.f = d + 1 ∧
        (N : ℝ) ≤ Real.exp
          (((t : ℝ) * Real.log 2 - Real.log H) * (d + 1) / 2) ∧
        2 ≤ Real.exp
          (((t : ℝ) * Real.log 2 - Real.log H) * (d + 1) / 4) ∧
        (NumberField.classNumber A.K : ℝ) ≤ H ^ A.f) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) := by
  apply Submission.Minkowski.erdos_unit_distance_of_complex_unit_data hγ hD
  intro N
  obtain ⟨d, A, ht, hdenom, hf, hN, habsorb, hclass⟩ := hdata N
  obtain ⟨U, hUcard, hU⟩ := proposition_2_2 A H hH hclass
  let C : Submission.Minkowski.ComplexUnitDatum (d + 1) D :=
    { K := A.K
      noRealPlaces := A.noRealPlaces
      complexPlaceEquiv := (finCongr hf.symm).trans A.complexPlaceEquiv
      U := U
      denominator_integral := by
        intro u hu
        obtain ⟨x, hx⟩ := (hU u hu).2.2
        refine ⟨x, ?_⟩
        rw [← hdenom]
        simpa [AdmissibleDatum.denom] using hx
      embedding_norm_one := by
        intro u hu σ
        exact (hU u hu).2.1 σ }
  refine ⟨d, C, hN, habsorb, ?_⟩
  change Real.exp
      (((t : ℝ) * Real.log 2 - Real.log H) * (d + 1)) ≤ U.card
  simpa [ht, hf] using hUcard

end Submission.ArithmeticInterface
