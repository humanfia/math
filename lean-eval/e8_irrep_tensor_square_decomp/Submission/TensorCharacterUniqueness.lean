import Submission.SimpleCandidateRecurrence

namespace Submission.TensorCharacterUniqueness

open Submission.TensorRecurrenceData

def SatisfiesRecurrence (h : Fin 40) (m : Fin 40 → Int) : Prop :=
  ∀ d : Fin 40,
    ((casimir h : Int) - casimir d) * m d =
      ∑ j : Fin 40,
        m j * TensorCoefficientCertificate.coefficient d j

def HasHighestBoundary (h : Fin 40) (m : Fin 40 → Int) : Prop :=
  m h = 1 ∧
    ∀ d : Fin 40, d ≠ h → casimir h ≤ casimir d → m d = 0

theorem eq_of_recurrence_of_boundary
    (h : Fin 40) (m n : Fin 40 → Int)
    (hmRec : SatisfiesRecurrence h m)
    (hnRec : SatisfiesRecurrence h n)
    (hmBoundary : HasHighestBoundary h m)
    (hnBoundary : HasHighestBoundary h n) :
    m = n := by
  funext d
  induction d using
      (measure fun d : Fin 40 => 340 - casimir d).wf.induction with
  | h d ih =>
      by_cases hdh : d = h
      · subst d
        rw [hmBoundary.1, hnBoundary.1]
      · by_cases hge : casimir h ≤ casimir d
        · rw [hmBoundary.2 d hdh hge,
            hnBoundary.2 d hdh hge]
        · have hlt : casimir d < casimir h := by omega
          have hrhs :
              (∑ j : Fin 40,
                m j * TensorCoefficientCertificate.coefficient d j) =
              ∑ j : Fin 40,
                n j * TensorCoefficientCertificate.coefficient d j := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hcoeff :
                TensorCoefficientCertificate.coefficient d j = 0
            · simp [hcoeff]
            · have hcas :
                  casimir d < casimir j :=
                TensorCoefficientCertificate.triangular d j hcoeff
              have hjBound :=
                TensorCoefficientCertificate.casimir_le_340 j
              have hdBound :=
                TensorCoefficientCertificate.casimir_le_340 d
              have hmeasure :
                  340 - casimir j < 340 - casimir d := by
                omega
              rw [ih j hmeasure]
          have heq :
              ((casimir h : Int) - casimir d) * m d =
                ((casimir h : Int) - casimir d) * n d :=
            (hmRec d).trans (hrhs.trans (hnRec d).symm)
          have hne :
              (casimir h : Int) - casimir d ≠ 0 := by
            exact_mod_cast (Nat.sub_ne_zero.mpr (Nat.le_of_lt hlt))
          exact mul_left_cancel₀ hne heq

end Submission.TensorCharacterUniqueness
