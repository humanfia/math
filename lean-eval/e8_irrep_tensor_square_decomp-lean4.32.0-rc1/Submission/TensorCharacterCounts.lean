import Submission.TensorCoefficientCertificate

namespace Submission.TensorCharacterCounts

open Submission.TensorRecurrenceData

def count {I : Type*} [Fintype I]
    (label : I → Fin 40) (h : Fin 40) : Nat :=
  (Finset.univ.filter fun i => label i = h).card

theorem sum_by_label {I : Type*} [Fintype I]
    (label : I → Fin 40) (f : Fin 40 → Int) :
    (∑ i : I, f (label i)) =
      ∑ h : Fin 40, (count label h : Int) * f h := by
  classical
  calc
    (∑ i : I, f (label i)) =
        ∑ i : I, ∑ h : Fin 40,
          if label i = h then f h else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (label i)]
      · simp
      · intro h _ hne
        simp [Ne.symm hne]
      · simp
    _ = ∑ h : Fin 40, ∑ i : I,
          if label i = h then f h else 0 :=
      Finset.sum_comm
    _ = ∑ h : Fin 40, (count label h : Int) * f h := by
      apply Finset.sum_congr rfl
      intro h _
      change (∑ i : I, if label i = h then f h else 0) =
        ((Finset.univ.filter fun i : I => label i = h).card : Int) * f h
      rw [← Finset.sum_filter]
      simp

theorem coefficient_vector_unique
    (C : Fin 40 → Fin 40 → Int)
    (y c e : Fin 40 → Int)
    (diagonal : ∀ h, C h h = 1)
    (boundary : ∀ (h d : Fin 40), h ≠ d → casimir h ≤ casimir d →
      C h d = 0)
    (hc : ∀ d, y d = ∑ h : Fin 40, c h * C h d)
    (he : ∀ d, y d = ∑ h : Fin 40, e h * C h d) :
    c = e := by
  funext d
  induction d using
      (measure fun d : Fin 40 => 340 - casimir d).wf.induction with
  | h d ih =>
      have hsum :
          ∑ h : Fin 40, (c h - e h) * C h d = 0 := by
        calc
          (∑ h : Fin 40, (c h - e h) * C h d) =
              (∑ h : Fin 40, c h * C h d) -
                ∑ h : Fin 40, e h * C h d := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro h _
            ring
          _ = y d - y d := by rw [← hc d, ← he d]
          _ = 0 := sub_self _
      have hsingle :
          (c d - e d) * C d d = 0 := by
        rw [← hsum]
        symm
        apply Finset.sum_eq_single d
        · intro h _ hne
          by_cases hle : casimir h ≤ casimir d
          · rw [boundary h d hne hle, mul_zero]
          · have hlt : casimir d < casimir h := by omega
            have hmeasure :
                340 - casimir h < 340 - casimir d := by
              have hh := TensorCoefficientCertificate.casimir_le_340 h
              have hd := TensorCoefficientCertificate.casimir_le_340 d
              omega
            rw [ih h hmeasure, sub_self, zero_mul]
        · simp
      rw [diagonal, mul_one] at hsingle
      exact sub_eq_zero.mp hsingle

end Submission.TensorCharacterCounts
