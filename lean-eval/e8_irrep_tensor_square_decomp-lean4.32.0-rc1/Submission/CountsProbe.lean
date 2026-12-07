import Mathlib

namespace Submission.CountsProbe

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
      simp [count, Finset.sum_ite_irrel, mul_comm]

end Submission.CountsProbe
