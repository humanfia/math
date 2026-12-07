import Submission.QCertificate41Aux
import Mathlib.Tactic

namespace Submission.Helpers

lemma getElem!_push_lt {α : Type} [Inhabited α]
    (xs : Array α) (x : α) (i : Nat) (h : i < xs.size) :
    (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_pos (xs.push x) i (by simp only [Array.size_push]; omega)]
  rw [getElem!_pos xs i h]
  exact Array.getElem_push_lt h

lemma getElem!_push_eq {α : Type} [Inhabited α]
    (xs : Array α) (x : α) :
    (xs.push x)[xs.size]! = x := by
  rw [getElem!_pos (xs.push x) xs.size (by simp)]
  exact Array.getElem_push_eq

lemma back!_eq_getElem! {α : Type} [Inhabited α]
    (xs : Array α) (i : Nat) (h : xs.size = i + 1) :
    xs.back! = xs[i]! := by
  unfold Array.back!
  rw [h]
  simp

lemma tsPowers_succ (n k : Nat) (a : TruncatedSeries) :
    tsPowers n (k + 1) a =
      (tsPowers n k a).push (tsMul n (tsPowers n k a).back! a) := by
  simp [tsPowers, Array.range_succ]

lemma tsPowers_size (n k : Nat) (a : TruncatedSeries) :
    (tsPowers n k a).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [tsPowers_succ]
      simp [ih]

lemma tsPowers_zero (n k : Nat) (a : TruncatedSeries) :
    (tsPowers n k a)[0]! = tsOne n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [tsPowers_succ]
      rw [getElem!_pos _ 0 (by simp [tsPowers_size])]
      rw [Array.getElem_push_lt (by simp [tsPowers_size])]
      rw [← getElem!_pos _ 0 (by simp [tsPowers_size])]
      exact ih

lemma tsPowers_step (n k : Nat) (a : TruncatedSeries) (i : Nat) (hi : i < k) :
    (tsPowers n k a)[i + 1]! =
      tsMul n (tsPowers n k a)[i]! a := by
  induction k with
  | zero => omega
  | succ k ih =>
      rw [tsPowers_succ]
      by_cases h : i = k
      · subst i
        rw [show k + 1 = (tsPowers n k a).size by
          symm; exact tsPowers_size n k a]
        rw [getElem!_push_eq]
        rw [getElem!_push_lt _ _ k (by simp [tsPowers_size])]
        rw [back!_eq_getElem! _ k (tsPowers_size n k a)]
      · have hi' : i < k := by omega
        rw [getElem!_push_lt _ _ (i + 1) (by
          rw [tsPowers_size]; omega)]
        rw [getElem!_push_lt _ _ i (by rw [tsPowers_size]; omega)]
        exact ih hi'

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qCertificate41_powers :
    let powers := tsPowers 1765 42 (jRegularSeries 1765)
    powers.size = 43 ∧ powers[0]! = tsOne 1765 ∧
      ∀ i : Fin 42,
        powers[i.1 + 1]! =
          tsMul 1765 powers[i.1]! (jRegularSeries 1765) := by
  dsimp only
  constructor
  · exact tsPowers_size 1765 42 (jRegularSeries 1765)
  constructor
  · exact tsPowers_zero 1765 42 (jRegularSeries 1765)
  · intro i
    exact tsPowers_step 1765 42 (jRegularSeries 1765) i.1 i.2

end Submission.Helpers
