import Mathlib

/-!
Elementary Alexander–Spanier cochain operations, on finite ordered tuples.
The prism is defined recursively so that its identity needs no reindexing of double sums.
-/

namespace Submission.Obl.hs304_as_nullhomotopy_exact

open scoped BigOperators

variable {X Y : Type*}

/-- The augmented alternating deletion differential on cochains of arity `n`. -/
def delta {n : ℕ} (c : (Fin n → X) → ℚ) (v : Fin (n + 1) → X) : ℚ :=
  ∑ i : Fin (n + 1), (-1 : ℚ) ^ i.val * c (v ∘ i.succAbove)

/-- Deleting the first coordinate separates the remaining differential. -/
theorem delta_cons {n : ℕ} (c : (Fin (n + 1) → X) → ℚ) (x : X)
    (v : Fin (n + 1) → X) :
    delta c (Fin.cons x v) = c v - delta (fun w => c (Fin.cons x w)) v := by
  unfold delta
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, one_mul, Fin.succAbove_zero,
    Fin.cons_comp_succ, Fin.cons_comp_succ_succAbove, pow_succ, mul_neg_one,
    neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

theorem delta_sub {n : ℕ} (c e : (Fin n → X) → ℚ) (v : Fin (n + 1) → X) :
    delta (fun w => c w - e w) v = delta c v - delta e v := by
  simp only [delta, mul_sub, Finset.sum_sub_distrib]

theorem delta_zero {n : ℕ} (v : Fin (n + 1) → X) :
    delta (fun _ : Fin n → X => (0 : ℚ)) v = 0 := by
  simp [delta]

theorem delta_comp {n : ℕ} (f : X → Y) (c : (Fin n → Y) → ℚ)
    (v : Fin (n + 1) → X) :
    delta (fun w => c (f ∘ w)) v = delta c (f ∘ v) := by
  rfl

/-- The cochain prism for two maps of vertex sets. -/
def prism (f g : X → Y) : (n : ℕ) → ((Fin (n + 1) → Y) → ℚ) → (Fin n → X) → ℚ
  | 0, _, _ => 0
  | n + 1, c, v =>
    c (Fin.cons (f (v 0)) (g ∘ v)) -
      prism f g n (fun w => c (Fin.cons (f (v 0)) w)) (Fin.tail v)

theorem prism_cons (f g : X → Y) (n : ℕ) (c : (Fin (n + 2) → Y) → ℚ)
    (x : X) (v : Fin n → X) :
    prism f g (n + 1) c (Fin.cons x v) =
      c (Fin.cons (f x) (Fin.cons (g x) (g ∘ v))) -
        prism f g n (fun w => c (Fin.cons (f x) w)) v := by
  simp only [prism, Fin.cons_zero, Fin.tail_cons, Fin.comp_cons]

theorem prism_sub (f g : X → Y) (n : ℕ) (c e : (Fin (n + 1) → Y) → ℚ)
    (v : Fin n → X) :
    prism f g n (fun w => c w - e w) v = prism f g n c v - prism f g n e v := by
  induction n with
  | zero => simp only [prism, sub_self]
  | succ n ih =>
    simp only [prism, ih]
    ring

/-- The prism identity, including the augmented degree zero. -/
theorem prism_identity (f g : X → Y) (n : ℕ) (c : (Fin (n + 1) → Y) → ℚ)
    (v : Fin (n + 1) → X) :
    delta (prism f g n c) v + prism f g (n + 1) (delta c) v =
      c (g ∘ v) - c (f ∘ v) := by
  induction n with
  | zero =>
    simp only [prism, delta_zero, zero_add, sub_zero]
    rw [delta_cons]
    simp [delta]
    congr 1
    funext i
    fin_cases i
    rfl
  | succ n ih =>
    obtain ⟨x, w, rfl⟩ : ∃ x w, v = Fin.cons x w :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    simp only [delta_cons, prism_cons, Fin.comp_cons]
    rw [delta_sub, prism_sub]
    rw [delta_comp g (fun z => c (Fin.cons (f x) (Fin.cons (g x) z)))]
    have h := ih (fun z => c (Fin.cons (f x) z)) w
    linarith only [h]

end Submission.Obl.hs304_as_nullhomotopy_exact
