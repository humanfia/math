import Submission.ExteriorPfaffian

namespace Submission.ExteriorWord

open ExteriorAlgebra

def paritySign (b : Bool) : ℝ :=
  if b then -1 else 1

@[simp]
theorem paritySign_false : paritySign false = 1 := rfl

@[simp]
theorem paritySign_true : paritySign true = -1 := rfl

@[simp]
theorem paritySign_not (b : Bool) :
    paritySign (!b) = -paritySign b := by
  cases b <;> norm_num [paritySign]

@[simp]
theorem paritySign_xor (a b : Bool) :
    paritySign (a ^^ b) = paritySign a * paritySign b := by
  cases a <;> cases b <;> norm_num [paritySign]

variable {ι V : Type*} [LinearOrder ι]
variable [AddCommGroup V] [Module ℝ V]

/-- Insert an index into a list while recording the parity of the swaps. -/
def signedInsert (x : ι) : List ι → Bool × List ι
  | [] => (false, [x])
  | y :: ys =>
      if x ≤ y then
        (false, x :: y :: ys)
      else
        let r := signedInsert x ys
        (!r.1, y :: r.2)

/-- Insertion sort together with the parity of its sorting permutation. -/
def signedSort : List ι → Bool × List ι
  | [] => (false, [])
  | x :: xs =>
      let tail := signedSort xs
      let head := signedInsert x tail.2
      (tail.1 ^^ head.1, head.2)

noncomputable def wedgeWord (f : ι → V) (l : List ι) :
    ExteriorAlgebra ℝ V :=
  (l.map fun i => ExteriorAlgebra.ι ℝ (f i)).prod

omit [LinearOrder ι] in
@[simp]
theorem wedgeWord_nil (f : ι → V) :
    wedgeWord f [] = 1 := rfl

omit [LinearOrder ι] in
@[simp]
theorem wedgeWord_cons (f : ι → V) (x : ι) (xs : List ι) :
    wedgeWord f (x :: xs) =
      ExteriorAlgebra.ι ℝ (f x) * wedgeWord f xs := by
  simp [wedgeWord]

omit [LinearOrder ι] in
@[simp]
theorem wedgeWord_append (f : ι → V) (l₁ l₂ : List ι) :
    wedgeWord f (l₁ ++ l₂) =
      wedgeWord f l₁ * wedgeWord f l₂ := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

omit [LinearOrder ι] in
theorem wedgeWord_flatten (f : ι → V) (ls : List (List ι)) :
    wedgeWord f ls.flatten =
      (ls.map (wedgeWord f)).prod := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [ih]

omit [LinearOrder ι] in
theorem wedgeWord_map
    {κ : Type*} (f : ι → V) (g : κ → ι) (l : List κ) :
    wedgeWord f (l.map g) = wedgeWord (f ∘ g) l := by
  simp [wedgeWord, List.map_map, Function.comp_def]

theorem wedgeWord_signedInsert (f : ι → V) (x : ι) (l : List ι) :
    ExteriorAlgebra.ι ℝ (f x) * wedgeWord f l =
      paritySign (signedInsert x l).1 •
        wedgeWord f (signedInsert x l).2 := by
  induction l with
  | nil => simp [signedInsert]
  | cons y ys ih =>
      by_cases hxy : x ≤ y
      · simp [signedInsert, hxy]
      · simp only [signedInsert, hxy, ↓reduceIte]
        let r := signedInsert x ys
        have hr : r = signedInsert x ys := rfl
        rw [show signedInsert x ys = r from hr.symm] at ih
        change
          ExteriorAlgebra.ι ℝ (f x) *
              (ExteriorAlgebra.ι ℝ (f y) * wedgeWord f ys) =
            paritySign (!r.1) •
              (ExteriorAlgebra.ι ℝ (f y) * wedgeWord f r.2)
        rw [← mul_assoc]
        have hswap :
            ExteriorAlgebra.ι ℝ (f x) * ExteriorAlgebra.ι ℝ (f y) =
              -(ExteriorAlgebra.ι ℝ (f y) *
                ExteriorAlgebra.ι ℝ (f x)) := by
          rw [eq_neg_iff_add_eq_zero]
          exact ExteriorAlgebra.ι_add_mul_swap _ _
        rw [hswap]
        calc
          -(ExteriorAlgebra.ι ℝ (f y) *
                ExteriorAlgebra.ι ℝ (f x)) *
              wedgeWord f ys =
              -(ExteriorAlgebra.ι ℝ (f y) *
                (ExteriorAlgebra.ι ℝ (f x) * wedgeWord f ys)) := by
                rw [neg_mul, mul_assoc]
          _ = -(ExteriorAlgebra.ι ℝ (f y) *
                (paritySign r.1 • wedgeWord f r.2)) := by rw [ih]
          _ = paritySign (!r.1) •
                (ExteriorAlgebra.ι ℝ (f y) * wedgeWord f r.2) := by
              rw [mul_smul_comm, ← neg_smul, paritySign_not]

theorem wedgeWord_signedSort (f : ι → V) (l : List ι) :
    wedgeWord f l =
      paritySign (signedSort l).1 •
        wedgeWord f (signedSort l).2 := by
  induction l with
  | nil => simp [signedSort]
  | cons x xs ih =>
      let tail := signedSort xs
      let head := signedInsert x tail.2
      have htail : tail = signedSort xs := rfl
      have hhead : head = signedInsert x tail.2 := rfl
      simp only [wedgeWord_cons]
      rw [ih]
      change
        ExteriorAlgebra.ι ℝ (f x) *
            (paritySign tail.1 • wedgeWord f tail.2) =
          paritySign (tail.1 ^^ head.1) • wedgeWord f head.2
      rw [mul_smul_comm, wedgeWord_signedInsert]
      rw [show signedInsert x tail.2 = head from hhead.symm]
      rw [paritySign_xor, smul_smul]

theorem wedgeWord_eq_of_signedSort_eq
    (f : ι → V) {l₁ l₂ : List ι}
    (h : signedSort l₁ = signedSort l₂) :
    wedgeWord f l₁ = wedgeWord f l₂ := by
  calc
    wedgeWord f l₁ =
        paritySign (signedSort l₁).1 •
          wedgeWord f (signedSort l₁).2 :=
      wedgeWord_signedSort f l₁
    _ = paritySign (signedSort l₂).1 •
          wedgeWord f (signedSort l₂).2 := by rw [h]
    _ = wedgeWord f l₂ := (wedgeWord_signedSort f l₂).symm

end Submission.ExteriorWord
