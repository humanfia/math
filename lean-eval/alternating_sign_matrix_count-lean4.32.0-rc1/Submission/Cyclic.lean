import Submission.GeneralizedTriangle

namespace Submission.Helpers

def IsTranslationInvariant (n : ℕ) (f : (Fin n → ℤ) → ℤ) : Prop :=
  ∀ (row : Fin n → ℤ) (c : ℤ), f (addConst row c) = f row

def IsCyclicWith (n : ℕ) (s : ℤ) (f : (Fin (n + 1) → ℤ) → ℤ) : Prop :=
  ∀ (x : ℤ) (row : Fin n → ℤ),
    f (Fin.cons x row) =
      s * f (Fin.snoc row (x - (n + 1 : ℕ)))

lemma generalizedInterlacingSum_cyclic_defect_step
    (n : ℕ) (s : ℤ) (f : (Fin (n + 1) → ℤ) → ℤ)
    (hcyclic : IsCyclicWith n s f)
    (tail : Fin (n + 1) → ℤ) (x : ℤ) :
    generalizedInterlacingSum (n + 1) (Fin.cons x tail) f +
        s * generalizedInterlacingSum (n + 1)
          (Fin.snoc tail (x - (n + 2 : ℕ))) f =
      generalizedInterlacingSum (n + 1) (Fin.cons (x + 1) tail) f +
        s * generalizedInterlacingSum (n + 1)
          (Fin.snoc tail ((x + 1) - (n + 2 : ℕ))) f := by
  rw [generalizedInterlacingSum_cons_step]
  have hshift : (x + 1) - (n + 2 : ℕ) = (x - (n + 2 : ℕ)) + 1 := by
    push_cast
    omega
  rw [hshift, generalizedInterlacingSum_snoc_step]
  have hrotateShift :
      x - (n + 1 : ℕ) = (x - (n + 2 : ℕ)) + 1 := by
    norm_num [Nat.cast_add, Nat.cast_one]
    ring
  have hpoint :
      generalizedInterlacingSum n tail (fun row => f (Fin.cons x row)) =
        s * generalizedInterlacingSum n tail
          (fun row => f (Fin.snoc row ((x - (n + 2 : ℕ)) + 1))) := by
    rw [← generalizedInterlacingSum_smul]
    apply generalizedInterlacingSum_congr
    intro row
    rw [hcyclic x row, hrotateShift]
  rw [hpoint, mul_add]
  abel

lemma generalizedInterlacingSum_cyclic_defect_eq
    (n : ℕ) (s : ℤ) (f : (Fin (n + 1) → ℤ) → ℤ)
    (hcyclic : IsCyclicWith n s f)
    (tail : Fin (n + 1) → ℤ) (x y : ℤ) :
    generalizedInterlacingSum (n + 1) (Fin.cons x tail) f +
        s * generalizedInterlacingSum (n + 1)
          (Fin.snoc tail (x - (n + 2 : ℕ))) f =
      generalizedInterlacingSum (n + 1) (Fin.cons y tail) f +
        s * generalizedInterlacingSum (n + 1)
          (Fin.snoc tail (y - (n + 2 : ℕ))) f := by
  let D : ℤ → ℤ := fun z =>
    generalizedInterlacingSum (n + 1) (Fin.cons z tail) f +
      s * generalizedInterlacingSum (n + 1)
        (Fin.snoc tail (z - (n + 2 : ℕ))) f
  change D x = D y
  refine Int.inductionOn' y x rfl ?_ ?_
  · intro k hx ih
    exact ih.trans
      (generalizedInterlacingSum_cyclic_defect_step n s f hcyclic tail k)
  · intro k hk ih
    have hstep :=
      generalizedInterlacingSum_cyclic_defect_step n s f hcyclic tail (k - 1)
    change D (k - 1) = D ((k - 1) + 1) at hstep
    rw [show k - 1 + 1 = k by ring] at hstep
    exact ih.trans hstep.symm

lemma generalizedTriangleCount_isTranslationInvariant (n : ℕ) :
    IsTranslationInvariant n (generalizedTriangleCount n) :=
  generalizedTriangleCount_addConst n

end Submission.Helpers
