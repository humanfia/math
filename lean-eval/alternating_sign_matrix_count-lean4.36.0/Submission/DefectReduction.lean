import Submission.Cyclic
import Submission.CyclicClosure

namespace Submission.Helpers

noncomputable def cyclicDefectValue
    (n : ℕ) (s x : ℤ) (tail : Fin (n + 1) → ℤ) : ℤ :=
  generalizedTriangleCount (n + 2) (Fin.cons x tail) +
    s * generalizedTriangleCount (n + 2)
      (Fin.snoc tail (x - (n + 2 : ℕ)))

noncomputable def cyclicResidualValue
    (n : ℕ) (s : ℤ) (tail : Fin (n + 1) → ℤ) : ℤ :=
  cyclicDefectValue n s 0 tail

lemma cyclicDefectValue_eq_residual
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (x : ℤ) (tail : Fin (n + 1) → ℤ) :
    cyclicDefectValue n s x tail = cyclicResidualValue n s tail := by
  exact generalizedTriangleCount_cyclic_defect_eq n s hcyclic tail x 0

lemma addConst_cons_zero
    {n : ℕ} (tail : Fin n → ℤ) (c : ℤ) :
    addConst (Fin.cons 0 tail) c = Fin.cons c (addConst tail c) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [addConst]
  · simp [addConst]

lemma addConst_snoc_sub
    {n : ℕ} (tail : Fin n → ℤ) (c d : ℤ) :
    addConst (Fin.snoc tail (-d)) c =
      Fin.snoc (addConst tail c) (c - d) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [addConst]
    ring
  · simp [addConst]

lemma cyclicResidualValue_addConst
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (tail : Fin (n + 1) → ℤ) (c : ℤ) :
    cyclicResidualValue n s (addConst tail c) =
      cyclicResidualValue n s tail := by
  rw [← cyclicDefectValue_eq_residual n s hcyclic c (addConst tail c)]
  simp only [cyclicDefectValue, cyclicResidualValue]
  rw [← addConst_cons_zero tail c]
  have hlast :
      Fin.snoc (addConst tail c) (c - (n + 2 : ℕ)) =
        addConst (Fin.snoc tail ((0 : ℤ) - (n + 2 : ℕ))) c := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [addConst]
      ring
    · simp [addConst]
  rw [hlast, generalizedTriangleCount_addConst,
    generalizedTriangleCount_addConst]

lemma cyclicResidualValue_reverseNeg
    (n : ℕ) (s : ℤ) (hs : s * s = 1)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (tail : Fin (n + 1) → ℤ) :
    cyclicResidualValue n s (reverseNeg tail) =
      s * cyclicResidualValue n s tail := by
  let v : Fin (n + 2) → ℤ := Fin.snoc tail 0
  let w : Fin (n + 2) → ℤ := Fin.cons (n + 2 : ℕ) tail
  have hvrev : reverseNeg v = Fin.cons 0 (reverseNeg tail) := by
    simp only [v, reverseNeg_snoc, neg_zero]
  have hwrev :
      reverseNeg w =
        Fin.snoc (reverseNeg tail) ((0 : ℤ) - (n + 2 : ℕ)) := by
    simp only [w, reverseNeg_cons, zero_sub]
  have hleft :
      cyclicResidualValue n s (reverseNeg tail) =
        generalizedTriangleCount (n + 2) v +
          s * generalizedTriangleCount (n + 2) w := by
    simp only [cyclicResidualValue, cyclicDefectValue]
    calc
      generalizedTriangleCount (n + 2) (Fin.cons 0 (reverseNeg tail)) +
            s * generalizedTriangleCount (n + 2)
              (Fin.snoc (reverseNeg tail) ((0 : ℤ) - (n + 2 : ℕ))) =
          generalizedTriangleCount (n + 2) (reverseNeg v) +
            s * generalizedTriangleCount (n + 2) (reverseNeg w) := by
              rw [hvrev, hwrev]
      _ = generalizedTriangleCount (n + 2) v +
            s * generalizedTriangleCount (n + 2) w := by
              rw [generalizedTriangleCount_reverseNeg,
                generalizedTriangleCount_reverseNeg]
  have hright :
      cyclicResidualValue n s tail =
        generalizedTriangleCount (n + 2) w +
          s * generalizedTriangleCount (n + 2) v := by
    rw [← cyclicDefectValue_eq_residual n s hcyclic (n + 2 : ℕ) tail]
    simp only [cyclicDefectValue, w, v]
    congr 2
    push_cast
    ring_nf
  rw [hleft, hright]
  rw [mul_add, ← mul_assoc, hs, one_mul]
  ring

lemma cyclicResidualValue_isCyclic
    (n : ℕ) (s : ℤ) (hs : s * s = 1)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom)) :
    IsCyclicWith n s (cyclicResidualValue n s) := by
  cases n with
  | zero =>
      have hs_one : s = 1 := by
        have h := hcyclic (fun _ : Fin 1 => 0)
        simpa [generalizedTriangleCount] using h.symm
      subst s
      intro x tail
      have htail : tail = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst tail
      simp only [cyclicResidualValue, cyclicDefectValue, one_mul]
      norm_num only
      rw [generalizedTriangleCount_two, generalizedTriangleCount_two,
        generalizedTriangleCount_two, generalizedTriangleCount_two]
      change
        (x - (0 : ℤ) + 1) + ((0 - 2) - x + 1) =
          ((x - 1) - 0 + 1) + ((0 - 2) - (x - 1) + 1)
      ring
  | succ n =>
      intro a middle
      rw [← cyclicDefectValue_eq_residual (n + 1) s hcyclic
        (a + 1) (Fin.cons a middle)]
      rw [← cyclicDefectValue_eq_residual (n + 1) s hcyclic a
        (Fin.snoc middle (a - (n + 2 : ℕ)))]
      simp only [cyclicDefectValue]
      have hshift₁ :
          (a + 1) - (n + 3 : ℕ) = a - (n + 2 : ℕ) := by
        push_cast
        ring
      have hshift₂ :
          a - (n + 3 : ℕ) = (a - (n + 2 : ℕ)) - 1 := by
        push_cast
        ring
      rw [hshift₁, hshift₂, fin_snoc_cons]
      have htwo :=
        generalizedTriangleCount_descending_pair_two_step
          n s hs hcyclic a middle
      rw [hshift₂] at htwo
      rw [htwo, mul_add, ← mul_assoc, hs, one_mul]
      ring

end Submission.Helpers
