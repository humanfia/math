import Submission.ShiftAntisymmetry

namespace Submission.Helpers

def cyclicCornerValue
    {n : ℕ} (f : (Fin (n + 2) → ℤ) → ℤ)
    (x : ℤ) (tail : Fin n → ℤ) : ℤ :=
  f (Fin.cons x (Fin.snoc tail (x - (n + 2 : ℕ)))) +
    f (Fin.cons (x + 1)
      (Fin.snoc tail ((x + 1) - (n + 2 : ℕ)))) -
    f (Fin.cons (x + 1)
      (Fin.snoc tail (x - (n + 2 : ℕ))))

lemma generalizedTriangleCount_cyclicCorner_zero_zero
    (x : ℤ) (tail : Fin 0 → ℤ) :
    cyclicCornerValue (generalizedTriangleCount 2) x tail = 0 := by
  have htail : tail = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  subst tail
  simp only [cyclicCornerValue, generalizedTriangleCount_two]
  change
    ((x - 2) - x + 1) +
        (((x + 1) - 2) - (x + 1) + 1) -
      ((x - 2) - (x + 1) + 1) = 0
  ring

lemma generalizedInterlacingSum_cyclicCornerValue
    (n : ℕ) (f : (Fin (n + 1) → ℤ) → ℤ)
    (x : ℤ) (tail : Fin n → ℤ) :
    cyclicCornerValue (generalizedInterlacingSum (n + 1) · f) x tail =
      generalizedInterlacingSum (n + 1)
          (Fin.cons (x + 1)
            (Fin.snoc tail (x - (n + 2 : ℕ)))) f +
        generalizedInterlacingSum n
          (Fin.snoc tail (x - (n + 2 : ℕ)))
          (fun row => f (Fin.cons x row)) +
        generalizedInterlacingSum n (Fin.cons (x + 1) tail)
          (fun row => f (Fin.snoc row
            ((x - (n + 2 : ℕ)) + 1))) := by
  have hshift :
      (x + 1) - (n + 2 : ℕ) = (x - (n + 2 : ℕ)) + 1 := by
    push_cast
    ring
  simp only [cyclicCornerValue]
  rw [generalizedInterlacingSum_cons_step]
  rw [hshift]
  rw [← fin_snoc_cons (x + 1) ((x - (n + 2 : ℕ)) + 1) tail,
    ← fin_snoc_cons (x + 1) (x - (n + 2 : ℕ)) tail]
  rw [generalizedInterlacingSum_snoc_step]
  ring

lemma generalizedInterlacingSum_duplicate_right
    (n : ℕ) (f : (Fin (n + 2) → ℤ) → ℤ)
    (tail : Fin (n + 1) → ℤ) (x : ℤ) :
    generalizedInterlacingSum (n + 2)
        (Fin.snoc (Fin.snoc tail x) x) f =
      generalizedInterlacingSum (n + 1) (Fin.snoc tail (x - 1))
        (fun row => f (Fin.snoc row x)) := by
  rw [generalizedInterlacingSum_right_matching]
  simp only [Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last,
    extendedSum_self]
  have hstep :=
    generalizedInterlacingSum_snoc_step n tail (x - 1)
      (fun row => f (Fin.snoc row x))
  rw [show x - 1 + 1 = x by ring] at hstep
  rw [hstep]
  ring

lemma generalizedInterlacingSum_duplicate_right_all
    (n : ℕ) (f : (Fin (n + 1) → ℤ) → ℤ)
    (tail : Fin n → ℤ) (x : ℤ) :
    generalizedInterlacingSum (n + 1)
        (Fin.snoc (Fin.snoc tail x) x) f =
      generalizedInterlacingSum n (Fin.snoc tail (x - 1))
        (fun row => f (Fin.snoc row x)) := by
  cases n with
  | zero =>
      change
        generalizedInterlacingSum 1 (Fin.snoc (Fin.snoc tail x) x) f =
          generalizedInterlacingSum 0 (Fin.snoc tail (x - 1))
            (fun row => f (Fin.snoc row x))
      rw [generalizedInterlacingSum_one_formula,
        generalizedInterlacingSum_zero]
      have hzero :
          (Fin.snoc (Fin.snoc tail x) x : Fin 2 → ℤ) 0 = x := by rfl
      have hone :
          (Fin.snoc (Fin.snoc tail x) x : Fin 2 → ℤ) 1 = x := by rfl
      rw [hzero, hone, extendedSum_self]
      congr 1
  | succ n =>
      exact generalizedInterlacingSum_duplicate_right n f tail x

lemma generalizedInterlacingSum_right_two
    (n : ℕ) (f : (Fin (n + 3) → ℤ) → ℤ)
    (initial : Fin (n + 2) → ℤ) (a b : ℤ) :
    generalizedInterlacingSum (n + 3)
        (Fin.snoc (Fin.snoc initial a) b) f =
      generalizedInterlacingSum (n + 1) initial (fun row =>
        generalizedInterlacingSum 2
          (Fin.cons (initial (Fin.last (n + 1)))
            (Fin.cons a (fun _ : Fin 1 => b)))
          (fun pair =>
            f (Fin.snoc (Fin.snoc row (pair 0)) (pair 1)))) -
      generalizedInterlacingSum n (Fin.init initial) (fun row =>
        extendedSum a b (fun x =>
          f (Fin.snoc
            (Fin.snoc (Fin.snoc row
              (initial (Fin.last (n + 1))))
              (initial (Fin.last (n + 1)))) x))) := by
  rw [generalizedInterlacingSum_right_matching,
    generalizedInterlacingSum_right_matching]
  simp only [Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]
  have hmain :
      generalizedInterlacingSum (n + 1) initial (fun row =>
          extendedSum (initial (Fin.last (n + 1))) a (fun x =>
            extendedSum a b (fun y =>
              f (Fin.snoc (Fin.snoc row x) y)))) -
        generalizedInterlacingSum (n + 1) initial (fun row =>
          f (Fin.snoc (Fin.snoc row a) a)) =
      generalizedInterlacingSum (n + 1) initial (fun row =>
        generalizedInterlacingSum 2
          (Fin.cons (initial (Fin.last (n + 1)))
            (Fin.cons a (fun _ : Fin 1 => b)))
          (fun pair =>
            f (Fin.snoc (Fin.snoc row (pair 0)) (pair 1)))) := by
    rw [← generalizedInterlacingSum_sub]
    apply generalizedInterlacingSum_congr
    intro row
    rw [generalizedInterlacingSum_two_formula]
    rfl
  linarith

lemma generalizedInterlacingSum_cyclicCornerValue_eq_duplicate_defect
    (n : ℕ) (s : ℤ) (f : (Fin (n + 1) → ℤ) → ℤ)
    (hcyclic : ∀ (x : ℤ) (row : Fin n → ℤ),
      f (Fin.cons x row) =
        s * f (Fin.snoc row (x - (n + 1 : ℕ))))
    (x : ℤ) (tail : Fin n → ℤ) :
    cyclicCornerValue (generalizedInterlacingSum (n + 1) · f) x tail =
      generalizedInterlacingSum (n + 1)
          (Fin.cons (x + 1)
            (Fin.snoc tail (x - (n + 1 : ℕ)))) f +
        s * generalizedInterlacingSum (n + 1)
          (Fin.snoc
            (Fin.snoc tail (x - (n + 1 : ℕ)))
            (x - (n + 1 : ℕ))) f := by
  rw [generalizedInterlacingSum_cyclicCornerValue]
  have hshift :
      (x - (n + 1 : ℕ)) - 1 = x - (n + 2 : ℕ) := by
    push_cast
    ring
  have hnext :
      x - (n + 2 : ℕ) + 1 = x - (n + 1 : ℕ) := by
    push_cast
    ring
  have hfirst :
      generalizedInterlacingSum (n + 1)
          (Fin.cons (x + 1)
            (Fin.snoc tail (x - (n + 2 : ℕ)))) f +
        generalizedInterlacingSum n (Fin.cons (x + 1) tail)
          (fun row => f (Fin.snoc row (x - (n + 1 : ℕ)))) =
      generalizedInterlacingSum (n + 1)
        (Fin.cons (x + 1)
          (Fin.snoc tail (x - (n + 1 : ℕ)))) f := by
    have hstep :=
      generalizedInterlacingSum_snoc_step n (Fin.cons (x + 1) tail)
        (x - (n + 2 : ℕ)) f
    rw [hnext, fin_snoc_cons, fin_snoc_cons] at hstep
    exact hstep.symm
  have hmiddle :
      generalizedInterlacingSum n
          (Fin.snoc tail (x - (n + 2 : ℕ)))
          (fun row => f (Fin.cons x row)) =
        s * generalizedInterlacingSum n
          (Fin.snoc tail (x - (n + 2 : ℕ)))
          (fun row => f (Fin.snoc row (x - (n + 1 : ℕ)))) := by
    rw [← generalizedInterlacingSum_smul]
    apply generalizedInterlacingSum_congr
    exact hcyclic x
  have hduplicate :
      generalizedInterlacingSum n
          (Fin.snoc tail (x - (n + 2 : ℕ)))
          (fun row => f (Fin.snoc row (x - (n + 1 : ℕ)))) =
        generalizedInterlacingSum (n + 1)
          (Fin.snoc
            (Fin.snoc tail (x - (n + 1 : ℕ)))
            (x - (n + 1 : ℕ))) f := by
    rw [← hshift, ← generalizedInterlacingSum_duplicate_right_all n f tail
      (x - (n + 1 : ℕ))]
  rw [hmiddle, hduplicate]
  rw [hnext]
  linarith

lemma generalizedTriangleCount_cyclic_of_corner
    (n : ℕ) (s : ℤ)
    (hcyclic : ∀ bottom : Fin (n + 1) → ℤ,
      generalizedTriangleCount (n + 1) bottom =
        s * generalizedTriangleCount (n + 1) (rotateBottom bottom))
    (hcorner : ∀ (x : ℤ) (tail : Fin n → ℤ),
      cyclicCornerValue (generalizedTriangleCount (n + 2)) x tail = 0)
    (x : ℤ) (tail : Fin (n + 1) → ℤ) :
    generalizedTriangleCount (n + 2) (Fin.cons x tail) =
      (-s) * generalizedTriangleCount (n + 2)
        (Fin.snoc tail (x - (n + 2 : ℕ))) := by
  let D : ℤ → (Fin (n + 1) → ℤ) → ℤ := fun z row =>
    generalizedTriangleCount (n + 2) (Fin.cons z row) +
      s * generalizedTriangleCount (n + 2)
        (Fin.snoc row (z - (n + 2 : ℕ)))
  have hdefect (row : Fin (n + 1) → ℤ) (a b : ℤ) :
      D a row = D b row := by
    exact generalizedTriangleCount_cyclic_defect_eq n s hcyclic row a b
  let y : ℤ := tail 0
  let rest : Fin n → ℤ := Fin.tail tail
  have htail : Fin.cons y rest = tail := by
    exact Fin.cons_self_tail tail
  have hdiagonal :
      D y (Fin.cons y rest) =
        shiftAntisymValue (generalizedTriangleCount (n + 2)) y y rest +
          s * cyclicCornerValue (generalizedTriangleCount (n + 2)) y rest := by
    have hsquare :=
      hdefect (Fin.cons (y + 1) rest) (y + 1) y
    rw [show
        D y (Fin.cons y rest) =
          D y (Fin.cons y rest) +
            D (y + 1) (Fin.cons (y + 1) rest) -
            D y (Fin.cons (y + 1) rest) by
      rw [hsquare]
      ring]
    simp only [D, shiftAntisymValue, cyclicCornerValue, fin_snoc_cons]
    ring
  have hanti :=
    generalizedTriangleCount_isShiftAntisymmetric n y y rest
  have hshiftZero :
      shiftAntisymValue (generalizedTriangleCount (n + 2)) y y rest = 0 := by
    linarith
  have hdiagZero : D y (Fin.cons y rest) = 0 := by
    rw [hdiagonal, hshiftZero, hcorner y rest]
    ring
  have hzero : D x tail = 0 := by
    rw [← htail]
    exact (hdefect (Fin.cons y rest) x y).trans hdiagZero
  dsimp only [D] at hzero
  linarith

end Submission.Helpers
