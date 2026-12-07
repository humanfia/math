import Submission.CyclicNormalizationRows

namespace Submission.Helpers

lemma tripleVanishing_snoc :
    ∀ (m : ℕ) (f : (Fin (m + 1) → ℤ) → ℤ),
      IsTripleVanishing (m + 1) f →
      ∀ z : ℤ,
        IsTripleVanishing m (fun row => f (Fin.snoc row z))
  | 0, _, _, _ => trivial
  | 1, _, _, _ => trivial
  | 2, _, _, _ => trivial
  | m + 3, f, hf, z => by
      constructor
      · intro a tail
        have hfront := hf.1 a (Fin.snoc tail z)
        simpa only [fin_snoc_cons] using hfront
      · intro a
        have htail :=
          tripleVanishing_snoc (m + 2)
            (fun row => f (Fin.cons a row)) (hf.2 a) z
        simpa only [fin_snoc_cons] using htail

lemma tripleVanishing_end :
    ∀ (m : ℕ) (f : (Fin (m + 3) → ℤ) → ℤ),
      IsTripleVanishing (m + 3) f →
      ∀ (row : Fin m → ℤ) (a : ℤ),
        f (Fin.snoc (Fin.snoc (Fin.snoc row a) a) a) = 0
  | 0, f, hf, row, a => by
      have hrow : row = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst row
      have hsnoc :
          (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) a) a :
            Fin 3 → ℤ) =
            Fin.cons a (Fin.cons a (Fin.cons a Fin.elim0)) := by
        funext i
        fin_cases i <;> rfl
      rw [hsnoc]
      exact hf.1 a Fin.elim0
  | m + 1, f, hf, row, a => by
      let x := row 0
      let tail := Fin.tail row
      have hrow : row = Fin.cons x tail := (Fin.cons_self_tail row).symm
      rw [hrow, fin_snoc_cons, fin_snoc_cons, fin_snoc_cons]
      exact tripleVanishing_end m (fun v => f (Fin.cons x v))
        (hf.2 x) tail a

lemma tripleVanishing_reverseNeg :
    ∀ (m : ℕ) (f : (Fin m → ℤ) → ℤ),
      IsTripleVanishing m f →
      IsTripleVanishing m (fun row => f (reverseNeg row))
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | 2, _, _ => trivial
  | m + 3, f, hf => by
      constructor
      · intro a tail
        change
          f (reverseNeg
            (Fin.cons a (Fin.cons a (Fin.cons a tail)))) = 0
        rw [reverseNeg_cons, reverseNeg_cons, reverseNeg_cons]
        exact tripleVanishing_end m f hf (reverseNeg tail) (-a)
      · intro a
        have hsnoc :
            IsTripleVanishing (m + 2)
              (fun row => f (Fin.snoc row (-a))) :=
          tripleVanishing_snoc (m + 2) f hf (-a)
        have hrev :=
          tripleVanishing_reverseNeg (m + 2)
            (fun row => f (Fin.snoc row (-a))) hsnoc
        simpa only [reverseNeg_cons] using hrev

lemma generalizedInterlacingSum_front_triple_zero
    (m : ℕ) (f : (Fin (m + 2) → ℤ) → ℤ)
    (htriple : IsTripleVanishing (m + 2) f)
    (a : ℤ) (tail : Fin m → ℤ) :
    generalizedInterlacingSum (m + 2)
        (Fin.cons a (Fin.cons a (Fin.cons a tail))) f = 0 := by
  cases m with
  | zero =>
      rw [generalizedInterlacingSum_duplicate_left_all (n := 1)]
      rw [generalizedInterlacingSum_one_formula]
      simp
  | succ m =>
      rw [generalizedInterlacingSum_left_matching]
      have hzero :
          (Fin.cons a (Fin.cons a (Fin.cons a tail)) :
            Fin (m + 4) → ℤ) 0 = a := rfl
      have hone :
          (Fin.cons a (Fin.cons a (Fin.cons a tail)) :
            Fin (m + 4) → ℤ) 1 = a := rfl
      have htail :
          Fin.tail
              (Fin.cons a (Fin.cons a (Fin.cons a tail)) :
                Fin (m + 4) → ℤ) =
            (Fin.cons a (Fin.cons a tail) : Fin (m + 3) → ℤ) := by
        rfl
      have htailRest :
          Fin.tail
              (Fin.cons a (Fin.cons a tail) :
                Fin (m + 3) → ℤ) =
            (Fin.cons a tail : Fin (m + 2) → ℤ) := by
        rfl
      rw [hzero, hone, htail, htailRest]
      simp_rw [extendedSum_self]
      rw [generalizedInterlacingSum_duplicate_left_all (n := m + 1)]
      have hstep :=
        generalizedInterlacingSum_cons_step m tail a
          (fun row => f (Fin.cons a (Fin.cons a row)))
      rw [hstep]
      have hzero :
          (fun row =>
              f (Fin.cons a (Fin.cons a (Fin.cons a row)))) =
            (fun _ : Fin m → ℤ => 0) := by
        funext row
        exact htriple.1 a row
      rw [hzero, generalizedInterlacingSum_zero_fun]
      ring

lemma generalizedInterlacingSum_end_triple_zero
    (m : ℕ) (f : (Fin (m + 2) → ℤ) → ℤ)
    (htriple : IsTripleVanishing (m + 2) f)
    (a : ℤ) (initial : Fin m → ℤ) :
    generalizedInterlacingSum (m + 2)
        (Fin.snoc (Fin.snoc (Fin.snoc initial a) a) a) f = 0 := by
  have hreverse :
      reverseNeg
          (Fin.snoc (Fin.snoc (Fin.snoc initial a) a) a) =
        Fin.cons (-a)
          (Fin.cons (-a) (Fin.cons (-a) (reverseNeg initial))) := by
    simp only [reverseNeg_snoc]
  rw [← reverseNeg_reverseNeg
      (Fin.snoc (Fin.snoc (Fin.snoc initial a) a) a)]
  rw [generalizedInterlacingSum_reverseNeg, hreverse]
  exact generalizedInterlacingSum_front_triple_zero m
    (fun row => f (reverseNeg row))
    (tripleVanishing_reverseNeg (m + 2) f htriple)
    (-a) (reverseNeg initial)

lemma generalizedInterlacingSum_pairedBottom
    (q : ℕ) (f : (Fin (2 * q + 1) → ℤ) → ℤ)
    (htriple : IsTripleVanishing (2 * q + 1) f) :
    generalizedInterlacingSum (2 * q + 1)
        (finRowToInt (pairedBottom q)) f =
      f (finRowToInt (canonicalInnerRow q)) := by
  rw [generalizedInterlacingSum_eq_sum_finInterlacingRows_monotone
    (2 * q + 1) (pairedBottom q) (pairedBottom_monotone q)
    f htriple]
  rw [Fintype.sum_eq_single (canonicalPairedInterlacingRow q)]
  · rfl
  · intro row hrow
    exact (hrow (finInterlacingRow_pairedBottom_unique q row)).elim

/-- The weak row
`1, 1, 3, 3, ..., 2q+1, 2q+1, 2q+2`. -/
def oddPairedIntBottom (q : ℕ) : Fin (2 * q + 3) → ℤ :=
  Fin.snoc (finRowToInt (pairedBottom q)) (2 * q + 2 : ℕ)

/-- The consecutive row `1, 2, ..., 2q+2`. -/
def unitIntRow (q : ℕ) : Fin (2 * q + 2) → ℤ :=
  Fin.snoc (finRowToInt (canonicalInnerRow q)) (2 * q + 2 : ℕ)

lemma generalizedInterlacingSum_oddPairedIntBottom
    (q : ℕ) (f : (Fin (2 * q + 2) → ℤ) → ℤ)
    (htriple : IsTripleVanishing (2 * q + 2) f) :
    generalizedInterlacingSum (2 * q + 2)
        (oddPairedIntBottom q) f =
      f (unitIntRow q) := by
  have hstep :=
    generalizedInterlacingSum_snoc_step (2 * q + 1)
      (finRowToInt (pairedBottom q)) (2 * q + 1 : ℕ) f
  change
    generalizedInterlacingSum (2 * q + 2)
        (oddPairedIntBottom q) f =
      generalizedInterlacingSum (2 * q + 2)
          (Fin.snoc (finRowToInt (pairedBottom q))
            (2 * q + 1 : ℕ)) f +
        generalizedInterlacingSum (2 * q + 1)
          (finRowToInt (pairedBottom q))
          (fun row => f (Fin.snoc row (2 * q + 2 : ℕ))) at hstep
  rw [hstep]
  have hlast :
      finRowToInt (pairedBottom q) =
        Fin.snoc
          (Fin.init (finRowToInt (pairedBottom q)))
          (2 * q + 1 : ℕ) := by
    have hvlast :
        finRowToInt (pairedBottom q) (Fin.last (2 * q + 1)) =
          ((2 * q + 1 : ℕ) : ℤ) := by
      simp [finRowToInt, pairedBottom]
      omega
    calc
      finRowToInt (pairedBottom q) =
          Fin.snoc (Fin.init (finRowToInt (pairedBottom q)))
            (finRowToInt (pairedBottom q) (Fin.last (2 * q + 1))) :=
        (Fin.snoc_init_self _).symm
      _ = _ := by rw [hvlast]
  have hzero :
      generalizedInterlacingSum (2 * q + 2)
          (Fin.snoc (finRowToInt (pairedBottom q))
            (2 * q + 1 : ℕ)) f = 0 := by
    have hpenult :
        Fin.init (finRowToInt (pairedBottom q)) =
          Fin.snoc
            (Fin.init (Fin.init (finRowToInt (pairedBottom q))))
            (2 * q + 1 : ℕ) := by
      have hvlast :
          Fin.init (finRowToInt (pairedBottom q)) (Fin.last (2 * q)) =
            ((2 * q + 1 : ℕ) : ℤ) := by
        change
          finRowToInt (pairedBottom q)
              (⟨2 * q, by omega⟩ : Fin (2 * q + 2)) =
            ((2 * q + 1 : ℕ) : ℤ)
        simp [finRowToInt, pairedBottom]
      calc
        Fin.init (finRowToInt (pairedBottom q)) =
            Fin.snoc
              (Fin.init (Fin.init (finRowToInt (pairedBottom q))))
              (Fin.init (finRowToInt (pairedBottom q)) (Fin.last (2 * q))) :=
          (Fin.snoc_init_self _).symm
        _ = _ := by rw [hvlast]
    rw [hlast, hpenult]
    exact generalizedInterlacingSum_end_triple_zero (2 * q)
      f htriple (2 * q + 1 : ℕ)
      (Fin.init (Fin.init (finRowToInt (pairedBottom q))))
  rw [hzero, zero_add,
    generalizedInterlacingSum_pairedBottom q
      (fun row => f (Fin.snoc row (2 * q + 2 : ℕ)))
      (tripleVanishing_snoc (2 * q + 1) f htriple
        (2 * q + 2 : ℕ))]
  rfl

end Submission.Helpers
