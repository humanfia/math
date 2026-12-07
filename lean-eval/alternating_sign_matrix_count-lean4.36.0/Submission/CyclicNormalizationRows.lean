import Submission.CyclicNormalization

namespace Submission.Helpers

/-- The weakly increasing row `1, 1, 3, 3, ..., 2q+1, 2q+1`. -/
def pairedBottom (q : ℕ) : Fin (2 * q + 2) → Fin (2 * q + 2) :=
  fun i => ⟨2 * (i.1 / 2) + 1, by omega⟩

/-- The unique strict row interlacing `pairedBottom q`. -/
def canonicalInnerRow (q : ℕ) : Fin (2 * q + 1) → Fin (2 * q + 2) :=
  fun i => ⟨i.1 + 1, by omega⟩

lemma pairedBottom_monotone (q : ℕ) :
    Monotone (pairedBottom q) := by
  intro i j hij
  apply Fin.le_iff_val_le_val.mpr
  change 2 * (i.1 / 2) + 1 ≤ 2 * (j.1 / 2) + 1
  omega

lemma canonicalInnerRow_strictMono (q : ℕ) :
    StrictMono (canonicalInnerRow q) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  apply Fin.mk_lt_mk.mpr
  change i.1 + 1 < i.1 + 1 + 1
  omega

lemma canonicalInnerRow_interlaces (q : ℕ) :
    CoordinateInterlaces (canonicalInnerRow q) (pairedBottom q) := by
  intro i
  constructor <;> apply Fin.le_iff_val_le_val.mpr
  · change 2 * (i.1 / 2) + 1 ≤ i.1 + 1
    omega
  · change i.1 + 1 ≤ 2 * ((i.1 + 1) / 2) + 1
    omega

def canonicalPairedInterlacingRow (q : ℕ) :
    FinInterlacingRow (pairedBottom q) :=
  ⟨⟨canonicalInnerRow q, canonicalInnerRow_strictMono q⟩,
    canonicalInnerRow_interlaces q⟩

lemma finInterlacingRow_pairedBottom_unique
    (q : ℕ) (row : FinInterlacingRow (pairedBottom q)) :
    row = canonicalPairedInterlacingRow q := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hlo := (row.property i).1
  have hhi := (row.property i).2
  change 2 * (i.1 / 2) + 1 ≤ (row.1.1 i).1 at hlo
  change (row.1.1 i).1 ≤ 2 * ((i.1 + 1) / 2) + 1 at hhi
  change (row.1.1 i).1 = i.1 + 1
  by_cases heven : i.1 % 2 = 0
  · omega
  · have hiNext : i.1 + 1 < 2 * q + 1 := by omega
    have hodd : i.1 % 2 = 1 := by omega
    have hiPos : 0 < i.1 := by omega
    let prev : Fin (2 * q + 1) := ⟨i.1 - 1, by omega⟩
    let next : Fin (2 * q + 1) := ⟨i.1 + 1, hiNext⟩
    have hprevLower := (row.property prev).1
    have hprevUpper := (row.property prev).2
    change 2 * ((i.1 - 1) / 2) + 1 ≤
      (row.1.1 prev).1 at hprevLower
    change (row.1.1 prev).1 ≤
      2 * (((i.1 - 1) + 1) / 2) + 1 at hprevUpper
    have hprevValue : (row.1.1 prev).1 = i.1 := by
      omega
    have hprevStrict : row.1.1 prev < row.1.1 i := by
      apply row.1.property
      apply Fin.mk_lt_mk.mpr
      omega
    have hprevStrictVal :
        (row.1.1 prev).1 < (row.1.1 i).1 :=
      hprevStrict
    have hstrict : row.1.1 i < row.1.1 next := by
      apply row.1.property
      apply Fin.mk_lt_mk.mpr
      omega
    have hstrictVal :
        (row.1.1 i).1 < (row.1.1 next).1 :=
      hstrict
    have hnextUpper := (row.property next).2
    change (row.1.1 next).1 ≤
      2 * ((i.1 + 2) / 2) + 1 at hnextUpper
    have hnextValue :
        2 * ((i.1 + 2) / 2) + 1 = i.1 + 2 := by
      omega
    rw [hnextValue] at hnextUpper
    rw [hprevValue] at hprevStrictVal
    omega

lemma finRowToInt_canonicalInnerRow (q : ℕ) :
    finRowToInt (canonicalInnerRow q) =
      finRowToInt (Fin.succAbove (0 : Fin (2 * q + 2))) := by
  funext i
  simp [finRowToInt, canonicalInnerRow, Fin.succAbove]

lemma generalizedTriangleCount_pairedBottom
    (q : ℕ)
    (htriple : IsTripleVanishing (2 * q + 1)
      (generalizedTriangleCount (2 * q + 1))) :
    generalizedTriangleCount (2 * q + 2)
        (finRowToInt (pairedBottom q)) =
      generalizedTriangleCount (2 * q + 1)
        (finRowToInt (canonicalInnerRow q)) := by
  change generalizedInterlacingSum (2 * q + 1)
      (finRowToInt (pairedBottom q))
      (generalizedTriangleCount (2 * q + 1)) = _
  rw [generalizedInterlacingSum_eq_sum_finInterlacingRows_monotone
    (2 * q + 1) (pairedBottom q) (pairedBottom_monotone q)
    _ htriple]
  rw [Fintype.sum_eq_single (canonicalPairedInterlacingRow q)]
  · rfl
  · intro row hrow
    exact (hrow (finInterlacingRow_pairedBottom_unique q row)).elim

lemma generalizedTriangleCount_pairedBottom_ne_zero
    (q : ℕ)
    (htriple : IsTripleVanishing (2 * q + 1)
      (generalizedTriangleCount (2 * q + 1))) :
    generalizedTriangleCount (2 * q + 2)
        (finRowToInt (pairedBottom q)) ≠ 0 := by
  rw [generalizedTriangleCount_pairedBottom q htriple,
    finRowToInt_canonicalInnerRow,
    ← topRefinedCount_eq_generalizedTriangleCount,
    topRefinedCount_zero_eq_interlacingCount]
  exact_mod_cast Nat.ne_of_gt (interlacingCount_pos (2 * q + 1))

end Submission.Helpers
