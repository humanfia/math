import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 400000

/-!
# `Submission.col_state_second`

The canonical column pattern of order `m` is the period-3 word of a phase
determined by `m % 12`, with its last three entries corrected by packed bits.
We prove that for `n ≥ 10` with `n % 12 ∈ {4,…,9}` the pattern of order `n+1`
restricted to `Fin n` has no two consecutive ones, is disjoint from the pattern
of order `n`, and every maximal zero run of it contains exactly one index where
the pattern of order `n` is false.  The pattern depends only on `i % 3` in the
interior and on the distance to the end in the last four positions, so the
arithmetic content is the finite check of the six possible residues.
-/

namespace Submission.Obl.col_state_second

/-- The packed bit constant of the canonical column pattern. -/
def bcol : ℕ := 216525349815715412

/-- `ColPat m i` is the canonical column pattern of order `m` at index `i`:
the period-3 word with phase `(bcol >>> (5 * (m % 12))) &&& 3`, whose last
three entries are corrected by the bits `5*(m%12)+2, 5*(m%12)+3, 5*(m%12)+4`. -/
def ColPat (m i : ℕ) : Prop :=
  (i + 3 < m ∧ i % 3 = ((bcol >>> (5 * (m % 12))) &&& 3)) ∨
  (i + 3 = m ∧ Nat.testBit bcol (5 * (m % 12) + 2) = true) ∨
  (i + 2 = m ∧ Nat.testBit bcol (5 * (m % 12) + 3) = true) ∨
  (i + 1 = m ∧ Nat.testBit bcol (5 * (m % 12) + 4) = true)

/-- A tail position of `Fin n` seen from the last index, as an element of `Fin 4`. -/
def tailIdx (n : ℕ) (i : Fin n) (h : n - 4 ≤ i.val) : Fin 4 :=
  ⟨i.val - (n - 4), by omega⟩

@[simp] lemma tailIdx_val {n : ℕ} (i : Fin n) (h : n - 4 ≤ i.val) :
    (tailIdx n i h).val = i.val - (n - 4) := rfl

/-- Unfold `ColPat (n+1)` at an index of `Fin n`; the fourth disjunct
(`i + 1 = n + 1`) is impossible. -/
lemma colPat_succ_iff {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ColPat (n + 1) i.val ↔
      (i.val ≤ n - 3 ∧ i.val % 3 = ((bcol >>> (5 * ((n + 1) % 12))) &&& 3)) ∨
      (i.val = n - 2 ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true) ∨
      (i.val = n - 1 ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true) := by
  unfold ColPat
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, h2⟩)
    · omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩))

/-- Unfold `ColPat n` at an index of `Fin n`. -/
lemma colPat_self_iff {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ColPat n i.val ↔
      (i.val ≤ n - 4 ∧ i.val % 3 = ((bcol >>> (5 * (n % 12))) &&& 3)) ∨
      (i.val = n - 3 ∧ Nat.testBit bcol (5 * (n % 12) + 2) = true) ∨
      (i.val = n - 2 ∧ Nat.testBit bcol (5 * (n % 12) + 3) = true) ∨
      (i.val = n - 1 ∧ Nat.testBit bcol (5 * (n % 12) + 4) = true) := by
  unfold ColPat
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, h2⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, h2⟩))

/-- In the interior (`i ≤ n-3`), `ColPat (n+1)` is purely periodic. -/
lemma colPat_succ_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : i.val ≤ n - 3) :
    ColPat (n + 1) i.val ↔ i.val % 3 = ((bcol >>> (5 * ((n + 1) % 12))) &&& 3) := by
  rw [colPat_succ_iff hn i]
  have h2 : i.val ≠ n - 2 := by omega
  have h3 : i.val ≠ n - 1 := by omega
  simp [hi, h2, h3]

/-- In the interior (`i ≤ n-4`), `ColPat n` is purely periodic. -/
lemma colPat_self_le {n : ℕ} (hn : 4 ≤ n) (i : Fin n) (hi : i.val ≤ n - 4) :
    ColPat n i.val ↔ i.val % 3 = ((bcol >>> (5 * (n % 12))) &&& 3) := by
  rw [colPat_self_iff hn i]
  have h2 : i.val ≠ n - 3 := by omega
  have h3 : i.val ≠ n - 2 := by omega
  have h4 : i.val ≠ n - 1 := by omega
  simp [hi, h2, h3, h4]

/-- `ColPat (n+1)` on the last four positions, in terms of the distance from the end. -/
lemma colPat_succ_tail {n : ℕ} (hn : 10 ≤ n)
    (φ : ℕ) (hφ : (bcol >>> (5 * ((n + 1) % 12))) &&& 3 = φ)
    (q : Fin 4 → Prop)
    (h0 : q 0 ↔ ((n - 4) % 3 = φ))
    (h1 : q 1 ↔ ((n - 3) % 3 = φ))
    (h2 : q 2 ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true)
    (h3 : q 3 ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true) :
    ∀ (i : Fin n) (hi : n - 4 ≤ i.val), ColPat (n + 1) i.val ↔ q (tailIdx n i hi) := by
  intro i hi
  have hc : i.val = n - 4 ∨ i.val = n - 3 ∨ i.val = n - 2 ∨ i.val = n - 1 := by omega
  rw [colPat_succ_iff (by omega) i, hφ]
  rcases hc with hc | hc | hc | hc
  · have hoff : tailIdx n i hi = 0 := Fin.ext (by simp only [tailIdx]; omega)
    rw [hoff, h0]
    have hle : i.val ≤ n - 3 := by omega
    have hne2 : i.val ≠ n - 2 := by omega
    have hne3 : i.val ≠ n - 1 := by omega
    have hmod : i.val % 3 = (n - 4) % 3 := by omega
    constructor
    · rintro (⟨-, hh⟩ | ⟨hh, -⟩ | ⟨hh, -⟩)
      · rw [hmod] at hh; exact hh
      · exfalso; omega
      · exfalso; omega
    · intro hh
      exact Or.inl ⟨hle, by rw [hmod]; exact hh⟩
  · have hoff : tailIdx n i hi = 1 := Fin.ext (by simp only [tailIdx]; omega)
    rw [hoff, h1]
    have hle : i.val ≤ n - 3 := by omega
    have hne2 : i.val ≠ n - 2 := by omega
    have hne3 : i.val ≠ n - 1 := by omega
    have hmod : i.val % 3 = (n - 3) % 3 := by omega
    constructor
    · rintro (⟨-, hh⟩ | ⟨hh, -⟩ | ⟨hh, -⟩)
      · rw [hmod] at hh; exact hh
      · exfalso; omega
      · exfalso; omega
    · intro hh
      exact Or.inl ⟨hle, by rw [hmod]; exact hh⟩
  · have hoff : tailIdx n i hi = 2 := Fin.ext (by simp only [tailIdx]; omega)
    rw [hoff, h2]
    have hle : ¬(i.val ≤ n - 3) := by omega
    have heq : i.val = n - 2 := by omega
    have hne3 : i.val ≠ n - 1 := by omega
    constructor
    · rintro (⟨hh, -⟩ | ⟨-, hh⟩ | ⟨hh, -⟩)
      · exfalso; omega
      · exact hh
      · exfalso; omega
    · intro hh
      exact Or.inr (Or.inl ⟨heq, hh⟩)
  · have hoff : tailIdx n i hi = 3 := Fin.ext (by simp only [tailIdx]; omega)
    rw [hoff, h3]
    have hle : ¬(i.val ≤ n - 3) := by omega
    have hne2 : i.val ≠ n - 2 := by omega
    have heq : i.val = n - 1 := by omega
    constructor
    · rintro (⟨hh, -⟩ | ⟨hh, -⟩ | ⟨-, hh⟩)
      · exfalso; omega
      · exfalso; omega
      · exact hh
    · intro hh
      exact Or.inr (Or.inr ⟨heq, hh⟩)

/-- `ColPat n` on the last four positions, in terms of the distance from the end. -/
lemma colPat_self_tail {n : ℕ} (hn : 10 ≤ n)
    (ψ : ℕ) (hψ : (bcol >>> (5 * (n % 12))) &&& 3 = ψ)
    (q : Fin 4 → Prop)
    (h0 : q 0 ↔ ((n - 4) % 3 = ψ))
    (h1 : q 1 ↔ Nat.testBit bcol (5 * (n % 12) + 2) = true)
    (h2 : q 2 ↔ Nat.testBit bcol (5 * (n % 12) + 3) = true)
    (h3 : q 3 ↔ Nat.testBit bcol (5 * (n % 12) + 4) = true) :
    ∀ (i : Fin n) (hi : n - 4 ≤ i.val), ColPat n i.val ↔ q (tailIdx n i hi) := by
  intro i hi
  have hc : i.val = n - 4 ∨ i.val = n - 3 ∨ i.val = n - 2 ∨ i.val = n - 1 := by omega
  rw [colPat_self_iff (by omega) i, hψ]
  rcases hc with hc | hc | hc | hc
  · have hoff : tailIdx n i hi = 0 := Fin.ext (by simp only [tailIdx]; omega)
    rw [hoff, h0]
    have hle : i.val ≤ n - 4 := by omega
    have hne3 : i.val ≠ n - 3 := by omega
    have hne2 : i.val ≠ n - 2 := by omega
    have hne1 : i.val ≠ n - 1 := by omega
    have hmod : i.val % 3 = (n - 4) % 3 := by omega
    constructor
    · rintro (⟨-, hh⟩ | ⟨hh, -⟩ | ⟨hh, -⟩ | ⟨hh, -⟩)
      · rw [hmod] at hh; exact hh
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
    · intro hh
      exact Or.inl ⟨hle, by rw [hmod]; exact hh⟩
  · have hoff : tailIdx n i hi = 1 := Fin.ext (by simp only [tailIdx]; omega)
    rw [hoff, h1]
    have hle : ¬(i.val ≤ n - 4) := by omega
    have heq : i.val = n - 3 := by omega
    have hne2 : i.val ≠ n - 2 := by omega
    have hne1 : i.val ≠ n - 1 := by omega
    constructor
    · rintro (⟨hh, -⟩ | ⟨-, hh⟩ | ⟨hh, -⟩ | ⟨hh, -⟩)
      · exfalso; omega
      · exact hh
      · exfalso; omega
      · exfalso; omega
    · intro hh
      exact Or.inr (Or.inl ⟨heq, hh⟩)
  · have hoff : tailIdx n i hi = 2 := Fin.ext (by simp only [tailIdx]; omega)
    rw [hoff, h2]
    have hle : ¬(i.val ≤ n - 4) := by omega
    have hne3 : i.val ≠ n - 3 := by omega
    have heq : i.val = n - 2 := by omega
    have hne1 : i.val ≠ n - 1 := by omega
    constructor
    · rintro (⟨hh, -⟩ | ⟨hh, -⟩ | ⟨-, hh⟩ | ⟨hh, -⟩)
      · exfalso; omega
      · exfalso; omega
      · exact hh
      · exfalso; omega
    · intro hh
      exact Or.inr (Or.inr (Or.inl ⟨heq, hh⟩))
  · have hoff : tailIdx n i hi = 3 := Fin.ext (by simp only [tailIdx]; omega)
    rw [hoff, h3]
    have hle : ¬(i.val ≤ n - 4) := by omega
    have hne3 : i.val ≠ n - 3 := by omega
    have hne2 : i.val ≠ n - 2 := by omega
    have heq : i.val = n - 1 := by omega
    constructor
    · rintro (⟨hh, -⟩ | ⟨hh, -⟩ | ⟨hh, -⟩ | ⟨-, hh⟩)
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exact hh
    · intro hh
      exact Or.inr (Or.inr (Or.inr ⟨heq, hh⟩))

/-- A concrete tail pattern given by four booleans (positions `n-4 … n-1`). -/
private abbrev bpat (b0 b1 b2 b3 : Bool) (k : Fin 4) : Prop :=
  if k.val = 0 then b0 = true else if k.val = 1 then b1 = true
  else if k.val = 2 then b2 = true else b3 = true

/-- The finite check of the last four positions, for given tail bits. -/
private abbrev tailCheck (b0 b1 b2 b3 p0 p1 p2 p3 : Bool) (Lb : Bool) : Prop :=
  ∀ (A B : Fin 4), A.val ≤ B.val → (A.val = 0 → Lb = true) →
    (∀ k : Fin 4, A.val ≤ k.val → k.val ≤ B.val → ¬ bpat b0 b1 b2 b3 k) →
    (∀ k : Fin 4, k.val + 1 = A.val → bpat b0 b1 b2 b3 k) →
    (∀ k : Fin 4, k.val = B.val + 1 → bpat b0 b1 b2 b3 k) →
    (∃ k : Fin 4, A.val ≤ k.val ∧ k.val ≤ B.val ∧ ¬ bpat p0 p1 p2 p3 k) ∧
      (∀ k k' : Fin 4, A.val ≤ k.val → k.val ≤ B.val → ¬ bpat p0 p1 p2 p3 k →
        A.val ≤ k'.val → k'.val ≤ B.val → ¬ bpat p0 p1 p2 p3 k' → k = k')


/-- Interior part of (C3): a maximal zero run of the periodic pattern
(`i % 3 = φ`) that begins at least five positions before the end contains
exactly one index where the pattern of order `n` (`i % 3 = ψ`) fails. -/
private lemma interior_C3 {n : ℕ} (hn : 10 ≤ n)
    {φ ψ : ℕ} (hφ : φ < 3) (hψ : ψ < 3) (hφψ : φ ≠ ψ) (hEdge : φ = 1 → ψ ≠ 0)
    {Q P : Fin n → Prop}
    (hQ : ∀ i : Fin n, i.val ≤ n - 3 → (Q i ↔ i.val % 3 = φ))
    (hP : ∀ i : Fin n, i.val ≤ n - 4 → (P i ↔ i.val % 3 = ψ))
    {a b : Fin n} (ha : a.val ≤ n - 5) (hab : a.val ≤ b.val)
    (hzero : ∀ i : Fin n, a.val ≤ i.val → i.val ≤ b.val → ¬ Q i)
    (hleft : ∀ i : Fin n, i.val + 1 = a.val → Q i)
    (hright : ∀ i : Fin n, i.val = b.val + 1 → Q i) :
    ∃! i : Fin n, a.val ≤ i.val ∧ i.val ≤ b.val ∧ ¬ P i := by
  have hb1 : b.val ≤ a.val + 1 := by
    by_contra hcon
    have hcon' : a.val + 2 ≤ b.val := by omega
    have h1 : a.val % 3 ≠ φ := by
      intro hh
      exact hzero a le_rfl (by omega) ((hQ a (by omega)).mpr hh)
    have h2 : (a.val + 1) % 3 ≠ φ := by
      intro hh
      have hi : (⟨a.val + 1, by omega⟩ : Fin n).val ≤ n - 3 := by
        show a.val + 1 ≤ n - 3
        omega
      exact hzero ⟨a.val + 1, by omega⟩ (show a.val ≤ a.val + 1 by omega)
        (show a.val + 1 ≤ b.val by omega) ((hQ _ hi).mpr hh)
    have h3 : (a.val + 2) % 3 ≠ φ := by
      intro hh
      have hi : (⟨a.val + 2, by omega⟩ : Fin n).val ≤ n - 3 := by
        show a.val + 2 ≤ n - 3
        omega
      exact hzero ⟨a.val + 2, by omega⟩ (show a.val ≤ a.val + 2 by omega)
        (show a.val + 2 ≤ b.val by omega) ((hQ _ hi).mpr hh)
    omega
  have hcases : b.val = a.val ∨ b.val = a.val + 1 := by omega
  rcases hcases with hba | hba
  · have hQa : ¬ Q a := hzero a le_rfl (by omega)
    have hQa' : a.val % 3 ≠ φ := fun h => hQa ((hQ a (by omega)).mpr h)
    have hQa1 : Q ⟨a.val + 1, by omega⟩ := by
      apply hright ⟨a.val + 1, by omega⟩
      show a.val + 1 = b.val + 1
      omega
    have hmod1 : (a.val + 1) % 3 = φ := by
      have h := (hQ ⟨a.val + 1, by omega⟩ (show a.val + 1 ≤ n - 3 by omega)).mp hQa1
      simpa using h
    by_cases ha0 : a.val = 0
    · have hφ1 : φ = 1 := by
        have h := hmod1
        rw [ha0] at h
        omega
      have hp0 : ¬ P ⟨0, by omega⟩ := by
        have hp0' : P ⟨0, by omega⟩ ↔ (0:ℕ) % 3 = ψ := by
          simpa using hP ⟨0, by omega⟩ (show (0:ℕ) ≤ n - 4 by omega)
        rw [hp0']
        intro hh
        have hψ0 : ψ ≠ 0 := hEdge hφ1
        omega
      refine ⟨⟨0, by omega⟩, ⟨?_, ?_, hp0⟩, ?_⟩
      · show a.val ≤ 0
        omega
      · show 0 ≤ b.val
        omega
      intro y hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      apply Fin.ext
      show y.val = 0
      omega
    · have hapos : 1 ≤ a.val := by omega
      have hQi : Q ⟨a.val - 1, by omega⟩ := by
        apply hleft ⟨a.val - 1, by omega⟩
        show a.val - 1 + 1 = a.val
        omega
      have hmodm : (a.val - 1) % 3 = φ := by
        have h := (hQ ⟨a.val - 1, by omega⟩ (show a.val - 1 ≤ n - 3 by omega)).mp hQi
        simpa using h
      exfalso
      omega
  · have hQa : ¬ Q a := hzero a le_rfl (by omega)
    have hQa' : a.val % 3 ≠ φ := fun h => hQa ((hQ a (by omega)).mpr h)
    have hQa1 : ¬ Q ⟨a.val + 1, by omega⟩ :=
      hzero ⟨a.val + 1, by omega⟩ (show a.val ≤ a.val + 1 by omega)
        (show a.val + 1 ≤ b.val by omega)
    have hQa1' : (a.val + 1) % 3 ≠ φ := by
      intro hh
      exact hQa1 ((hQ ⟨a.val + 1, by omega⟩ (show a.val + 1 ≤ n - 3 by omega)).mpr hh)
    have h2 : (a.val + 2) % 3 = φ := by omega
    have hP_a : P a ↔ a.val % 3 = ψ := hP a (by omega)
    by_cases hψa : a.val % 3 = ψ
    · have hnot : ¬ P ⟨a.val + 1, by omega⟩ := by
        have hw : P ⟨a.val + 1, by omega⟩ ↔ (a.val + 1) % 3 = ψ :=
          hP ⟨a.val + 1, by omega⟩ (show a.val + 1 ≤ n - 4 by omega)
        rw [hw]
        omega
      refine ⟨⟨a.val + 1, by omega⟩, ⟨?_, ?_, hnot⟩, ?_⟩
      · show a.val ≤ a.val + 1
        omega
      · show a.val + 1 ≤ b.val
        omega
      intro y hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      have hyc : y.val = a.val ∨ y.val = a.val + 1 := by omega
      rcases hyc with hyc | hyc
      · exfalso
        apply hy3
        have hyP : P y ↔ y.val % 3 = ψ := hP y (by omega)
        rw [hyP]
        omega
      · apply Fin.ext
        omega
    · have hnot : ¬ P a := by rw [hP_a]; exact hψa
      refine ⟨a, ⟨le_rfl, by omega, hnot⟩, ?_⟩
      intro y hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      have hyc : y.val = a.val ∨ y.val = a.val + 1 := by omega
      rcases hyc with hyc | hyc
      · apply Fin.ext
        omega
      · exfalso
        apply hy3
        have hyP : P y ↔ y.val % 3 = ψ := hP y (by omega)
        rw [hyP]
        omega


/-- The main engine: given the phase and correction values of the two patterns
and the concrete behaviour of the last four positions, the three column
conditions hold. -/
private lemma core {n : ℕ} (hn : 10 ≤ n)
    (φ ψ : ℕ) (hQφ : (bcol >>> (5 * ((n + 1) % 12))) &&& 3 = φ)
    (hPψ : (bcol >>> (5 * (n % 12))) &&& 3 = ψ)
    (hφ : φ < 3) (hψ : ψ < 3) (hφψ : φ ≠ ψ) (hEdge : φ = 1 → ψ ≠ 0)
    (hA : ¬((n - 3) % 3 = φ ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true))
    (hB : ¬(Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true ∧
            Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true))
    (hC : (n - 3) % 3 = φ → ¬(Nat.testBit bcol (5 * (n % 12) + 2) = true))
    (hD : Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true →
            ¬(Nat.testBit bcol (5 * (n % 12) + 3) = true))
    (hE : Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true →
            ¬(Nat.testBit bcol (5 * (n % 12) + 4) = true))
    (Qr Pr : Fin 4 → Prop)
    (hQr : ∀ (i : Fin n) (hi : n - 4 ≤ i.val), ColPat (n + 1) i.val ↔ Qr (tailIdx n i hi))
    (hPr : ∀ (i : Fin n) (hi : n - 4 ≤ i.val), ColPat n i.val ↔ Pr (tailIdx n i hi))
    (Lb : Bool)
    (hQ5 : ∀ (i : Fin n), i.val = n - 5 → (ColPat (n + 1) i.val ↔ (Lb = true)))
    (hfin : ∀ (A B : Fin 4), A.val ≤ B.val → (A.val = 0 → Lb = true) →
        (∀ k : Fin 4, A.val ≤ k.val → k.val ≤ B.val → ¬ Qr k) →
        (∀ k : Fin 4, k.val + 1 = A.val → Qr k) →
        (∀ k : Fin 4, k.val = B.val + 1 → Qr k) →
        (∃ k : Fin 4, A.val ≤ k.val ∧ k.val ≤ B.val ∧ ¬ Pr k) ∧
          (∀ k k' : Fin 4, A.val ≤ k.val → k.val ≤ B.val → ¬ Pr k →
            A.val ≤ k'.val → k'.val ≤ B.val → ¬ Pr k' → k = k')) :
    (∀ i j : Fin n, j.val = i.val + 1 → ¬(ColPat (n + 1) i.val ∧ ColPat (n + 1) j.val)) ∧
    (∀ i : Fin n, ColPat (n + 1) i.val → ¬ ColPat n i.val) ∧
    (∀ a b : Fin n, a.val ≤ b.val →
        (∀ i : Fin n, a.val ≤ i.val → i.val ≤ b.val → ¬ ColPat (n + 1) i.val) →
        (∀ i : Fin n, i.val + 1 = a.val → ColPat (n + 1) i.val) →
        (∀ i : Fin n, i.val = b.val + 1 → ColPat (n + 1) i.val) →
        ∃! i : Fin n, a.val ≤ i.val ∧ i.val ≤ b.val ∧ ¬ ColPat n i.val) := by
  have hQ : ∀ i : Fin n, ColPat (n + 1) i.val ↔
      (i.val ≤ n - 3 ∧ i.val % 3 = φ) ∨
      (i.val = n - 2 ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true) ∨
      (i.val = n - 1 ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true) := by
    intro i
    rw [colPat_succ_iff (by omega) i, hQφ]
  have hP : ∀ i : Fin n, ColPat n i.val ↔
      (i.val ≤ n - 4 ∧ i.val % 3 = ψ) ∨
      (i.val = n - 3 ∧ Nat.testBit bcol (5 * (n % 12) + 2) = true) ∨
      (i.val = n - 2 ∧ Nat.testBit bcol (5 * (n % 12) + 3) = true) ∨
      (i.val = n - 1 ∧ Nat.testBit bcol (5 * (n % 12) + 4) = true) := by
    intro i
    rw [colPat_self_iff (by omega) i, hPψ]
  have hQle : ∀ (i : Fin n), i.val ≤ n - 3 → (ColPat (n + 1) i.val ↔ i.val % 3 = φ) := by
    intro i hi
    rw [colPat_succ_le (by omega) i hi, hQφ]
  have hPle : ∀ (i : Fin n), i.val ≤ n - 4 → (ColPat n i.val ↔ i.val % 3 = ψ) := by
    intro i hi
    rw [colPat_self_le (by omega) i hi, hPψ]
  constructor
  · -- (C1) no two consecutive ones
    intro i j hij ⟨hQi, hQj⟩
    have hi := (hQ i).mp hQi
    have hj := (hQ j).mp hQj
    rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
    · rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · omega
      · have hie : i.val = n - 3 := by omega
        exact hA ⟨by rw [← hie]; exact hi2, hj2⟩
      · omega
    · rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · omega
      · omega
      · exact hB ⟨hi2, hj2⟩
    · omega
  constructor
  · -- (C2) disjointness
    intro i hQi hPi
    have hi := (hQ i).mp hQi
    have hp := (hP i).mp hPi
    rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
    · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · omega
      · exact hC (by rw [← hp1]; exact hi2) hp2
      · omega
      · omega
    · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · omega
      · omega
      · exact hD hi2 hp2
      · omega
    · rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · omega
      · omega
      · omega
      · exact hE hi2 hp2
  · -- (C3) every maximal zero run contains exactly one false entry
    intro a b hab hzero hleft hright
    by_cases htail : n - 4 ≤ a.val
    · -- the run lies in the last four positions: finite check
      let A : Fin 4 := ⟨a.val - (n - 4), by omega⟩
      let B : Fin 4 := ⟨b.val - (n - 4), by omega⟩
      have hAdef : A.val = a.val - (n - 4) := rfl
      have hBdef : B.val = b.val - (n - 4) := rfl
      have hAB : A.val ≤ B.val := by rw [hAdef, hBdef]; omega
      have hA0 : A.val = 0 → Lb = true := by
        intro h0
        have hav : a.val = n - 4 := by rw [hAdef] at h0; omega
        have hleft5 : ColPat (n + 1) (⟨n - 5, by omega⟩ : Fin n).val := by
          apply hleft ⟨n - 5, by omega⟩
          show n - 5 + 1 = a.val
          omega
        exact (hQ5 ⟨n - 5, by omega⟩ rfl).mp hleft5
      have hzero' : ∀ k : Fin 4, A.val ≤ k.val → k.val ≤ B.val → ¬ Qr k := by
        intro k hk1 hk2 hQk
        have hik : n - 4 + k.val < n := by omega
        have hi_ge : n - 4 ≤ n - 4 + k.val := by omega
        have hai : a.val ≤ n - 4 + k.val := by
          have hk1' : a.val - (n - 4) ≤ k.val := by rwa [hAdef] at hk1
          omega
        have hib : n - 4 + k.val ≤ b.val := by
          have hk2' : k.val ≤ b.val - (n - 4) := by rwa [hBdef] at hk2
          omega
        have hneq : ¬ ColPat (n + 1) (n - 4 + k.val) :=
          hzero ⟨n - 4 + k.val, hik⟩ hai hib
        have hiff := hQr ⟨n - 4 + k.val, hik⟩ hi_ge
        have hk_eq : tailIdx n ⟨n - 4 + k.val, hik⟩ hi_ge = k := by
          apply Fin.ext
          show n - 4 + k.val - (n - 4) = k.val
          omega
        have hQk' : Qr (tailIdx n ⟨n - 4 + k.val, hik⟩ hi_ge) := by
          rw [hk_eq]
          exact hQk
        exact hneq (hiff.mpr hQk')
      have hleft' : ∀ k : Fin 4, k.val + 1 = A.val → Qr k := by
        intro k hk
        have hik : n - 4 + k.val < n := by omega
        have hi_ge : n - 4 ≤ n - 4 + k.val := by omega
        have hii : (⟨n - 4 + k.val, hik⟩ : Fin n).val + 1 = a.val := by
          have hk' : k.val + 1 = a.val - (n - 4) := by rwa [hAdef] at hk
          show n - 4 + k.val + 1 = a.val
          omega
        have hQi := hleft ⟨n - 4 + k.val, hik⟩ hii
        have hiff := hQr ⟨n - 4 + k.val, hik⟩ hi_ge
        have hk_eq : tailIdx n ⟨n - 4 + k.val, hik⟩ hi_ge = k := by
          apply Fin.ext
          show n - 4 + k.val - (n - 4) = k.val
          omega
        have hQk' : Qr (tailIdx n ⟨n - 4 + k.val, hik⟩ hi_ge) := hiff.mp hQi
        rwa [hk_eq] at hQk'
      have hright' : ∀ k : Fin 4, k.val = B.val + 1 → Qr k := by
        intro k hk
        have hik : n - 4 + k.val < n := by omega
        have hi_ge : n - 4 ≤ n - 4 + k.val := by omega
        have hii : (⟨n - 4 + k.val, hik⟩ : Fin n).val = b.val + 1 := by
          have hk' : k.val = b.val - (n - 4) + 1 := by rwa [hBdef] at hk
          show n - 4 + k.val = b.val + 1
          omega
        have hQi := hright ⟨n - 4 + k.val, hik⟩ hii
        have hiff := hQr ⟨n - 4 + k.val, hik⟩ hi_ge
        have hk_eq : tailIdx n ⟨n - 4 + k.val, hik⟩ hi_ge = k := by
          apply Fin.ext
          show n - 4 + k.val - (n - 4) = k.val
          omega
        have hQk' : Qr (tailIdx n ⟨n - 4 + k.val, hik⟩ hi_ge) := hiff.mp hQi
        rwa [hk_eq] at hQk'
      obtain ⟨⟨k, hk⟩, huniq⟩ := hfin A B hAB hA0 hzero' hleft' hright'
      refine ⟨⟨n - 4 + k.val, by omega⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · have hk1' : a.val - (n - 4) ≤ k.val := by rw [hAdef] at hk; exact hk.1
        show a.val ≤ n - 4 + k.val
        omega
      · have hk1' : k.val ≤ b.val - (n - 4) := by rw [hBdef] at hk; exact hk.2.1
        show n - 4 + k.val ≤ b.val
        omega
      · have hi_ge : n - 4 ≤ n - 4 + k.val := by omega
        have hiff := hPr ⟨n - 4 + k.val, by omega⟩ hi_ge
        have hk_eq : tailIdx n ⟨n - 4 + k.val, by omega⟩ hi_ge = k := by
          apply Fin.ext
          show n - 4 + k.val - (n - 4) = k.val
          omega
        have hnotPr : ¬ Pr (tailIdx n ⟨n - 4 + k.val, by omega⟩ hi_ge) := by
          rw [hk_eq]
          exact hk.2.2
        exact fun hc => hnotPr (hiff.mp hc)
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        have hy_ge : n - 4 ≤ y.val := by omega
        have hky : A.val ≤ (tailIdx n y hy_ge).val ∧ (tailIdx n y hy_ge).val ≤ B.val ∧
            ¬ Pr (tailIdx n y hy_ge) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hAdef]
            show a.val - (n - 4) ≤ y.val - (n - 4)
            omega
          · rw [hBdef]
            show y.val - (n - 4) ≤ b.val - (n - 4)
            omega
          · intro hpr
            exact hy3 ((hPr y hy_ge).mpr hpr)
        have huniq' : tailIdx n y hy_ge = k :=
          huniq (tailIdx n y hy_ge) k hky.1 hky.2.1 hky.2.2 hk.1 hk.2.1 hk.2.2
        have hkk : (tailIdx n y hy_ge).val = k.val := by rw [huniq']
        have hyval : y.val = n - 4 + k.val := by
          have hkk' : y.val - (n - 4) = k.val := hkk
          omega
        apply Fin.ext
        omega
    · -- the run starts in the interior
      have ha5 : a.val ≤ n - 5 := by omega
      exact interior_C3 hn hφ hψ hφψ hEdge hQle hPle ha5 hab hzero hleft hright


/-- The three column conditions for the canonical patterns. -/
theorem col_state_second_aux (n : ℕ) (hn : 10 ≤ n) (h4 : 4 ≤ n % 12) (h9 : n % 12 ≤ 9) :
    (∀ i j : Fin n, j.val = i.val + 1 → ¬(ColPat (n + 1) i.val ∧ ColPat (n + 1) j.val)) ∧
    (∀ i : Fin n, ColPat (n + 1) i.val → ¬ ColPat n i.val) ∧
    (∀ a b : Fin n, a.val ≤ b.val →
        (∀ i : Fin n, a.val ≤ i.val → i.val ≤ b.val → ¬ ColPat (n + 1) i.val) →
        (∀ i : Fin n, i.val + 1 = a.val → ColPat (n + 1) i.val) →
        (∀ i : Fin n, i.val = b.val + 1 → ColPat (n + 1) i.val) →
        ∃! i : Fin n, a.val ≤ i.val ∧ i.val ≤ b.val ∧ ¬ ColPat n i.val) := by
  have hcases : n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 := by
    omega
  rcases hcases with h | h | h | h | h | h

  · -- n % 12 = 4
    have hQφ : (bcol >>> (5 * ((n + 1) % 12))) &&& 3 = 0 := by
      rw [show (n + 1) % 12 = 5 by omega]; decide
    have hPψ : (bcol >>> (5 * (n % 12))) &&& 3 = 2 := by
      rw [show n % 12 = 4 by omega]; decide
    have hA : ¬((n - 3) % 3 = (0:ℕ) ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 1 by omega, show 5 * ((n + 1) % 12) + 2 = 27 by omega]
      decide
    have hB : ¬(Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true ∧
                Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 27 by omega, show 5 * ((n + 1) % 12) + 3 = 28 by omega]
      decide
    have hC : (n - 3) % 3 = (0:ℕ) → ¬(Nat.testBit bcol (5 * (n % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 1 by omega, show 5 * (n % 12) + 2 = 22 by omega]
      decide
    have hD : Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 27 by omega, show 5 * (n % 12) + 3 = 23 by omega]
      decide
    have hE : Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 4) = true) := by
      rw [show 5 * ((n + 1) % 12) + 3 = 28 by omega, show 5 * (n % 12) + 4 = 24 by omega]
      decide
    have h0 : (bpat true false false true) (0 : Fin 4) ↔ ((n - 4) % 3 = (0:ℕ)) := by
      rw [show (n - 4) % 3 = 0 by omega]; decide
    have h1 : (bpat true false false true) (1 : Fin 4) ↔ ((n - 3) % 3 = (0:ℕ)) := by
      rw [show (n - 3) % 3 = 1 by omega]; decide
    have h2 : (bpat true false false true) (2 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true := by
      rw [show 5 * ((n + 1) % 12) + 2 = 27 by omega]; decide
    have h3 : (bpat true false false true) (3 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true := by
      rw [show 5 * ((n + 1) % 12) + 3 = 28 by omega]; decide
    have k0 : (bpat false false true false) (0 : Fin 4) ↔ ((n - 4) % 3 = (2:ℕ)) := by
      rw [show (n - 4) % 3 = 0 by omega]; decide
    have k1 : (bpat false false true false) (1 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 2) = true := by
      rw [show 5 * (n % 12) + 2 = 22 by omega]; decide
    have k2 : (bpat false false true false) (2 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 3) = true := by
      rw [show 5 * (n % 12) + 3 = 23 by omega]; decide
    have k3 : (bpat false false true false) (3 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 4) = true := by
      rw [show 5 * (n % 12) + 4 = 24 by omega]; decide
    have hfin : tailCheck true false false true false false true false false := by decide
    have hQ5 : ∀ (i : Fin n), i.val = n - 5 → (ColPat (n + 1) i.val ↔ ((false : Bool) = true)) := by
      intro i hi5
      rw [colPat_succ_le (by omega) i (by omega), hQφ]
      have hv : i.val % 3 = 2 := by omega
      rw [hv]
      decide
    exact core hn 0 2 hQφ hPψ (by norm_num) (by norm_num) (by omega) (by norm_num)
      hA hB hC hD hE (bpat true false false true) (bpat false false true false)
      (colPat_succ_tail hn 0 hQφ _ h0 h1 h2 h3)
      (colPat_self_tail hn 2 hPψ _ k0 k1 k2 k3)
      false hQ5 hfin

  · -- n % 12 = 5
    have hQφ : (bcol >>> (5 * ((n + 1) % 12))) &&& 3 = 2 := by
      rw [show (n + 1) % 12 = 6 by omega]; decide
    have hPψ : (bcol >>> (5 * (n % 12))) &&& 3 = 0 := by
      rw [show n % 12 = 5 by omega]; decide
    have hA : ¬((n - 3) % 3 = (2:ℕ) ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 2 by omega, show 5 * ((n + 1) % 12) + 2 = 32 by omega]
      decide
    have hB : ¬(Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true ∧
                Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 32 by omega, show 5 * ((n + 1) % 12) + 3 = 33 by omega]
      decide
    have hC : (n - 3) % 3 = (2:ℕ) → ¬(Nat.testBit bcol (5 * (n % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 2 by omega, show 5 * (n % 12) + 2 = 27 by omega]
      decide
    have hD : Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 32 by omega, show 5 * (n % 12) + 3 = 28 by omega]
      decide
    have hE : Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 4) = true) := by
      rw [show 5 * ((n + 1) % 12) + 3 = 33 by omega, show 5 * (n % 12) + 4 = 29 by omega]
      decide
    have h0 : (bpat false true false false) (0 : Fin 4) ↔ ((n - 4) % 3 = (2:ℕ)) := by
      rw [show (n - 4) % 3 = 1 by omega]; decide
    have h1 : (bpat false true false false) (1 : Fin 4) ↔ ((n - 3) % 3 = (2:ℕ)) := by
      rw [show (n - 3) % 3 = 2 by omega]; decide
    have h2 : (bpat false true false false) (2 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true := by
      rw [show 5 * ((n + 1) % 12) + 2 = 32 by omega]; decide
    have h3 : (bpat false true false false) (3 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true := by
      rw [show 5 * ((n + 1) % 12) + 3 = 33 by omega]; decide
    have k0 : (bpat false false true false) (0 : Fin 4) ↔ ((n - 4) % 3 = (0:ℕ)) := by
      rw [show (n - 4) % 3 = 1 by omega]; decide
    have k1 : (bpat false false true false) (1 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 2) = true := by
      rw [show 5 * (n % 12) + 2 = 27 by omega]; decide
    have k2 : (bpat false false true false) (2 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 3) = true := by
      rw [show 5 * (n % 12) + 3 = 28 by omega]; decide
    have k3 : (bpat false false true false) (3 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 4) = true := by
      rw [show 5 * (n % 12) + 4 = 29 by omega]; decide
    have hfin : tailCheck false true false false false false true false false := by decide
    have hQ5 : ∀ (i : Fin n), i.val = n - 5 → (ColPat (n + 1) i.val ↔ ((false : Bool) = true)) := by
      intro i hi5
      rw [colPat_succ_le (by omega) i (by omega), hQφ]
      have hv : i.val % 3 = 0 := by omega
      rw [hv]
      decide
    exact core hn 2 0 hQφ hPψ (by norm_num) (by norm_num) (by omega) (by norm_num)
      hA hB hC hD hE (bpat false true false false) (bpat false false true false)
      (colPat_succ_tail hn 2 hQφ _ h0 h1 h2 h3)
      (colPat_self_tail hn 0 hPψ _ k0 k1 k2 k3)
      false hQ5 hfin

  · -- n % 12 = 6
    have hQφ : (bcol >>> (5 * ((n + 1) % 12))) &&& 3 = 1 := by
      rw [show (n + 1) % 12 = 7 by omega]; decide
    have hPψ : (bcol >>> (5 * (n % 12))) &&& 3 = 2 := by
      rw [show n % 12 = 6 by omega]; decide
    have hA : ¬((n - 3) % 3 = (1:ℕ) ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 0 by omega, show 5 * ((n + 1) % 12) + 2 = 37 by omega]
      decide
    have hB : ¬(Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true ∧
                Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 37 by omega, show 5 * ((n + 1) % 12) + 3 = 38 by omega]
      decide
    have hC : (n - 3) % 3 = (1:ℕ) → ¬(Nat.testBit bcol (5 * (n % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 0 by omega, show 5 * (n % 12) + 2 = 32 by omega]
      decide
    have hD : Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 37 by omega, show 5 * (n % 12) + 3 = 33 by omega]
      decide
    have hE : Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 4) = true) := by
      rw [show 5 * ((n + 1) % 12) + 3 = 38 by omega, show 5 * (n % 12) + 4 = 34 by omega]
      decide
    have h0 : (bpat false false true false) (0 : Fin 4) ↔ ((n - 4) % 3 = (1:ℕ)) := by
      rw [show (n - 4) % 3 = 2 by omega]; decide
    have h1 : (bpat false false true false) (1 : Fin 4) ↔ ((n - 3) % 3 = (1:ℕ)) := by
      rw [show (n - 3) % 3 = 0 by omega]; decide
    have h2 : (bpat false false true false) (2 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true := by
      rw [show 5 * ((n + 1) % 12) + 2 = 37 by omega]; decide
    have h3 : (bpat false false true false) (3 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true := by
      rw [show 5 * ((n + 1) % 12) + 3 = 38 by omega]; decide
    have k0 : (bpat true false false false) (0 : Fin 4) ↔ ((n - 4) % 3 = (2:ℕ)) := by
      rw [show (n - 4) % 3 = 2 by omega]; decide
    have k1 : (bpat true false false false) (1 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 2) = true := by
      rw [show 5 * (n % 12) + 2 = 32 by omega]; decide
    have k2 : (bpat true false false false) (2 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 3) = true := by
      rw [show 5 * (n % 12) + 3 = 33 by omega]; decide
    have k3 : (bpat true false false false) (3 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 4) = true := by
      rw [show 5 * (n % 12) + 4 = 34 by omega]; decide
    have hfin : tailCheck false false true false true false false false true := by decide
    have hQ5 : ∀ (i : Fin n), i.val = n - 5 → (ColPat (n + 1) i.val ↔ ((true : Bool) = true)) := by
      intro i hi5
      rw [colPat_succ_le (by omega) i (by omega), hQφ]
      have hv : i.val % 3 = 1 := by omega
      rw [hv]
      decide
    exact core hn 1 2 hQφ hPψ (by norm_num) (by norm_num) (by omega) (by norm_num)
      hA hB hC hD hE (bpat false false true false) (bpat true false false false)
      (colPat_succ_tail hn 1 hQφ _ h0 h1 h2 h3)
      (colPat_self_tail hn 2 hPψ _ k0 k1 k2 k3)
      true hQ5 hfin

  · -- n % 12 = 7
    have hQφ : (bcol >>> (5 * ((n + 1) % 12))) &&& 3 = 0 := by
      rw [show (n + 1) % 12 = 8 by omega]; decide
    have hPψ : (bcol >>> (5 * (n % 12))) &&& 3 = 1 := by
      rw [show n % 12 = 7 by omega]; decide
    have hA : ¬((n - 3) % 3 = (0:ℕ) ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 1 by omega, show 5 * ((n + 1) % 12) + 2 = 42 by omega]
      decide
    have hB : ¬(Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true ∧
                Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 42 by omega, show 5 * ((n + 1) % 12) + 3 = 43 by omega]
      decide
    have hC : (n - 3) % 3 = (0:ℕ) → ¬(Nat.testBit bcol (5 * (n % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 1 by omega, show 5 * (n % 12) + 2 = 37 by omega]
      decide
    have hD : Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 42 by omega, show 5 * (n % 12) + 3 = 38 by omega]
      decide
    have hE : Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 4) = true) := by
      rw [show 5 * ((n + 1) % 12) + 3 = 43 by omega, show 5 * (n % 12) + 4 = 39 by omega]
      decide
    have h0 : (bpat true false false false) (0 : Fin 4) ↔ ((n - 4) % 3 = (0:ℕ)) := by
      rw [show (n - 4) % 3 = 0 by omega]; decide
    have h1 : (bpat true false false false) (1 : Fin 4) ↔ ((n - 3) % 3 = (0:ℕ)) := by
      rw [show (n - 3) % 3 = 1 by omega]; decide
    have h2 : (bpat true false false false) (2 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true := by
      rw [show 5 * ((n + 1) % 12) + 2 = 42 by omega]; decide
    have h3 : (bpat true false false false) (3 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true := by
      rw [show 5 * ((n + 1) % 12) + 3 = 43 by omega]; decide
    have k0 : (bpat false true false true) (0 : Fin 4) ↔ ((n - 4) % 3 = (1:ℕ)) := by
      rw [show (n - 4) % 3 = 0 by omega]; decide
    have k1 : (bpat false true false true) (1 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 2) = true := by
      rw [show 5 * (n % 12) + 2 = 37 by omega]; decide
    have k2 : (bpat false true false true) (2 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 3) = true := by
      rw [show 5 * (n % 12) + 3 = 38 by omega]; decide
    have k3 : (bpat false true false true) (3 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 4) = true := by
      rw [show 5 * (n % 12) + 4 = 39 by omega]; decide
    have hfin : tailCheck true false false false false true false true false := by decide
    have hQ5 : ∀ (i : Fin n), i.val = n - 5 → (ColPat (n + 1) i.val ↔ ((false : Bool) = true)) := by
      intro i hi5
      rw [colPat_succ_le (by omega) i (by omega), hQφ]
      have hv : i.val % 3 = 2 := by omega
      rw [hv]
      decide
    exact core hn 0 1 hQφ hPψ (by norm_num) (by norm_num) (by omega) (by norm_num)
      hA hB hC hD hE (bpat true false false false) (bpat false true false true)
      (colPat_succ_tail hn 0 hQφ _ h0 h1 h2 h3)
      (colPat_self_tail hn 1 hPψ _ k0 k1 k2 k3)
      false hQ5 hfin

  · -- n % 12 = 8
    have hQφ : (bcol >>> (5 * ((n + 1) % 12))) &&& 3 = 2 := by
      rw [show (n + 1) % 12 = 9 by omega]; decide
    have hPψ : (bcol >>> (5 * (n % 12))) &&& 3 = 0 := by
      rw [show n % 12 = 8 by omega]; decide
    have hA : ¬((n - 3) % 3 = (2:ℕ) ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 2 by omega, show 5 * ((n + 1) % 12) + 2 = 47 by omega]
      decide
    have hB : ¬(Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true ∧
                Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 47 by omega, show 5 * ((n + 1) % 12) + 3 = 48 by omega]
      decide
    have hC : (n - 3) % 3 = (2:ℕ) → ¬(Nat.testBit bcol (5 * (n % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 2 by omega, show 5 * (n % 12) + 2 = 42 by omega]
      decide
    have hD : Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 47 by omega, show 5 * (n % 12) + 3 = 43 by omega]
      decide
    have hE : Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 4) = true) := by
      rw [show 5 * ((n + 1) % 12) + 3 = 48 by omega, show 5 * (n % 12) + 4 = 44 by omega]
      decide
    have h0 : (bpat false true false true) (0 : Fin 4) ↔ ((n - 4) % 3 = (2:ℕ)) := by
      rw [show (n - 4) % 3 = 1 by omega]; decide
    have h1 : (bpat false true false true) (1 : Fin 4) ↔ ((n - 3) % 3 = (2:ℕ)) := by
      rw [show (n - 3) % 3 = 2 by omega]; decide
    have h2 : (bpat false true false true) (2 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true := by
      rw [show 5 * ((n + 1) % 12) + 2 = 47 by omega]; decide
    have h3 : (bpat false true false true) (3 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true := by
      rw [show 5 * ((n + 1) % 12) + 3 = 48 by omega]; decide
    have k0 : (bpat false false false false) (0 : Fin 4) ↔ ((n - 4) % 3 = (0:ℕ)) := by
      rw [show (n - 4) % 3 = 1 by omega]; decide
    have k1 : (bpat false false false false) (1 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 2) = true := by
      rw [show 5 * (n % 12) + 2 = 42 by omega]; decide
    have k2 : (bpat false false false false) (2 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 3) = true := by
      rw [show 5 * (n % 12) + 3 = 43 by omega]; decide
    have k3 : (bpat false false false false) (3 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 4) = true := by
      rw [show 5 * (n % 12) + 4 = 44 by omega]; decide
    have hfin : tailCheck false true false true false false false false false := by decide
    have hQ5 : ∀ (i : Fin n), i.val = n - 5 → (ColPat (n + 1) i.val ↔ ((false : Bool) = true)) := by
      intro i hi5
      rw [colPat_succ_le (by omega) i (by omega), hQφ]
      have hv : i.val % 3 = 0 := by omega
      rw [hv]
      decide
    exact core hn 2 0 hQφ hPψ (by norm_num) (by norm_num) (by omega) (by norm_num)
      hA hB hC hD hE (bpat false true false true) (bpat false false false false)
      (colPat_succ_tail hn 2 hQφ _ h0 h1 h2 h3)
      (colPat_self_tail hn 0 hPψ _ k0 k1 k2 k3)
      false hQ5 hfin

  · -- n % 12 = 9
    have hQφ : (bcol >>> (5 * ((n + 1) % 12))) &&& 3 = 0 := by
      rw [show (n + 1) % 12 = 10 by omega]; decide
    have hPψ : (bcol >>> (5 * (n % 12))) &&& 3 = 2 := by
      rw [show n % 12 = 9 by omega]; decide
    have hA : ¬((n - 3) % 3 = (0:ℕ) ∧ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 0 by omega, show 5 * ((n + 1) % 12) + 2 = 52 by omega]
      decide
    have hB : ¬(Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true ∧
                Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 52 by omega, show 5 * ((n + 1) % 12) + 3 = 53 by omega]
      decide
    have hC : (n - 3) % 3 = (0:ℕ) → ¬(Nat.testBit bcol (5 * (n % 12) + 2) = true) := by
      rw [show (n - 3) % 3 = 0 by omega, show 5 * (n % 12) + 2 = 47 by omega]
      decide
    have hD : Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 3) = true) := by
      rw [show 5 * ((n + 1) % 12) + 2 = 52 by omega, show 5 * (n % 12) + 3 = 48 by omega]
      decide
    have hE : Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true →
              ¬(Nat.testBit bcol (5 * (n % 12) + 4) = true) := by
      rw [show 5 * ((n + 1) % 12) + 3 = 53 by omega, show 5 * (n % 12) + 4 = 49 by omega]
      decide
    have h0 : (bpat false true false false) (0 : Fin 4) ↔ ((n - 4) % 3 = (0:ℕ)) := by
      rw [show (n - 4) % 3 = 2 by omega]; decide
    have h1 : (bpat false true false false) (1 : Fin 4) ↔ ((n - 3) % 3 = (0:ℕ)) := by
      rw [show (n - 3) % 3 = 0 by omega]; decide
    have h2 : (bpat false true false false) (2 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 2) = true := by
      rw [show 5 * ((n + 1) % 12) + 2 = 52 by omega]; decide
    have h3 : (bpat false true false false) (3 : Fin 4) ↔ Nat.testBit bcol (5 * ((n + 1) % 12) + 3) = true := by
      rw [show 5 * ((n + 1) % 12) + 3 = 53 by omega]; decide
    have k0 : (bpat true false true false) (0 : Fin 4) ↔ ((n - 4) % 3 = (2:ℕ)) := by
      rw [show (n - 4) % 3 = 2 by omega]; decide
    have k1 : (bpat true false true false) (1 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 2) = true := by
      rw [show 5 * (n % 12) + 2 = 47 by omega]; decide
    have k2 : (bpat true false true false) (2 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 3) = true := by
      rw [show 5 * (n % 12) + 3 = 48 by omega]; decide
    have k3 : (bpat true false true false) (3 : Fin 4) ↔ Nat.testBit bcol (5 * (n % 12) + 4) = true := by
      rw [show 5 * (n % 12) + 4 = 49 by omega]; decide
    have hfin : tailCheck false true false false true false true false false := by decide
    have hQ5 : ∀ (i : Fin n), i.val = n - 5 → (ColPat (n + 1) i.val ↔ ((false : Bool) = true)) := by
      intro i hi5
      rw [colPat_succ_le (by omega) i (by omega), hQφ]
      have hv : i.val % 3 = 1 := by omega
      rw [hv]
      decide
    exact core hn 0 2 hQφ hPψ (by norm_num) (by norm_num) (by omega) (by norm_num)
      hA hB hC hD hE (bpat false true false false) (bpat true false true false)
      (colPat_succ_tail hn 0 hQφ _ h0 h1 h2 h3)
      (colPat_self_tail hn 2 hPψ _ k0 k1 k2 k3)
      false hQ5 hfin



end Submission.Obl.col_state_second

theorem Submission.col_state_second : ∀ (n : ℕ), 10 ≤ n → 4 ≤ n % 12 → n % 12 ≤ 9 → (∀ (i j : Fin n), j.val = i.val + 1 → ¬(((i.val + 3 < (n + 1) ∧ i.val % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (i.val + 3 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ (i.val + 2 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ (i.val + 1 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true)) ∧ ((j.val + 3 < (n + 1) ∧ j.val % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (j.val + 3 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ (j.val + 2 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ (j.val + 1 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true)))) ∧ (∀ (i : Fin n), ((i.val + 3 < (n + 1) ∧ i.val % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (i.val + 3 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ (i.val + 2 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ (i.val + 1 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true)) → ¬((i.val + 3 < n ∧ i.val % 3 = ((216525349815715412 >>> (5 * (n % 12))) &&& 3)) ∨ (i.val + 3 = n ∧ Nat.testBit 216525349815715412 (5 * (n % 12) + 2) = true) ∨ (i.val + 2 = n ∧ Nat.testBit 216525349815715412 (5 * (n % 12) + 3) = true) ∨ (i.val + 1 = n ∧ Nat.testBit 216525349815715412 (5 * (n % 12) + 4) = true))) ∧ (∀ (a b : Fin n), a.val ≤ b.val → (∀ (i : Fin n), a.val ≤ i.val → i.val ≤ b.val → ¬((i.val + 3 < (n + 1) ∧ i.val % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (i.val + 3 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ (i.val + 2 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ (i.val + 1 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true))) → (∀ (i : Fin n), i.val + 1 = a.val → ((i.val + 3 < (n + 1) ∧ i.val % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (i.val + 3 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ (i.val + 2 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ (i.val + 1 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true))) → (∀ (i : Fin n), i.val = b.val + 1 → ((i.val + 3 < (n + 1) ∧ i.val % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (i.val + 3 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ (i.val + 2 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ (i.val + 1 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true))) → ∃! (i : Fin n), a.val ≤ i.val ∧ i.val ≤ b.val ∧ ¬((i.val + 3 < n ∧ i.val % 3 = ((216525349815715412 >>> (5 * (n % 12))) &&& 3)) ∨ (i.val + 3 = n ∧ Nat.testBit 216525349815715412 (5 * (n % 12) + 2) = true) ∨ (i.val + 2 = n ∧ Nat.testBit 216525349815715412 (5 * (n % 12) + 3) = true) ∨ (i.val + 1 = n ∧ Nat.testBit 216525349815715412 (5 * (n % 12) + 4) = true))) := by
  intro n hn h4 h9
  exact Submission.Obl.col_state_second.col_state_second_aux n hn h4 h9
