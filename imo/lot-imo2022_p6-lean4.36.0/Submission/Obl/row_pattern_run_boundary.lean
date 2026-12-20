import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-!
# `Submission.row_pattern_run_boundary`

Every zero-run of the canonical row pattern `q` of order `n+1` that starts within the
last four places contains exactly one false entry of the word `p` (the canonical row
pattern of order `n` with the column-pattern corner bit at the last position).

The two packed literals decode, for each of the six residues `n % 12 ∈ {0,1,2,3,10,11}`,
a phase and three end bits; for these six classes the two words are 3-periodic with
distinct phases up to the very last position, where at most one of them deviates.  The
run analysis is therefore finite: inside the last five positions every zero-run has
length one or two, and in a length-two run exactly one of the two positions has the
`p`-phase.  The proofs below decode the bits (`decide` on the literals), record the
values at the five offsets `n, n-1, ..., n-4` (and `n-5` for the start condition),
verify the resulting finite table by `decide`, and hand the arithmetic to `core`.
-/

namespace Submission.Obl.row_pattern_run_boundary

/-- The canonical row pattern of order `n+1`, at column `j` (the `q` word). -/
def Qf (n j : ℕ) : Prop :=
  ((j + 3 < n + 1 ∧ j % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨
   (j + 3 = n + 1 ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨
   (j + 2 = n + 1 ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨
   (j + 1 = n + 1 ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))

/-- The `p` word: the canonical row pattern of order `n` on the first `n` columns,
with the column-pattern corner bit at the last position. -/
def Pf (n j : ℕ) : Prop :=
  (((j + 3 < n ∧ j % 3 = ((299637269399378450 >>> (5 * (n % 12))) &&& 3)) ∨
    (j + 3 = n ∧ Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true) ∨
    (j + 2 = n ∧ Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = true) ∨
    (j + 1 = n ∧ Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = true)) ∨
   (j = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true))

lemma eq_false_of_iff_false {b : Bool} {P : Prop} (h : b = true ↔ P) (hP : ¬ P) : b = false := by
  cases b
  · rfl
  · exact absurd (h.mp rfl) hP

/-! ### The value of `Qf` and `Pf` at the five boundary offsets -/

lemma Qf_zero {n j : ℕ} (hj : j = n) :
    Qf n j ↔ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true := by
  subst hj
  constructor
  · rintro (⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨-,h⟩) <;> omega
  · intro h; exact Or.inr (Or.inr (Or.inr ⟨by omega, h⟩))

lemma Qf_one {n j : ℕ} (hn : 10 ≤ n) (hj : j = n - 1) :
    Qf n j ↔ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true := by
  subst hj
  constructor
  · rintro (⟨h,-⟩ | ⟨h,-⟩ | ⟨-,h⟩ | ⟨h,-⟩) <;> omega
  · intro h; exact Or.inr (Or.inr (Or.inl ⟨by omega, h⟩))

lemma Qf_two {n j : ℕ} (hn : 10 ≤ n) (hj : j = n - 2) :
    Qf n j ↔ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true := by
  subst hj
  constructor
  · rintro (⟨h,-⟩ | ⟨-,h⟩ | ⟨h,-⟩ | ⟨h,-⟩) <;> omega
  · intro h; exact Or.inr (Or.inl ⟨by omega, h⟩)

lemma Qf_three {n j : ℕ} (hn : 10 ≤ n) (hj : j = n - 3) :
    Qf n j ↔ (n - 3) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) := by
  subst hj
  constructor
  · rintro (⟨-,h⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩) <;> omega
  · intro h; exact Or.inl ⟨by omega, h⟩

lemma Qf_four {n j : ℕ} (hn : 10 ≤ n) (hj : j = n - 4) :
    Qf n j ↔ (n - 4) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) := by
  subst hj
  constructor
  · rintro (⟨-,h⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩) <;> omega
  · intro h; exact Or.inl ⟨by omega, h⟩

lemma Qf_five {n j : ℕ} (hn : 10 ≤ n) (hj : j = n - 5) :
    Qf n j ↔ (n - 5) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) := by
  subst hj
  constructor
  · rintro (⟨-,h⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩) <;> omega
  · intro h; exact Or.inl ⟨by omega, h⟩

lemma Pf_zero {n j : ℕ} (hj : j = n) :
    Pf n j ↔ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true := by
  subst hj
  constructor
  · rintro ((⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩) | ⟨-,h⟩) <;> omega
  · intro h; exact Or.inr ⟨by omega, h⟩

lemma Pf_one {n j : ℕ} (hn : 10 ≤ n) (hj : j = n - 1) :
    Pf n j ↔ Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = true := by
  subst hj
  constructor
  · rintro ((⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨-,h⟩) | ⟨h,-⟩) <;> omega
  · intro h; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by omega, h⟩)))

lemma Pf_two {n j : ℕ} (hn : 10 ≤ n) (hj : j = n - 2) :
    Pf n j ↔ Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = true := by
  subst hj
  constructor
  · rintro ((⟨h,-⟩ | ⟨h,-⟩ | ⟨-,h⟩ | ⟨h,-⟩) | ⟨h,-⟩) <;> omega
  · intro h; exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, h⟩)))

lemma Pf_three {n j : ℕ} (hn : 10 ≤ n) (hj : j = n - 3) :
    Pf n j ↔ Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true := by
  subst hj
  constructor
  · rintro ((⟨h,-⟩ | ⟨-,h⟩ | ⟨h,-⟩ | ⟨h,-⟩) | ⟨h,-⟩) <;> omega
  · intro h; exact Or.inl (Or.inr (Or.inl ⟨by omega, h⟩))

lemma Pf_four {n j : ℕ} (hn : 10 ≤ n) (hj : j = n - 4) :
    Pf n j ↔ (n - 4) % 3 = ((299637269399378450 >>> (5 * (n % 12))) &&& 3) := by
  subst hj
  constructor
  · rintro ((⟨-,h⟩ | ⟨h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩) | ⟨h,-⟩) <;> omega
  · intro h; exact Or.inl (Or.inl ⟨by omega, h⟩)

/-! ### The same, packaged with the frozen hypotheses -/

lemma q_zero_iff {n : ℕ} {q : Fin (n + 1) → Bool}
    (hq : ∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n) :
    q j = true ↔ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true :=
  (hq j).trans (Qf_zero (n := n) (j := (j : ℕ)) hj)

lemma q_one_iff {n : ℕ} {q : Fin (n + 1) → Bool}
    (hn : 10 ≤ n) (hq : ∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n - 1) :
    q j = true ↔ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true :=
  (hq j).trans (Qf_one (n := n) (j := (j : ℕ)) hn hj)

lemma q_two_iff {n : ℕ} {q : Fin (n + 1) → Bool}
    (hn : 10 ≤ n) (hq : ∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n - 2) :
    q j = true ↔ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true :=
  (hq j).trans (Qf_two (n := n) (j := (j : ℕ)) hn hj)

lemma q_three_iff {n : ℕ} {q : Fin (n + 1) → Bool}
    (hn : 10 ≤ n) (hq : ∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n - 3) :
    q j = true ↔ (n - 3) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) :=
  (hq j).trans (Qf_three (n := n) (j := (j : ℕ)) hn hj)

lemma q_four_iff {n : ℕ} {q : Fin (n + 1) → Bool}
    (hn : 10 ≤ n) (hq : ∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n - 4) :
    q j = true ↔ (n - 4) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) :=
  (hq j).trans (Qf_four (n := n) (j := (j : ℕ)) hn hj)

lemma q_five_iff {n : ℕ} {q : Fin (n + 1) → Bool}
    (hn : 10 ≤ n) (hq : ∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n - 5) :
    q j = true ↔ (n - 5) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) :=
  (hq j).trans (Qf_five (n := n) (j := (j : ℕ)) hn hj)

lemma p_zero_iff {n : ℕ} {p : Fin (n + 1) → Bool}
    (hp : ∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n) :
    p j = true ↔ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true :=
  (hp j).trans (Pf_zero (n := n) (j := (j : ℕ)) hj)

lemma p_one_iff {n : ℕ} {p : Fin (n + 1) → Bool}
    (hn : 10 ≤ n) (hp : ∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n - 1) :
    p j = true ↔ Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = true :=
  (hp j).trans (Pf_one (n := n) (j := (j : ℕ)) hn hj)

lemma p_two_iff {n : ℕ} {p : Fin (n + 1) → Bool}
    (hn : 10 ≤ n) (hp : ∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n - 2) :
    p j = true ↔ Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = true :=
  (hp j).trans (Pf_two (n := n) (j := (j : ℕ)) hn hj)

lemma p_three_iff {n : ℕ} {p : Fin (n + 1) → Bool}
    (hn : 10 ≤ n) (hp : ∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n - 3) :
    p j = true ↔ Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true :=
  (hp j).trans (Pf_three (n := n) (j := (j : ℕ)) hn hj)

lemma p_four_iff {n : ℕ} {p : Fin (n + 1) → Bool}
    (hn : 10 ≤ n) (hp : ∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ))
    {j : Fin (n + 1)} (hj : (j : ℕ) = n - 4) :
    p j = true ↔ (n - 4) % 3 = ((299637269399378450 >>> (5 * (n % 12))) &&& 3) :=
  (hp j).trans (Pf_four (n := n) (j := (j : ℕ)) hn hj)

/-! ### The finite run argument -/

/-- If the values of `q` and `p` at the offsets `n, n-1, ..., n-5` and `n, ..., n-4`
are given by the Boolean sequences `qv` and `pv`, and the finite table check holds,
then every zero-run of `q` starting in the last five positions has a unique `p`-false
entry. -/
lemma core {n : ℕ} (hn : 10 ≤ n) {p q : Fin (n + 1) → Bool} (qv pv : ℕ → Bool)
    (hq : ∀ v : ℕ, v ≤ 5 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → q j = qv v)
    (hp : ∀ v : ℕ, v ≤ 4 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → p j = pv v)
    (hcheck : ∀ T : ℕ, T ≤ 4 → qv T = false → qv (T + 1) = true →
      ∃! v' : ℕ, v' ≤ T ∧ pv v' = false ∧ ∀ w : ℕ, v' ≤ w → w ≤ T → qv w = false)
    (s : Fin (n + 1)) (hs : (s : ℕ) + 5 > n) (hqs : q s = false)
    (hstart : (s : ℕ) = 0 ∨ ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) :
    ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
      ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  have hsn : (s : ℕ) ≤ n := by have := s.isLt; omega
  have hs0 : (s : ℕ) ≠ 0 := by omega
  have hT4 : n - (s : ℕ) ≤ 4 := by omega
  rcases hstart with h0 | h
  · exact absurd h0 hs0
  obtain ⟨s', hs', hqs'⟩ := h
  have hqT : qv (n - (s : ℕ)) = false := by
    rw [← hq (n - (s:ℕ)) (by omega) s (by omega)]
    exact hqs
  have hqT1 : qv ((n - (s : ℕ)) + 1) = true := by
    rw [← hq ((n - (s:ℕ)) + 1) (by omega) s' (by omega)]
    exact hqs'
  obtain ⟨v', ⟨hv1, hv2, hv3⟩, huniq⟩ := hcheck (n - (s : ℕ)) hT4 hqT hqT1
  refine ⟨⟨n - v', by omega⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hp v' (by omega) ⟨n - v', by omega⟩ rfl]
    exact hv2
  · show (s : ℕ) ≤ n - v'
    omega
  · intro k hsk hkj
    have hkj' : (k : ℕ) ≤ n - v' := hkj
    have hkv : (k : ℕ) = n - (n - (k : ℕ)) := by omega
    rw [hq (n - (k : ℕ)) (by omega) k hkv]
    exact hv3 (n - (k : ℕ)) (by omega) (by omega)
  · intro j' hj'
    obtain ⟨hpj', hsj', hqj'⟩ := hj'
    have hpv : pv (n - (j' : ℕ)) = false := by
      rw [← hp (n - (j' : ℕ)) (by omega) j' (by omega)]
      exact hpj'
    have hqv : ∀ w : ℕ, n - (j' : ℕ) ≤ w → w ≤ n - (s : ℕ) → qv w = false := by
      intro w hw1 hw2
      rw [← hq w (by omega) ⟨n - w, by omega⟩ rfl]
      have h1 : (s : ℕ) ≤ n - w := by omega
      have h2 : n - w ≤ (j' : ℕ) := by omega
      exact hqj' ⟨n - w, by omega⟩ h1 h2
    have hwv : n - (j' : ℕ) = v' := huniq (n - (j' : ℕ)) ⟨by omega, hpv, hqv⟩
    apply Fin.ext
    change (j' : ℕ) = n - v'
    omega


-- ============ case n % 12 = 0 ============
lemma case0 (n : ℕ) (hn : 10 ≤ n) (hn12 : n % 12 = 0) :
    ∀ (p q : Fin (n + 1) → Bool),
      (∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ)) →
      (∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ)) →
      ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false →
        ((s : ℕ) = 0 ∨ ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) →
        ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
          ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro p q hp hq s hs hqs hstart
  have hm : (n + 1) % 12 = 1 := by omega
  have hphi' : ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) = 0 := by rw [hm]; decide
  have hb2 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = false := by rw [hm]; decide
  have hb3 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = false := by rw [hm]; decide
  have hb4 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true := by rw [hm]; decide
  have hphi : ((299637269399378450 >>> (5 * (n % 12))) &&& 3) = 2 := by rw [hn12]; decide
  have hr2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = false := by rw [hn12]; decide
  have hr3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = false := by rw [hn12]; decide
  have hr4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = true := by rw [hn12]; decide
  have hK : Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = false := by rw [hm]; decide
  let qv : ℕ → Bool := fun v => match v with | 0 => true | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false
  let pv : ℕ → Bool := fun v => match v with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true | _ => false
  have hq_off : ∀ v : ℕ, v ≤ 5 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → q j = qv v := by
    intro v hv j hj
    interval_cases v
    · show q j = true
      exact (q_zero_iff (n := n) (q := q) hq (j := j) (by omega)).mpr hb4
    · show q j = false
      exact eq_false_of_iff_false (q_one_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hb3]; simp)
    · show q j = false
      exact eq_false_of_iff_false (q_two_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hb2]; simp)
    · show q j = true
      exact (q_three_iff (n := n) (q := q) hn hq (j := j) hj).mpr (by rw [hphi']; omega)
    · show q j = false
      exact eq_false_of_iff_false (q_four_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
    · show q j = false
      exact eq_false_of_iff_false (q_five_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
  have hp_off : ∀ v : ℕ, v ≤ 4 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → p j = pv v := by
    intro v hv j hj
    interval_cases v
    · show p j = false
      exact eq_false_of_iff_false (p_zero_iff (n := n) (p := p) hp (j := j) (by omega)) (by rw [hK]; simp)
    · show p j = true
      exact (p_one_iff (n := n) (p := p) hn hp (j := j) hj).mpr hr4
    · show p j = false
      exact eq_false_of_iff_false (p_two_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr3]; simp)
    · show p j = false
      exact eq_false_of_iff_false (p_three_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr2]; simp)
    · show p j = true
      exact (p_four_iff (n := n) (p := p) hn hp (j := j) hj).mpr (by rw [hphi]; omega)
  have hcheck : ∀ T : ℕ, T ≤ 4 → qv T = false → qv (T + 1) = true →
      ∃! v' : ℕ, v' ≤ T ∧ pv v' = false ∧ ∀ w : ℕ, v' ≤ w → w ≤ T → qv w = false := by
    intro T hT hqT hqT1
    interval_cases T
    · exact absurd hqT (by decide)
    · exact absurd hqT1 (by decide)
    · refine ⟨2, ⟨by omega, by decide, ?_⟩, ?_⟩
      · intro w h1 h2
        interval_cases w <;> decide
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        interval_cases y
        · exact absurd (hy3 0 (by omega) (by omega)) (by decide)
        · exact absurd hy2 (by decide)
        · rfl
    · exact absurd hqT (by decide)
    · exact absurd hqT1 (by decide)
  exact core hn qv pv hq_off hp_off hcheck s hs hqs hstart

-- ============ case n % 12 = 1 ============
lemma case1 (n : ℕ) (hn : 10 ≤ n) (hn12 : n % 12 = 1) :
    ∀ (p q : Fin (n + 1) → Bool),
      (∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ)) →
      (∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ)) →
      ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false →
        ((s : ℕ) = 0 ∨ ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) →
        ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
          ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro p q hp hq s hs hqs hstart
  have hm : (n + 1) % 12 = 2 := by omega
  have hphi' : ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) = 2 := by rw [hm]; decide
  have hb2 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true := by rw [hm]; decide
  have hb3 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = false := by rw [hm]; decide
  have hb4 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = false := by rw [hm]; decide
  have hphi : ((299637269399378450 >>> (5 * (n % 12))) &&& 3) = 0 := by rw [hn12]; decide
  have hr2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = false := by rw [hn12]; decide
  have hr3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = false := by rw [hn12]; decide
  have hr4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = true := by rw [hn12]; decide
  have hK : Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = false := by rw [hm]; decide
  let qv : ℕ → Bool := fun v => match v with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false
  let pv : ℕ → Bool := fun v => match v with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true | _ => false
  have hq_off : ∀ v : ℕ, v ≤ 5 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → q j = qv v := by
    intro v hv j hj
    interval_cases v
    · show q j = false
      exact eq_false_of_iff_false (q_zero_iff (n := n) (q := q) hq (j := j) (by omega)) (by rw [hb4]; simp)
    · show q j = false
      exact eq_false_of_iff_false (q_one_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hb3]; simp)
    · show q j = true
      exact (q_two_iff (n := n) (q := q) hn hq (j := j) hj).mpr hb2
    · show q j = false
      exact eq_false_of_iff_false (q_three_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
    · show q j = false
      exact eq_false_of_iff_false (q_four_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
    · show q j = true
      exact (q_five_iff (n := n) (q := q) hn hq (j := j) hj).mpr (by rw [hphi']; omega)
  have hp_off : ∀ v : ℕ, v ≤ 4 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → p j = pv v := by
    intro v hv j hj
    interval_cases v
    · show p j = false
      exact eq_false_of_iff_false (p_zero_iff (n := n) (p := p) hp (j := j) (by omega)) (by rw [hK]; simp)
    · show p j = true
      exact (p_one_iff (n := n) (p := p) hn hp (j := j) hj).mpr hr4
    · show p j = false
      exact eq_false_of_iff_false (p_two_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr3]; simp)
    · show p j = false
      exact eq_false_of_iff_false (p_three_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr2]; simp)
    · show p j = true
      exact (p_four_iff (n := n) (p := p) hn hp (j := j) hj).mpr (by rw [hphi]; omega)
  have hcheck : ∀ T : ℕ, T ≤ 4 → qv T = false → qv (T + 1) = true →
      ∃! v' : ℕ, v' ≤ T ∧ pv v' = false ∧ ∀ w : ℕ, v' ≤ w → w ≤ T → qv w = false := by
    intro T hT hqT hqT1
    interval_cases T
    · exact absurd hqT1 (by decide)
    · refine ⟨0, ⟨by omega, by decide, ?_⟩, ?_⟩
      · intro w h1 h2
        interval_cases w <;> decide
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        interval_cases y
        · rfl
        · exact absurd hy2 (by decide)
    · exact absurd hqT (by decide)
    · exact absurd hqT1 (by decide)
    · refine ⟨3, ⟨by omega, by decide, ?_⟩, ?_⟩
      · intro w h1 h2
        interval_cases w <;> decide
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        interval_cases y
        · exact absurd (hy3 2 (by omega) (by omega)) (by decide)
        · exact absurd hy2 (by decide)
        · exact absurd (hy3 2 (by omega) (by omega)) (by decide)
        · rfl
        · exact absurd hy2 (by decide)
  exact core hn qv pv hq_off hp_off hcheck s hs hqs hstart

-- ============ case n % 12 = 2 ============
lemma case2 (n : ℕ) (hn : 10 ≤ n) (hn12 : n % 12 = 2) :
    ∀ (p q : Fin (n + 1) → Bool),
      (∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ)) →
      (∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ)) →
      ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false →
        ((s : ℕ) = 0 ∨ ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) →
        ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
          ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro p q hp hq s hs hqs hstart
  have hm : (n + 1) % 12 = 3 := by omega
  have hphi' : ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) = 1 := by rw [hm]; decide
  have hb2 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = false := by rw [hm]; decide
  have hb3 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true := by rw [hm]; decide
  have hb4 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = false := by rw [hm]; decide
  have hphi : ((299637269399378450 >>> (5 * (n % 12))) &&& 3) = 2 := by rw [hn12]; decide
  have hr2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true := by rw [hn12]; decide
  have hr3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = false := by rw [hn12]; decide
  have hr4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
  have hK : Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = false := by rw [hm]; decide
  let qv : ℕ → Bool := fun v => match v with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true | 5 => false | _ => false
  let pv : ℕ → Bool := fun v => match v with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | _ => false
  have hq_off : ∀ v : ℕ, v ≤ 5 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → q j = qv v := by
    intro v hv j hj
    interval_cases v
    · show q j = false
      exact eq_false_of_iff_false (q_zero_iff (n := n) (q := q) hq (j := j) (by omega)) (by rw [hb4]; simp)
    · show q j = true
      exact (q_one_iff (n := n) (q := q) hn hq (j := j) hj).mpr hb3
    · show q j = false
      exact eq_false_of_iff_false (q_two_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hb2]; simp)
    · show q j = false
      exact eq_false_of_iff_false (q_three_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
    · show q j = true
      exact (q_four_iff (n := n) (q := q) hn hq (j := j) hj).mpr (by rw [hphi']; omega)
    · show q j = false
      exact eq_false_of_iff_false (q_five_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
  have hp_off : ∀ v : ℕ, v ≤ 4 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → p j = pv v := by
    intro v hv j hj
    interval_cases v
    · show p j = false
      exact eq_false_of_iff_false (p_zero_iff (n := n) (p := p) hp (j := j) (by omega)) (by rw [hK]; simp)
    · show p j = false
      exact eq_false_of_iff_false (p_one_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr4]; simp)
    · show p j = false
      exact eq_false_of_iff_false (p_two_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr3]; simp)
    · show p j = true
      exact (p_three_iff (n := n) (p := p) hn hp (j := j) hj).mpr hr2
    · show p j = false
      exact eq_false_of_iff_false (p_four_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hphi]; omega)
  have hcheck : ∀ T : ℕ, T ≤ 4 → qv T = false → qv (T + 1) = true →
      ∃! v' : ℕ, v' ≤ T ∧ pv v' = false ∧ ∀ w : ℕ, v' ≤ w → w ≤ T → qv w = false := by
    intro T hT hqT hqT1
    interval_cases T
    · refine ⟨0, ⟨by omega, by decide, ?_⟩, ?_⟩
      · intro w h1 h2
        interval_cases w <;> decide
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        interval_cases y
        · rfl
    · exact absurd hqT (by decide)
    · exact absurd hqT1 (by decide)
    · refine ⟨2, ⟨by omega, by decide, ?_⟩, ?_⟩
      · intro w h1 h2
        interval_cases w <;> decide
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        interval_cases y
        · exact absurd (hy3 1 (by omega) (by omega)) (by decide)
        · exact absurd (hy3 1 (by omega) (by omega)) (by decide)
        · rfl
        · exact absurd hy2 (by decide)
    · exact absurd hqT (by decide)
  exact core hn qv pv hq_off hp_off hcheck s hs hqs hstart

-- ============ case n % 12 = 3 ============
lemma case3 (n : ℕ) (hn : 10 ≤ n) (hn12 : n % 12 = 3) :
    ∀ (p q : Fin (n + 1) → Bool),
      (∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ)) →
      (∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ)) →
      ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false →
        ((s : ℕ) = 0 ∨ ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) →
        ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
          ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro p q hp hq s hs hqs hstart
  have hm : (n + 1) % 12 = 4 := by omega
  have hphi' : ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) = 0 := by rw [hm]; decide
  have hb2 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = false := by rw [hm]; decide
  have hb3 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = false := by rw [hm]; decide
  have hb4 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = false := by rw [hm]; decide
  have hphi : ((299637269399378450 >>> (5 * (n % 12))) &&& 3) = 1 := by rw [hn12]; decide
  have hr2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = false := by rw [hn12]; decide
  have hr3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = true := by rw [hn12]; decide
  have hr4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
  have hK : Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true := by rw [hm]; decide
  let qv : ℕ → Bool := fun v => match v with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false
  let pv : ℕ → Bool := fun v => match v with | 0 => true | 1 => false | 2 => true | 3 => false | 4 => false | _ => false
  have hq_off : ∀ v : ℕ, v ≤ 5 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → q j = qv v := by
    intro v hv j hj
    interval_cases v
    · show q j = false
      exact eq_false_of_iff_false (q_zero_iff (n := n) (q := q) hq (j := j) (by omega)) (by rw [hb4]; simp)
    · show q j = false
      exact eq_false_of_iff_false (q_one_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hb3]; simp)
    · show q j = false
      exact eq_false_of_iff_false (q_two_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hb2]; simp)
    · show q j = true
      exact (q_three_iff (n := n) (q := q) hn hq (j := j) hj).mpr (by rw [hphi']; omega)
    · show q j = false
      exact eq_false_of_iff_false (q_four_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
    · show q j = false
      exact eq_false_of_iff_false (q_five_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
  have hp_off : ∀ v : ℕ, v ≤ 4 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → p j = pv v := by
    intro v hv j hj
    interval_cases v
    · show p j = true
      exact (p_zero_iff (n := n) (p := p) hp (j := j) (by omega)).mpr hK
    · show p j = false
      exact eq_false_of_iff_false (p_one_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr4]; simp)
    · show p j = true
      exact (p_two_iff (n := n) (p := p) hn hp (j := j) hj).mpr hr3
    · show p j = false
      exact eq_false_of_iff_false (p_three_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr2]; simp)
    · show p j = false
      exact eq_false_of_iff_false (p_four_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hphi]; omega)
  have hcheck : ∀ T : ℕ, T ≤ 4 → qv T = false → qv (T + 1) = true →
      ∃! v' : ℕ, v' ≤ T ∧ pv v' = false ∧ ∀ w : ℕ, v' ≤ w → w ≤ T → qv w = false := by
    intro T hT hqT hqT1
    interval_cases T
    · exact absurd hqT1 (by decide)
    · exact absurd hqT1 (by decide)
    · refine ⟨1, ⟨by omega, by decide, ?_⟩, ?_⟩
      · intro w h1 h2
        interval_cases w <;> decide
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        interval_cases y
        · exact absurd hy2 (by decide)
        · rfl
        · exact absurd hy2 (by decide)
    · exact absurd hqT (by decide)
    · exact absurd hqT1 (by decide)
  exact core hn qv pv hq_off hp_off hcheck s hs hqs hstart

-- ============ case n % 12 = 10 ============
lemma case10 (n : ℕ) (hn : 10 ≤ n) (hn12 : n % 12 = 10) :
    ∀ (p q : Fin (n + 1) → Bool),
      (∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ)) →
      (∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ)) →
      ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false →
        ((s : ℕ) = 0 ∨ ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) →
        ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
          ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro p q hp hq s hs hqs hstart
  have hm : (n + 1) % 12 = 11 := by omega
  have hphi' : ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) = 0 := by rw [hm]; decide
  have hb2 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = false := by rw [hm]; decide
  have hb3 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true := by rw [hm]; decide
  have hb4 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = false := by rw [hm]; decide
  have hphi : ((299637269399378450 >>> (5 * (n % 12))) &&& 3) = 2 := by rw [hn12]; decide
  have hr2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = false := by rw [hn12]; decide
  have hr3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = true := by rw [hn12]; decide
  have hr4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
  have hK : Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = false := by rw [hm]; decide
  let qv : ℕ → Bool := fun v => match v with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true | 5 => false | _ => false
  let pv : ℕ → Bool := fun v => match v with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | _ => false
  have hq_off : ∀ v : ℕ, v ≤ 5 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → q j = qv v := by
    intro v hv j hj
    interval_cases v
    · show q j = false
      exact eq_false_of_iff_false (q_zero_iff (n := n) (q := q) hq (j := j) (by omega)) (by rw [hb4]; simp)
    · show q j = true
      exact (q_one_iff (n := n) (q := q) hn hq (j := j) hj).mpr hb3
    · show q j = false
      exact eq_false_of_iff_false (q_two_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hb2]; simp)
    · show q j = false
      exact eq_false_of_iff_false (q_three_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
    · show q j = true
      exact (q_four_iff (n := n) (q := q) hn hq (j := j) hj).mpr (by rw [hphi']; omega)
    · show q j = false
      exact eq_false_of_iff_false (q_five_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
  have hp_off : ∀ v : ℕ, v ≤ 4 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → p j = pv v := by
    intro v hv j hj
    interval_cases v
    · show p j = false
      exact eq_false_of_iff_false (p_zero_iff (n := n) (p := p) hp (j := j) (by omega)) (by rw [hK]; simp)
    · show p j = false
      exact eq_false_of_iff_false (p_one_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr4]; simp)
    · show p j = true
      exact (p_two_iff (n := n) (p := p) hn hp (j := j) hj).mpr hr3
    · show p j = false
      exact eq_false_of_iff_false (p_three_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr2]; simp)
    · show p j = false
      exact eq_false_of_iff_false (p_four_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hphi]; omega)
  have hcheck : ∀ T : ℕ, T ≤ 4 → qv T = false → qv (T + 1) = true →
      ∃! v' : ℕ, v' ≤ T ∧ pv v' = false ∧ ∀ w : ℕ, v' ≤ w → w ≤ T → qv w = false := by
    intro T hT hqT hqT1
    interval_cases T
    · refine ⟨0, ⟨by omega, by decide, ?_⟩, ?_⟩
      · intro w h1 h2
        interval_cases w <;> decide
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        interval_cases y
        · rfl
    · exact absurd hqT (by decide)
    · exact absurd hqT1 (by decide)
    · refine ⟨3, ⟨by omega, by decide, ?_⟩, ?_⟩
      · intro w h1 h2
        interval_cases w <;> decide
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        interval_cases y
        · exact absurd (hy3 1 (by omega) (by omega)) (by decide)
        · exact absurd (hy3 1 (by omega) (by omega)) (by decide)
        · exact absurd hy2 (by decide)
        · rfl
    · exact absurd hqT (by decide)
  exact core hn qv pv hq_off hp_off hcheck s hs hqs hstart

-- ============ case n % 12 = 11 ============
lemma case11 (n : ℕ) (hn : 10 ≤ n) (hn12 : n % 12 = 11) :
    ∀ (p q : Fin (n + 1) → Bool),
      (∀ j : Fin (n + 1), p j = true ↔ Pf n (j : ℕ)) →
      (∀ j : Fin (n + 1), q j = true ↔ Qf n (j : ℕ)) →
      ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false →
        ((s : ℕ) = 0 ∨ ∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) →
        ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
          ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro p q hp hq s hs hqs hstart
  have hm : (n + 1) % 12 = 0 := by omega
  have hphi' : ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3) = 2 := by rw [hm]; decide
  have hb2 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = false := by rw [hm]; decide
  have hb3 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = false := by rw [hm]; decide
  have hb4 : Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true := by rw [hm]; decide
  have hphi : ((299637269399378450 >>> (5 * (n % 12))) &&& 3) = 0 := by rw [hn12]; decide
  have hr2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = false := by rw [hn12]; decide
  have hr3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = true := by rw [hn12]; decide
  have hr4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
  have hK : Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = false := by rw [hm]; decide
  let qv : ℕ → Bool := fun v => match v with | 0 => true | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false
  let pv : ℕ → Bool := fun v => match v with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | _ => false
  have hq_off : ∀ v : ℕ, v ≤ 5 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → q j = qv v := by
    intro v hv j hj
    interval_cases v
    · show q j = true
      exact (q_zero_iff (n := n) (q := q) hq (j := j) (by omega)).mpr hb4
    · show q j = false
      exact eq_false_of_iff_false (q_one_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hb3]; simp)
    · show q j = false
      exact eq_false_of_iff_false (q_two_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hb2]; simp)
    · show q j = true
      exact (q_three_iff (n := n) (q := q) hn hq (j := j) hj).mpr (by rw [hphi']; omega)
    · show q j = false
      exact eq_false_of_iff_false (q_four_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
    · show q j = false
      exact eq_false_of_iff_false (q_five_iff (n := n) (q := q) hn hq (j := j) hj) (by rw [hphi']; omega)
  have hp_off : ∀ v : ℕ, v ≤ 4 → ∀ j : Fin (n + 1), (j : ℕ) = n - v → p j = pv v := by
    intro v hv j hj
    interval_cases v
    · show p j = false
      exact eq_false_of_iff_false (p_zero_iff (n := n) (p := p) hp (j := j) (by omega)) (by rw [hK]; simp)
    · show p j = false
      exact eq_false_of_iff_false (p_one_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr4]; simp)
    · show p j = true
      exact (p_two_iff (n := n) (p := p) hn hp (j := j) hj).mpr hr3
    · show p j = false
      exact eq_false_of_iff_false (p_three_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hr2]; simp)
    · show p j = false
      exact eq_false_of_iff_false (p_four_iff (n := n) (p := p) hn hp (j := j) hj) (by rw [hphi]; omega)
  have hcheck : ∀ T : ℕ, T ≤ 4 → qv T = false → qv (T + 1) = true →
      ∃! v' : ℕ, v' ≤ T ∧ pv v' = false ∧ ∀ w : ℕ, v' ≤ w → w ≤ T → qv w = false := by
    intro T hT hqT hqT1
    interval_cases T
    · exact absurd hqT (by decide)
    · exact absurd hqT1 (by decide)
    · refine ⟨1, ⟨by omega, by decide, ?_⟩, ?_⟩
      · intro w h1 h2
        interval_cases w <;> decide
      · intro y hy
        obtain ⟨hy1, hy2, hy3⟩ := hy
        interval_cases y
        · exact absurd (hy3 0 (by omega) (by omega)) (by decide)
        · rfl
        · exact absurd hy2 (by decide)
    · exact absurd hqT (by decide)
    · exact absurd hqT1 (by decide)
  exact core hn qv pv hq_off hp_off hcheck s hs hqs hstart

end Submission.Obl.row_pattern_run_boundary

theorem Submission.row_pattern_run_boundary : ∀ (n : ℕ), 10 ≤ n → (n % 12 ≤ 3 ∨ n % 12 = 10 ∨ n % 12 = 11) → ∀ (p q : Fin (n + 1) → Bool), (∀ j : Fin (n + 1), (p j = true ↔ (((j : ℕ) + 3 < (n) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n) ∧ Nat.testBit 299637269399378450 (5 * ((n) % 12) + 4) = true)) ∨ ((j : ℕ) = n ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true))) → (∀ j : Fin (n + 1), (q j = true ↔ ((j : ℕ) + 3 < (n + 1) ∧ (j : ℕ) % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((j : ℕ) + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ ((j : ℕ) + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ ((j : ℕ) + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → ∀ s : Fin (n + 1), (s : ℕ) + 5 > n → q s = false → ((s : ℕ) = 0 ∨ (∃ s' : Fin (n + 1), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true)) → ∃! j : Fin (n + 1), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧ ∀ k : Fin (n + 1), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false := by
  intro n hn hres p q hp hq s hs hqs hstart
  have hp' : ∀ j : Fin (n + 1), p j = true ↔ Submission.Obl.row_pattern_run_boundary.Pf n (j : ℕ) := hp
  have hq' : ∀ j : Fin (n + 1), q j = true ↔ Submission.Obl.row_pattern_run_boundary.Qf n (j : ℕ) := hq
  have h12 : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 10 ∨ n % 12 = 11 := by omega
  rcases h12 with h | h | h | h | h | h
  · exact Submission.Obl.row_pattern_run_boundary.case0 n hn h p q hp' hq' s hs hqs hstart
  · exact Submission.Obl.row_pattern_run_boundary.case1 n hn h p q hp' hq' s hs hqs hstart
  · exact Submission.Obl.row_pattern_run_boundary.case2 n hn h p q hp' hq' s hs hqs hstart
  · exact Submission.Obl.row_pattern_run_boundary.case3 n hn h p q hp' hq' s hs hqs hstart
  · exact Submission.Obl.row_pattern_run_boundary.case10 n hn h p q hp' hq' s hs hqs hstart
  · exact Submission.Obl.row_pattern_run_boundary.case11 n hn h p q hp' hq' s hs hqs hstart
