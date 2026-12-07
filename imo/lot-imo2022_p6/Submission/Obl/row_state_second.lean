import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.row_state_second`

For n at least 10 with n mod 12 in {4,...,9}, the canonical row patterns satisfy
(D1) no two consecutive 1s, (D2) q2 implies not P, (D3) every maximal run of zeros
of q2 contains exactly one index where P is false.

The two packed literals `299637269399378450` (rows) and `216525349815715412`
(columns) encode, for each residue r = m % 12, a phase in bits 5r,5r+1 and the
last three bits at 5r+2,5r+3,5r+4.  For the six residues appearing here the
resulting `Pat` predicate is exactly 3-periodic (the three "last bits" agree with
the phase), and the intermediate row `P` is 3-periodic except for a small
correction at the last two positions; the proofs below check exactly that and
then that every maximal zero run has one P-false point.
-/

namespace Submission.Obl.row_state_second

/-- The packed pattern predicate: phase `j % 3 = ((L >>> (5 * (m % 12))) &&& 3)`
with the last three entries overwritten by the packed bits. -/
def Pat (L m j : ℕ) : Prop :=
  (j + 3 < m ∧ j % 3 = ((L >>> (5 * (m % 12))) &&& 3)) ∨
  (j + 3 = m ∧ Nat.testBit L (5 * (m % 12) + 2) = true) ∨
  (j + 2 = m ∧ Nat.testBit L (5 * (m % 12) + 3) = true) ∨
  (j + 1 = m ∧ Nat.testBit L (5 * (m % 12) + 4) = true)

/-- The canonical row pattern of order `n+1`, evaluated at column `j`. -/
def Q (n j : ℕ) : Prop := Pat 299637269399378450 (n + 1) j

/-- Row pattern of order `n` on the first `n` columns, column pattern of order
`n+1` at `n-1` in the last column. -/
def P (n j : ℕ) : Prop :=
  (j < n ∧ Pat 299637269399378450 n j) ∨
  (j = n ∧ Pat 216525349815715412 (n + 1) (n - 1))

/-- In a two-element zero run of a 3-periodic pattern of phase `φ`, exactly one
element has residue `ψ` (for `ψ ≠ φ`). -/
lemma pair_lemma (φ ψ : ℕ) (hφ : φ < 3) (hψ : ψ < 3) (hφψ : φ ≠ ψ)
    (a b : ℕ) (hba : b = a + 1)
    (hz : ∀ j, a ≤ j → j ≤ b → j % 3 ≠ φ) :
    ∃! j, a ≤ j ∧ j ≤ b ∧ j % 3 ≠ ψ := by
  have ha3 : a % 3 = (φ + 1) % 3 := by
    have h1 : a % 3 ≠ φ := hz a le_rfl (by omega)
    have h2 : (a + 1) % 3 ≠ φ := hz (a + 1) (by omega) (by omega)
    omega
  have hb3 : b % 3 = (φ + 2) % 3 := by omega
  by_cases haw : a % 3 = ψ
  · refine ⟨b, ⟨by omega, by omega, by omega⟩, ?_⟩
    intro j hj
    have hja : j = a ∨ j = b := by omega
    rcases hja with rfl | rfl
    · exact absurd haw hj.2.2
    · rfl
  · refine ⟨a, ⟨le_rfl, by omega, haw⟩, ?_⟩
    intro j hj
    have hja : j = a ∨ j = b := by omega
    rcases hja with rfl | rfl
    · rfl
    · omega

/-- Transport a unique existence over `ℕ` in a range below `n` to `Fin (n+1)`. -/
lemma unique_fin {n a b : ℕ} {R : ℕ → Prop} (hb : b ≤ n)
    (h : ∃! j : ℕ, a ≤ j ∧ j ≤ b ∧ R j) :
    ∃! j : Fin (n+1), a ≤ j.val ∧ j.val ≤ b ∧ R j.val := by
  obtain ⟨j0, ⟨h1,h2,h3⟩, hu⟩ := h
  refine ⟨⟨j0, by omega⟩, ⟨h1,h2,h3⟩, ?_⟩
  intro j hj
  exact Fin.ext (hu j.val ⟨hj.1, hj.2.1, hj.2.2⟩)

/-- The column-pattern part at the last position: only the `j+2` disjunct can hold. -/
lemma Pat_last (n : ℕ) (h10 : 10 ≤ n) :
    (Pat 216525349815715412 (n + 1) (n - 1) ↔
      Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) := by
  have h1 : ¬((n - 1) + 3 < n + 1) := by omega
  have h2 : ¬((n - 1) + 3 = n + 1) := by omega
  have h3 : (n - 1) + 2 = n + 1 := by omega
  have h4 : ¬((n - 1) + 1 = n + 1) := by omega
  unfold Pat
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, hb⟩ | ⟨h, -⟩)
    · omega
    · omega
    · exact hb
    · omega
  · intro hb
    exact Or.inr (Or.inr (Or.inl ⟨h3, hb⟩))

/-- The statement of the obligation with the three patterns packaged as `Q`/`P`. -/
def Aim (n : ℕ) : Prop :=
  (∀ (i j : Fin (n + 1)), j.val = i.val + 1 → ¬(Q n i.val ∧ Q n j.val)) ∧
  (∀ (j : Fin (n + 1)), Q n j.val → ¬ P n j.val) ∧
  (∀ (a b : Fin (n + 1)), a.val ≤ b.val → (∀ (j : Fin (n + 1)), a.val ≤ j.val → j.val ≤ b.val → ¬ Q n j.val) → (∀ (j : Fin (n + 1)), j.val + 1 = a.val → Q n j.val) → (∀ (j : Fin (n + 1)), j.val = b.val + 1 → Q n j.val) → ∃! (j : Fin (n + 1)), a.val ≤ j.val ∧ j.val ≤ b.val ∧ ¬ P n j.val)

-- ============ case n % 12 = 4 ============
lemma case4 (n : ℕ) (h10 : 10 ≤ n) (hn : n % 12 = 4) : Aim n := by
  have hq : ∀ j : ℕ, j ≤ n → (Q n j ↔ j % 3 = 2) := by
    intro j hj
    have hm : (n+1) % 12 = 5 := by omega
    have hφ : (299637269399378450 >>> (5 * ((n+1) % 12))) &&& 3 = 2 := by rw [hm]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 2) = true := by rw [hm]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 3) = false := by rw [hm]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold Q Pat
    rw [hφ, h2, h3, h4]
    simp
    omega
  have hp : ∀ j : ℕ, j ≤ n → (P n j ↔ j % 3 = 0 ∧ j ≠ n - 1 ∨ j = n) := by
    intro j hj
    have hm : (n+1) % 12 = 5 := by omega
    have hn12 : n % 12 = 4 := hn
    have hψ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 0 := by rw [hn12]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = false := by rw [hn12]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = false := by rw [hn12]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
    have hd : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 3) = true := by rw [hm]; decide
    have hd2 : (216525349815715412 >>> (5 * ((n+1) % 12))) &&& 3 = 0 := by rw [hm]; decide
    have hd3 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 2) = false := by rw [hm]; decide
    have hd4 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold P Pat
    rw [hψ, h2, h3, h4, hd, hd2, hd3, hd4]
    simp
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hq i.val (by omega), hq j.val (by omega)]
    omega
  · intro j hQ
    rw [hp j.val (by omega)]
    have h2 := (hq j.val (by omega)).mp hQ
    omega
  · intro a b hab hz hl hr
    have hb : b.val ≤ n := by omega
    have hzN : ∀ j, a.val ≤ j → j ≤ b.val → ¬ Q n j := fun j h1 h2 => hz ⟨j, by omega⟩ h1 h2
    have hlN : ∀ j, j + 1 = a.val → j ≤ n → Q n j := fun j h1 h2 => hl ⟨j, by omega⟩ h1
    have hrN : ∀ j, j = b.val + 1 → j ≤ n → Q n j := fun j h1 h2 => hr ⟨j, by omega⟩ h1
    have key : ∃! j : ℕ, a.val ≤ j ∧ j ≤ b.val ∧ ¬ P n j := by
      have hb1 : b.val ≤ a.val + 1 := by
        by_contra hcon
        push_neg at hcon
        have h3 : a.val % 3 = 2 ∨ (a.val+1) % 3 = 2 ∨ (a.val+2) % 3 = 2 := by omega
        rcases h3 with h | h | h
        · exact hzN a.val le_rfl (by omega) ((hq a.val (by omega)).mpr h)
        · exact hzN (a.val+1) (by omega) (by omega) ((hq (a.val+1) (by omega)).mpr h)
        · exact hzN (a.val+2) (by omega) (by omega) ((hq (a.val+2) (by omega)).mpr h)
      rcases eq_or_lt_of_le hab with h | hlt
      · -- singleton run
        have h3 : a.val = 0 ∨ a.val = n := by
          by_contra hc
          push_neg at hc
          have hleft : (a.val - 1) % 3 = 2 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          have hright : (a.val + 1) % 3 = 2 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        rcases h3 with h3 | h3
        · -- a = 0 : contradiction from right neighbour
          exfalso
          have hright : (a.val + 1) % 3 = 2 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        · -- a = n : contradiction from left neighbour
          exfalso
          have hleft : (a.val - 1) % 3 = 2 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          omega
      · -- pair run
        have hba : b.val = a.val + 1 := by omega
        by_cases htail : b.val ≤ n - 2
        · -- interior pair
          have hR : ∀ j, a.val ≤ j → j ≤ b.val → (¬ P n j ↔ j % 3 ≠ 0) := by
            intro j h1 h2
            rw [hp j (by omega)]
            try omega
          have hpure := pair_lemma 2 0 (by norm_num) (by norm_num) (by norm_num) a.val b.val hba
            (fun j h1 h2 => by
              have := hzN j h1 h2
              rw [hq j (by omega)] at this
              omega)
          obtain ⟨j0, ⟨j1,j2,j3⟩, hu⟩ := hpure
          refine ⟨j0, ⟨j1, j2, (hR j0 j1 j2).mpr j3⟩, ?_⟩
          intro j hj
          exact hu j ⟨hj.1, hj.2.1, (hR j hj.1 hj.2.1).mp hj.2.2⟩
        · -- tail: b = n-1 or b = n
          have hbn : b.val = n - 1 ∨ b.val = n := by omega
          rcases hbn with hbn | hbn
          · -- b = n-1, a = n-2 : Q (n-2) holds since (n-2) % 3 = 2
            exfalso
            have h1 : (n - 2) % 3 = 2 := by omega
            exact hzN (n-2) (by omega) (by omega) ((hq (n-2) (by omega)).mpr h1)
          · -- b = n, a = n-1 : witness n-1
            have han : a.val = n - 1 := by omega
            refine ⟨n - 1, ⟨by omega, by omega, ?_⟩, ?_⟩
            · rw [hp (n-1) (by omega)]; try omega
            · intro j hj
              have hJ : j = n - 1 ∨ j = n := by omega
              rcases hJ with hJ | hJ
              · omega
              · exfalso
                rw [hJ, hp n (by omega)] at hj
                omega
    exact unique_fin hb key
-- ============ case n % 12 = 5 ============
lemma case5 (n : ℕ) (h10 : 10 ≤ n) (hn : n % 12 = 5) : Aim n := by
  have hq : ∀ j : ℕ, j ≤ n → (Q n j ↔ j % 3 = 1) := by
    intro j hj
    have hm : (n+1) % 12 = 6 := by omega
    have hφ : (299637269399378450 >>> (5 * ((n+1) % 12))) &&& 3 = 1 := by rw [hm]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 2) = false := by rw [hm]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 3) = true := by rw [hm]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold Q Pat
    rw [hφ, h2, h3, h4]
    simp
    omega
  have hp : ∀ j : ℕ, j ≤ n → (P n j ↔ j % 3 = 2 ∧ j ≠ n) := by
    intro j hj
    have hm : (n+1) % 12 = 6 := by omega
    have hn12 : n % 12 = 5 := hn
    have hψ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 2 := by rw [hn12]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true := by rw [hn12]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = false := by rw [hn12]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
    have hd : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 3) = false := by rw [hm]; decide
    have hd2 : (216525349815715412 >>> (5 * ((n+1) % 12))) &&& 3 = 2 := by rw [hm]; decide
    have hd3 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 2) = false := by rw [hm]; decide
    have hd4 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold P Pat
    rw [hψ, h2, h3, h4, hd, hd2, hd3, hd4]
    simp
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hq i.val (by omega), hq j.val (by omega)]
    omega
  · intro j hQ
    rw [hp j.val (by omega)]
    have h2 := (hq j.val (by omega)).mp hQ
    omega
  · intro a b hab hz hl hr
    have hb : b.val ≤ n := by omega
    have hzN : ∀ j, a.val ≤ j → j ≤ b.val → ¬ Q n j := fun j h1 h2 => hz ⟨j, by omega⟩ h1 h2
    have hlN : ∀ j, j + 1 = a.val → j ≤ n → Q n j := fun j h1 h2 => hl ⟨j, by omega⟩ h1
    have hrN : ∀ j, j = b.val + 1 → j ≤ n → Q n j := fun j h1 h2 => hr ⟨j, by omega⟩ h1
    have key : ∃! j : ℕ, a.val ≤ j ∧ j ≤ b.val ∧ ¬ P n j := by
      have hb1 : b.val ≤ a.val + 1 := by
        by_contra hcon
        push_neg at hcon
        have h3 : a.val % 3 = 1 ∨ (a.val+1) % 3 = 1 ∨ (a.val+2) % 3 = 1 := by omega
        rcases h3 with h | h | h
        · exact hzN a.val le_rfl (by omega) ((hq a.val (by omega)).mpr h)
        · exact hzN (a.val+1) (by omega) (by omega) ((hq (a.val+1) (by omega)).mpr h)
        · exact hzN (a.val+2) (by omega) (by omega) ((hq (a.val+2) (by omega)).mpr h)
      rcases eq_or_lt_of_le hab with h | hlt
      · -- singleton run
        have h3 : a.val = 0 ∨ a.val = n := by
          by_contra hc
          push_neg at hc
          have hleft : (a.val - 1) % 3 = 1 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          have hright : (a.val + 1) % 3 = 1 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        rcases h3 with h3 | h3
        · -- a = 0 : witness 0
          refine ⟨0, ⟨by omega, by omega, ?_⟩, ?_⟩
          · rw [hp 0 (by omega)]; try omega
          · intro j hj; omega
        · -- a = n : witness n
          refine ⟨n, ⟨by omega, by omega, ?_⟩, ?_⟩
          · rw [hp n (by omega)]; try omega
          · intro j hj; omega
      · -- pair run
        have hba : b.val = a.val + 1 := by omega
        by_cases htail : b.val ≤ n - 1
        · -- interior pair
          have hR : ∀ j, a.val ≤ j → j ≤ b.val → (¬ P n j ↔ j % 3 ≠ 2) := by
            intro j h1 h2
            rw [hp j (by omega)]
            try omega
          have hpure := pair_lemma 1 2 (by norm_num) (by norm_num) (by norm_num) a.val b.val hba
            (fun j h1 h2 => by
              have := hzN j h1 h2
              rw [hq j (by omega)] at this
              omega)
          obtain ⟨j0, ⟨j1,j2,j3⟩, hu⟩ := hpure
          refine ⟨j0, ⟨j1, j2, (hR j0 j1 j2).mpr j3⟩, ?_⟩
          intro j hj
          exact hu j ⟨hj.1, hj.2.1, (hR j hj.1 hj.2.1).mp hj.2.2⟩
        · -- b = n, a = n-1 : Q (n-1) holds since (n-1) % 3 = 1
          have hbn : b.val = n := by omega
          exfalso
          have h1 : (n - 1) % 3 = 1 := by omega
          exact hzN (n-1) (by omega) (by omega) ((hq (n-1) (by omega)).mpr h1)
    exact unique_fin hb key
-- ============ case n % 12 = 6 ============
lemma case6 (n : ℕ) (h10 : 10 ≤ n) (hn : n % 12 = 6) : Aim n := by
  have hq : ∀ j : ℕ, j ≤ n → (Q n j ↔ j % 3 = 0) := by
    intro j hj
    have hm : (n+1) % 12 = 7 := by omega
    have hφ : (299637269399378450 >>> (5 * ((n+1) % 12))) &&& 3 = 0 := by rw [hm]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 2) = false := by rw [hm]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 3) = false := by rw [hm]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 4) = true := by rw [hm]; decide
    unfold Q Pat
    rw [hφ, h2, h3, h4]
    simp
    omega
  have hp : ∀ j : ℕ, j ≤ n → (P n j ↔ j % 3 = 1) := by
    intro j hj
    have hm : (n+1) % 12 = 7 := by omega
    have hn12 : n % 12 = 6 := hn
    have hψ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 1 := by rw [hn12]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = false := by rw [hn12]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = true := by rw [hn12]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
    have hd : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 3) = false := by rw [hm]; decide
    have hd2 : (216525349815715412 >>> (5 * ((n+1) % 12))) &&& 3 = 1 := by rw [hm]; decide
    have hd3 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 2) = true := by rw [hm]; decide
    have hd4 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 4) = true := by rw [hm]; decide
    unfold P Pat
    rw [hψ, h2, h3, h4, hd, hd2, hd3, hd4]
    simp
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hq i.val (by omega), hq j.val (by omega)]
    omega
  · intro j hQ
    rw [hp j.val (by omega)]
    have h2 := (hq j.val (by omega)).mp hQ
    omega
  · intro a b hab hz hl hr
    have hb : b.val ≤ n := by omega
    have hzN : ∀ j, a.val ≤ j → j ≤ b.val → ¬ Q n j := fun j h1 h2 => hz ⟨j, by omega⟩ h1 h2
    have hlN : ∀ j, j + 1 = a.val → j ≤ n → Q n j := fun j h1 h2 => hl ⟨j, by omega⟩ h1
    have hrN : ∀ j, j = b.val + 1 → j ≤ n → Q n j := fun j h1 h2 => hr ⟨j, by omega⟩ h1
    have key : ∃! j : ℕ, a.val ≤ j ∧ j ≤ b.val ∧ ¬ P n j := by
      have hb1 : b.val ≤ a.val + 1 := by
        by_contra hcon
        push_neg at hcon
        have h3 : a.val % 3 = 0 ∨ (a.val+1) % 3 = 0 ∨ (a.val+2) % 3 = 0 := by omega
        rcases h3 with h | h | h
        · exact hzN a.val le_rfl (by omega) ((hq a.val (by omega)).mpr h)
        · exact hzN (a.val+1) (by omega) (by omega) ((hq (a.val+1) (by omega)).mpr h)
        · exact hzN (a.val+2) (by omega) (by omega) ((hq (a.val+2) (by omega)).mpr h)
      rcases eq_or_lt_of_le hab with h | hlt
      · -- singleton run
        have h3 : a.val = 0 ∨ a.val = n := by
          by_contra hc
          push_neg at hc
          have hleft : (a.val - 1) % 3 = 0 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          have hright : (a.val + 1) % 3 = 0 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        rcases h3 with h3 | h3
        · -- a = 0 : contradiction from right neighbour
          exfalso
          have hright : (a.val + 1) % 3 = 0 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        · -- a = n : contradiction from left neighbour
          exfalso
          have hleft : (a.val - 1) % 3 = 0 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          omega
      · -- pair run
        have hba : b.val = a.val + 1 := by omega
        have hR : ∀ j, a.val ≤ j → j ≤ b.val → (¬ P n j ↔ j % 3 ≠ 1) := by
          intro j h1 h2
          rw [hp j (by omega)]
          try omega
        have hpure := pair_lemma 0 1 (by norm_num) (by norm_num) (by norm_num) a.val b.val hba
          (fun j h1 h2 => by
            have := hzN j h1 h2
            rw [hq j (by omega)] at this
            omega)
        obtain ⟨j0, ⟨j1,j2,j3⟩, hu⟩ := hpure
        refine ⟨j0, ⟨j1, j2, (hR j0 j1 j2).mpr j3⟩, ?_⟩
        intro j hj
        exact hu j ⟨hj.1, hj.2.1, (hR j hj.1 hj.2.1).mp hj.2.2⟩
    exact unique_fin hb key
-- ============ case n % 12 = 7 ============
lemma case7 (n : ℕ) (h10 : 10 ≤ n) (hn : n % 12 = 7) : Aim n := by
  have hq : ∀ j : ℕ, j ≤ n → (Q n j ↔ j % 3 = 2) := by
    intro j hj
    have hm : (n+1) % 12 = 8 := by omega
    have hφ : (299637269399378450 >>> (5 * ((n+1) % 12))) &&& 3 = 2 := by rw [hm]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 2) = true := by rw [hm]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 3) = false := by rw [hm]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold Q Pat
    rw [hφ, h2, h3, h4]
    simp
    omega
  have hp : ∀ j : ℕ, j ≤ n → (P n j ↔ j % 3 = 0) := by
    intro j hj
    have hm : (n+1) % 12 = 8 := by omega
    have hn12 : n % 12 = 7 := hn
    have hψ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 0 := by rw [hn12]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = false := by rw [hn12]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = false := by rw [hn12]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = true := by rw [hn12]; decide
    have hd : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 3) = false := by rw [hm]; decide
    have hd2 : (216525349815715412 >>> (5 * ((n+1) % 12))) &&& 3 = 0 := by rw [hm]; decide
    have hd3 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 2) = false := by rw [hm]; decide
    have hd4 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold P Pat
    rw [hψ, h2, h3, h4, hd, hd2, hd3, hd4]
    simp
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hq i.val (by omega), hq j.val (by omega)]
    omega
  · intro j hQ
    rw [hp j.val (by omega)]
    have h2 := (hq j.val (by omega)).mp hQ
    omega
  · intro a b hab hz hl hr
    have hb : b.val ≤ n := by omega
    have hzN : ∀ j, a.val ≤ j → j ≤ b.val → ¬ Q n j := fun j h1 h2 => hz ⟨j, by omega⟩ h1 h2
    have hlN : ∀ j, j + 1 = a.val → j ≤ n → Q n j := fun j h1 h2 => hl ⟨j, by omega⟩ h1
    have hrN : ∀ j, j = b.val + 1 → j ≤ n → Q n j := fun j h1 h2 => hr ⟨j, by omega⟩ h1
    have key : ∃! j : ℕ, a.val ≤ j ∧ j ≤ b.val ∧ ¬ P n j := by
      have hb1 : b.val ≤ a.val + 1 := by
        by_contra hcon
        push_neg at hcon
        have h3 : a.val % 3 = 2 ∨ (a.val+1) % 3 = 2 ∨ (a.val+2) % 3 = 2 := by omega
        rcases h3 with h | h | h
        · exact hzN a.val le_rfl (by omega) ((hq a.val (by omega)).mpr h)
        · exact hzN (a.val+1) (by omega) (by omega) ((hq (a.val+1) (by omega)).mpr h)
        · exact hzN (a.val+2) (by omega) (by omega) ((hq (a.val+2) (by omega)).mpr h)
      rcases eq_or_lt_of_le hab with h | hlt
      · -- singleton run
        have h3 : a.val = 0 ∨ a.val = n := by
          by_contra hc
          push_neg at hc
          have hleft : (a.val - 1) % 3 = 2 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          have hright : (a.val + 1) % 3 = 2 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        rcases h3 with h3 | h3
        · -- a = 0 : contradiction from right neighbour
          exfalso
          have hright : (a.val + 1) % 3 = 2 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        · -- a = n : contradiction from left neighbour
          exfalso
          have hleft : (a.val - 1) % 3 = 2 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          omega
      · -- pair run
        have hba : b.val = a.val + 1 := by omega
        have hR : ∀ j, a.val ≤ j → j ≤ b.val → (¬ P n j ↔ j % 3 ≠ 0) := by
          intro j h1 h2
          rw [hp j (by omega)]
          try omega
        have hpure := pair_lemma 2 0 (by norm_num) (by norm_num) (by norm_num) a.val b.val hba
          (fun j h1 h2 => by
            have := hzN j h1 h2
            rw [hq j (by omega)] at this
            omega)
        obtain ⟨j0, ⟨j1,j2,j3⟩, hu⟩ := hpure
        refine ⟨j0, ⟨j1, j2, (hR j0 j1 j2).mpr j3⟩, ?_⟩
        intro j hj
        exact hu j ⟨hj.1, hj.2.1, (hR j hj.1 hj.2.1).mp hj.2.2⟩
    exact unique_fin hb key
-- ============ case n % 12 = 8 ============
lemma case8 (n : ℕ) (h10 : 10 ≤ n) (hn : n % 12 = 8) : Aim n := by
  have hq : ∀ j : ℕ, j ≤ n → (Q n j ↔ j % 3 = 0) := by
    intro j hj
    have hm : (n+1) % 12 = 9 := by omega
    have hφ : (299637269399378450 >>> (5 * ((n+1) % 12))) &&& 3 = 0 := by rw [hm]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 2) = true := by rw [hm]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 3) = false := by rw [hm]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold Q Pat
    rw [hφ, h2, h3, h4]
    simp
    omega
  have hp : ∀ j : ℕ, j ≤ n → (P n j ↔ j % 3 = 2) := by
    intro j hj
    have hm : (n+1) % 12 = 9 := by omega
    have hn12 : n % 12 = 8 := hn
    have hψ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 2 := by rw [hn12]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true := by rw [hn12]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = false := by rw [hn12]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
    have hd : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 3) = true := by rw [hm]; decide
    have hd2 : (216525349815715412 >>> (5 * ((n+1) % 12))) &&& 3 = 2 := by rw [hm]; decide
    have hd3 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 2) = false := by rw [hm]; decide
    have hd4 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold P Pat
    rw [hψ, h2, h3, h4, hd, hd2, hd3, hd4]
    simp
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hq i.val (by omega), hq j.val (by omega)]
    omega
  · intro j hQ
    rw [hp j.val (by omega)]
    have h2 := (hq j.val (by omega)).mp hQ
    omega
  · intro a b hab hz hl hr
    have hb : b.val ≤ n := by omega
    have hzN : ∀ j, a.val ≤ j → j ≤ b.val → ¬ Q n j := fun j h1 h2 => hz ⟨j, by omega⟩ h1 h2
    have hlN : ∀ j, j + 1 = a.val → j ≤ n → Q n j := fun j h1 h2 => hl ⟨j, by omega⟩ h1
    have hrN : ∀ j, j = b.val + 1 → j ≤ n → Q n j := fun j h1 h2 => hr ⟨j, by omega⟩ h1
    have key : ∃! j : ℕ, a.val ≤ j ∧ j ≤ b.val ∧ ¬ P n j := by
      have hb1 : b.val ≤ a.val + 1 := by
        by_contra hcon
        push_neg at hcon
        have h3 : a.val % 3 = 0 ∨ (a.val+1) % 3 = 0 ∨ (a.val+2) % 3 = 0 := by omega
        rcases h3 with h | h | h
        · exact hzN a.val le_rfl (by omega) ((hq a.val (by omega)).mpr h)
        · exact hzN (a.val+1) (by omega) (by omega) ((hq (a.val+1) (by omega)).mpr h)
        · exact hzN (a.val+2) (by omega) (by omega) ((hq (a.val+2) (by omega)).mpr h)
      rcases eq_or_lt_of_le hab with h | hlt
      · -- singleton run
        have h3 : a.val = 0 ∨ a.val = n := by
          by_contra hc
          push_neg at hc
          have hleft : (a.val - 1) % 3 = 0 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          have hright : (a.val + 1) % 3 = 0 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        rcases h3 with h3 | h3
        · -- a = 0 : contradiction from right neighbour
          exfalso
          have hright : (a.val + 1) % 3 = 0 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        · -- a = n : contradiction from left neighbour
          exfalso
          have hleft : (a.val - 1) % 3 = 0 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          omega
      · -- pair run
        have hba : b.val = a.val + 1 := by omega
        have hR : ∀ j, a.val ≤ j → j ≤ b.val → (¬ P n j ↔ j % 3 ≠ 2) := by
          intro j h1 h2
          rw [hp j (by omega)]
          try omega
        have hpure := pair_lemma 0 2 (by norm_num) (by norm_num) (by norm_num) a.val b.val hba
          (fun j h1 h2 => by
            have := hzN j h1 h2
            rw [hq j (by omega)] at this
            omega)
        obtain ⟨j0, ⟨j1,j2,j3⟩, hu⟩ := hpure
        refine ⟨j0, ⟨j1, j2, (hR j0 j1 j2).mpr j3⟩, ?_⟩
        intro j hj
        exact hu j ⟨hj.1, hj.2.1, (hR j hj.1 hj.2.1).mp hj.2.2⟩
    exact unique_fin hb key
-- ============ case n % 12 = 9 ============
lemma case9 (n : ℕ) (h10 : 10 ≤ n) (hn : n % 12 = 9) : Aim n := by
  have hq : ∀ j : ℕ, j ≤ n → (Q n j ↔ j % 3 = 2) := by
    intro j hj
    have hm : (n+1) % 12 = 10 := by omega
    have hφ : (299637269399378450 >>> (5 * ((n+1) % 12))) &&& 3 = 2 := by rw [hm]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 2) = false := by rw [hm]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 3) = true := by rw [hm]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold Q Pat
    rw [hφ, h2, h3, h4]
    simp
    omega
  have hp : ∀ j : ℕ, j ≤ n → (P n j ↔ j % 3 = 0 ∧ j ≠ n) := by
    intro j hj
    have hm : (n+1) % 12 = 10 := by omega
    have hn12 : n % 12 = 9 := hn
    have hψ : (299637269399378450 >>> (5 * (n % 12))) &&& 3 = 0 := by rw [hn12]; decide
    have h2 : Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true := by rw [hn12]; decide
    have h3 : Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = false := by rw [hn12]; decide
    have h4 : Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = false := by rw [hn12]; decide
    have hd : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 3) = false := by rw [hm]; decide
    have hd2 : (216525349815715412 >>> (5 * ((n+1) % 12))) &&& 3 = 0 := by rw [hm]; decide
    have hd3 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 2) = false := by rw [hm]; decide
    have hd4 : Nat.testBit 216525349815715412 (5 * ((n+1) % 12) + 4) = false := by rw [hm]; decide
    unfold P Pat
    rw [hψ, h2, h3, h4, hd, hd2, hd3, hd4]
    simp
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [hq i.val (by omega), hq j.val (by omega)]
    omega
  · intro j hQ
    rw [hp j.val (by omega)]
    have h2 := (hq j.val (by omega)).mp hQ
    omega
  · intro a b hab hz hl hr
    have hb : b.val ≤ n := by omega
    have hzN : ∀ j, a.val ≤ j → j ≤ b.val → ¬ Q n j := fun j h1 h2 => hz ⟨j, by omega⟩ h1 h2
    have hlN : ∀ j, j + 1 = a.val → j ≤ n → Q n j := fun j h1 h2 => hl ⟨j, by omega⟩ h1
    have hrN : ∀ j, j = b.val + 1 → j ≤ n → Q n j := fun j h1 h2 => hr ⟨j, by omega⟩ h1
    have key : ∃! j : ℕ, a.val ≤ j ∧ j ≤ b.val ∧ ¬ P n j := by
      have hb1 : b.val ≤ a.val + 1 := by
        by_contra hcon
        push_neg at hcon
        have h3 : a.val % 3 = 2 ∨ (a.val+1) % 3 = 2 ∨ (a.val+2) % 3 = 2 := by omega
        rcases h3 with h | h | h
        · exact hzN a.val le_rfl (by omega) ((hq a.val (by omega)).mpr h)
        · exact hzN (a.val+1) (by omega) (by omega) ((hq (a.val+1) (by omega)).mpr h)
        · exact hzN (a.val+2) (by omega) (by omega) ((hq (a.val+2) (by omega)).mpr h)
      rcases eq_or_lt_of_le hab with h | hlt
      · -- singleton run
        have h3 : a.val = 0 ∨ a.val = n := by
          by_contra hc
          push_neg at hc
          have hleft : (a.val - 1) % 3 = 2 := by
            have := hlN (a.val - 1) (by omega) (by omega)
            exact (hq (a.val - 1) (by omega)).mp this
          have hright : (a.val + 1) % 3 = 2 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        rcases h3 with h3 | h3
        · -- a = 0 : right neighbour 1 has 1 % 3 = 2, contradiction
          exfalso
          have hright : (a.val + 1) % 3 = 2 := by
            have := hrN (a.val + 1) (by omega) (by omega)
            exact (hq (a.val + 1) (by omega)).mp this
          omega
        · -- a = n : witness n
          refine ⟨n, ⟨by omega, by omega, ?_⟩, ?_⟩
          · rw [hp n (by omega)]; try omega
          · intro j hj; omega
      · -- pair run
        have hba : b.val = a.val + 1 := by omega
        by_cases htail : b.val ≤ n - 1
        · -- interior pair
          have hR : ∀ j, a.val ≤ j → j ≤ b.val → (¬ P n j ↔ j % 3 ≠ 0) := by
            intro j h1 h2
            rw [hp j (by omega)]
            try omega
          have hpure := pair_lemma 2 0 (by norm_num) (by norm_num) (by norm_num) a.val b.val hba
            (fun j h1 h2 => by
              have := hzN j h1 h2
              rw [hq j (by omega)] at this
              omega)
          obtain ⟨j0, ⟨j1,j2,j3⟩, hu⟩ := hpure
          refine ⟨j0, ⟨j1, j2, (hR j0 j1 j2).mpr j3⟩, ?_⟩
          intro j hj
          exact hu j ⟨hj.1, hj.2.1, (hR j hj.1 hj.2.1).mp hj.2.2⟩
        · -- b = n, a = n-1 : Q (n-1) holds since (n-1) % 3 = 2
          have hbn : b.val = n := by omega
          exfalso
          have h1 : (n - 1) % 3 = 2 := by omega
          exact hzN (n-1) (by omega) (by omega) ((hq (n-1) (by omega)).mpr h1)
    exact unique_fin hb key

end Submission.Obl.row_state_second

theorem Submission.row_state_second : ∀ (n : ℕ), 10 ≤ n → 4 ≤ n % 12 → n % 12 ≤ 9 → (∀ (i j : Fin (n + 1)), j.val = i.val + 1 → ¬(((i.val + 3 < (n + 1) ∧ i.val % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (i.val + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ (i.val + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ (i.val + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true)) ∧ ((j.val + 3 < (n + 1) ∧ j.val % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (j.val + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ (j.val + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ (j.val + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true)))) ∧ (∀ (j : Fin (n + 1)), ((j.val + 3 < (n + 1) ∧ j.val % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (j.val + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ (j.val + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ (j.val + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true)) → ¬((j.val < n ∧ ((j.val + 3 < n ∧ j.val % 3 = ((299637269399378450 >>> (5 * (n % 12))) &&& 3)) ∨ (j.val + 3 = n ∧ Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true) ∨ (j.val + 2 = n ∧ Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = true) ∨ (j.val + 1 = n ∧ Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = true))) ∨ (j.val = n ∧ (((n - 1) + 3 < (n + 1) ∧ (n - 1) % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((n - 1) + 3 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ ((n - 1) + 2 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ ((n - 1) + 1 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true))))) ∧ (∀ (a b : Fin (n + 1)), a.val ≤ b.val → (∀ (j : Fin (n + 1)), a.val ≤ j.val → j.val ≤ b.val → ¬((j.val + 3 < (n + 1) ∧ j.val % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (j.val + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ (j.val + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ (j.val + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → (∀ (j : Fin (n + 1)), j.val + 1 = a.val → ((j.val + 3 < (n + 1) ∧ j.val % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (j.val + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ (j.val + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ (j.val + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → (∀ (j : Fin (n + 1)), j.val = b.val + 1 → ((j.val + 3 < (n + 1) ∧ j.val % 3 = ((299637269399378450 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ (j.val + 3 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 2) = true) ∨ (j.val + 2 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 3) = true) ∨ (j.val + 1 = (n + 1) ∧ Nat.testBit 299637269399378450 (5 * ((n + 1) % 12) + 4) = true))) → ∃! (j : Fin (n + 1)), a.val ≤ j.val ∧ j.val ≤ b.val ∧ ¬((j.val < n ∧ ((j.val + 3 < n ∧ j.val % 3 = ((299637269399378450 >>> (5 * (n % 12))) &&& 3)) ∨ (j.val + 3 = n ∧ Nat.testBit 299637269399378450 (5 * (n % 12) + 2) = true) ∨ (j.val + 2 = n ∧ Nat.testBit 299637269399378450 (5 * (n % 12) + 3) = true) ∨ (j.val + 1 = n ∧ Nat.testBit 299637269399378450 (5 * (n % 12) + 4) = true))) ∨ (j.val = n ∧ (((n - 1) + 3 < (n + 1) ∧ (n - 1) % 3 = ((216525349815715412 >>> (5 * ((n + 1) % 12))) &&& 3)) ∨ ((n - 1) + 3 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 2) = true) ∨ ((n - 1) + 2 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 3) = true) ∨ ((n - 1) + 1 = (n + 1) ∧ Nat.testBit 216525349815715412 (5 * ((n + 1) % 12) + 4) = true))))) := by
  intro n h10 h4 h9
  have h6 : n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 := by omega
  rcases h6 with h | h | h | h | h | h
  · exact Submission.Obl.row_state_second.case4 n h10 h
  · exact Submission.Obl.row_state_second.case5 n h10 h
  · exact Submission.Obl.row_state_second.case6 n h10 h
  · exact Submission.Obl.row_state_second.case7 n h10 h
  · exact Submission.Obl.row_state_second.case8 n h10 h
  · exact Submission.Obl.row_state_second.case9 n h10 h
