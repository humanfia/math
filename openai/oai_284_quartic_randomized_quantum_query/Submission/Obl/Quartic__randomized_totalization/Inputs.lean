import Submission.Obl.Quartic__randomized_totalization.FiniteLaw
import Submission.Obl.Quartic__randomized_totalization.Tree

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

abbrev BitIndex (m r b N S : ℕ) :=
  (Fin m × Fin m) ⊕ ((Fin m × Fin r × Fin N) ⊕
    (Fin m × (Fin r → Bool) × ((Fin m × Fin b) ⊕ (Fin r × Fin S))))

variable {m r b N S : ℕ}

abbrev flag (i j : Fin m) : BitIndex m r b N S := Sum.inl (i, j)
abbrev address (i : Fin m) (h : Fin r) (j : Fin N) : BitIndex m r b N S := Sum.inr (Sum.inl (i, h, j))
abbrev cell (i : Fin m) (s : Fin r → Bool) (v : (Fin m × Fin b) ⊕ (Fin r × Fin S)) :
    BitIndex m r b N S := Sum.inr (Sum.inr (i, s, v))

def Winner (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin b → Bool) ≃ Fin m) (x : BitIndex m r b N S → Bool)
    (i : Fin m) (s : Fin r → Bool) : Prop :=
  (∀ j, x (flag i j) = true) ∧
  (∀ h, P (fun j => x (address i h j)) = some (s h) ∧
    (fun g => x (cell i s (Sum.inr (h, g)))) = E (fun j => x (address i h j))) ∧
  (∀ j, j ≠ i → x (flag j (decode (fun b => x (cell i s (Sum.inl (j, b)))))) = false)

noncomputable def totalFunction (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin b → Bool) ≃ Fin m)
    (x : BitIndex m r b N S → Bool) : Bool :=
  @decide (∃ i s, Winner P E decode x i s) (Classical.propDecidable _)

def answer (P : (Fin N → Bool) → Option Bool) (a : Fin N → Bool) : Bool := (P a).getD false

def trueAddress (P : (Fin N → Bool) → Option Bool)
    (A : Fin m → Fin r → Fin N → Bool) (i : Fin m) : Fin r → Bool :=
  fun h => answer P (A i h)

def dummy (Z : Fin m → Fin m) (A : Fin m → Fin r → Fin N → Bool) : BitIndex m r b N S → Bool
  | .inl (i, j) => decide (j ≠ Z i)
  | .inr (.inl (i, h, j)) => A i h j
  | .inr (.inr _) => false

def planted (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin b → Bool) ≃ Fin m) (Z : Fin m → Fin m)
    (A : Fin m → Fin r → Fin N → Bool) (I : Fin m) : BitIndex m r b N S → Bool
  | .inl (i, j) => if i = I then true else decide (j ≠ Z i)
  | .inr (.inl (i, h, j)) => A i h j
  | .inr (.inr (i, s, v)) =>
      if i = I ∧ s = trueAddress P A I then
        match v with
        | .inl (j, k) => decode.symm (Z j) k
        | .inr (h, g) => E (A I h) g
      else false

@[simp] theorem dummy_flag (Z : Fin m → Fin m) (A : Fin m → Fin r → Fin N → Bool)
    (i j : Fin m) : dummy (b := b) (S := S) Z A (flag i j) = decide (j ≠ Z i) := rfl

@[simp] theorem dummy_address (Z : Fin m → Fin m) (A : Fin m → Fin r → Fin N → Bool)
    (i : Fin m) (h : Fin r) (j : Fin N) :
    dummy (b := b) (S := S) Z A (address i h j) = A i h j := rfl

@[simp] theorem dummy_cell (Z : Fin m → Fin m) (A : Fin m → Fin r → Fin N → Bool)
    (i : Fin m) (s : Fin r → Bool) (v : (Fin m × Fin b) ⊕ (Fin r × Fin S)) :
    dummy Z A (cell i s v) = false := rfl

@[simp] theorem total_dummy (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin b → Bool) ≃ Fin m)
    (Z : Fin m → Fin m) (A : Fin m → Fin r → Fin N → Bool) :
    totalFunction P E decode (dummy Z A) = false := by
  classical
  simp only [totalFunction, decide_eq_false_iff_not, not_exists]
  intro i s hw
  have h := hw.1 (Z i)
  simp at h

theorem option_answer {P : (Fin N → Bool) → Option Bool} {a : Fin N → Bool}
    (h : P a ≠ none) : P a = some (answer P a) := by
  unfold answer
  cases hv : P a with
  | none => exact (h hv).elim
  | some v => rfl

@[simp] theorem total_planted (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin b → Bool) ≃ Fin m)
    (Z : Fin m → Fin m) (A : Fin m → Fin r → Fin N → Bool) (I : Fin m)
    (hdom : ∀ h, P (A I h) ≠ none) :
    totalFunction P E decode (planted P E decode Z A I) = true := by
  classical
  apply @decide_eq_true _ (Classical.propDecidable _)
  refine ⟨I, trueAddress P A I, ?_, ?_, ?_⟩
  · intro j
    simp [planted]
  · intro h
    constructor
    · simpa [planted, trueAddress] using option_answer (hdom h)
    · funext g
      simp [planted]
  · intro j hj
    simp [planted, hj]

/-- The coupling changes only the erased zero and the true-address cell. -/
theorem dummy_planted_agree (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin b → Bool) ≃ Fin m)
    (Z : Fin m → Fin m) (A : Fin m → Fin r → Fin N → Bool) (I : Fin m)
    (q : BitIndex m r b N S) (hz : q ≠ flag I (Z I))
    (hc : ∀ v, q ≠ cell I (trueAddress P A I) v) :
    dummy Z A q = planted P E decode Z A I q := by
  classical
  rcases q with ⟨i, j⟩ | (⟨i, h, j⟩ | ⟨i, s, v⟩)
  · by_cases hi : i = I
    · subst i
      have hj : j ≠ Z I := by simpa using hz
      simp [dummy, planted, hj]
    · simp [dummy, planted, hi]
  · rfl
  · have hn : ¬ (i = I ∧ s = trueAddress P A I) := by
      rintro ⟨rfl, rfl⟩
      exact hc v rfl
    simp [dummy, planted, hn]

/-- Resampling one hidden zero changes just two flags in that column. -/
theorem dummy_resample_agree (Z : Fin m → Fin m)
    (A : Fin m → Fin r → Fin N → Bool) (i j : Fin m) (q : BitIndex m r b N S)
    (h1 : q ≠ flag i (Z i)) (h2 : q ≠ flag i j) :
    dummy Z A q = dummy (Function.update Z i j) A q := by
  classical
  rcases q with ⟨k, l⟩ | (⟨k, h, l⟩ | ⟨k, s, v⟩)
  · by_cases hk : k = i
    · subst k
      have hl1 : l ≠ Z i := by simpa using h1
      have hl2 : l ≠ j := by simpa using h2
      simp [dummy, hl1, hl2]
    · simp [dummy, hk]
  · rfl
  · rfl

end Submission.Obl.Quartic__randomized_totalization
