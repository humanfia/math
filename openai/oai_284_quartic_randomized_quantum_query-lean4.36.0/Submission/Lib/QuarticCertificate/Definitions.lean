/-
Adapted from: here:o004
-/

import ChallengeDeps
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

noncomputable section

namespace Submission.Lib.QuarticCertificate

/-- The three parts of the explicitly addressed input: flags, decoder inputs,
and addressed cells containing pointers and transcripts. -/
abbrev BitIndex (m r l N S : ℕ) :=
  (Fin m × Fin m) ⊕
    ((Fin m × Fin r × Fin N) ⊕
      (Fin m × (Fin r → Bool) × ((Fin m × Fin l) ⊕ (Fin r × Fin S))))

def flagIndex {m r l N S : ℕ} (i j : Fin m) : BitIndex m r l N S :=
  Sum.inl (i, j)

def inputIndex {m r l N S : ℕ} (i : Fin m) (h : Fin r) (j : Fin N) :
    BitIndex m r l N S :=
  Sum.inr (Sum.inl (i, h, j))

def pointerIndex {m r l N S : ℕ} (i : Fin m) (s : Fin r → Bool)
    (j : Fin m) (b : Fin l) : BitIndex m r l N S :=
  Sum.inr (Sum.inr (i, s, Sum.inl (j, b)))

def transcriptIndex {m r l N S : ℕ} (i : Fin m) (s : Fin r → Bool)
    (h : Fin r) (g : Fin S) : BitIndex m r l N S :=
  Sum.inr (Sum.inr (i, s, Sum.inr (h, g)))

def readInput {m r l N S : ℕ}
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (j : BitIndex m r l N S) : Bool :=
  x (Fintype.equivFin (BitIndex m r l N S) j)

def columnInput {m r l N S : ℕ} (x : BitIndex m r l N S → Bool)
    (i : Fin m) (h : Fin r) : Fin N → Bool :=
  fun j => x (inputIndex i h j)

def columnTranscript {m r l N S : ℕ} (x : BitIndex m r l N S → Bool)
    (i : Fin m) (s : Fin r → Bool) (h : Fin r) : Fin S → Bool :=
  fun g => x (transcriptIndex i s h g)

def pointer {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (x : BitIndex m r l N S → Bool) (i : Fin m) (s : Fin r → Bool)
    (j : Fin m) : Fin m :=
  decode (fun b => x (pointerIndex i s j b))

/-- A winner together with its proposed address, exactly as in the frozen goal. -/
def WinsAt {m r l N S : ℕ} (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin l → Bool) ≃ Fin m)
    (x : BitIndex m r l N S → Bool) (i : Fin m) (s : Fin r → Bool) : Prop :=
  (∀ j, x (flagIndex i j) = true) ∧
    (∀ h, P (columnInput x i h) = some (s h) ∧
      columnTranscript x i s h = E (columnInput x i h)) ∧
    (∀ j, j ≠ i → x (flagIndex j (pointer decode x i s j)) = false)

noncomputable def winnerFunction {m r l N S : ℕ}
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin l → Bool) ≃ Fin m) :
    QueryComplexity.BoolFun (Fintype.card (BitIndex m r l N S)) :=
  fun x => @decide (∃ i s, WinsAt P E decode (readInput x) i s)
    (Classical.propDecidable _)

theorem winsAt_column_unique {m r l N S : ℕ}
    {P : (Fin N → Bool) → Option Bool} {E : (Fin N → Bool) → Fin S → Bool}
    {decode : (Fin l → Bool) ≃ Fin m} {x : BitIndex m r l N S → Bool}
    {i j : Fin m} {s u : Fin r → Bool}
    (hi : WinsAt P E decode x i s) (hj : WinsAt P E decode x j u) : i = j := by
  by_contra hij
  have hz := hi.2.2 j (Ne.symm hij)
  have ho := hj.1 (pointer decode x i s j)
  rw [ho] at hz
  cases hz

theorem winsAt_address_unique {m r l N S : ℕ}
    {P : (Fin N → Bool) → Option Bool} {E : (Fin N → Bool) → Fin S → Bool}
    {decode : (Fin l → Bool) ≃ Fin m} {x : BitIndex m r l N S → Bool}
    {i : Fin m} {s u : Fin r → Bool}
    (hs : WinsAt P E decode x i s) (hu : WinsAt P E decode x i u) : s = u := by
  funext h
  exact Option.some.inj ((hs.2.1 h).1.symm.trans (hu.2.1 h).1)

theorem winsAt_unique {m r l N S : ℕ}
    {P : (Fin N → Bool) → Option Bool} {E : (Fin N → Bool) → Fin S → Bool}
    {decode : (Fin l → Bool) ≃ Fin m} {x : BitIndex m r l N S → Bool}
    {i j : Fin m} {s u : Fin r → Bool}
    (hi : WinsAt P E decode x i s) (hj : WinsAt P E decode x j u) :
    i = j ∧ s = u := by
  have hij := winsAt_column_unique hi hj
  subst j
  exact ⟨rfl, winsAt_address_unique hi hj⟩

end Submission.Lib.QuarticCertificate
