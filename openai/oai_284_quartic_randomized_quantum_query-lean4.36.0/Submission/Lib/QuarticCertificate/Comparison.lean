/-
Adapted from: here:o004
-/

import Submission.Lib.QuarticCertificate.Definitions

set_option autoImplicit false

noncomputable section

namespace Submission.Lib.QuarticCertificate

def disqualifies {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (x : BitIndex m r l N S → Bool) (i : Fin m) (s : Fin r → Bool)
    (j : Fin m) : Bool :=
  !(x (flagIndex j (pointer decode x i s j)))

/-- The symmetric unordered-pair comparison used in the paper. -/
def compareLeft {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (x : BitIndex m r l N S → Bool) (i : Fin m) (s : Fin r → Bool)
    (j : Fin m) (u : Fin r → Bool) : Bool :=
  if i = j then false else
    if disqualifies decode x i s j = disqualifies decode x j u i then
      decide (i < j)
    else disqualifies decode x i s j

theorem compareLeft_self {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (x : BitIndex m r l N S → Bool) (i : Fin m) (s u : Fin r → Bool) :
    compareLeft decode x i s i u = false := by
  simp [compareLeft]

theorem compareLeft_swap {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (x : BitIndex m r l N S → Bool) (i : Fin m) (s : Fin r → Bool)
    (j : Fin m) (u : Fin r → Bool) (hij : i ≠ j) :
    compareLeft decode x j u i s = !compareLeft decode x i s j u := by
  have hord : decide (j < i) = !decide (i < j) := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [hlt, not_lt_of_ge hlt.le]
    · simp [hgt, not_lt_of_ge hgt.le]
  cases hi : disqualifies decode x i s j <;>
    cases hj : disqualifies decode x j u i <;>
    simp [compareLeft, hij, Ne.symm hij, hi, hj, hord]

theorem winner_disqualifies {m r l N S : ℕ}
    {P : (Fin N → Bool) → Option Bool} {E : (Fin N → Bool) → Fin S → Bool}
    {decode : (Fin l → Bool) ≃ Fin m} {x : BitIndex m r l N S → Bool}
    {i : Fin m} {s : Fin r → Bool} (hi : WinsAt P E decode x i s)
    (j : Fin m) (hji : j ≠ i) : disqualifies decode x i s j = true := by
  simp [disqualifies, hi.2.2 j hji]

theorem winner_not_disqualified {m r l N S : ℕ}
    {P : (Fin N → Bool) → Option Bool} {E : (Fin N → Bool) → Fin S → Bool}
    {decode : (Fin l → Bool) ≃ Fin m} {x : BitIndex m r l N S → Bool}
    {i : Fin m} {s : Fin r → Bool} (hi : WinsAt P E decode x i s)
    (j : Fin m) (u : Fin r → Bool) : disqualifies decode x j u i = false := by
  simp [disqualifies, hi.1]

theorem winner_compareLeft {m r l N S : ℕ}
    {P : (Fin N → Bool) → Option Bool} {E : (Fin N → Bool) → Fin S → Bool}
    {decode : (Fin l → Bool) ≃ Fin m} {x : BitIndex m r l N S → Bool}
    {i : Fin m} {s : Fin r → Bool} (hi : WinsAt P E decode x i s)
    (j : Fin m) (hji : j ≠ i) (u : Fin r → Bool) :
    compareLeft decode x i s j u = true := by
  simp [compareLeft, Ne.symm hji, winner_disqualifies hi j hji,
    winner_not_disqualified hi j u]

/-- Classical distribution of the retained address registers after decoding. -/
def comparisonProbability {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (x : BitIndex m r l N S → Bool) (p : Fin m → (Fin r → Bool) → ℝ)
    (i j : Fin m) : ℝ :=
  ∑ s, ∑ u, if compareLeft decode x i s j u then p i s * p j u else 0

theorem comparisonProbability_self {m r l N S : ℕ}
    (decode : (Fin l → Bool) ≃ Fin m) (x : BitIndex m r l N S → Bool)
    (p : Fin m → (Fin r → Bool) → ℝ) (i : Fin m) :
    comparisonProbability decode x p i i = 0 := by
  simp [comparisonProbability, compareLeft_self]

theorem comparisonProbability_complement {m r l N S : ℕ}
    (decode : (Fin l → Bool) ≃ Fin m) (x : BitIndex m r l N S → Bool)
    (p : Fin m → (Fin r → Bool) → ℝ) (hp : ∀ i, ∑ s, p i s = 1)
    (i j : Fin m) (hij : i ≠ j) :
    comparisonProbability decode x p i j + comparisonProbability decode x p j i = 1 := by
  unfold comparisonProbability
  rw [Finset.sum_comm (f := fun s u =>
    if compareLeft decode x j s i u then p j s * p i u else 0)]
  simp_rw [compareLeft_swap _ _ _ _ _ _ hij, mul_comm (p j _) (p i _)]
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have hsum : ∀ s u,
      (if compareLeft decode x i s j u then p i s * p j u else 0) +
      (if !compareLeft decode x i s j u then p i s * p j u else 0) = p i s * p j u := by
    intro s u
    cases compareLeft decode x i s j u <;> simp
  simp_rw [hsum, ← Finset.mul_sum, hp, mul_one, hp]

theorem comparisonProbability_dominant {m r l N S : ℕ}
    {P : (Fin N → Bool) → Option Bool} {E : (Fin N → Bool) → Fin S → Bool}
    {decode : (Fin l → Bool) ≃ Fin m} {x : BitIndex m r l N S → Bool}
    (p : Fin m → (Fin r → Bool) → ℝ) (hp0 : ∀ i s, 0 ≤ p i s)
    (hp1 : ∀ i, ∑ s, p i s = 1) {i : Fin m} {s : Fin r → Bool}
    (hi : WinsAt P E decode x i s) (j : Fin m) (hji : j ≠ i) :
    p i s ≤ comparisonProbability decode x p i j := by
  have hterm : ∀ a b, 0 ≤
      (if compareLeft decode x i a j b then p i a * p j b else 0) := by
    intro a b
    split
    · exact mul_nonneg (hp0 i a) (hp0 j b)
    · exact le_rfl
  calc
    p i s = ∑ u, if compareLeft decode x i s j u then p i s * p j u else 0 := by
      simp only [winner_compareLeft hi j hji, if_true,
        ← Finset.mul_sum, hp1, mul_one]
    _ ≤ ∑ a, ∑ b, if compareLeft decode x i a j b then p i a * p j b else 0 :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hterm a b))
        (Finset.mem_univ s)
    _ = comparisonProbability decode x p i j := rfl

end Submission.Lib.QuarticCertificate
