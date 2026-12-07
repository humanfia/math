import Submission.Helpers

open scoped BigOperators

namespace Submission.TorusSectors

open Helpers

/-- The parity of a finite cardinality, represented as an element of `Fin 2`. -/
def parityFin (n : ℕ) : Fin 2 :=
  ⟨n % 2, Nat.mod_lt _ (by norm_num)⟩

/-- Horizontal bonds crossing the chosen vertical seam of the torus. -/
def crossesHorizontalSeam {L : ℕ} [NeZero L] : IsingBond L → Prop
  | Sum.inl p => p.1 = -1
  | Sum.inr _ => False

/-- Vertical bonds crossing the chosen horizontal seam of the torus. -/
def crossesVerticalSeam {L : ℕ} [NeZero L] : IsingBond L → Prop
  | Sum.inl _ => False
  | Sum.inr p => p.2 = -1

instance {L : ℕ} [NeZero L] (e : IsingBond L) :
    Decidable (crossesHorizontalSeam e) := by
  cases e with
  | inl p => exact decEq p.1 (-1)
  | inr _ => exact isFalse id

instance {L : ℕ} [NeZero L] (e : IsingBond L) :
    Decidable (crossesVerticalSeam e) := by
  cases e with
  | inl _ => exact isFalse id
  | inr p => exact decEq p.2 (-1)

def horizontalParity {L : ℕ} [NeZero L] (A : Finset (IsingBond L)) : Fin 2 :=
  parityFin (A.filter crossesHorizontalSeam).card

def verticalParity {L : ℕ} [NeZero L] (A : Finset (IsingBond L)) : Fin 2 :=
  parityFin (A.filter crossesVerticalSeam).card

/-- The high-temperature polynomial in one of the four torus homology sectors. -/
noncomputable def sectorPolynomial (L : ℕ) [NeZero L]
    (a b : Fin 2) (t : ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset,
    if IsEvenSubgraph A ∧ horizontalParity A = a ∧ verticalParity A = b then
      t ^ A.card
    else 0

theorem sectorPolynomial_nonneg (L : ℕ) [NeZero L]
    (a b : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ sectorPolynomial L a b t := by
  rw [sectorPolynomial]
  apply Finset.sum_nonneg
  intro A _
  split_ifs
  · exact pow_nonneg ht _
  · exact le_rfl

/-- The unsigned even-subgraph polynomial is the sum of its four homology
sectors. -/
theorem sum_sectorPolynomial (L : ℕ) [NeZero L] (t : ℝ) :
    ∑ a : Fin 2, ∑ b : Fin 2, sectorPolynomial L a b t =
      evenSubgraphPolynomial L t := by
  classical
  rw [evenSubgraphPolynomial]
  simp only [sectorPolynomial]
  calc
    (∑ a : Fin 2, ∑ b : Fin 2,
        ∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset,
          if IsEvenSubgraph A ∧ horizontalParity A = a ∧ verticalParity A = b then
            t ^ A.card else 0) =
        ∑ a : Fin 2,
          ∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset,
            ∑ b : Fin 2,
              if IsEvenSubgraph A ∧ horizontalParity A = a ∧ verticalParity A = b then
                t ^ A.card else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = ∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset,
          ∑ a : Fin 2, ∑ b : Fin 2,
            if IsEvenSubgraph A ∧ horizontalParity A = a ∧ verticalParity A = b then
              t ^ A.card else 0 := Finset.sum_comm
    _ = ∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset,
          if IsEvenSubgraph A then t ^ A.card else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      by_cases heven : IsEvenSubgraph A
      · generalize horizontalParity A = hhorizontal
        generalize verticalParity A = hvertical
        fin_cases hhorizontal <;> fin_cases hvertical <;> simp [heven]
      · simp [heven]

/-- The four Arf-adjusted signed sector sums.  Each row negates exactly one
homology sector; their sum is twice the unsigned polynomial. -/
def signedSector (e₀₀ e₁₀ e₀₁ e₁₁ : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => -e₀₀ + e₁₀ + e₀₁ + e₁₁
  | ⟨1, _⟩ => e₀₀ - e₁₀ + e₀₁ + e₁₁
  | ⟨2, _⟩ => e₀₀ + e₁₀ - e₀₁ + e₁₁
  | ⟨3, _⟩ => e₀₀ + e₁₀ + e₀₁ - e₁₁

def maxSignedAbs (e₀₀ e₁₀ e₀₁ e₁₁ : ℝ) : ℝ :=
  max |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 0|
    (max |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 1|
      (max |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 2|
        |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 3|))

theorem abs_signedSector_le_sum
    {e₀₀ e₁₀ e₀₁ e₁₁ : ℝ}
    (h₀₀ : 0 ≤ e₀₀) (h₁₀ : 0 ≤ e₁₀)
    (h₀₁ : 0 ≤ e₀₁) (h₁₁ : 0 ≤ e₁₁)
    (i : Fin 4) :
    |signedSector e₀₀ e₁₀ e₀₁ e₁₁ i| ≤
      e₀₀ + e₁₀ + e₀₁ + e₁₁ := by
  fin_cases i <;> simp only [signedSector] <;>
    rw [abs_le] <;> constructor <;> linarith

theorem maxSignedAbs_le_sum
    {e₀₀ e₁₀ e₀₁ e₁₁ : ℝ}
    (h₀₀ : 0 ≤ e₀₀) (h₁₀ : 0 ≤ e₁₀)
    (h₀₁ : 0 ≤ e₀₁) (h₁₁ : 0 ≤ e₁₁) :
    maxSignedAbs e₀₀ e₁₀ e₀₁ e₁₁ ≤
      e₀₀ + e₁₀ + e₀₁ + e₁₁ := by
  rw [maxSignedAbs, max_le_iff, max_le_iff, max_le_iff]
  exact ⟨abs_signedSector_le_sum h₀₀ h₁₀ h₀₁ h₁₁ 0,
    abs_signedSector_le_sum h₀₀ h₁₀ h₀₁ h₁₁ 1,
    abs_signedSector_le_sum h₀₀ h₁₀ h₀₁ h₁₁ 2,
    abs_signedSector_le_sum h₀₀ h₁₀ h₀₁ h₁₁ 3⟩

theorem sum_le_two_mul_maxSignedAbs
    (e₀₀ e₁₀ e₀₁ e₁₁ : ℝ) :
    e₀₀ + e₁₀ + e₀₁ + e₁₁ ≤
      2 * maxSignedAbs e₀₀ e₁₀ e₀₁ e₁₁ := by
  have h₀ : |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 0| ≤
      maxSignedAbs e₀₀ e₁₀ e₀₁ e₁₁ := by
    simp [maxSignedAbs]
  have h₁ : |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 1| ≤
      maxSignedAbs e₀₀ e₁₀ e₀₁ e₁₁ := by
    simp [maxSignedAbs]
  have h₂ : |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 2| ≤
      maxSignedAbs e₀₀ e₁₀ e₀₁ e₁₁ := by
    simp [maxSignedAbs]
  have h₃ : |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 3| ≤
      maxSignedAbs e₀₀ e₁₀ e₀₁ e₁₁ := by
    simp [maxSignedAbs]
  have hsum :
      signedSector e₀₀ e₁₀ e₀₁ e₁₁ 0 +
          signedSector e₀₀ e₁₀ e₀₁ e₁₁ 1 +
          signedSector e₀₀ e₁₀ e₀₁ e₁₁ 2 +
          signedSector e₀₀ e₁₀ e₀₁ e₁₁ 3 =
        2 * (e₀₀ + e₁₀ + e₀₁ + e₁₁) := by
    simp [signedSector]
    ring
  calc
    e₀₀ + e₁₀ + e₀₁ + e₁₁ =
        (signedSector e₀₀ e₁₀ e₀₁ e₁₁ 0 +
          signedSector e₀₀ e₁₀ e₀₁ e₁₁ 1 +
          signedSector e₀₀ e₁₀ e₀₁ e₁₁ 2 +
          signedSector e₀₀ e₁₀ e₀₁ e₁₁ 3) / 2 := by
            rw [hsum]
            ring
    _ ≤ (|signedSector e₀₀ e₁₀ e₀₁ e₁₁ 0| +
          |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 1| +
          |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 2| +
          |signedSector e₀₀ e₁₀ e₀₁ e₁₁ 3|) / 2 := by
      linarith [le_abs_self (signedSector e₀₀ e₁₀ e₀₁ e₁₁ 0),
        le_abs_self (signedSector e₀₀ e₁₀ e₀₁ e₁₁ 1),
        le_abs_self (signedSector e₀₀ e₁₀ e₀₁ e₁₁ 2),
        le_abs_self (signedSector e₀₀ e₁₀ e₀₁ e₁₁ 3)]
    _ ≤ 2 * maxSignedAbs e₀₀ e₁₀ e₀₁ e₁₁ := by
      linarith

noncomputable def torusSignedPolynomial (L : ℕ) [NeZero L]
    (t : ℝ) (i : Fin 4) : ℝ :=
  signedSector (sectorPolynomial L 0 0 t) (sectorPolynomial L 1 0 t)
    (sectorPolynomial L 0 1 t) (sectorPolynomial L 1 1 t) i

noncomputable def maxTorusSignedAbs (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  maxSignedAbs (sectorPolynomial L 0 0 t) (sectorPolynomial L 1 0 t)
    (sectorPolynomial L 0 1 t) (sectorPolynomial L 1 1 t)

/-- For nonnegative edge weight, the unsigned polynomial and the largest of
the four signed sector polynomials have the same exponential growth rate. -/
theorem max_signed_sandwich (L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    maxTorusSignedAbs L t ≤ evenSubgraphPolynomial L t ∧
      evenSubgraphPolynomial L t ≤ 2 * maxTorusSignedAbs L t := by
  have h₀₀ := sectorPolynomial_nonneg L 0 0 ht
  have h₁₀ := sectorPolynomial_nonneg L 1 0 ht
  have h₀₁ := sectorPolynomial_nonneg L 0 1 ht
  have h₁₁ := sectorPolynomial_nonneg L 1 1 ht
  have hsum : evenSubgraphPolynomial L t =
      sectorPolynomial L 0 0 t + sectorPolynomial L 1 0 t +
        sectorPolynomial L 0 1 t + sectorPolynomial L 1 1 t := by
    rw [← sum_sectorPolynomial]
    simp only [Fin.sum_univ_two]
    ring
  rw [hsum]
  exact ⟨maxSignedAbs_le_sum h₀₀ h₁₀ h₀₁ h₁₁,
    sum_le_two_mul_maxSignedAbs _ _ _ _⟩

end Submission.TorusSectors
