import Mathlib

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Finset MeasureTheory

private def partialSum {n : ℕ} (b : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k, if k ≤ j then b k else 0

private lemma prefix_sub_before {n : ℕ} (b : Fin n → ℝ) (j : Fin n) :
    partialSum b j - (∑ k, if k < j then b k else 0) = b j := by
  have heq (k : Fin n) : (if k ≤ j then b k else 0) =
      (if k < j then b k else 0) + (if k = j then b k else 0) := by
    by_cases hlt : k < j
    · simp [hlt, hlt.le, hlt.ne]
    · by_cases he : k = j
      · simp [he]
      · have hle : ¬ k ≤ j := fun h => hlt (lt_of_le_of_ne h he)
        simp [hlt, he, hle]
  simp only [partialSum, heq, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

private lemma outgoing_sum {n : ℕ} (t : Fin n → ℝ) (j : Fin n) :
    (if j.val + 1 = n then t j else 0) +
      (∑ k : Fin n, if j.val + 1 = k.val then t j else 0) = t j := by
  by_cases h : j.val + 1 < n
  · let k : Fin n := ⟨j.val + 1, h⟩
    have heq (r : Fin n) : (j.val + 1 = r.val) ↔ r = k := by
      constructor
      · intro hr
        apply Fin.ext
        exact hr.symm
      · rintro rfl
        rfl
    simp_rw [heq]
    have hn : j.val + 1 ≠ n := by omega
    simp [hn]
  · have hn : j.val + 1 = n := by omega
    have hnone (k : Fin n) : j.val + 1 ≠ k.val := by omega
    rw [ite_eq_left hn]
    simp [hnone]

private lemma incoming_sum {n : ℕ} (b : Fin n → ℝ) (j : Fin n) :
    (∑ k : Fin n, if k.val + 1 = j.val then partialSum b k else 0) =
      ∑ r, if r < j then b r else 0 := by
  by_cases h : j.val = 0
  · have hnone (k : Fin n) : k.val + 1 ≠ j.val := by omega
    have hlt (r : Fin n) : ¬ r < j := by
      change ¬ r.val < j.val
      omega
    simp [hnone, hlt]
  · let k : Fin n := ⟨j.val - 1, by omega⟩
    have heq (r : Fin n) : (r.val + 1 = j.val) ↔ r = k := by
      constructor
      · intro hr
        apply Fin.ext
        dsimp [k]
        omega
      · rintro rfl
        dsimp [k]
        omega
    simp_rw [heq]
    rw [sum_ite_eq']
    simp only [mem_univ, ite_true, partialSum]
    apply sum_congr rfl
    intro r _
    have hr : (r ≤ k) ↔ r < j := by
      change (r.val ≤ k.val) ↔ r.val < j.val
      dsimp [k]
      omega
    simp only [hr]

private lemma adjacent_scalar_identity {n : ℕ} (b : Fin n → ℝ) (j : Fin n) :
    (if j.val + 1 = n then partialSum b j else 0) +
      (∑ k : Fin n, if j.val + 1 = k.val then partialSum b j
        else if k.val + 1 = j.val then -(partialSum b k) else 0) = b j := by
  have heq (k : Fin n) :
      (if j.val + 1 = k.val then partialSum b j
        else if k.val + 1 = j.val then -(partialSum b k) else 0) =
      (if j.val + 1 = k.val then partialSum b j else 0) -
        (if k.val + 1 = j.val then partialSum b k else 0) := by
    by_cases h₁ : j.val + 1 = k.val
    · have h₂ : k.val + 1 ≠ j.val := by omega
      simp [h₁, h₂]
    · by_cases h₂ : k.val + 1 = j.val <;> simp [h₁, h₂]
  simp_rw [heq, sum_sub_distrib]
  rw [← add_sub_assoc, outgoing_sum, incoming_sum, prefix_sub_before]

private lemma last_prefix_sum {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) :
    (∑ j : Fin n, if j.val + 1 = n then partialSum b j else 0) = ∑ j, b j := by
  let z : Fin n := ⟨n - 1, by omega⟩
  have heq (j : Fin n) : (j.val + 1 = n) ↔ j = z := by
    constructor
    · intro hj
      apply Fin.ext
      dsimp [z]
      omega
    · rintro rfl
      dsimp [z]
      omega
  simp_rw [heq]
  rw [sum_ite_eq']
  simp only [mem_univ, ite_true, partialSum]
  apply sum_congr rfl
  intro j _
  have hj : j ≤ z := by
    change j.val ≤ z.val
    dsimp [z]
    omega
  simp [hj]

noncomputable def adjacentNu {n : ℕ} (c : Fin n → ℝ)
    (τ : Fin n → Measure (ℝ × ℝ)) (j k : Fin n) : Measure (ℝ × ℝ) :=
  if j.val + 1 = k.val then ENNReal.ofReal ((c k - c j)⁻¹) • τ j
  else if k.val + 1 = j.val then ENNReal.ofReal ((c j - c k)⁻¹) • τ k else 0

noncomputable def adjacentSigma {n : ℕ}
    (τ : Fin n → Measure (ℝ × ℝ)) (j : Fin n) : Measure (ℝ × ℝ) :=
  if j.val + 1 = n then τ j else 0

lemma adjacentNu_symm {n : ℕ} (c : Fin n → ℝ)
    (τ : Fin n → Measure (ℝ × ℝ)) (j k : Fin n) :
    adjacentNu c τ j k = adjacentNu c τ k j := by
  by_cases h₁ : j.val + 1 = k.val
  · have h₂ : k.val + 1 ≠ j.val := by omega
    simp [adjacentNu, h₁, h₂]
  · by_cases h₂ : k.val + 1 = j.val <;> simp [adjacentNu, h₁, h₂]

lemma adjacentNu_diag {n : ℕ} (c : Fin n → ℝ)
    (τ : Fin n → Measure (ℝ × ℝ)) (j : Fin n) : adjacentNu c τ j j = 0 := by
  simp [adjacentNu]

lemma adjacentNu_finite {n : ℕ} (c : Fin n → ℝ)
    (τ : Fin n → Measure (ℝ × ℝ)) (Q : Set (ℝ × ℝ))
    (hτ : ∀ j, τ j Q < ⊤) (j k : Fin n) : adjacentNu c τ j k Q < ⊤ := by
  unfold adjacentNu
  split_ifs
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hτ j)
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hτ k)
  · simp

lemma adjacentSigma_finite {n : ℕ} (τ : Fin n → Measure (ℝ × ℝ))
    (Q : Set (ℝ × ℝ)) (hτ : ∀ j, τ j Q < ⊤) (j : Fin n) :
    adjacentSigma τ j Q < ⊤ := by
  unfold adjacentSigma
  split_ifs
  · exact hτ j
  · simp

private lemma adjacentNu_weighted_integral {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c)
    (τ : Fin n → Measure (ℝ × ℝ)) (φ : (ℝ × ℝ) → ℝ) (j k : Fin n) :
    (c k - c j) * (∫ q, φ q ∂adjacentNu c τ j k) =
      if j.val + 1 = k.val then (∫ q, φ q ∂τ j)
      else if k.val + 1 = j.val then -(∫ q, φ q ∂τ k) else 0 := by
  unfold adjacentNu
  split_ifs with h₁ h₂
  · have hlt : j < k := by change j.val < k.val; omega
    have hp : 0 < c k - c j := sub_pos.mpr (hc hlt)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  · have hlt : k < j := by change k.val < j.val; omega
    have hp : 0 < c j - c k := sub_pos.mpr (hc hlt)
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le), smul_eq_mul]
    calc
      (c k - c j) * ((c j - c k)⁻¹ * (∫ q, φ q ∂τ k)) =
          -((c j - c k) * ((c j - c k)⁻¹ * (∫ q, φ q ∂τ k))) := by ring
      _ = -(∫ q, φ q ∂τ k) := by
        rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  · simp

private lemma adjacentSigma_integral {n : ℕ} (τ : Fin n → Measure (ℝ × ℝ))
    (φ : (ℝ × ℝ) → ℝ) (j : Fin n) :
    (∫ q, φ q ∂adjacentSigma τ j) = if j.val + 1 = n then (∫ q, φ q ∂τ j) else 0 := by
  unfold adjacentSigma
  split_ifs <;> simp

/-- Cumulative flux measures give the node identity through adjacent clocks. -/
lemma adjacent_characteristic {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c)
    (τ : Fin n → Measure (ℝ × ℝ)) (φ : (ℝ × ℝ) → ℝ) (b : Fin n → ℝ)
    (hτ : ∀ j, (∑ k : Fin n, if k ≤ j then b k else 0) = ∫ q, φ q ∂τ j)
    (j : Fin n) :
    b j = (∫ q, φ q ∂adjacentSigma τ j) +
      ∑ k : Fin n, (c k - c j) * (∫ q, φ q ∂adjacentNu c τ j k) := by
  have ht (k : Fin n) : (∫ q, φ q ∂τ k) = partialSum b k := (hτ k).symm
  rw [adjacentSigma_integral]
  simp_rw [adjacentNu_weighted_integral c hc, ht]
  exact (adjacent_scalar_identity b j).symm

/-- The label measure is the total cumulative characteristic flux. -/
lemma adjacent_label {n : ℕ} (hn : 0 < n) (τ : Fin n → Measure (ℝ × ℝ))
    (φ : (ℝ × ℝ) → ℝ) (b : Fin n → ℝ)
    (hτ : ∀ j, (∑ k : Fin n, if k ≤ j then b k else 0) = ∫ q, φ q ∂τ j) :
    (∑ j : Fin n, ∫ q, φ q ∂adjacentSigma τ j) = ∑ j, b j := by
  have ht (k : Fin n) : (∫ q, φ q ∂τ k) = partialSum b k := (hτ k).symm
  simp_rw [adjacentSigma_integral, ht]
  exact last_prefix_sum hn b

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
