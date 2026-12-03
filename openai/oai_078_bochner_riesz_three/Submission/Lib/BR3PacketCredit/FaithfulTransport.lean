/-
Adapted from: here:o044
Finite packet credit and candidate laws, developed by session x0156.
-/

import Submission.Lib.BR3PacketCredit.RootSupport

/-!
The exact frozen positive-transport hypothesis, applied to biased candidate
laws using geometric support counts. No packet mass estimates are assumed in
this finite step.
-/

namespace Submission.Lib.BR3PacketCredit

open scoped BigOperators
open Submission.Lib.BR3Transport

/-- The positive-transport hypothesis of the frozen endpoint theorem. -/
def PositiveTransport : Prop := (∀ γ κ K τ D : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 < τ → τ ≤ K → 1 ≤ D → ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 → ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A : Fin n → ℂ) (b a c : Fin m → ℝ) (r z w : Fin m → ℂ) (h : ℝ), (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 → (∀ i, μ i = ∑ j, p i j) → (∀ j, ν j = ∑ i, p i j) → (∀ i, ‖V i‖ ≤ D ∧ ‖A i‖ ≤ D) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧ c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) → (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) → (∀ i j, 0 < p i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A i + c j • V i - w j) * r j).re| ≤ e ^ (b j + t) ∧ |((A i + c j • V i - w j) * r j).im| ≤ e ^ (a j + t)) → (∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (b a : Fin k → ℝ) (r z w : Fin k → ℂ), (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) → (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ L ∧ ‖r j‖ = 1) → (∀ i j, 0 < q i j → |((V i - z j) * r j).re| ≤ e ^ b j ∧ |((V i - z j) * r j).im| ≤ e ^ a j ∧ |((A i - w j) * r j).re| ≤ e ^ b j ∧ |((A i - w j) * r j).im| ≤ e ^ a j) → (∑ i, ∑ j, q i j * ((1 + γ) * b j + (1 - γ) * a j - Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e))) ≤ h) → (∑ j, ν j * ((1 + γ) * b j + (1 - γ) * a j)) - (∑ i, ∑ j, p i j * (Real.log (p i j / (μ i * ν j)) + 2 * Real.log ((∑ k, if c k = c j then p i k else 0) / μ i))) / Real.log (1 / e) ≤ h + γ * t + κ)

/-- Geometric support counts give the faithful classical bound used in a
prepared repayment cut. The entropy of the arbitrary particle marginal
cancels from its root bound exactly. -/
theorem faithful_classical_bound (htransport : PositiveTransport)
    (gamma kappa K tau D : ℝ)
    (hgamma : 0 < gamma) (hgamma1 : gamma < 1) (hkappa : 0 < kappa)
    (htau : 0 < tau) (htauK : tau ≤ K) (hD : 1 ≤ D) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      ∀ t L : ℝ, tau ≤ t → t ≤ L → L ≤ K →
      ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (mu : Fin n → ℝ)
        (nu : Fin m → ℝ) (V A : Fin n → ℂ) (b a c : Fin m → ℝ)
        (r z w : Fin m → ℂ) (g : ℝ),
      (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
      (∀ i, mu i = ∑ j, p i j) → (∀ j, nu j = ∑ i, p i j) →
      (∀ i, ‖V i‖ ≤ D ∧ ‖A i‖ ≤ D) →
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
        c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
      (∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|) →
      (∀ i j, 0 < p i j →
        InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
        InRectangle (A i + c j • V i) (w j) (r j)
          (e ^ (b j + t)) (e ^ (a j + t))) →
      (∀ b0 a0 : ℝ, 0 ≤ b0 → b0 ≤ a0 → a0 ≤ L →
        ∀ r0 z0 w0 : ℂ, ‖r0‖ = 1 →
          ((rootCap e V A b0 a0 r0 z0 w0).card : ℝ) ≤
            (1 / e) ^ (g - apertureWeight gamma b0 a0)) →
      transportScore e (fun j => apertureWeight gamma (b j) (a j)) p mu c +
        massEntropy mu / Real.log (1 / e) ≤ g + gamma * t + kappa := by
  classical
  obtain ⟨e0, he0, htr⟩ := htransport gamma kappa K tau D
    hgamma hgamma1 hkappa htau htauK hD
  refine ⟨e0, he0, ?_⟩
  intro e he heSmall t L ht htL hLK n m p mu nu V A b a c r z w g
    hp hprob hrow hcol hbounds hshape hsep hcompat hcounts
  have he1 : e < 1 := lt_of_lt_of_le heSmall (min_le_right _ _)
  have hmusum : (∑ i, mu i) = 1 := by
    simp_rw [hrow]
    exact hprob
  have hroot := rootBound_of_cap_support mu V A he he1 hmusum hcounts
  have hrootFlat : ∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ)
      (b0 a0 : Fin k → ℝ) (r0 z0 w0 : Fin k → ℂ),
      (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = mu i) →
      (∀ j, 0 ≤ b0 j ∧ b0 j ≤ a0 j ∧ a0 j ≤ L ∧ ‖r0 j‖ = 1) →
      (∀ i j, 0 < q i j →
        |((V i - z0 j) * r0 j).re| ≤ e ^ b0 j ∧
        |((V i - z0 j) * r0 j).im| ≤ e ^ a0 j ∧
        |((A i - w0 j) * r0 j).re| ≤ e ^ b0 j ∧
        |((A i - w0 j) * r0 j).im| ≤ e ^ a0 j) →
      (∑ i, ∑ j, q i j * (apertureWeight gamma (b0 j) (a0 j) -
        Real.log (q i j / (mu i * ∑ l, q l j)) / Real.log (1 / e))) ≤
          g - massEntropy mu / Real.log (1 / e) := by
    intro k q b0 a0 r0 z0 w0 hq hqrow hqshape hqcompat
    apply hroot k q b0 a0 r0 z0 w0 hq hqrow hqshape
    intro i j hij
    obtain ⟨hv1, hv2, ha1, ha2⟩ := hqcompat i j hij
    exact ⟨⟨hv1, hv2⟩, ⟨ha1, ha2⟩⟩
  have hcompatFlat : ∀ i j, 0 < p i j →
      |((V i - z j) * r j).re| ≤ e ^ b j ∧
      |((V i - z j) * r j).im| ≤ e ^ a j ∧
      |((A i + c j • V i - w j) * r j).re| ≤ e ^ (b j + t) ∧
      |((A i + c j • V i - w j) * r j).im| ≤ e ^ (a j + t) := by
    intro i j hij
    obtain ⟨⟨hv1, hv2⟩, ⟨ha1, ha2⟩⟩ := hcompat i j hij
    exact ⟨hv1, hv2, ha1, ha2⟩
  have hs := htr e he heSmall t L ht htL hLK n m p mu nu V A b a c r z w
    (g - massEntropy mu / Real.log (1 / e)) hp hprob hrow hcol hbounds hshape
    hsep hcompatFlat hrootFlat
  have hweight :
      (∑ j, nu j * ((1 + gamma) * b j + (1 - gamma) * a j)) =
        ∑ i, ∑ j, p i j * apertureWeight gamma (b j) (a j) := by
    simp_rw [hcol]
    rw [Finset.sum_comm]
    simp only [apertureWeight, Finset.sum_mul]
  have hinfo : tableInformation p =
      ∑ i, ∑ j, p i j * Real.log (p i j / (mu i * nu j)) := by
    rw [tableInformation_eq_sum p hp]
    simp_rw [hrow, hcol]
  have hsum :
      (∑ i, ∑ j, p i j * (Real.log (p i j / (mu i * nu j)) +
        2 * Real.log ((∑ k, if c k = c j then p i k else 0) / mu i))) =
      tableInformation p + 2 *
        (∑ i, ∑ j, p i j * Real.log ((∑ k, if c k = c j then p i k else 0) / mu i)) := by
    rw [hinfo]
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum]
  rw [hweight, hsum, add_div] at hs
  unfold transportScore fiberMass
  simp only [mul_div_assoc] at hs ⊢
  linarith

end Submission.Lib.BR3PacketCredit
