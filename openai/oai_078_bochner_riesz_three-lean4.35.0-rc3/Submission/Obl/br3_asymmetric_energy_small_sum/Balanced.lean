import Submission.Obl.br3_asymmetric_energy_small_sum.Paths
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Finset Filter
open scoped Pointwise

/-- The two retained subsets and their full sumset estimate. -/
def Extracts (X B : Finset ℤ) (t K : ℝ) : Prop :=
  ∃ A C : Finset ℤ, A ⊆ X ∧ C ⊆ B ∧ A.Nonempty ∧ C.Nonempty ∧
    t * X.card ≤ (A.card : ℝ) ∧ t * B.card ≤ (C.card : ℝ) ∧
    ((A + C).card : ℝ) ≤ K * A.card

/-- Ordinary BSG suffices when the input cardinality ratio is a small ambient power. -/
theorem balanced_energy_extraction (τ : ℝ) (hτ : 0 < τ) :
    ∃ e D : ℝ, 0 < e ∧ 2 ≤ D ∧ ∀ L : ℝ, D ≤ L →
      ∀ X B : Finset ℤ, X.Nonempty → B.Nonempty →
      (X.card : ℝ) ≤ L ^ (τ / 2) * B.card →
      L ^ (-e) * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) →
      Extracts X B (L ^ (-τ)) (L ^ τ) := by
  let e := τ / 100
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨D₀, hD₀⟩ := (tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop (by positivity : 0 < τ / 4))) (9437184 : ℝ)
  refine ⟨e, max 2 D₀, he, le_max_left _ _, ?_⟩
  intro L hL X B hX hB hratio hE
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hconst : (9437184 : ℝ) ≤ L ^ (τ / 4) :=
    hD₀ L (le_trans (le_max_right _ _) hL)
  obtain ⟨A, C, hAX, hCB, hA, hC, hAc, hCc, hs⟩ :=
    energy_small_sum_ratio X B hX hB (L ^ (-e)) (Real.rpow_pos_of_pos hL0 _) hE
  have hmass : 12 * L ^ (-τ) ≤ L ^ (-e) := by
    calc
      _ ≤ L ^ (τ / 4) * L ^ (-τ) := by gcongr; linarith
      _ = L ^ (τ / 4 - τ) := by rw [← Real.rpow_add hL0]; rfl
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [e]; linarith)
  refine ⟨A, C, hAX, hCB, hA, hC, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg X.card)]
  · nlinarith [mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg B.card)]
  · have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    have hp : 0 < (L ^ (-e)) ^ 9 := by positivity
    have hcoef : 9437184 * L ^ (τ / 2) ≤ (L ^ (-e)) ^ 9 * L ^ τ := by
      calc
        _ ≤ L ^ (τ / 4) * L ^ (τ / 2) := by gcongr
        _ = L ^ (τ / 4 + τ / 2) := (Real.rpow_add hL0 _ _).symm
        _ ≤ L ^ ((-e) * 9 + τ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [e]; linarith)
        _ = _ := by
          rw [Real.rpow_add hL0]
          congr 1
          convert Real.rpow_mul_natCast hL0.le (-e) 9 using 1 <;> norm_num
    have htotal : (L ^ (-e)) ^ 9 * ((A + C).card : ℝ) * B.card ≤
        (L ^ (-e)) ^ 9 * (L ^ τ * A.card) * B.card := by
      calc
        _ ≤ (9437184 : ℝ) * X.card * A.card := hs
        _ ≤ 9437184 * (L ^ (τ / 2) * B.card) * A.card := by gcongr
        _ = (9437184 * L ^ (τ / 2)) * A.card * B.card := by ring
        _ ≤ ((L ^ (-e)) ^ 9 * L ^ τ) * A.card * B.card := by gcongr
        _ = _ := by ring
    have ht : ((A + C).card : ℝ) * B.card ≤ (L ^ τ * A.card) * B.card := by
      apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith [htotal]
    exact (mul_le_mul_iff_left₀ hb).mp ht

end Submission.Obl.br3_asymmetric_energy_small_sum
