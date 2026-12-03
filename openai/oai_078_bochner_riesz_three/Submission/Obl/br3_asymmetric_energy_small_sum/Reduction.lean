import Submission.Obl.br3_asymmetric_energy_small_sum.Balanced
import Submission.Obl.br3_restricted_root_packet_bounds.Packing

namespace Submission.Obl.br3_asymmetric_energy_small_sum

open Finset Filter
open scoped Pointwise

/-- A finite asymmetric extraction with an arbitrarily small cardinality power.
This definition records a finite combinatorial input as a proposition. -/
def FiniteAsymmetricExtraction : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, ∃ n : ℕ, 1 ≤ M ∧
    ∀ K : ℝ, 1 ≤ K → ∀ X B : Finset ℤ, X.Nonempty → B.Nonempty →
      K⁻¹ * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) →
      ∃ A C : Finset ℤ, A ⊆ X ∧ C ⊆ B ∧ A.Nonempty ∧ C.Nonempty ∧
        (X.card : ℝ) ≤ M * K ^ n * A.card ∧
        (B.card : ℝ) ≤ M * K ^ n * C.card ∧
        ((A + C).card : ℝ) ≤ M * K ^ n * (X.card : ℝ) ^ δ * A.card

/-- All constants in the finite asymmetric theorem are absorbed after fixing the loss. -/
theorem ambient_extraction_of_finite (hfinite : FiniteAsymmetricExtraction)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ e D : ℝ, 0 < e ∧ 2 ≤ D ∧ ∀ L : ℝ, D ≤ L →
      ∀ X B : Finset ℤ, X.Nonempty → B.Nonempty →
      (∀ x ∈ X, |(x : ℝ)| ≤ L) →
      L ^ (-e) * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) →
      Extracts X B (L ^ (-τ)) (L ^ τ) := by
  obtain ⟨M, n, hM, hfin⟩ := hfinite (τ / 4) (by positivity)
  let e := τ / (4 * (n + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have hen : e * n ≤ τ / 4 := by
    dsimp [e]
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n + 1))).mpr
    nlinarith
  have hthree : 1 ≤ (3 : ℝ) ^ (τ / 4) := Real.one_le_rpow (by norm_num) (by positivity)
  obtain ⟨D₀, hD₀⟩ := (tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop (by positivity : 0 < τ / 4))) (M * (3 : ℝ) ^ (τ / 4))
  refine ⟨e, max 2 D₀, he, le_max_left _ _, ?_⟩
  intro L hL X B hX hB hXL hE
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hconst : M * (3 : ℝ) ^ (τ / 4) ≤ L ^ (τ / 4) :=
    hD₀ L (le_trans (le_max_right _ _) hL)
  have hMbound : M ≤ L ^ (τ / 4) := by nlinarith
  have hXbound : (X.card : ℝ) ≤ 3 * L := by
    have hsub : X ⊆ Icc ⌈-L⌉ ⌊L⌋ := by
      intro x hx
      have ha := abs_le.mp (hXL x hx)
      exact mem_Icc.mpr ⟨Int.ceil_le.mpr ha.1, Int.le_floor.mpr ha.2⟩
    have hc := Submission.Obl.br3_restricted_root_packet_bounds.card_int_interval_le
      (show -L ≤ L by linarith)
    have hh : (X.card : ℝ) ≤ ((Icc ⌈-L⌉ ⌊L⌋).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    linarith
  have hK1 : 1 ≤ L ^ e := Real.one_le_rpow hL1 he.le
  have hEin : (L ^ e)⁻¹ * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) := by
    simpa only [Real.rpow_neg hL0.le] using hE
  obtain ⟨A, C, hAX, hCB, hA, hC, hAc, hCc, hsum⟩ :=
    hfin (L ^ e) hK1 X B hX hB hEin
  have hpow : (L ^ e) ^ n = L ^ (e * n) :=
    (Real.rpow_mul_natCast hL0.le e n).symm
  have hcost : M * (L ^ e) ^ n ≤ L ^ τ := by
    calc
      _ ≤ L ^ (τ / 4) * L ^ (e * n) := by rw [hpow]; gcongr
      _ = L ^ (τ / 4 + e * n) := (Real.rpow_add hL0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hsumcost : M * (L ^ e) ^ n * (X.card : ℝ) ^ (τ / 4) ≤ L ^ τ := by
    calc
      _ ≤ M * (L ^ e) ^ n * (3 * L) ^ (τ / 4) := by gcongr
      _ = (M * (3 : ℝ) ^ (τ / 4)) * L ^ (e * n + τ / 4) := by
        rw [hpow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hL0.le, Real.rpow_add hL0]
        ring
      _ ≤ L ^ (τ / 4) * L ^ (e * n + τ / 4) := by gcongr
      _ = L ^ (τ / 4 + (e * n + τ / 4)) := (Real.rpow_add hL0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hinv : L ^ (-τ) * L ^ τ = 1 := by
    rw [← Real.rpow_add hL0, neg_add_cancel, Real.rpow_zero]
  refine ⟨A, C, hAX, hCB, hA, hC, ?_, ?_, ?_⟩
  · calc
      _ ≤ L ^ (-τ) * (M * (L ^ e) ^ n * A.card) := by gcongr
      _ ≤ L ^ (-τ) * (L ^ τ * A.card) := by gcongr
      _ = _ := by rw [← mul_assoc, hinv, one_mul]
  · calc
      _ ≤ L ^ (-τ) * (M * (L ^ e) ^ n * C.card) := by gcongr
      _ ≤ L ^ (-τ) * (L ^ τ * C.card) := by gcongr
      _ = _ := by rw [← mul_assoc, hinv, one_mul]
  · exact hsum.trans (mul_le_mul_of_nonneg_right hsumcost (Nat.cast_nonneg A.card))

end Submission.Obl.br3_asymmetric_energy_small_sum
