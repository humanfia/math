import Mathlib
import Submission.Obl.br3_regular_iterated_sumset_saturation.Grid

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset

/-- The actual iterated integer sumset. -/
def integerSumset (B : Finset ℤ) (t : ℕ) : Finset ℤ :=
  (Fintype.piFinset (fun _ : Fin t => B)).image (fun w => ∑ i, w i)

/-- The sum observation on independent points of `B`. -/
def sumObservation (B : Finset ℤ) (t : ℕ) (w : Fin t → B) : ℤ :=
  ∑ i, (w i : ℤ)

/-- Product of the uniform laws on `B`. -/
noncomputable def uniformProduct (B : Finset ℤ) (t : ℕ) : (Fin t → B) → ℝ :=
  fun _ => ∏ _i : Fin t, (B.card : ℝ)⁻¹

/-- All coordinate prefixes at the indicated level. -/
def levelTag (B : Finset ℤ) (m l j t : ℕ) (w : Fin t → B) : Fin t → ℤ :=
  fun i => blockIndex m l j (w i)

theorem uniformProduct_nonneg (B : Finset ℤ) (t : ℕ) (w : Fin t → B) :
    0 ≤ uniformProduct B t w := by
  unfold uniformProduct
  exact prod_nonneg (fun i _ => inv_nonneg.mpr (Nat.cast_nonneg B.card))

theorem uniformProduct_sum (B : Finset ℤ) (hB : B.Nonempty) (t : ℕ) :
    ∑ w, uniformProduct B t w = 1 := by
  have hcard : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  have hone : ∑ _x : B, (B.card : ℝ)⁻¹ = 1 := by
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  change (∑ w : Fin t → B, ∏ i, (fun _ : B => (B.card : ℝ)⁻¹) (w i)) = 1
  rw [← Fintype.prod_sum (fun _i : Fin t => fun _x : B => (B.card : ℝ)⁻¹)]
  simp only [hone, prod_const_one]

theorem sumObservation_mem (B : Finset ℤ) (t : ℕ) (w : Fin t → B) :
    sumObservation B t w ∈ integerSumset B t := by
  apply mem_image.mpr
  exact ⟨fun i => (w i : ℤ), Fintype.mem_piFinset.mpr (fun i => (w i).property), rfl⟩

theorem integerSumset_nonempty (B : Finset ℤ) (hB : B.Nonempty) (t : ℕ) :
    (integerSumset B t).Nonempty := by
  obtain ⟨b, hb⟩ := hB
  exact ⟨sumObservation B t (fun _ => ⟨b, hb⟩), sumObservation_mem B t _⟩

end Submission.Obl.br3_regular_iterated_sumset_saturation
