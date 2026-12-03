import Submission.Obl.br3_fixed_shape_cap_standardization.Localization
import Submission.Obl.br3_fixed_shape_cap_standardization.RowPartition

namespace Submission.Obl.br3_fixed_shape_cap_standardization

open Finset
open Submission.Lib.BR3Transport

/-- Isotropic localization removes the common tangent depth. The remaining
error depends only on an absolute grid menu, not on the particle alphabet. -/
theorem fixed_shape_bound {n m : ℕ} {e t γ δ E B A L h : ℝ}
    (he : 0 < e) (he1 : e < 1) (ht : 0 < t)
    (hB : 0 ≤ B) (hBA : B ≤ A) (hAL : A + t ≤ L) (hE : (A - B) / t ≤ E)
    (hunit : UnitCase γ δ E (e ^ t))
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (ν : Fin m → ℝ) (V A₀ : Fin n → ℂ)
    (c : Fin m → ℝ) (r z w : Fin m → ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j) (hcol : ∀ j, ν j = ∑ i, p i j)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → e ^ t ≤ |c j - c k|)
    (hcompat : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (r j) (e ^ B) (e ^ A) ∧
      InRectangle (A₀ i + c j • V i) (w j) (r j) (e ^ (B + t)) (e ^ (A + t)))
    (hroot : CapMassBound e γ L μ V A₀ h) :
    (1 + γ) * B + (1 - γ) * A - logTransport p μ ν c / Real.log (1 / e) ≤
      h + γ * t + δ * t + Real.log 14641 / Real.log (1 / e) := by
  classical
  let d : Fin n → (ℤ × ℤ) × (ℤ × ℤ) := fun i =>
    (gridIndex (e ^ B) (V i), gridIndex (e ^ B) (A₀ i))
  let menu : Fin m → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun j =>
    gridMenu (e ^ B) (z j) ×ˢ gridMenu (e ^ B) (w j - c j • z j)
  have hmenu (j : Fin m) : (menu j).Nonempty ∧ (menu j).card ≤ 14641 := by
    have hh : (menu j).card = 14641 := by simp [menu, card_product, gridMenu_card]
    exact ⟨card_pos.mp (by omega), by omega⟩
  have hsupport (i : Fin n) (j : Fin m) (hij : 0 < p i j) : d i ∈ menu j :=
    transport_grid_menu he he1.le ht.le hBA (hc j).1 (hc j).2
      (hcompat i j hij).1 (hcompat i j hij).2
  have hcell (x : (ℤ × ℤ) × (ℤ × ℤ)) :
      (∑ i, ∑ j, if d i = x then p i j else 0) * Real.log (1 / e) *
        ((1 + γ) * B + (1 - γ) * A - h - γ * t - δ * t) ≤
      logTransport (fun i j => if d i = x then p i j else 0)
        (fun i => if d i = x then μ i else 0)
        (fun j => fiberMass (fun i => p i j) d x) c := by
    have hnonneg (i : Fin n) (j : Fin m) : 0 ≤ (if d i = x then p i j else 0) := by
      split_ifs
      · exact hp i j
      · exact le_rfl
    by_cases hm : 0 < ∑ i, ∑ j, if d i = x then p i j else 0
    · have hnorm (i : Fin n) (hi : d i = x) :
          ‖rescale (e ^ B) (gridOrigin (e ^ B) x.1) (V i)‖ ≤ 2 ∧
          ‖rescale (e ^ B) (gridOrigin (e ^ B) x.2) (A₀ i)‖ ≤ 2 := by
        rw [← hi]
        exact ⟨grid_rescale_norm (Real.rpow_pos_of_pos he B) (V i),
          grid_rescale_norm (Real.rpow_pos_of_pos he B) (A₀ i)⟩
      exact local_cell_bound he he1 ht hB hBA hAL hE hunit p μ V A₀ c r z w
        (fun i => d i = x) (gridOrigin (e ^ B) x.1) (gridOrigin (e ^ B) x.2)
        hp hrow hnorm hc hsep hcompat hroot hm
    · have hmass : (∑ i, ∑ j, if d i = x then p i j else 0) = 0 :=
        le_antisymm (le_of_not_gt hm) (sum_nonneg (fun i _ => sum_nonneg (fun j _ => hnonneg i j)))
      have hzero (i : Fin n) (j : Fin m) : (if d i = x then p i j else 0) = 0 := by
        apply le_antisymm _ (hnonneg i j)
        calc
          (if d i = x then p i j else 0) ≤ ∑ k, if d i = x then p i k else 0 :=
            single_le_sum (fun k _ => hnonneg i k) (mem_univ j)
          _ ≤ ∑ l, ∑ k, if d l = x then p l k else 0 :=
            single_le_sum (fun l _ => sum_nonneg (fun k _ => hnonneg l k)) (mem_univ i)
          _ = 0 := hmass
      simp only [hmass, zero_mul, logTransport, hzero, sum_const_zero, le_refl]
  have hmasspoint (x : (ℤ × ℤ) × (ℤ × ℤ)) :
      (∑ i, ∑ j, if d i = x then p i j else 0) = fiberMass (fun i => ∑ j, p i j) d x := by
    simp [fiberMass, sum_ite_irrel]
  have hmass : (∑ x ∈ univ.image d, ∑ i, ∑ j, if d i = x then p i j else 0) = 1 := by
    simp_rw [hmasspoint]
    exact (sum_fiberMass (fun i => ∑ j, p i j) d).trans hprob
  have hl := sum_le_sum (s := univ.image d) (fun x _ => hcell x)
  simp only [← sum_mul, hmass, one_mul] at hl
  have hi := row_partition_information_le p μ ν c d hp hrow hcol menu 14641 hmenu hsupport
  rw [hprob, one_mul] at hi
  have hh := hl.trans hi
  have hell : 0 < Real.log (1 / e) := Real.log_pos ((one_lt_div he).mpr he1)
  have hd : (1 + γ) * B + (1 - γ) * A - h - γ * t - δ * t ≤
      logTransport p μ ν c / Real.log (1 / e) + Real.log 14641 / Real.log (1 / e) := by
    rw [← add_div]
    apply (le_div_iff₀ hell).mpr
    nlinarith only [hh]
  linarith

end Submission.Obl.br3_fixed_shape_cap_standardization
