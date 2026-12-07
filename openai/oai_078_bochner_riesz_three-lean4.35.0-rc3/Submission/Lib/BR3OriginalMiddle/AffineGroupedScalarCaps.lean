/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/AffineGroupedScalarCaps.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.FiniteGroupedSlices

namespace Submission.Lib.BR3OriginalMiddle

open Finset Submission.Lib.BR3FiniteCore
open scoped Classical

/-- The first actual coordinate product transfers the X cap to `L|N`
when, in each old middle cell, `L` is an affine function of X up to
finest-scale error. Averaging the cell bounds costs no parent mass. -/
theorem affine_scalar_cap_given_middle_parent {Ω S B : Type*}
    [Fintype Ω] [DecidableEq S] [DecidableEq B]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (G : Fin 3 → Ω → S) (N : Ω → B) (X L : Ω → ℝ)
    (offset : S → ℝ) (decodeN : S → B) (decodeX : S → ℤ)
    {ρ α K AX x : ℝ} (hρ : 0 < ρ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hK : 0 ≤ K) (hAX : 0 ≤ AX) (hx : 0 ≤ x)
    (hparent : ∀ ω, decodeN (G 1 ω) = N ω)
    (hX : ∀ ω, decodeX (G 0 ω) = FiniteBlocks.bin ρ (X ω))
    (happrox : ∀ ω, |L ω - (offset (G 1 ω) + α * X ω)| ≤ 2 * ρ)
    (hprod : ∀ a, fiberIn p univ (fun ω => fun j => G j ω) a ≤
      K * ∏ j, fiberIn p univ (G j) (a j))
    (hXcap : ∀ t R, ρ ≤ R →
      setMass p (univ.filter (fun ω => |X ω - t| ≤ R)) ≤ AX * R ^ x)
    (n : B) (t r : ℝ) (hr : ρ ≤ r) :
    setMass p (univ.filter (fun ω => N ω = n ∧ |L ω - t| ≤ r)) ≤
      (K * AX * (4 / α) ^ x) * r ^ x * fiberIn p univ N n := by
  let E := univ.filter (fun ω => N ω = n ∧ |L ω - t| ≤ r)
  let C := K * AX * (4 / α) ^ x * r ^ x
  have hr0 : 0 < r := hρ.trans_le hr
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hcell (a : S) : fiberIn p E (G 1) a ≤ C * fiberIn p univ (G 1) a := by
    let Ea := E.filter (fun ω => G 1 ω = a)
    let R := (r + 2 * ρ) / α
    have hR0 : 0 ≤ R := by dsimp only [R]; positivity
    have hpred : ∀ ω ∈ Ea, |X ω - (t - offset a) / α| ≤ R := by
      intro ω hω
      obtain ⟨hωE, hωa⟩ := mem_filter.mp hω
      have hwindow := (mem_filter.mp hωE).2.2
      have happ := happrox ω
      rw [hωa] at happ
      have heq : X ω - (t - offset a) / α = ((offset a + α * X ω) - t) / α := by
        field_simp
        ring
      rw [heq, abs_div, abs_of_pos hα]
      apply (div_le_iff₀ hα).mpr
      have htri := abs_sub (L ω - t) (L ω - (offset a + α * X ω))
      have heq' : (L ω - t) - (L ω - (offset a + α * X ω)) = offset a + α * X ω - t := by ring
      rw [heq'] at htri
      dsimp only [R]
      rw [div_mul_cancel₀ _ hα.ne']
      linarith only [hwindow, happ, htri]
    let T : Fin 3 → Finset S := ![Ea.image (G 0), {a}, univ.image (G 2)]
    have hpoint : ∀ ω ∈ Ea, 0 < p ω → ∀ j, G j ω ∈ T j := by
      intro ω hω _ j
      fin_cases j
      · exact mem_image_of_mem (G 0) hω
      · change G 1 ω ∈ ({a} : Finset S)
        exact mem_singleton.mpr (mem_filter.mp hω).2
      · exact mem_image_of_mem (G 2) (mem_univ _)
    have hmain := mass_le_product p hp (fun ω j => G j ω) (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa only [mul_one] using hprod) T Ea hpoint
    simp only [mul_one] at hmain
    rw [Fin.prod_univ_three] at hmain
    change (∑ ω ∈ Ea, p ω) ≤ K *
      ((∑ b ∈ Ea.image (G 0), fiberIn p univ (G 0) b) *
        (∑ b ∈ ({a} : Finset S), fiberIn p univ (G 1) b) *
        (∑ b ∈ univ.image (G 2), fiberIn p univ (G 2) b)) at hmain
    rw [sum_singleton, sum_fiberIn_univ_image, hp1, mul_one] at hmain
    have hXsum : (∑ b ∈ Ea.image (G 0), fiberIn p univ (G 0) b) ≤ AX * (R + ρ) ^ x :=
      (sum_fiberIn_image_window_le p hp hρ (G 0) X decodeX hX Ea _ R hpred).trans
        (hXcap _ (R + ρ) (by linarith only [hR0]))
    have hRbound : R + ρ ≤ (4 / α) * r := by
      have hlow : α * ρ ≤ ρ := by nlinarith only [hα1, hρ]
      have heq : R + ρ = (r + 2 * ρ + α * ρ) / α := by dsimp only [R]; field_simp
      rw [heq, div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right (by linarith only [hr, hlow]) hα.le)
    have hpow : (R + ρ) ^ x ≤ (4 / α) ^ x * r ^ x := by
      calc
        _ ≤ ((4 / α) * r) ^ x := Real.rpow_le_rpow (by linarith only [hR0, hρ]) hRbound hx
        _ = _ := Real.mul_rpow (by positivity) hr0.le
    calc
      _ = ∑ ω ∈ Ea, p ω := rfl
      _ ≤ K * ((AX * (R + ρ) ^ x) * fiberIn p univ (G 1) a) := hmain.trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hXsum (fiberIn_nonneg hp _ _ _)) hK)
      _ ≤ K * ((AX * ((4 / α) ^ x * r ^ x)) * fiberIn p univ (G 1) a) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hAX) (fiberIn_nonneg hp _ _ _)) hK
      _ = _ := by dsimp only [C]; ring
  have hsum : (∑ a ∈ E.image (G 1), fiberIn p E (G 1) a) = setMass p E :=
    sum_fiberwise_of_maps_to (fun ω hω => mem_image_of_mem (G 1) hω) p
  rw [← hsum]
  calc
    _ ≤ ∑ a ∈ E.image (G 1), C * fiberIn p univ (G 1) a := sum_le_sum fun a _ => hcell a
    _ = C * ∑ a ∈ E.image (G 1), fiberIn p univ (G 1) a := (mul_sum ..).symm
    _ ≤ C * fiberIn p univ N n := mul_le_mul_of_nonneg_left
      (sum_fiberIn_image_parent_le p hp (G 1) N decodeN hparent E n
        (fun ω hω => (mem_filter.mp hω).2.1)) hC
    _ = _ := rfl

end Submission.Lib.BR3OriginalMiddle
