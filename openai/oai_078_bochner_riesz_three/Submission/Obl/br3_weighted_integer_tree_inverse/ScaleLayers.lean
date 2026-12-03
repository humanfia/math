import Submission.Obl.br3_weighted_integer_tree_inverse.Layers
import Submission.Obl.br3_isotropic_grid_projections.Counting

namespace Submission.Obl.br3_weighted_integer_tree_inverse

open Finset

theorem integer_card_le_four_scale (S : Finset ℤ) {lam : ℝ} (hlam : 2 ≤ lam)
    (hS : ∀ z ∈ S, |(z : ℝ)| ≤ lam) : (S.card : ℝ) ≤ 4 * lam := by
  let U : Finset (Fin 1 → ℤ) := S.image (fun z _ => z)
  have hinj : Function.Injective (fun z : ℤ => fun _ : Fin 1 => z) := by
    intro z w h
    exact congrFun h 0
  have hcard : U.card = S.card := card_image_of_injective S hinj
  have hU (x : Fin 1 → ℤ) (hx : x ∈ U) (i : Fin 1) : |(x i : ℝ) - (0 : ℤ)| ≤ lam := by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    simpa using hS z hz
  have hh := Submission.Obl.br3_isotropic_grid_projections.integer_box_card U
    (fun _ => 0) (by linarith : 0 ≤ lam) hU
  rw [hcard, pow_one] at hh
  linarith

/-- A uniform inverse theorem can be applied to one weight layer, with an
arbitrarily small additional exponent loss and a fixed scale threshold. -/
theorem exists_weight_layer_at_scale (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ lam : ℝ, D ≤ lam →
      ∀ X S : Finset ℤ, X.Nonempty →
      (∀ z ∈ S, |(z : ℝ)| ≤ lam) →
      ∀ ν : ℤ → ℝ, (∀ z ∈ S, 0 ≤ ν z) → (∑ z ∈ S, ν z) = 1 →
      lam ^ (-κ / 2) * X.card ≤ weightedEnergy X S ν →
      ∃ B : Finset ℤ, B ⊆ S ∧ B.Nonempty ∧
        lam ^ (-κ) ≤ ∑ z ∈ B, ν z ∧
        lam ^ (-2 * κ) * X.card * (B.card : ℝ) ^ 2 ≤ (X.addEnergy B : ℝ) ∧
        4 ≤ lam ^ κ ∧
        ∃ a : ℝ, 0 < a ∧ ∀ z ∈ B, a / 2 ≤ ν z ∧ ν z ≤ a := by
  obtain ⟨C, hC, hcutoff⟩ :=
    Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients.exists_dyadic_cutoff_constant
      4 (κ / 4) (by norm_num) (by positivity)
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by positivity : 0 < κ / 4)).eventually
      (Filter.eventually_ge_atTop (max (2 * C) 4)))
  refine ⟨max D 2, le_max_right _ _, ?_⟩
  intro lam hlam X S hX hS ν hν hmass henergy
  have hlam2 : 2 ≤ lam := (le_max_right D 2).trans hlam
  have hlam1 : 1 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hpow := hD lam ((le_max_left D 2).trans hlam)
  have hpowC : 2 * C ≤ lam ^ (κ / 4) := (le_max_left _ _).trans hpow
  have hpow4 : 4 ≤ lam ^ (κ / 4) := (le_max_right _ _).trans hpow
  have hfour : 4 ≤ lam ^ κ := hpow4.trans
    (Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith))
  obtain ⟨L, hL, hcut, hLs⟩ := hcutoff lam hlam2
  have hScard := integer_card_le_four_scale S hlam2 hS
  have htail : (S.card : ℝ) / (2 : ℝ) ^ L ≤ lam ^ (-κ) := by
    calc
      _ = (S.card : ℝ) * (1 / (2 : ℝ) ^ L) := by ring
      _ ≤ (4 * lam) * lam ^ (-4 : ℝ) :=
        mul_le_mul hScard hcut (by positivity) (by positivity)
      _ = 4 * lam ^ (-3 : ℝ) := by
        calc
          _ = 4 * (lam ^ (1 : ℝ) * lam ^ (-4 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hlam0]; norm_num
      _ ≤ lam ^ (2 : ℝ) * lam ^ (-3 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.rpow_two]
        nlinarith
      _ = lam ^ (-1 : ℝ) := by rw [← Real.rpow_add hlam0]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlam1 (by linarith)
  have hbudget : 2 * ((L : ℝ) + 1) ^ 2 ≤ lam ^ (κ / 2) := by
    calc
      _ ≤ (2 * C) * lam ^ (κ / 4) := by linarith [hLs]
      _ ≤ lam ^ (κ / 4) * lam ^ (κ / 4) :=
        mul_le_mul_of_nonneg_right hpowC (by positivity)
      _ = _ := by rw [← Real.rpow_add hlam0]; congr 1; ring
  have hE : 2 * ((L : ℝ) + 1) ^ 2 * lam ^ (-κ) * X.card ≤
      weightedEnergy X S ν := by
    calc
      _ ≤ lam ^ (κ / 2) * lam ^ (-κ) * X.card :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbudget (by positivity)) (Nat.cast_nonneg _)
      _ = lam ^ (-κ / 2) * X.card := by
        rw [← Real.rpow_add hlam0]
        congr 2
        ring
      _ ≤ _ := henergy
  obtain ⟨B, hBS, hB, hmassB, hEB, a, ha, hflat⟩ :=
    exists_weight_layer X S hX ν hν hmass L (lam ^ (-κ))
      (by positivity) htail hE
  have hq : lam ^ (-2 * κ) ≤ lam ^ (-κ) / 4 := by
    have heq : lam ^ (-2 * κ) * lam ^ κ = lam ^ (-κ) := by
      rw [← Real.rpow_add hlam0]
      congr 1
      ring
    nlinarith [mul_le_mul_of_nonneg_left hfour (by positivity : 0 ≤ lam ^ (-2 * κ))]
  refine ⟨B, hBS, hB, hmassB, ?_, hfour, a, ha, hflat⟩
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)) (sq_nonneg _)).trans hEB

theorem mass_of_flat_subset (B T : Finset ℤ) (ν : ℤ → ℝ) (hTB : T ⊆ B)
    (a q b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hflat : ∀ z ∈ B, a / 2 ≤ ν z ∧ ν z ≤ a)
    (hmass : q ≤ ∑ z ∈ B, ν z)
    (hcard : b * B.card ≤ (T.card : ℝ)) :
    b * q / 2 ≤ ∑ z ∈ T, ν z := by
  have hB : ∑ z ∈ B, ν z ≤ a * B.card := by
    calc
      _ ≤ ∑ _z ∈ B, a := sum_le_sum (fun z hz => (hflat z hz).2)
      _ = _ := by simp [mul_comm]
  have hT : a / 2 * T.card ≤ ∑ z ∈ T, ν z := by
    calc
      _ = ∑ _z ∈ T, a / 2 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum (fun z hz => (hflat z (hTB hz)).1)
  have hh := mul_le_mul_of_nonneg_left (hmass.trans hB) hb
  have hh' := mul_le_mul_of_nonneg_left hcard ha
  nlinarith

end Submission.Obl.br3_weighted_integer_tree_inverse
