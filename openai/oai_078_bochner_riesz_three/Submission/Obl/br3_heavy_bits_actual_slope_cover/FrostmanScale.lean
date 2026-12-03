import Submission.Lib.BR3ScalarExpansion.Part2

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

/-- The normalized unit-radius bound extends to all larger radii when its coefficient is at least one. -/
theorem frostman_of_unit_bound (A : Finset ℝ) {δ F s : ℝ}
    (hδ : 0 < δ) (hF : 1 ≤ F) (hs : 0 ≤ s)
    (hNC : ∀ z t : ℝ, δ ≤ t → t ≤ 1 →
      ((A.filter (fun y => |y - z| ≤ t)).card : ℝ) ≤ F * t ^ s * A.card) :
    RealFiniteFrostman δ F s A := by
  intro z t hδt
  by_cases ht : t ≤ 1
  · simpa only [Real.dist_eq] using hNC z t hδt ht
  have ht1 : 1 ≤ t := le_of_not_ge ht
  have htpow : 1 ≤ t ^ s := Real.one_le_rpow ht1 hs
  have hprod : 1 ≤ F * t ^ s := by nlinarith
  calc
    _ ≤ (A.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ ≤ F * t ^ s * A.card := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)

/-- Moving to a finer cutoff costs only the ratio of the two scales to the Frostman exponent. -/
theorem frostman_finer (A : Finset ℝ) {δ ρ F q s : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hF : 0 ≤ F) (hq : 1 ≤ q) (hs : 0 ≤ s)
    (hscale : δ ≤ q * ρ) (hNC : RealFiniteFrostman δ F s A) :
    RealFiniteFrostman ρ (F * q ^ s) s A := by
  intro z t ht
  have ht0 : 0 < t := hρ.trans_le ht
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqpow : 1 ≤ q ^ s := Real.one_le_rpow hq hs
  by_cases hδt : δ ≤ t
  · have h := hNC z t hδt
    apply h.trans
    have hpow : 0 ≤ t ^ s := (Real.rpow_pos_of_pos ht0 _).le
    nlinarith [mul_nonneg hF (mul_nonneg hpow (Nat.cast_nonneg A.card))]
  have htd : t ≤ δ := le_of_not_ge hδt
  have hsub : A.filter (fun y => dist y z ≤ t) ⊆ A.filter (fun y => dist y z ≤ δ) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans htd⟩
  have hpow : δ ^ s ≤ q ^ s * t ^ s := by
    rw [← Real.mul_rpow hqp.le ht0.le]
    apply Real.rpow_le_rpow hδ.le _ hs
    exact hscale.trans (mul_le_mul_of_nonneg_left ht hqp.le)
  calc
    _ ≤ ((A.filter (fun y => dist y z ≤ δ)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ F * δ ^ s * A.card := hNC z δ le_rfl
    _ ≤ (F * q ^ s) * t ^ s * A.card := by
      calc
        _ ≤ F * (q ^ s * t ^ s) * A.card :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hF) (Nat.cast_nonneg A.card)
        _ = _ := by ring

/-- Contracting a scalar finite set transports its Frostman bound with the exact scale ratio. -/
theorem frostman_div_image (A : Finset ℝ) {δ ρ F q s : ℝ}
    (hρ : 0 < ρ) (hq : 0 < q) (hscale : δ ≤ q * ρ)
    (hNC : RealFiniteFrostman δ F s A) :
    RealFiniteFrostman ρ (F * q ^ s) s (A.image (fun x => x / q)) := by
  classical
  have hinj : Function.Injective (fun x : ℝ => x / q) := fun _ _ h => (div_left_inj' hq.ne').mp h
  have hc : ∀ S : Finset ℝ, (S.image (fun x => x / q)).card = S.card :=
    fun S => Finset.card_image_iff.mpr (fun _ _ _ _ h => hinj h)
  intro z t ht
  have ht0 : 0 < t := hρ.trans_le ht
  have he : ∀ y : ℝ, y / q - z = (y - q * z) / q := by
    intro y
    field_simp
  have hfilter : A.filter (fun y => dist (y / q) z ≤ t) =
      A.filter (fun y => dist y (q * z) ≤ q * t) := by
    ext y
    simp only [Finset.mem_filter, Real.dist_eq, he, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    rw [mul_comm t q]
  rw [Finset.filter_image, hc, hc, hfilter]
  have h := hNC (q * z) (q * t) (hscale.trans (mul_le_mul_of_nonneg_left ht hq.le))
  rw [Real.mul_rpow hq.le ht0.le] at h
  convert h using 1 <;> ring

/-- A bounded scale ratio is absorbed in one additional small Frostman exponent. -/
theorem frostman_coefficient_budget {δ ρ q h s : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hh : 0 ≤ h) (hq : 1 ≤ q)
    (hs : s ≤ 1) (hqbudget : q ≤ ρ ^ (-h)) :
    δ ^ (-h) * q ^ s ≤ ρ ^ (-(2 * h)) := by
  have hd : δ ^ (-h) ≤ ρ ^ (-h) := Real.rpow_le_rpow_of_nonpos hρ hρδ (by linarith)
  have hqs : q ^ s ≤ q := by
    convert Real.rpow_le_rpow_of_exponent_le hq hs using 1
    exact (Real.rpow_one q).symm
  calc
    _ ≤ ρ ^ (-h) * ρ ^ (-h) :=
      mul_le_mul hd (hqs.trans hqbudget) (Real.rpow_nonneg (by linarith) _) (Real.rpow_pos_of_pos hρ _).le
    _ = ρ ^ (-(2 * h)) := by rw [← Real.rpow_add hρ]; congr 1; ring

end Submission.Obl.br3_heavy_bits_actual_slope_cover
