import Submission.Obl.k4_narrow_projected_row_parents.Model

namespace Submission.Obl.k4_narrow_projected_row_parents

open Filter

/-- The common comparison area has exponent at most the larger of the true
transverse area exponent and the projected-width exponent. -/
theorem comparison_area_lower_exponent (N H β m : ℕ → ℝ)
    (hN : ∀ k, 1 ≤ N k) (hH : ∀ k, 1 ≤ H k) (hHsub : Model.Subpow N H)
    {A B : ℝ}
    (hβ : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, N k ^ (-B - δ) ≤ β k)
    (hm : ∀ᶠ k in atTop, min (N k ^ (-A)) (β k) / H k ≤ m k) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, N k ^ (-max A B - δ) ≤ m k := by
  intro δ hδ
  filter_upwards [hβ (δ / 2) (by positivity), hHsub (δ / 2) (by positivity), hm]
    with k hβk hHk hmk
  have hNpos : 0 < N k := by linarith [hN k]
  have hHpos : 0 < H k := by linarith [hH k]
  have hlo : N k ^ (-max A B - δ / 2) ≤ min (N k ^ (-A)) (β k) := by
    apply le_min
    · exact Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith [le_max_left A B])
    · exact (Real.rpow_le_rpow_of_exponent_le (hN k)
        (by linarith [le_max_right A B])).trans hβk
  apply le_trans _ hmk
  rw [le_div_iff₀ hHpos]
  calc N k ^ (-max A B - δ) * H k ≤ N k ^ (-max A B - δ) * N k ^ (δ / 2) :=
         mul_le_mul_of_nonneg_left hHk (Real.rpow_nonneg hNpos.le _)
       _ = N k ^ (-max A B - δ / 2) := by
         rw [← Real.rpow_add hNpos]
         congr 1
         ring
       _ ≤ min (N k ^ (-A)) (β k) := hlo

end Submission.Obl.k4_narrow_projected_row_parents
