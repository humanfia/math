import Submission.Obl.hs304_first_cyclic_homology_comparison.CyclicAlgebra

open CategoryTheory

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model

noncomputable section

/-- The frozen higher vanishing, together with simple connectedness, covers all positive degrees. -/
theorem odd_positive_homotopy_subsingleton (j : ℕ) (Y : TopCat.{0})
    (hY : SimplyConnectedSpace Y)
    (hvan : ∀ (m : ℕ) (y : Y), m + 2 ≠ 2 * j + 3 →
      Subsingleton (HomotopyGroup.Pi (m + 2) Y y)) :
    ∀ (k : ℕ) (y : Y), 1 ≤ k → k ≠ 2 * j + 3 →
      Subsingleton (HomotopyGroup.Pi k Y y) := by
  letI := hY
  intro k y hk hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  cases m with
  | zero => exact Submission.Obl.hs304_first_cyclic_homology_comparison.pi_one_subsingleton y
  | succ m => exact hvan m y hn



end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
