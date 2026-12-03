import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.Coefficients
import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.Collapse

namespace Submission.Obl.hs304_acyclic_base_mapping_fiber_homology

open CategoryTheory Limits
open Submission.Lib.HS304BicomplexChains

noncomputable section

/-- The homology comparison follows from the two descriptions of the
second pages of a Dress bicomplex. -/
def comparisonOfBicomplex (B F X : TopCat.{0}) [PathConnectedSpace B]
    (hB : ∀ q : ℕ, Subsingleton
      (rationalHomology B (ModuleCat.of ℚ ℚ) (q + 1)))
    (D : RationalBicomplex)
    (column : ∀ p q : ℕ, secondPage D p q ≅
      rationalHomology B (rationalHomology F (ModuleCat.of ℚ ℚ) q) p)
    (rowVanishing : ∀ p q : ℕ, 0 < p → Subsingleton (secondPage D.flip p q))
    (rowZero : ∀ n : ℕ, secondPage D.flip 0 n ≅
      rationalHomology X (ModuleCat.of ℚ ℚ) n)
    (n : ℕ) : rationalHomology F (ModuleCat.of ℚ ℚ) n ≅
      rationalHomology X (ModuleCat.of ℚ ℚ) n := by
  have hD (p q : ℕ) (hp : 0 < p) : Subsingleton (secondPage D p q) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    have := acyclic_constant_coefficients B hB
      (rationalHomology F (ModuleCat.of ℚ ℚ) q) k
    exact ModuleCat.subsingleton_of_isZero
      ((ModuleCat.isZero_of_subsingleton _).of_iso (column (k + 1) q))
  exact (connected_coefficient_zero_iso B
      (rationalHomology F (ModuleCat.of ℚ ℚ) n)).symm ≪≫
    (column 0 n).symm ≪≫ twoPageComparison D hD rowVanishing n ≪≫ rowZero n

end

end Submission.Obl.hs304_acyclic_base_mapping_fiber_homology
