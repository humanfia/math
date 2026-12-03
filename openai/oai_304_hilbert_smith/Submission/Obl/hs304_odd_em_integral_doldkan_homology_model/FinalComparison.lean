module

public import Mathlib
public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.DirectComparison
import all Submission.Obl.hs304_first_nonzero_hurewicz.Straightening
import all Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.CocycleLifting
import all Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.HurewiczCocycle
import all Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.Lifting

/-!
# Homology comparison with the integral Dold–Kan model

The fundamental cocycle from coherent straightening is normalized on based
odd-dimensional simplices. Its simplicial adjoint lifts all simplex boundaries,
so it induces a homology isomorphism for rational coefficients.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model

open Submission.Obl.hs304_first_nonzero_hurewicz

/-- The integral fundamental cocycle compares singular and model homology in every degree. -/
public theorem integral_model_homology_comparison (d : ℕ) (Y : TopCat.{0})
    [SimplyConnectedSpace Y] (y : Y)
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ)
    (hodd : Odd (d + 2))
    (hπ : ∀ (k : ℕ) (y' : Y), 1 ≤ k → k ≠ d + 2 →
      Subsingleton (HomotopyGroup.Pi k Y y')) (q : ℕ) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
      (ModuleCat.of ℚ ℚ)).obj Y) ≃ₗ[ℚ]
      ((model (AddCommGrpCat.of ℤ) (d + 2)).chainComplex (ModuleCat.of ℚ ℚ)).homology q) := by
  let D := Straightening.ofVanishing y (d + 1)
    (fun m hm hmn => hπ m y (by omega) (by omega))
  let c := fundamentalCocycleChainMap d y D e
  have hn : TopLifting.IsNormalized y e (Lifting.cochain c) :=
    normalizedFundamentalCocycle_isNormalized d y D e hodd
  have hl := Lifting.liftsBoundaries c y e hπ hn
  exact ⟨comparisonOfCocycleLifting Y (d + 2) c hl q⟩

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
