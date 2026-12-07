module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_primary_obstruction.YSide
import all Submission.Obl.hs304_polyhedral_primary_obstruction.HornFilling

namespace Submission.Obl.hs304_polyhedral_primary_obstruction

open Mathoverflow1973 HigherHurewicz.SimplexGeometry

noncomputable section

/-- The vanishing rational obstruction fills a family of based simplex faces. -/
theorem exists_fill_of_normalized_cocycle (d : ℕ) {Y : Type} [TopologicalSpace Y]
    (y : Y) (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2))) (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ)
    (hc : c.comp ((rationalSingularComplex Y).d (d + 3) (d + 2)).hom = 0)
    (hnorm : NormalizedCochain d y e q c)
    (τ : Fin (d + 4) → BasedSimplex (d + 2) y)
    (hsum : (∑ i : Fin (d + 4), (-1 : ℚ) ^ i.val * legacyCochain c (τ i).val) = 0) :
    ∃ G : C(FirstHurewicz.Simplex (d + 3), Y),
      ∀ i s, G (FirstHurewicz.simplexFace (d + 2) i s) = (τ i).val s := by
  exact Horn.exists_fill_of_cocycle_sum (legacyCochain c)
    (legacyCochain_cocycle (d + 2) c hc)
    (fun τ₀ τ₁ heq => ⟨legacyCochain_homotopy y e q hq c hnorm
      τ₀.val τ₁.val τ₀.property τ₁.property heq⟩) τ hsum

end

end Submission.Obl.hs304_polyhedral_primary_obstruction
