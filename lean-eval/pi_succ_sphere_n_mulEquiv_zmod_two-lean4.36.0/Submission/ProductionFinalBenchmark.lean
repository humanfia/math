import Submission.ProductionMorseSaddleBeforeArcSeedMarkClosure
import Submission.ProductionMorseDefiniteNoncollision
import Submission.ProductionFinalBridgeAssembly
import Submission.BridgeEntryResidualExistence

/-!
# The benchmark, with no hypotheses

Every supply of the production assembly is now a theorem:

* `productionMorseMinimumExteriorCardinalityKits` and
  `productionMorseMaximumExteriorCardinalityKits`
  (`ProductionMorseDefiniteNoncollision`);
* `productionMorseSaddleSuppliesUnconditional`
  (`ProductionMorseSaddleBeforeArcSeedMarkClosure`);
* the bridge side, which needs nothing beyond the signed-cobordism delta
  invariant (`BridgeEntryResidualExistence.pi_succ_sphere_n_mulEquiv_zmod_two_of_deltaInvariant`).

Assembling them gives `π_{n+1}(Sⁿ) ≅ ℤ/2` for every `n ≥ 3` outright.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

/-- The production event geometry kit, with no hypotheses. -/
def productionMorseEventGeometryKitFinal (a : ℕ) :
    ProductionMorseEventGeometryKit a :=
  productionMorseEventGeometryKit_of_minimalSupplies
    productionMorseMinimumExteriorCardinalityKits
    (productionMorseSaddleSuppliesUnconditional a)
    productionMorseMaximumExteriorCardinalityKits

/-- **The benchmark: `π_{n+1}(Sⁿ) ≅ ℤ/2` for every `n ≥ 3`.** -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_final (n : ℕ) (hn : 3 ≤ n)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Nonempty
      (HomotopyGroup.Pi (n + 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = a + 2 := ⟨n - 2, by omega⟩
  have ha : 0 < a := by omega
  exact
    BridgeEntryResidualExistence.pi_succ_sphere_n_mulEquiv_zmod_two_of_deltaInvariant
      a (productionMorseEventGeometryKitFinal a).toSignedCobordismDeltaInvariant
      ha x

end Submission
