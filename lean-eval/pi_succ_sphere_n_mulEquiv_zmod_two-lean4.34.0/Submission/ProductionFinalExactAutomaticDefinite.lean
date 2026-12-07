import Submission.ProductionMorseDefiniteNoncollision
import Submission.ProductionFinalBridgeAssembly

/-!
# Final exact production wrapper with automatic definite-event kits

The minimum and maximum exterior cardinality kits are now canonical outputs of
the definite-event noncollision theorem.  The exact final bridge frontier can
therefore hide both families and leave only the saddle supply and the
bridge-indexed exact reduction as production inputs.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

/-- Production event geometry with both definite-event families filled by the
canonical distance/noncollision construction. -/
theorem productionMorseEventGeometryKit_of_saddleSupplies {a : ℕ}
    (Ksaddle : ProductionMorseSaddleSupplies a) :
    ProductionMorseEventGeometryKit a :=
  productionMorseEventGeometryKit_of_minimalSupplies
    productionMorseMinimumExteriorCardinalityKits
    Ksaddle
    productionMorseMaximumExteriorCardinalityKits

/-- Exact final production frontier with automatic minimum and maximum kits.
Among geometric/reduction supplies, callers now provide only `Ksaddle` and
`Kbridge`. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_saddleExactBridgeSupplies
    {a : ℕ}
    (Ksaddle : ProductionMorseSaddleSupplies a)
    (Kbridge : ∀ {z : StableSpherePi (a + 2)}
      (B : BridgeData (a + 2) z),
        Nonempty (ConcreteConfigurationBridgeExactReduction.Data a B))
    (x : UnitSphere (EuclideanSpace ℝ (Fin (a + 3)))) :
    Nonempty
      (HomotopyGroup.Pi (a + 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a + 3))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  pi_succ_sphere_n_mulEquiv_zmod_two_of_minimalExactProductionSupplies
    productionMorseMinimumExteriorCardinalityKits
    Ksaddle
    productionMorseMaximumExteriorCardinalityKits
    Kbridge x

end Submission
