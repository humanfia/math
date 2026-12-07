import Submission.ConcreteConfigurationBridgeReduction
import Submission.ConcreteConfigurationBridgeExactReduction
import Submission.ProductionMorseDefiniteCanonicalPairingAdapter
import Submission.ProductionMorseSaddleSupply

/-!
# Final bridge-specific production assembly

The benchmark only compares signed fibers arising from bridge presentations.
Consequently the production Morse invariant should be paired directly with
`BridgeDiagonalNormalizationData`, rather than routed through the stronger
`ConfigurationReductionKit` for arbitrary signed level sets.

This file records that sharp final interface and then expands the currently
reduced event supplies and bridge-indexed finite reductions into it.  It is
the last adapter before `Submission.pi_succ_sphere_n_mulEquiv_zmod_two`.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

namespace ProductionMorseEventGeometryKit

variable {a : ℕ}

/-- Final classification from production event geometry and exactly the
bridge-specific two-standard normalizer used by the inverse PT argument. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeNormalization
    (K : ProductionMorseEventGeometryKit a)
    (N : BridgeDiagonalNormalizationData (a + 2))
    (x : UnitSphere (EuclideanSpace ℝ (Fin (a + 3)))) :
    Nonempty
      (HomotopyGroup.Pi (a + 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a + 3))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  N.pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeNormalization
    K.toSignedCobordismDeltaInvariant (by omega) (by omega) x

end ProductionMorseEventGeometryKit

/-- Assemble the final event geometry directly from definite cardinality
supplies and the strict-minimal actual saddle supplies. -/
def productionMorseEventGeometryKit_of_minimalSupplies {a : ℕ}
    (Kmin : ProductionMorseMinimumExteriorCardinalityKits a)
    (Ksaddle : ProductionMorseSaddleSupplies a)
    (Kmax : ProductionMorseMaximumExteriorCardinalityKits a) :
    ProductionMorseEventGeometryKit a :=
  productionMorseEventGeometryKit_of_reducedKits
    Kmin (frameClassKits_of_saddleSupplies Ksaddle) Kmax

/-- Exact final frontier.  No all-presentations configuration reducer and no
raw Morse model/frame data remain: callers supply only the reduced production
event families and bridge-indexed concrete reductions. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_minimalProductionSupplies
    {a : ℕ} (h3 : 3 ≤ a + 2)
    (Kmin : ProductionMorseMinimumExteriorCardinalityKits a)
    (Ksaddle : ProductionMorseSaddleSupplies a)
    (Kmax : ProductionMorseMaximumExteriorCardinalityKits a)
    (Kbridge : ∀ {z : StableSpherePi (a + 2)}
      (B : BridgeData (a + 2) z),
        Nonempty (ConcreteConfigurationBridgeReduction.Data a h3 B))
    (x : UnitSphere (EuclideanSpace ℝ (Fin (a + 3)))) :
    Nonempty
      (HomotopyGroup.Pi (a + 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a + 3))) 1) x ≃*
        Multiplicative (ZMod 2)) := by
  let K := productionMorseEventGeometryKit_of_minimalSupplies
    Kmin Ksaddle Kmax
  let N := ConcreteConfigurationBridgeReduction.toBridgeDiagonalNormalizationData
    a h3 Kbridge
  exact K.pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeNormalization N x

/-- Sharper exact-trace frontier.  Intermediate configuration normalizers are
absent: each bridge supplies one initial connector into its deterministic
compact trace, whose remaining endpoints are literal equalities. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_minimalExactProductionSupplies
    {a : ℕ}
    (Kmin : ProductionMorseMinimumExteriorCardinalityKits a)
    (Ksaddle : ProductionMorseSaddleSupplies a)
    (Kmax : ProductionMorseMaximumExteriorCardinalityKits a)
    (Kbridge : ∀ {z : StableSpherePi (a + 2)}
      (B : BridgeData (a + 2) z),
        Nonempty (ConcreteConfigurationBridgeExactReduction.Data a B))
    (x : UnitSphere (EuclideanSpace ℝ (Fin (a + 3)))) :
    Nonempty
      (HomotopyGroup.Pi (a + 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (a + 3))) 1) x ≃*
        Multiplicative (ZMod 2)) := by
  let K := productionMorseEventGeometryKit_of_minimalSupplies
    Kmin Ksaddle Kmax
  let N :=
    ConcreteConfigurationBridgeExactReduction.toBridgeDiagonalNormalizationData
      a Kbridge
  exact K.pi_succ_sphere_n_mulEquiv_zmod_two_of_bridgeNormalization N x

end Submission
