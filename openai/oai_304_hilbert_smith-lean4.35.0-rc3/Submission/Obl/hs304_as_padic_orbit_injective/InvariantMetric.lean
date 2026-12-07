import Mathlib

/-! A compatible invariant metric for a compact group action, using orbit maps
into the supremum-metric space of continuous functions on the group. -/

namespace Submission.Obl.hs304_as_padic_orbit_injective

open Topology

noncomputable section

variable (G X : Type*) [AddGroup G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [AddAction G X] [ContinuousVAdd G X]

def orbitFunction (x : X) : C(G, X) :=
  ⟨fun g => g +ᵥ x, continuous_id.vadd continuous_const⟩

theorem continuous_orbitFunction : Continuous (orbitFunction G X) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.vadd continuous_fst

theorem orbitFunction_injective : Function.Injective (orbitFunction G X) := by
  intro x y h
  have heq := congrArg (fun f : C(G, X) => f 0) h
  simpa only [orbitFunction, ContinuousMap.coe_mk, zero_vadd] using heq

/-- This metric inherits exactly the existing topology of `X`. -/
abbrev invariantMetric : MetricSpace X := by
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact Topology.IsEmbedding.comapMetricSpace (orbitFunction G X)
    ((continuous_orbitFunction G X).isClosedEmbedding (orbitFunction_injective G X)).isEmbedding

theorem invariantMetric_topology :
    (invariantMetric G X).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) := rfl

theorem invariantMetric_dist_vadd (g : G) (x y : X) :
    letI : MetricSpace X := invariantMetric G X
    dist (g +ᵥ x) (g +ᵥ y) = dist x y := by
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  change dist (orbitFunction G X (g +ᵥ x)) (orbitFunction G X (g +ᵥ y)) =
    dist (orbitFunction G X x) (orbitFunction G X y)
  apply le_antisymm
  · apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro a
    change dist (a +ᵥ (g +ᵥ x)) (a +ᵥ (g +ᵥ y)) ≤ _
    simpa only [orbitFunction, ContinuousMap.coe_mk, add_vadd] using
      ContinuousMap.dist_apply_le_dist (f := orbitFunction G X x)
        (g := orbitFunction G X y) (a + g)
  · apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro a
    change dist (a +ᵥ x) (a +ᵥ y) ≤ _
    have h := ContinuousMap.dist_apply_le_dist
      (f := orbitFunction G X (g +ᵥ x)) (g := orbitFunction G X (g +ᵥ y)) (a - g)
    simpa only [orbitFunction, ContinuousMap.coe_mk, ← add_vadd, sub_add_cancel] using h

theorem invariantMetric_isometry (g : G) :
    letI : MetricSpace X := invariantMetric G X
    Isometry (fun x : X => g +ᵥ x) := by
  letI : MetricSpace X := invariantMetric G X
  exact Isometry.of_dist_eq (invariantMetric_dist_vadd G X g)

end

end Submission.Obl.hs304_as_padic_orbit_injective
