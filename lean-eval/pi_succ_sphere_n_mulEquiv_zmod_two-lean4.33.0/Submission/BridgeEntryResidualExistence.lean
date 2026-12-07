import Mathlib
import Submission.BridgeEntryTransitionDatumExistence
import Submission.CanonicalPlacementTauField

/-!
# The bridge-entry residual: the uniform outer bound

`BridgeEntryTransitionDatumExistence.Residual` has two fields.  This file
discharges the second one, `outer`, outright.

The mechanism is the **background plateau**.  Both maps of the undeformed pair
are, far away from the origin, literally the constant `compactBackground m`:

* the placed standard configuration is the canonical placement pullback of
  `standardTarget hm B`, which is a `FlatSignedConfiguration` — its defining
  map *is* `compactBackground m` outside its own radius;
* the background-harmonized bridge endpoint is the compact background gauge
  applied to the finite discrepancy gauge applied to the matched placed
  bridge source; the discrepancy gauge is the identity outside
  `CanonicalRotationField.outerRadius`
  (`spatialGauge_eq_one_of_outerRadius_le`), the matched placed source is the
  double ambient pullback of `B.fls`, whose defining map is the native
  background `-B.y` outside radius `m + 4` (`BridgeData.fls_flatOutside`), and
  the background gauge carries `-B.y` to `compactBackground m`
  (`BridgeCompactBackgroundGauge.Data.gauge_one_apply_source`).

The only interface that was missing is the **properness of the endpoint
ambient diffeomorphism**: `A.inverse 1` maps the complement of a large ball
into the complement of any prescribed ball.  That is proved here directly from
the `SmoothAmbientIsotopy` fields, by exactly the argument the structure
already uses for `pullback.fiber_bounded`: the preimage of a closed ball under
`A.inverse 1` is `A.forward 1 '' closedBall`, a continuous image of a compact
set, hence bounded.

With both plateaus in hand the convex combination is constant far out, so the
uniform lower bound is `‖compactBackground m‖`.

Main results:

* `SmoothAmbientIsotopy.exists_radius_lt_norm_inverse` — properness;
* `EventuallyConst` and its two transport lemmas;
* `residual_outer` — the `outer` field of `Residual`, for every bridge.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace BridgeEntryResidualExistence

/-! ## Properness of the endpoint ambient diffeomorphism -/

/-- **The endpoint ambient diffeomorphism is proper.**  Outside a large enough
ball, `A.inverse 1` takes values outside any prescribed ball.

This is the only fact about the placement interfaces the outer bound needs,
and it uses nothing beyond the `SmoothAmbientIsotopy` fields themselves. -/
theorem exists_radius_lt_norm_inverse {n : ℕ} (A : SmoothAmbientIsotopy n)
    (K : ℝ) :
    ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin (n + 1)), R ≤ ‖x‖ →
      K < ‖A.inverse 1 x‖ := by
  have hcompact : IsCompact (A.forward 1 ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) K) :=
    (isCompact_closedBall _ _).image (A.contDiff_forward_slice 1).continuous
  obtain ⟨R₀, hR₀⟩ := hcompact.isBounded.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin (n + 1)))
  refine ⟨R₀ + 1, fun x hx => ?_⟩
  by_contra hcon
  have hle : ‖A.inverse 1 x‖ ≤ K := not_lt.mp hcon
  have hmem : A.inverse 1 x ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hle
  have hximg : x ∈ A.forward 1 ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) K :=
    ⟨A.inverse 1 x, hmem, A.right_inv 1 ⟨zero_le_one, le_rfl⟩ x⟩
  have hball := hR₀ hximg
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  linarith

/-! ## Maps which are constant far from the origin -/

/-- The map equals the constant `c` outside some ball centred at the origin. -/
def EventuallyConst {k l : ℕ}
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l))
    (c : EuclideanSpace ℝ (Fin l)) : Prop :=
  ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin k), R ≤ ‖x‖ → g x = c

/-- Flatness outside a ball around any centre gives eventual constancy. -/
theorem eventuallyConst_of_flatOutside {n : ℕ} {X : FramedLevelSet n}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (h : X.FlatOutside c p R) : EventuallyConst X.g c := by
  refine ⟨R + ‖p‖, fun x hx => ?_⟩
  refine h x ?_
  have hsub : ‖x‖ - ‖p‖ ≤ ‖x - p‖ := norm_sub_norm_le x p
  rw [dist_eq_norm]
  linarith

/-- **Eventual constancy survives an ambient pullback**, by properness. -/
theorem eventuallyConst_pullback {n : ℕ} (A : SmoothAmbientIsotopy n)
    {X : FramedLevelSet n} {c : EuclideanSpace ℝ (Fin n)}
    (h : EventuallyConst X.g c) :
    EventuallyConst (A.pullback X).g c := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨R, hR⟩ := exists_radius_lt_norm_inverse A K
  exact ⟨R, fun x hx => hK _ (hR x hx).le⟩

/-- The placement endpoint is literally the ambient pullback. -/
theorem endpointX_eq_pullback {m : ℕ} {X : FramedLevelSet (m + 2)}
    (P : ConcreteConfigurationConfigure.ComponentPlacementData m X) :
    P.endpointX = P.ambient.pullback X := rfl

/-! ## The two plateaus -/

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open BridgeEntryStandardTarget
open ConcreteConfigurationBridgeOrbitMatching
open ConcreteConfigurationBridgeEntryChain (canonicalGaugeData)

variable {m : ℕ} {z : StableSpherePi (m + 2)}

/-- **The placed standard configuration plateaus at the compact
background.** -/
theorem eventuallyConst_targetPlacement (hm : 0 < m)
    (A : FlatSignedConfiguration (m + 2) (compactBackground m)) :
    EventuallyConst (targetPlacement hm A.X).endpointX.g
      (compactBackground m) := by
  rw [endpointX_eq_pullback]
  exact eventuallyConst_pullback _ (eventuallyConst_of_flatOutside A.flatOutside)

/-- **The matched placed bridge source plateaus at the native
background.** -/
theorem eventuallyConst_matchedPlacedX {B : BridgeData (m + 2) z} (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T) :
    EventuallyConst (matchedPlacedX hm M).g (-B.y) := by
  have hB : EventuallyConst B.fls.g (-B.y) :=
    eventuallyConst_of_flatOutside B.fls_flatOutside
  have hSrc : EventuallyConst (sourcePlacement (B := B) hm).endpointX.g (-B.y) := by
    rw [endpointX_eq_pullback]
    exact eventuallyConst_pullback _ hB
  exact eventuallyConst_pullback (M.matchingAmbient hm) hSrc

/-- **The background-harmonized bridge endpoint plateaus at the compact
background.**

Far from the origin the finite discrepancy gauge is the identity
(`spatialGauge_eq_one_of_outerRadius_le`) and the matched placed source is the
native background, which the compact background gauge carries to
`compactBackground m`. -/
theorem eventuallyConst_harmonizedEndpoint {B : BridgeData (m + 2) z}
    (hm : 0 < m) {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    EventuallyConst (harmonizedEndpoint hm M F G).g (compactBackground m) := by
  obtain ⟨R₀, hR₀⟩ := eventuallyConst_matchedPlacedX hm M
  refine ⟨max R₀ (CanonicalRotationField.outerRadius (targetField m Y)),
    fun x hx => ?_⟩
  have hx1 : R₀ ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hx2 : CanonicalRotationField.outerRadius (targetField m Y) ≤ ‖x‖ :=
    le_trans (le_max_right _ _) hx
  have hgauge : SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
      (targetField m Y) (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm)
      1 x = 1 :=
    CanonicalRotationField.spatialGauge_eq_one_of_outerRadius_le
      (targetField m Y) (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm)
      1 hx2
  have hstep : (discrepancyHomotopy hm M F).toCobordism.X₁.g x =
      SOFrameGauge.toCLM
        (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
          (targetField m Y) (F.smoothDiscrepancyLoop hm)
          (F.smoothNullGauge hm) 1 x)
        ((matchedPlacedX hm M).g x) := rfl
  have hstep2 : (discrepancyHomotopy hm M F).toCobordism.X₁.g x =
      (matchedPlacedX hm M).g x := by
    rw [hstep, hgauge, SOFrameGauge.toCLM_one, ContinuousLinearMap.id_apply]
  rw [harmonizedEndpoint_g hm M F G x, hstep2, hR₀ x hx1]
  exact G.gauge_one_apply_source x

/-! ## The `outer` field of the residual -/

/-- **The uniform outer bound on the undeformed pair**, for every bridge.

Both maps plateau at `compactBackground m`, so every convex combination is
that constant far from the origin, and `‖compactBackground m‖` is a uniform
lower bound. -/
theorem residual_outer (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2))
    (B : BridgeData (m + 2) z) :
    ∃ R eps : ℝ, 0 < eps ∧ ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm (standardMatch Iv hm B)
              (standardFrameMatch Iv hm B) (canonicalGaugeData B)).g x +
          r • (targetPlacement hm (standardTarget hm B).X).endpointX.g x‖ := by
  obtain ⟨R₁, h₁⟩ := eventuallyConst_harmonizedEndpoint hm
    (standardMatch Iv hm B) (standardFrameMatch Iv hm B) (canonicalGaugeData B)
  obtain ⟨R₂, h₂⟩ := eventuallyConst_targetPlacement hm (standardTarget hm B)
  refine ⟨max R₁ R₂, ‖compactBackground m‖, ?_, ?_⟩
  · rw [norm_pos_iff]
    exact CompactBirth.background_ne_zero (m + 1)
  · intro x hx r _ _
    have hone : (1 - r) + r = 1 := by ring
    rw [h₁ x (le_trans (le_max_left _ _) hx),
      h₂ x (le_trans (le_max_right _ _) hx), ← add_smul, hone, one_smul]

/-! ## The tangent-field agreement -/

open CanonicalPlacementTauField

/-- **The matched placed bridge source induces the canonical unit tangent.**

The canonical placement of the bridge source already induces it
(`tauField_placedEndpoint_targetLift`), and the rematching ambient matches the
two period-one lifts parameter for parameter
(`SignedFramedOrbitEquiv.matchingAmbient_circlePoint`), so the transport is
along a further orientation-compatible ambient. -/
theorem tauField_matchedPlacedX_targetLift {B : BridgeData (m + 2) z}
    (hm : 0 < m) {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (P : (targetField m Y).OrbitIndex) (u : ℝ) :
    tauField (matchedPlacedX hm M).g
        (TamedField.FourierEmbeddingTrack.targetLift (V := targetField m Y)
          (ConcreteConfigurationConfigure.dimension_ge_two m) P u) =
      canonTau (ConcreteConfigurationConfigure.dimension_ge_two m) u := by
  obtain ⟨O, rfl⟩ := M.orbitEquiv.surjective P
  have hfib : ∀ t : ℝ,
      TamedField.FourierEmbeddingTrack.targetLift
          (V := (ConcreteConfigurationConfigure.field m : TamedField B.fls))
          (ConcreteConfigurationConfigure.dimension_ge_two m) O t ∈
        (sourcePlacement (B := B) hm).endpointX.fiber := by
    intro t
    rw [(sourcePlacement (B := B) hm).endpoint_fiber]
    exact CanonicalCircleFrameClass.point_mem_targetUnion
      (ConcreteConfigurationConfigure.field m)
      (ConcreteConfigurationConfigure.dimension_ge_two m) O (2 * Real.pi * t)
  have htau : ∀ t : ℝ,
      tauField (sourcePlacement (B := B) hm).endpointX.g
          (TamedField.FourierEmbeddingTrack.targetLift
            (V := (ConcreteConfigurationConfigure.field m : TamedField B.fls))
            (ConcreteConfigurationConfigure.dimension_ge_two m) O t) =
        canonTau (ConcreteConfigurationConfigure.dimension_ge_two m) t :=
    fun t => tauField_placedEndpoint_targetLift (sourcePlacement (B := B) hm) O t
  have hcomp : ∀ t : ℝ,
      TamedField.FourierEmbeddingTrack.targetLift (V := targetField m Y)
          (ConcreteConfigurationConfigure.dimension_ge_two m)
          (M.orbitEquiv O) t =
        (M.matchingAmbient hm).forward 1
          (TamedField.FourierEmbeddingTrack.targetLift
            (V := (ConcreteConfigurationConfigure.field m : TamedField B.fls))
            (ConcreteConfigurationConfigure.dimension_ge_two m) O t) := by
    intro t
    rw [TamedField.FourierEmbeddingTrack.targetLift_eq_circlePoint,
      TamedField.FourierEmbeddingTrack.targetLift_eq_circlePoint]
    exact (M.matchingAmbient_circlePoint hm O (t : AddCircle (1 : ℝ))).symm
  exact tauField_pullback_targetLift
    (ConcreteConfigurationConfigure.dimension_ge_two m) O (M.orbitEquiv O)
    (M.matchingAmbient hm) hfib htau hcomp u

/-- Angle form. -/
theorem tauField_matchedPlacedX_canonicalPoint {B : BridgeData (m + 2) z}
    (hm : 0 < m) {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (P : (targetField m Y).OrbitIndex) (theta : ℝ) :
    tauField (matchedPlacedX hm M).g
        (CanonicalRoundOrbit.point (targetField m Y)
          (ConcreteConfigurationConfigure.dimension_ge_two m) P theta) =
      canonTau (ConcreteConfigurationConfigure.dimension_ge_two m)
        (theta / (2 * Real.pi)) := by
  rw [point_eq_targetLift]
  exact tauField_matchedPlacedX_targetLift hm M P _

/-- Any `SO` gauge has positive determinant. -/
theorem det_clmMatrix_toCLM_pos {k : ℕ} (R : SOGroup k) :
    0 < (PolarDecompositionCLM.clmMatrix
      (SOFrameGauge.toCLM R :
        EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))).det := by
  have h := CanonicalCircleFrameClass.det_clmMatrix_smul_toCLM_pos
    (1 : ℝ) one_pos R
  rwa [one_smul] at h

/-- **The two codomain gauges do not turn the unit kernel field.** -/
theorem tauField_harmonizedEndpoint_eq_matchedPlacedX
    {B : BridgeData (m + 2) z} (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (P : (targetField m Y).OrbitIndex) (theta : ℝ) :
    tauField (harmonizedEndpoint hm M F G).g
        (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) =
      tauField (matchedPlacedX hm M).g
        (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) := by
  have h1 : tauField (harmonizedEndpoint hm M F G).g
      (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) =
      (1 : ℝ) • tauField (discrepancyHomotopy hm M F).toCobordism.X₁.g
        (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) :=
    CanonicalCircleFrameClass.tauField_gaugeTransform_of_det_pos
      (discrepancyHomotopy hm M F).toCobordism.X₁ (G.gauge 1)
      (contDiff_gauge_slice G.gauge_smooth 1)
      (fun x => G.gauge_bijective 1 x)
      (CanonicalCircleFrameClass.point_mem_gaugeEndpoint_fiber hm M F P theta)
      (CanonicalCircleFrameClass.det_clmMatrix_smul_toCLM_pos
        (G.scalar 1) (G.scalar_pos 1) (G.soPath.Q 1))
  have h2 : tauField (discrepancyHomotopy hm M F).toCobordism.X₁.g
      (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) =
      (1 : ℝ) • tauField (matchedPlacedX hm M).g
        (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) :=
    CanonicalCircleFrameClass.tauField_gaugeTransform_of_det_pos
      (matchedPlacedX hm M)
      (fun x => SOFrameGauge.toCLM
        (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
          (targetField m Y) (F.smoothDiscrepancyLoop hm)
          (F.smoothNullGauge hm) 1 x))
      (SOFrameGauge.contDiff_toCLM (fun i j =>
        ((SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge_smooth
          (targetField m Y) (F.smoothDiscrepancyLoop hm)
          (F.smoothNullGauge hm) i j)).comp
          (contDiff_const.prodMk contDiff_id)))
      (fun x => SOFrameGauge.toCLM_bijective _)
      (CanonicalCircleFrameClass.point_mem_matchedPlaced_fiber hm M P theta)
      (det_clmMatrix_toCLM_pos _)
  rw [h1, h2, one_smul, one_smul]

/-- **The tangent-field agreement**, for every bridge. -/
theorem residual_tau (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2))
    (B : BridgeData (m + 2) z)
    (P : (targetField m (standardTarget hm B).X).OrbitIndex) (theta : ℝ) :
    tauField (targetPlacement hm (standardTarget hm B).X).endpointX.g
        (CanonicalRoundOrbit.point (targetField m (standardTarget hm B).X)
          (by omega) P theta) =
      tauField (harmonizedEndpoint hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B) (canonicalGaugeData B)).g
        (CanonicalRoundOrbit.point (targetField m (standardTarget hm B).X)
          (by omega) P theta) := by
  have htarget := tauField_placedEndpoint_canonicalPoint
    (targetPlacement hm (standardTarget hm B).X) P theta
  have hsource := tauField_matchedPlacedX_canonicalPoint hm
    (standardMatch Iv hm B) P theta
  have hgauge := tauField_harmonizedEndpoint_eq_matchedPlacedX hm
    (standardMatch Iv hm B) (standardFrameMatch Iv hm B)
    (canonicalGaugeData B) P theta
  rw [hgauge, hsource, htarget]

/-! ## The residual, and the benchmark conclusion -/

/-- **The bridge-side residual is a theorem.**

Both of its fields are now proved: the tangent-field agreement by transporting
the orientation through the placement isotopies, the orbit matching and the
two codomain gauges, and the outer bound by the background plateau. -/
theorem residual (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2)) :
    BridgeEntryTransitionDatumExistence.Residual m hm Iv where
  tau := fun {_z} B P theta => residual_tau hm Iv B P theta
  outer := fun {_z} B => residual_outer hm Iv B

set_option maxHeartbeats 4000000 in
/-- **The benchmark conclusion from the signed-cobordism delta invariant
alone**, with no bridge-side hypothesis. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_deltaInvariant
    (m : ℕ) (Iv : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  BridgeEntryTransitionDatumExistence.pi_succ_sphere_n_mulEquiv_zmod_two_of_deltaInvariant
    m Iv hm (residual m hm Iv) x

end BridgeEntryResidualExistence
end Submission
