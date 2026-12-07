import Mathlib
import Submission.ConcreteConfigurationEntryFrameJet

/-!
# The normalizing `SO(m+2)` field of the bridge entry

`ConcreteConfigurationEntryFrameJet` reduced the bridge entry to one socket:

`ConcreteConfigurationEntryFrameJet.ofRotationJetAndTrace` produces the
complete `ConcreteConfigurationBridgeCobordismTrace.Data m B` from

* an `SO(m+2)`-valued field `Rot : ℝ → ℝ^{m+3} → SO(m+2)`, entrywise jointly
  smooth, with `Rot 0 = 1` — i.e. an `SO` gauge *joined to the identity*, which
  is a free cobordism leg;
* the **fiberwise jet equation** `D Y(p) = Rot 1 p ∘ D X(p)` on the canonical
  fiber, where `X` is the background-harmonized discrepancy-gauge endpoint and
  `Y` is the placed literal first compact head;
* the uniform outer bound, and a compact trace.

This module builds that field.

## The geometry that makes it possible

The canonical fiber is not an abstract compact one-manifold: after placement
and rematching it is literally the finite union of *round unit circles*
`CanonicalRoundOrbit.targetUnion`, one per orbit slot, sitting in a common
coordinate plane with centres separated along `e₂`
(`harmonized_fiber_eq_targetUnion` below).  Consequently:

* Every fiber point is a canonical point `CanonicalRoundOrbit.point W P θ`
  (`exists_canonicalPoint_of_mem_targetUnion`), so the fiberwise jet equation
  is a *circlewise* condition, one closed `SO(m+2)` loop per slot.

* The committed finite canonical gauge
  `SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge` converts a family
  of null-gauge data — one per slot — into exactly the required global field:
  jointly smooth, equal to `1` at time `0`, and equal on the circle of slot
  `P` to the prescribed loop of that slot, all other factors being supported
  in disjoint tubes.

* Because each factor is the identity off its own radius-`1/3` tube, the
  assembled field is the identity outside a ball
  (`spatialGauge_eq_one_of_outerRadius_le`).  Hence
  `SameFiberFrameJetNormalization.outer_of_gauge_eq_id_outside` applies and
  the outer bound is required only for the *undeformed* pair: normalizing
  costs nothing at spatial infinity.

## The residual, and why `F` is exactly what removes the obstruction

The transition automorphism `Φ(p) = D Y(p) ∘ D X(p)⁻¹` is canonical and
bijective on the fiber (`transition_unique`, `transition_bijective`), so the
jet equation *forces* `Rot 1 = Φ` there; the only obstruction to connecting
such a field to the identity through `SO` fields is the `ℤ/2` class of the
loop it traces along each fiber circle.  `M.ActualFrameLoopMatch` is precisely
the certificate that the matched source and target frame loops carry equal
`ℤ/2` classes, and therefore that every *discrepancy* loop
`target * source⁻¹` is null (`discrepancy_loopClassZ2_eq_zero`).  So the
residual input is only the **realization** statement: that the recorded
discrepancy loops are the actual normal-jet transitions along the canonical
circles.  Everything else — nullity, the null gauges, the global field, its
smoothness, its value at time `0`, its support, and the outer bound — is
constructed here.

Contents:

* `CanonicalRotationField` — the generic half: fiber points are canonical
  points, the finite canonical gauge is the identity far away, and its time-one
  value on each canonical circle is the prescribed loop.
* `nonempty_toFirstSource_of_canonicalLoopJet` / `…_of_circleJet` — the bridge
  entry connector from a slotwise loop family solving the circlewise jet
  equation (with null gauges, resp. with `ℤ/2`-nullity).
* `FrameJetRealization` — the residual datum: the recorded frame discrepancies
  of `F` realize the normal first-jet transition on every canonical circle.
* `ofFrameMatchAndTrace` / `nonempty_bridgeData_of_frameMatch` — the complete
  `ConcreteConfigurationBridgeCobordismTrace.Data m B` from the realization
  datum, the undeformed outer bound, and a compact trace.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission

/-! ## Generic canonical-circle rotation fields -/

namespace CanonicalRotationField

/-! ### Every fiber point is a canonical point -/

/-- Cartesian coordinates of the class of a real number in `AddCircle 1`. -/
theorem addCircleCartesian_coe_real (t : ℝ) :
    addCircleCartesian ((t : AddCircle (1 : ℝ))) =
      (Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)) := by
  apply Prod.ext
  · change (((AddCircle.homeomorphCircle one_ne_zero
        ((t : AddCircle (1 : ℝ))) : Circle) : ℂ).re) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Circle.coe_exp, Complex.exp_mul_I]
    norm_num
    have harg : (2 : ℂ) * (Real.pi : ℂ) * (t : ℂ) =
        ((2 * Real.pi * t : ℝ) : ℂ) := by norm_num
    rw [harg, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    simp
  · change (((AddCircle.homeomorphCircle one_ne_zero
        ((t : AddCircle (1 : ℝ))) : Circle) : ℂ).im) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
      Circle.coe_exp, Complex.exp_mul_I]
    norm_num
    have harg : (2 : ℂ) * (Real.pi : ℂ) * (t : ℂ) =
        ((2 * Real.pi * t : ℝ) : ℂ) := by norm_num
    rw [harg, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    simp

section Points

variable {n : ℕ} {X : FramedLevelSet n}

/-- Every point of a canonical round target circle is a canonical point. -/
theorem exists_theta_of_mem_target (V : TamedField X) (h2 : 2 ≤ n)
    (P : V.OrbitIndex) {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ CanonicalRoundOrbit.target V h2 P) :
    ∃ theta : ℝ, p = CanonicalRoundOrbit.point V h2 P theta := by
  obtain ⟨a, rfl⟩ := hp
  induction a using QuotientAddGroup.induction_on with
  | H t =>
      refine ⟨2 * Real.pi * t, ?_⟩
      rw [CanonicalRoundOrbit.circlePoint, CanonicalRoundOrbit.point,
        addCircleCartesian_coe_real t]

/-- A canonical point lies on its canonical circle. -/
theorem point_mem_target (V : TamedField X) (h2 : 2 ≤ n)
    (P : V.OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 P theta ∈
      CanonicalRoundOrbit.target V h2 P := by
  refine ⟨((theta / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [CanonicalRoundOrbit.circlePoint, addCircleCartesian_coe_real]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by
    have := Real.pi_pos
    positivity
  rw [mul_div_cancel₀ theta hpi]
  rfl

/-- **The canonical fiber is swept by canonical points.**  This is what turns
the fiberwise jet equation into a circlewise one. -/
theorem exists_canonicalPoint_of_mem_targetUnion (V : TamedField X)
    (h2 : 2 ≤ n) {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ CanonicalRoundOrbit.targetUnion V h2) :
    ∃ (P : V.OrbitIndex) (theta : ℝ),
      p = CanonicalRoundOrbit.point V h2 P theta := by
  obtain ⟨P, hP⟩ := Set.mem_iUnion.mp hp
  obtain ⟨theta, htheta⟩ := exists_theta_of_mem_target V h2 P hP
  exact ⟨P, theta, htheta⟩

end Points

/-! ### The assembled field is the identity far from the origin -/

section Support

variable {m : ℕ}

/-- Points far from the unit circle lie outside the outer tube. -/
theorem not_mem_tubeRegion_of_norm
    {v : EuclideanSpace ℝ (Fin (m + 3))} (hv : 4 / 3 ≤ ‖v‖) :
    v ∉ tubeRegion (m := m) (1 / 3) := by
  intro hmem
  have hlt : tubeDistSq v < (1 / 3 : ℝ) ^ 2 := hmem
  have hrad : rad v ≤ ‖v‖ := rad_le_norm v
  have hval : tubeDistSq v = ‖v‖ ^ 2 + 1 - 2 * rad v := rfl
  nlinarith

/-- A uniform bound for the norms of the canonical slot centres. -/
theorem norm_center_le {X₀ : FramedLevelSet (m + 2)} (V₀ : TamedField X₀)
    (O : V₀.OrbitIndex) :
    ‖CanonicalRoundOrbit.center V₀ (by omega : 2 ≤ m + 2) O‖ ≤
      X₀.fiberBoundingRadius + 3 + 4 * (Fintype.card V₀.OrbitIndex : ℝ) := by
  have he : ‖CanonicalRoundOrbit.e₂ (n := m + 2) (by omega : 2 ≤ m + 2)‖ = 1 := by
    rw [CanonicalRoundOrbit.e₂]
    simp
  have hslot : ((V₀.orbitSlot O : ℕ) : ℝ) ≤ (Fintype.card V₀.OrbitIndex : ℝ) := by
    have h : (V₀.orbitSlot O : ℕ) ≤ Fintype.card V₀.OrbitIndex :=
      le_of_lt (V₀.orbitSlot O).isLt
    exact_mod_cast h
  have hnn : (0 : ℝ) ≤ X₀.fiberBoundingRadius + 3 + 4 * (V₀.orbitSlot O : ℕ) := by
    have h1 := X₀.fiberBoundingRadius_nonneg
    have h2 : (0 : ℝ) ≤ ((V₀.orbitSlot O : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [CanonicalRoundOrbit.center, norm_smul, he, mul_one, Real.norm_eq_abs,
    abs_of_nonneg hnn]
  linarith

/-- A radius outside which every canonical slot tube has been left. -/
def outerRadius {X₀ : FramedLevelSet (m + 2)} (V₀ : TamedField X₀) : ℝ :=
  X₀.fiberBoundingRadius + 3 + 4 * (Fintype.card V₀.OrbitIndex : ℝ) + 2

variable {X₀ : FramedLevelSet (m + 2)} (V₀ : TamedField X₀)
variable (L₀ : V₀.OrbitIndex → SmoothCartesianSOLoop (m + 2))
variable (D₀ : ∀ O : V₀.OrbitIndex, (L₀ O).NullGaugeData)

/-- An ordered product of translated supported gauges is the identity at any
point outside every relevant outer tube. -/
theorem listSpatialGauge_eq_one_of_forall_not_mem
    (tl : List V₀.OrbitIndex) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 3)))
    (h : ∀ O ∈ tl, x - CanonicalRoundOrbit.center V₀ (by omega) O ∉
      tubeRegion (m := m) (1 / 3)) :
    SmoothCartesianSOLoop.CanonicalFiniteGauge.listSpatialGauge
      V₀ L₀ D₀ tl s x = 1 := by
  induction tl with
  | nil => rfl
  | cons O tl ih =>
      rw [SmoothCartesianSOLoop.CanonicalFiniteGauge.listSpatialGauge,
        (D₀ O).centeredSpatialGauge_eq_one_off_outer
          (CanonicalRoundOrbit.center V₀ (by omega) O) s
          (h O (by simp)),
        ih (fun Q hQ => h Q (by simp [hQ])), mul_one]

/-- **The assembled canonical field is compactly supported.**  Outside the ball
of radius `outerRadius V₀` it is literally the identity, so it costs nothing in
the outer bound. -/
theorem spatialGauge_eq_one_of_outerRadius_le
    (s : ℝ) {x : EuclideanSpace ℝ (Fin (m + 3))}
    (hx : outerRadius V₀ ≤ ‖x‖) :
    SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
      V₀ L₀ D₀ s x = 1 := by
  apply listSpatialGauge_eq_one_of_forall_not_mem
  intro O _
  apply not_mem_tubeRegion_of_norm
  have hc := norm_center_le V₀ O
  have hsub : ‖x‖ - ‖CanonicalRoundOrbit.center V₀ (by omega) O‖ ≤
      ‖x - CanonicalRoundOrbit.center V₀ (by omega) O‖ :=
    norm_sub_norm_le _ _
  rw [outerRadius] at hx
  linarith

/-- The time-one value of the assembled field on the canonical circle of a
slot, with the dimension proof supplied by the caller. -/
theorem spatialGauge_one_point (h2 : 2 ≤ m + 2)
    (P : V₀.OrbitIndex) (theta : ℝ) :
    SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge V₀ L₀ D₀ 1
        (CanonicalRoundOrbit.point V₀ h2 P theta) =
      (L₀ P).cartesian (Real.cos theta, Real.sin theta) :=
  SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge_one_canonicalPoint
    V₀ L₀ D₀ P theta

end Support

/-! ### Passing from a circle-local loop to its smooth upgrade -/

/-- On the unit circle the smooth upgrade of a circle-local loop has the same
Cartesian values as the loop itself. -/
theorem cartesian_smoothCartesianSOLoopOfClassZero
    {r : ℕ} (L : LocallySmoothCartesianSOLoop r) (hr : 3 ≤ r)
    (hclass : loopClassZ2 L.loop L.closed = 0)
    {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 = 1) :
    (LocallySmoothCartesianSOLoop.smoothCartesianSOLoopOfClassZero
        L hr hclass).cartesian z = L.cartesian z :=
  (LocallySmoothCartesianSOLoop.nullGaugeDataOfClassZero L hr hclass).endpoint_circle
    z hz

end CanonicalRotationField

/-! ## The concrete bridge entry -/

namespace ConcreteConfigurationEntryRotationField

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationBridgeCobordismTrace
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeEntry
open ConcreteConfigurationBridgeEntryChain
open ConcreteConfigurationBridgeEntryClosure

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

/-- **The canonical fiber of the bridge-entry residual is a finite union of
round circles.**  Harmonization is a codomain gauge and the discrepancy gauge
has the matched placed fiber, which is the canonical round target union of the
literal first-head source field. -/
theorem harmonized_fiber_eq_targetUnion
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    (harmonizedEndpoint hm M F G).fiber =
      CanonicalRoundOrbit.targetUnion
        (firstSourceField Z kind tail) (by omega) := by
  rw [harmonizedEndpoint_fiber hm M F G]
  exact gaugeEndpoint_fiber hm M F

/-- **The harmonized first jet on a canonical circle, factored.**  On the
canonical circle of slot `P` the first jet of the background-harmonized
discrepancy-gauge endpoint is the first jet of the matched placed source,
twisted by the recorded frame discrepancy of that slot and then by the
background gauge.  Both stages are codomain gauges, so the product rule
correction dies on the fiber.

This exhibits explicitly where the recorded discrepancy loop sits inside the
residual, and is the natural starting point for discharging
`FrameJetRealization`. -/
theorem fderiv_harmonizedEndpoint_canonicalPoint
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (P : (firstSourceField Z kind tail).OrbitIndex) (theta : ℝ) :
    fderiv ℝ (harmonizedEndpoint hm M F G).g
        (CanonicalRoundOrbit.point
          (firstSourceField Z kind tail) (by omega) P theta) =
      (G.gauge 1 (CanonicalRoundOrbit.point
          (firstSourceField Z kind tail) (by omega) P theta)).comp
        ((SOFrameGauge.toCLM
            ((F.discrepancyLoop P).cartesian
              (Real.cos theta, Real.sin theta))).comp
          (fderiv ℝ (matchedPlacedX hm M).g
            (CanonicalRoundOrbit.point
              (firstSourceField Z kind tail) (by omega) P theta))) := by
  have hmemUnion : CanonicalRoundOrbit.point
      (firstSourceField Z kind tail) (by omega) P theta ∈
      CanonicalRoundOrbit.targetUnion
        (firstSourceField Z kind tail) (by omega) :=
    Set.mem_iUnion.mpr
      ⟨P, CanonicalRotationField.point_mem_target _ _ P theta⟩
  have hmem₁ : CanonicalRoundOrbit.point
      (firstSourceField Z kind tail) (by omega) P theta ∈
      (discrepancyHomotopy hm M F).toCobordism.X₁.fiber := by
    rw [gaugeEndpoint_fiber hm M F]
    exact hmemUnion
  have hmem₀ : CanonicalRoundOrbit.point
      (firstSourceField Z kind tail) (by omega) P theta ∈
      (matchedPlacedX hm M).fiber := by
    rw [matchedPlacedX_fiber hm M]
    exact hmemUnion
  have h₁ := SameFiberFrameJetNormalization.fderiv_gaugeTransform_eq
    (discrepancyHomotopy hm M F).toCobordism.X₁
    (G.gauge 1)
    (contDiff_gauge_slice G.gauge_smooth 1)
    (fun x => G.gauge_bijective 1 x)
    hmem₁
  have h₂ := SameFiberFrameJetNormalization.fderiv_gaugeTransform_eq
    (matchedPlacedX hm M)
    (fun x => SOFrameGauge.toCLM
      (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
        (firstSourceField Z kind tail)
        (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm) 1 x))
    (SOFrameGauge.contDiff_toCLM (fun i j =>
      ((SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge_smooth
        (firstSourceField Z kind tail)
        (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm) i j)).comp
        (contDiff_const.prodMk contDiff_id)))
    (fun x => SOFrameGauge.toCLM_bijective _)
    hmem₀
  have hloop : (F.smoothDiscrepancyLoop hm P).cartesian
      (Real.cos theta, Real.sin theta) =
      (F.discrepancyLoop P).cartesian (Real.cos theta, Real.sin theta) :=
    (F.nullGauge hm P).endpoint_circle _ (Real.cos_sq_add_sin_sq theta)
  have h₁' : fderiv ℝ (harmonizedEndpoint hm M F G).g
        (CanonicalRoundOrbit.point
          (firstSourceField Z kind tail) (by omega) P theta) =
      (G.gauge 1 (CanonicalRoundOrbit.point
          (firstSourceField Z kind tail) (by omega) P theta)).comp
        (fderiv ℝ (discrepancyHomotopy hm M F).toCobordism.X₁.g
          (CanonicalRoundOrbit.point
            (firstSourceField Z kind tail) (by omega) P theta)) := h₁
  have h₂' : fderiv ℝ (discrepancyHomotopy hm M F).toCobordism.X₁.g
        (CanonicalRoundOrbit.point
          (firstSourceField Z kind tail) (by omega) P theta) =
      (SOFrameGauge.toCLM
          (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
            (firstSourceField Z kind tail)
            (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm) 1
            (CanonicalRoundOrbit.point
              (firstSourceField Z kind tail) (by omega) P theta))).comp
        (fderiv ℝ (matchedPlacedX hm M).g
          (CanonicalRoundOrbit.point
            (firstSourceField Z kind tail) (by omega) P theta)) := h₂
  rw [h₁', h₂', CanonicalRotationField.spatialGauge_one_point
    (firstSourceField Z kind tail)
    (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm)
    (by omega) P theta, hloop]

/-! ### The connector from a slotwise loop family -/

/-- **Bridge-entry connector from a slotwise family of null-gauged loops,
composed with an arbitrary auxiliary gauge path.**

The assembled finite canonical gauge
`SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge` *is* the normalizing
`SO(m+2)` field: jointly smooth, equal to the identity at time `0` and outside
a ball, and equal on the canonical circle of slot `P` to the prescribed loop of
that slot.  Composing it with any gauge path `A` from the identity — which is
itself a free cobordism leg, being unobstructed — the residual becomes the
*circlewise* jet equation, and the outer bound is required for the
**undeformed** pair only. -/
theorem nonempty_toFirstSource_of_canonicalLoopPathJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (L₀ : (firstSourceField Z kind tail).OrbitIndex →
      SmoothCartesianSOLoop (m + 2))
    (D₀ : ∀ P : (firstSourceField Z kind tail).OrbitIndex,
      (L₀ P).NullGaugeData)
    (A : ℝ → EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hA : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 3)) => A p.1 p.2))
    (hAzero : ∀ x, A 0 x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (hAbij : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Function.Bijective (A s x))
    (RA : ℝ)
    (hAout : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), RA ≤ ‖x‖ →
      A 1 x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (hjet : ∀ (P : (firstSourceField Z kind tail).OrbitIndex) (theta : ℝ),
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g
          (CanonicalRoundOrbit.point
            (firstSourceField Z kind tail) (by omega) P theta) =
        (SOFrameGauge.toCLM
          ((L₀ P).cartesian (Real.cos theta, Real.sin theta))).comp
          ((A 1 (CanonicalRoundOrbit.point
              (firstSourceField Z kind tail) (by omega) P theta)).comp
            (fderiv ℝ (harmonizedEndpoint hm M F G).g
              (CanonicalRoundOrbit.point
                (firstSourceField Z kind tail) (by omega) P theta)))) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) := by
  have hsmoothSO : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 3)) =>
        SOFrameGauge.toCLM
          (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
            (firstSourceField Z kind tail) L₀ D₀ p.1 p.2)) :=
    SOFrameGauge.contDiff_toCLM
      (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge_smooth
        (firstSourceField Z kind tail) L₀ D₀)
  refine ConcreteConfigurationEntryFrameJet.nonempty_toFirstSource_of_gaugePathJet
    hm M F G
    (fun s x => (SOFrameGauge.toCLM
      (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
        (firstSourceField Z kind tail) L₀ D₀ s x)).comp (A s x))
    (hsmoothSO.clm_comp hA) ?_ ?_
    (max R (max (CanonicalRotationField.outerRadius
      (firstSourceField Z kind tail)) RA))
    eps eps_pos ?_ ?_
  · intro x
    rw [SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge_zero,
      SOFrameGauge.toCLM_one, hAzero x]
    exact ContinuousLinearMap.id_comp _
  · intro s hs x
    have hcoe : ⇑((SOFrameGauge.toCLM
        (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
          (firstSourceField Z kind tail) L₀ D₀ s x)).comp (A s x)) =
        ⇑(SOFrameGauge.toCLM
          (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
            (firstSourceField Z kind tail) L₀ D₀ s x)) ∘ ⇑(A s x) := rfl
    rw [hcoe]
    exact (SOFrameGauge.toCLM_bijective _).comp (hAbij s hs x)
  · refine SameFiberFrameJetNormalization.outer_of_gauge_eq_id_outside
      (harmonizedEndpoint hm M F G)
      (firstSourcePlacement hm Z kind tail).endpointX
      (fun x => (SOFrameGauge.toCLM
        (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
          (firstSourceField Z kind tail) L₀ D₀ 1 x)).comp (A 1 x))
      R (max (CanonicalRotationField.outerRadius
        (firstSourceField Z kind tail)) RA)
      eps ?_ outer
    intro x hx
    rw [CanonicalRotationField.spatialGauge_eq_one_of_outerRadius_le
        (firstSourceField Z kind tail) L₀ D₀ 1
        (le_trans (le_max_left _ _) hx),
      SOFrameGauge.toCLM_one,
      hAout x (le_trans (le_max_right _ _) hx)]
    exact ContinuousLinearMap.id_comp _
  · intro p hp
    have hp' : p ∈ CanonicalRoundOrbit.targetUnion
        (firstSourceField Z kind tail) (by omega) := by
      rw [← harmonized_fiber_eq_targetUnion hm M F G]
      exact hp
    obtain ⟨P, theta, rfl⟩ :=
      CanonicalRotationField.exists_canonicalPoint_of_mem_targetUnion
        (firstSourceField Z kind tail) (by omega) hp'
    rw [CanonicalRotationField.spatialGauge_one_point
      (firstSourceField Z kind tail) L₀ D₀ (by omega) P theta,
      ContinuousLinearMap.comp_assoc]
    exact hjet P theta

/-- **Bridge-entry connector from a slotwise family of null-gauged loops.**
The pure `SO(m+2)` case of `nonempty_toFirstSource_of_canonicalLoopPathJet`:
the recorded loops solve the circlewise jet equation on the nose. -/
theorem nonempty_toFirstSource_of_canonicalLoopJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (L₀ : (firstSourceField Z kind tail).OrbitIndex →
      SmoothCartesianSOLoop (m + 2))
    (D₀ : ∀ P : (firstSourceField Z kind tail).OrbitIndex,
      (L₀ P).NullGaugeData)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (hjet : ∀ (P : (firstSourceField Z kind tail).OrbitIndex) (theta : ℝ),
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g
          (CanonicalRoundOrbit.point
            (firstSourceField Z kind tail) (by omega) P theta) =
        (SOFrameGauge.toCLM
          ((L₀ P).cartesian (Real.cos theta, Real.sin theta))).comp
          (fderiv ℝ (harmonizedEndpoint hm M F G).g
            (CanonicalRoundOrbit.point
              (firstSourceField Z kind tail) (by omega) P theta))) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) := by
  refine nonempty_toFirstSource_of_canonicalLoopPathJet hm M F G L₀ D₀
    (fun _ _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    contDiff_const (fun _ => rfl)
    (fun _ _ _ => Function.bijective_id) 0 (fun _ _ => rfl)
    R eps eps_pos outer ?_
  intro P theta
  rw [ContinuousLinearMap.id_comp]
  exact hjet P theta

/-- **The near-identity distortion form.**  A single smooth gauge field `A₀`
with operator-norm distortion below one, equal to the identity outside a ball,
is joined to the identity by the straight-line path; so the recorded loops need
only realize the transition *up to* `A₀`. -/
theorem nonempty_toFirstSource_of_canonicalLoopDistortedJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (L₀ : (firstSourceField Z kind tail).OrbitIndex →
      SmoothCartesianSOLoop (m + 2))
    (D₀ : ∀ P : (firstSourceField Z kind tail).OrbitIndex,
      (L₀ P).NullGaugeData)
    (A₀ : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hA₀ : ContDiff ℝ ∞ A₀)
    (hA₀norm : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      ‖(1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) - A₀ x‖ < 1)
    (RA : ℝ)
    (hA₀out : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), RA ≤ ‖x‖ →
      A₀ x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (hjet : ∀ (P : (firstSourceField Z kind tail).OrbitIndex) (theta : ℝ),
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g
          (CanonicalRoundOrbit.point
            (firstSourceField Z kind tail) (by omega) P theta) =
        (SOFrameGauge.toCLM
          ((L₀ P).cartesian (Real.cos theta, Real.sin theta))).comp
          ((A₀ (CanonicalRoundOrbit.point
              (firstSourceField Z kind tail) (by omega) P theta)).comp
            (fderiv ℝ (harmonizedEndpoint hm M F G).g
              (CanonicalRoundOrbit.point
                (firstSourceField Z kind tail) (by omega) P theta)))) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) := by
  have hone : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      (1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) -
        (1 : ℝ) • ((1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 2))) - A₀ x) = A₀ x := by
    intro x
    rw [one_smul, sub_sub_cancel]
  refine nonempty_toFirstSource_of_canonicalLoopPathJet hm M F G L₀ D₀
    (fun s x => (1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 2))) -
      s • ((1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) - A₀ x))
    (contDiff_const.sub (contDiff_fst.smul
      (contDiff_const.sub (hA₀.comp contDiff_snd))))
    ?_ ?_ RA ?_ R eps eps_pos outer ?_
  · intro x
    ext v
    simp
  · intro s hs x
    refine SameFiberFirstJetNormalization.bijective_of_one_sub_norm_lt _ ?_
    have hsimp : (1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) -
        ((1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 2))) -
          s • ((1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
            EuclideanSpace ℝ (Fin (m + 2))) - A₀ x)) =
        s • ((1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 2))) - A₀ x) := by
      rw [sub_sub_cancel]
    rw [hsimp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have h1 := hA₀norm x
    nlinarith [norm_nonneg ((1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 2))) - A₀ x), hs.1, hs.2]
  · intro x hx
    rw [hone x]
    exact hA₀out x hx
  · intro P theta
    rw [hone]
    exact hjet P theta

/-- **Bridge-entry connector from a slotwise family of null loops.**  The
null gauges are constructed from `ℤ/2`-nullity by stable completeness; no
gauge witness is an input. -/
theorem nonempty_toFirstSource_of_circleJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (L : (firstSourceField Z kind tail).OrbitIndex →
      LocallySmoothCartesianSOLoop (m + 2))
    (hclass : ∀ P, loopClassZ2 (L P).loop (L P).closed = 0)
    (A₀ : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hA₀ : ContDiff ℝ ∞ A₀)
    (hA₀norm : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      ‖(1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) - A₀ x‖ < 1)
    (RA : ℝ)
    (hA₀out : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), RA ≤ ‖x‖ →
      A₀ x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (hjet : ∀ (P : (firstSourceField Z kind tail).OrbitIndex) (theta : ℝ),
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g
          (CanonicalRoundOrbit.point
            (firstSourceField Z kind tail) (by omega) P theta) =
        (SOFrameGauge.toCLM
          ((L P).cartesian (Real.cos theta, Real.sin theta))).comp
          ((A₀ (CanonicalRoundOrbit.point
              (firstSourceField Z kind tail) (by omega) P theta)).comp
            (fderiv ℝ (harmonizedEndpoint hm M F G).g
              (CanonicalRoundOrbit.point
                (firstSourceField Z kind tail) (by omega) P theta)))) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) := by
  refine nonempty_toFirstSource_of_canonicalLoopDistortedJet hm M F G
    (fun P => LocallySmoothCartesianSOLoop.smoothCartesianSOLoopOfClassZero
      (L P) (by omega) (hclass P))
    (fun P => LocallySmoothCartesianSOLoop.smoothNullGaugeDataOfClassZero
      (L P) (by omega) (hclass P))
    A₀ hA₀ hA₀norm RA hA₀out R eps eps_pos outer ?_
  intro P theta
  rw [CanonicalRotationField.cartesian_smoothCartesianSOLoopOfClassZero
    (L P) (by omega) (hclass P) (Real.cos_sq_add_sin_sq theta)]
  exact hjet P theta

/-! ### The residual: the recorded discrepancies realize the transition -/

/-- **The residual geometric datum of the bridge entry.**

`M.ActualFrameLoopMatch` records, for every matched orbit component, an actual
source frame loop and an actual target frame loop with equal `ℤ/2` classes.
Their pointwise discrepancy `target * source⁻¹` is therefore a *null* `SO(m+2)`
loop on each canonical circle.  What no formal manipulation can supply is that
these recorded discrepancies are the *actual normal first-jet transitions*
between the two presentations of the residual — that is this structure, and
nothing else remains. -/
structure FrameJetRealization
    (hm : 0 < m)
    {M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign}
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) where
  /-- An auxiliary distortion gauge, absorbing the unobstructed (positive,
  near-identity) part of the transition; take it to be the identity for the
  exact form (`ofExact`). -/
  A : EuclideanSpace ℝ (Fin (m + 3)) →
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2))
  A_smooth : ContDiff ℝ ∞ A
  /-- The distortion is unobstructed: it is joined to the identity by the
  straight-line path, which is therefore a free cobordism leg. -/
  A_nearIdentity : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
    ‖(1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 2))) - A x‖ < 1
  /-- Spatial radius outside which the distortion is trivial. -/
  A_radius : ℝ
  A_eq_id_outside : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), A_radius ≤ ‖x‖ →
    A x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2)))
  /-- On every canonical circle the recorded frame discrepancy carries the
  normal first jet of the harmonized endpoint onto that of the placed head. -/
  jet : ∀ (P : (firstSourceField Z kind tail).OrbitIndex) (theta : ℝ),
    fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g
        (CanonicalRoundOrbit.point
          (firstSourceField Z kind tail) (by omega) P theta) =
      (SOFrameGauge.toCLM
        ((F.discrepancyLoop P).cartesian
          (Real.cos theta, Real.sin theta))).comp
        ((A (CanonicalRoundOrbit.point
            (firstSourceField Z kind tail) (by omega) P theta)).comp
          (fderiv ℝ (harmonizedEndpoint hm M F G).g
            (CanonicalRoundOrbit.point
              (firstSourceField Z kind tail) (by omega) P theta)))

namespace FrameJetRealization

/-- The exact form: the recorded discrepancies *are* the normal first-jet
transitions on the canonical circles, with no distortion. -/
def ofExact
    (hm : 0 < m)
    {M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign}
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (jet : ∀ (P : (firstSourceField Z kind tail).OrbitIndex) (theta : ℝ),
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g
          (CanonicalRoundOrbit.point
            (firstSourceField Z kind tail) (by omega) P theta) =
        (SOFrameGauge.toCLM
          ((F.discrepancyLoop P).cartesian
            (Real.cos theta, Real.sin theta))).comp
          (fderiv ℝ (harmonizedEndpoint hm M F G).g
            (CanonicalRoundOrbit.point
              (firstSourceField Z kind tail) (by omega) P theta))) :
    FrameJetRealization hm F G where
  A := fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2)))
  A_smooth := contDiff_const
  A_nearIdentity := by
    intro x
    have h : (1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))) = 0 := by
      ext v
      simp
    rw [h, norm_zero]
    norm_num
  A_radius := 0
  A_eq_id_outside := fun _ _ => rfl
  jet := by
    intro P theta
    rw [ContinuousLinearMap.id_comp]
    exact jet P theta

end FrameJetRealization

/-- **The recorded discrepancies are null.**  This is exactly the content of
`M.ActualFrameLoopMatch`: `M` preserves the orbit frame class and `F` realizes
both classes, so every matched discrepancy loop is trivial in `π₁ SO(m+2)`. -/
theorem discrepancyLoop_loopClassZ2_eq_zero
    {M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign}
    (F : M.ActualFrameLoopMatch)
    (P : (firstSourceField Z kind tail).OrbitIndex) :
    loopClassZ2 (F.discrepancyLoop P).loop (F.discrepancyLoop P).closed = 0 :=
  LocallySmoothCartesianSOLoop.discrepancy_loopClassZ2_eq_zero
    (F.source (M.orbitEquiv.symm P)) (F.target P) (F.matched_frameClass P)

/-- **Bridge-entry connector from the frame match itself.**  Given the
realization datum, no further geometric hypothesis is used: the null gauges,
the global normalizing `SO(m+2)` field and its compact support are all
constructed. -/
theorem nonempty_toFirstSource_of_frameMatch
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (real : FrameJetRealization hm F G)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) :=
  nonempty_toFirstSource_of_circleJet hm M F G
    (fun P => F.discrepancyLoop P)
    (fun P => discrepancyLoop_loopClassZ2_eq_zero F P)
    real.A real.A_smooth real.A_nearIdentity real.A_radius
    real.A_eq_id_outside
    R eps eps_pos outer real.jet

/-! ### The complete bridge cobordism-trace data -/

/-- **The bridge entry, closed.**  From the actual signed/framed orbit
matching `M`, its frame-loop match `F`, a background gauge `G`, the
realization datum, the undeformed outer bound and a compact trace, the
complete `ConcreteConfigurationBridgeCobordismTrace.Data m B`. -/
def ofFrameMatchAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (real : FrameJetRealization hm F G)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B := by
  let Pl : ConcreteConfigurationBridgeCobordismTrace.Plan m Z
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign) :=
    ConcreteConfigurationBridgeCobordismTrace.Plan.ofLocalHeadTrace
      kind tail trace
  refine
    { zeroPairSaddle := Z
      plan := Pl
      initial := ?_ }
  exact SignedFramedLevelCobordism.nonempty_trans
    (nonempty_toGaugeEndpoint hm M F)
    (nonempty_toFirstSource_of_frameMatch hm M F G real R eps eps_pos outer)

/-- **The bridge entry, closed (existence form).** -/
theorem nonempty_bridgeData_of_frameMatch
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (real : FrameJetRealization hm F G)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    Nonempty (ConcreteConfigurationBridgeCobordismTrace.Data m B) :=
  ⟨ofFrameMatchAndTrace hm Z kind tail M F G real R eps eps_pos outer trace⟩

/-- **The bridge entry from an arbitrary slotwise family of null loops.**  The
most general form: any family of circle-local `SO(m+2)` loops with vanishing
`ℤ/2` class, realizing the normal first-jet transition on the canonical circles
up to a near-identity distortion, closes the bridge entry.  Taking the recorded
discrepancies of `F` (whose nullity is `discrepancyLoop_loopClassZ2_eq_zero`)
recovers `ofFrameMatchAndTrace`. -/
def ofCircleJetAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (L : (firstSourceField Z kind tail).OrbitIndex →
      LocallySmoothCartesianSOLoop (m + 2))
    (hclass : ∀ P, loopClassZ2 (L P).loop (L P).closed = 0)
    (A₀ : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hA₀ : ContDiff ℝ ∞ A₀)
    (hA₀norm : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      ‖(1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) - A₀ x‖ < 1)
    (RA : ℝ)
    (hA₀out : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), RA ≤ ‖x‖ →
      A₀ x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖)
    (hjet : ∀ (P : (firstSourceField Z kind tail).OrbitIndex) (theta : ℝ),
      fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g
          (CanonicalRoundOrbit.point
            (firstSourceField Z kind tail) (by omega) P theta) =
        (SOFrameGauge.toCLM
          ((L P).cartesian (Real.cos theta, Real.sin theta))).comp
          ((A₀ (CanonicalRoundOrbit.point
              (firstSourceField Z kind tail) (by omega) P theta)).comp
            (fderiv ℝ (harmonizedEndpoint hm M F G).g
              (CanonicalRoundOrbit.point
                (firstSourceField Z kind tail) (by omega) P theta))))
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B := by
  let Pl : ConcreteConfigurationBridgeCobordismTrace.Plan m Z
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign) :=
    ConcreteConfigurationBridgeCobordismTrace.Plan.ofLocalHeadTrace
      kind tail trace
  refine
    { zeroPairSaddle := Z
      plan := Pl
      initial := ?_ }
  exact SignedFramedLevelCobordism.nonempty_trans
    (nonempty_toGaugeEndpoint hm M F)
    (nonempty_toFirstSource_of_circleJet hm M F G L hclass
      A₀ hA₀ hA₀norm RA hA₀out R eps eps_pos outer hjet)

end ConcreteConfigurationEntryRotationField
end Submission
