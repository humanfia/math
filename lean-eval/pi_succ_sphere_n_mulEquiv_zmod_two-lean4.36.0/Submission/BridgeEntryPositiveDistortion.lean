import Mathlib
import Submission.ConcreteConfigurationEntryRotationField

/-!
# Positive-definite distortion in the bridge-entry first-jet residual

`ConcreteConfigurationEntryRotationField` closes the bridge entry from a
slotwise family of null `SO(m+2)` loops solving the circlewise jet equation
**up to a distortion gauge `A₀`**, where the committed admissibility condition
on `A₀` is the Neumann-series bound `‖1 - A₀ x‖ < 1`
(`nonempty_toFirstSource_of_canonicalLoopDistortedJet`,
`nonempty_toFirstSource_of_circleJet`, `FrameJetRealization.A_nearIdentity`).

That bound is the wrong currency for the intended construction, and it is the
reason the committed residual `FrameJetRealization` is not provable as stated.
The distortion is not an arbitrary small perturbation: it is the *positive
factor of the polar decomposition* of the canonical transition automorphism

`Φ(p) = D Y(p) ∘ D X(p)⁻¹ ∈ GL(m+2)`,

`X` being the background-harmonized discrepancy-gauge endpoint and `Y` the
placed literal first compact head.  Writing `Φ = R · P` with `R ∈ O(m+2)` and
`P = (Φᵀ Φ)^{1/2}` positive definite is the *only* canonical way to separate
the obstructed `SO`-loop part of `Φ` from its unobstructed part, and the
positive factor `P` obeys **no** norm bound whatsoever: its eigenvalues are the
singular values of `Φ`, which are arbitrary positive reals.  So
`‖1 - P‖ < 1` fails as soon as the two presentations differ by a normal
rescaling of size `2` anywhere on the canonical fiber, which nothing in the
development forbids — the harmonization and placement stages are built from
opaque `Classical.choice` isotopies.

This module replaces the Neumann bound by the correct hypothesis.  The
admissibility of a distortion is *not* smallness but **positive
definiteness**: if `A₀ x` has positive-definite symmetric part, i.e.

`∀ v ≠ 0, 0 < ⟪A₀ x v, v⟫`,

then the entire straight-line path `s ↦ 1 - s • (1 - A₀ x)` from the identity
to `A₀ x` consists of bijections, because the quadratic form of the path point
is the positive convex combination `(1 - s) ⟪v, v⟫ + s ⟪A₀ x v, v⟫`.  This is
strictly weaker than `‖1 - A₀ x‖ < 1` in the direction that matters (no bound
on `‖A₀ x‖` at all) and is exactly what the polar factor supplies.

Main results:

* `bijective_one_sub_smul_of_inner_pos` — the straight-line path from the
  identity to a quadratic-form-positive operator stays bijective;
* `nonempty_toFirstSource_of_canonicalLoopPositiveJet` — the positive-distortion
  analogue of `nonempty_toFirstSource_of_canonicalLoopDistortedJet`;
* `nonempty_toFirstSource_of_circlePositiveJet` — the positive-distortion
  analogue of `nonempty_toFirstSource_of_circleJet`: any slotwise family of
  circle-local `SO(m+2)` loops with vanishing `ℤ/2` class realizing the normal
  first-jet transition up to a *positive definite* distortion closes the bridge
  entry;
* `PositiveFrameJetRealization` — the corrected residual datum, and
  `ofPositiveFrameMatchAndTrace` / `nonempty_bridgeData_of_positiveFrameMatch`
  the complete `ConcreteConfigurationBridgeCobordismTrace.Data m B` built from
  it;
* `PositiveFrameJetRealization.ofExact` — the exact-agreement special case, so
  nothing available through `FrameJetRealization.ofExact` is lost.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission

/-! ## The straight-line path to a quadratic-form-positive operator -/

namespace PositiveDistortion

variable {k : ℕ}

/-- Applying the straight-line path point. -/
theorem one_sub_smul_apply (s : ℝ)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) :
    ((1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) -
        s • ((1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) - T))
      v = v - s • (v - T v) := by
  simp

/-- The quadratic form of a straight-line path point is the convex combination
of the two endpoint quadratic forms. -/
theorem inner_one_sub_smul (s : ℝ)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (v : EuclideanSpace ℝ (Fin k)) :
    ⟪((1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) -
          s • ((1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) - T))
        v, v⟫ =
      (1 - s) * ⟪v, v⟫ + s * ⟪T v, v⟫ := by
  rw [one_sub_smul_apply, inner_sub_left, real_inner_smul_left, inner_sub_left]
  ring

/-- **Positive definiteness, not smallness, is the admissibility condition.**
If the quadratic form of `T` is positive definite then every point of the
straight-line path from the identity to `T` is bijective.  No bound on `‖T‖`
is used: this is exactly the property enjoyed by the positive factor of a
polar decomposition. -/
theorem bijective_one_sub_smul_of_inner_pos
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (hT : ∀ v : EuclideanSpace ℝ (Fin k), v ≠ 0 → 0 < ⟪T v, v⟫)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Function.Bijective
      ((1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) -
        s • ((1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) - T)) := by
  set A := (1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) -
    s • ((1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) - T)
    with hAdef
  have hpos : ∀ v : EuclideanSpace ℝ (Fin k), v ≠ 0 → 0 < ⟪A v, v⟫ := by
    intro v hv
    have hvv : (0 : ℝ) < ⟪v, v⟫ := real_inner_self_pos.mpr hv
    have hTv : (0 : ℝ) < ⟪T v, v⟫ := hT v hv
    rw [hAdef, inner_one_sub_smul]
    rcases eq_or_lt_of_le hs1 with heq | hlt
    · rw [heq]
      linarith
    · have h1 : (0 : ℝ) < (1 - s) * ⟪v, v⟫ :=
        mul_pos (sub_pos.mpr hlt) hvv
      have h2 : (0 : ℝ) ≤ s * ⟪T v, v⟫ := mul_nonneg hs0 hTv.le
      linarith
  have hker : ∀ v : EuclideanSpace ℝ (Fin k), A v = 0 → v = 0 := by
    intro v hv0
    by_contra hv
    have hlt := hpos v hv
    rw [hv0, inner_zero_left] at hlt
    exact lt_irrefl (0 : ℝ) hlt
  have hinj : Function.Injective ⇑(A : EuclideanSpace ℝ (Fin k) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k)) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    exact hker v hv
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end PositiveDistortion

namespace BridgeEntryPositiveDistortion

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationBridgeCobordismTrace
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeEntry
open ConcreteConfigurationBridgeEntryChain
open ConcreteConfigurationBridgeEntryClosure
open ConcreteConfigurationEntryRotationField

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

/-! ## The positive-distortion connector -/

/-- **The positive-distortion form of the bridge-entry connector.**  A single
smooth gauge field `A₀` whose pointwise quadratic form is positive definite,
equal to the identity outside a ball, is joined to the identity by the
straight-line path; so the recorded loops need only realize the transition *up
to* `A₀`.

This is the exact analogue of
`ConcreteConfigurationEntryRotationField.nonempty_toFirstSource_of_canonicalLoopDistortedJet`
with the Neumann bound `‖1 - A₀ x‖ < 1` replaced by positive definiteness.  The
two conditions are incomparable in general, but only the latter is satisfied by
the positive factor of the polar decomposition of the transition automorphism,
which is the distortion the geometry actually produces. -/
theorem nonempty_toFirstSource_of_canonicalLoopPositiveJet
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
    (hA₀pos : ∀ (x : EuclideanSpace ℝ (Fin (m + 3)))
      (v : EuclideanSpace ℝ (Fin (m + 2))), v ≠ 0 → 0 < ⟪A₀ x v, v⟫)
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
    exact PositiveDistortion.bijective_one_sub_smul_of_inner_pos (A₀ x)
      (fun v hv => hA₀pos x v hv) hs.1 hs.2
  · intro x hx
    rw [hone x]
    exact hA₀out x hx
  · intro P theta
    rw [hone]
    exact hjet P theta

/-- **Bridge-entry connector from a slotwise family of null loops and a
positive-definite distortion.**  The null gauges are constructed from
`ℤ/2`-nullity by stable completeness; no gauge witness is an input. -/
theorem nonempty_toFirstSource_of_circlePositiveJet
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
    (hA₀pos : ∀ (x : EuclideanSpace ℝ (Fin (m + 3)))
      (v : EuclideanSpace ℝ (Fin (m + 2))), v ≠ 0 → 0 < ⟪A₀ x v, v⟫)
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
  refine nonempty_toFirstSource_of_canonicalLoopPositiveJet hm M F G
    (fun P => LocallySmoothCartesianSOLoop.smoothCartesianSOLoopOfClassZero
      (L P) (by omega) (hclass P))
    (fun P => LocallySmoothCartesianSOLoop.smoothNullGaugeDataOfClassZero
      (L P) (by omega) (hclass P))
    A₀ hA₀ hA₀pos RA hA₀out R eps eps_pos outer ?_
  intro P theta
  rw [CanonicalRotationField.cartesian_smoothCartesianSOLoopOfClassZero
    (L P) (by omega) (hclass P) (Real.cos_sq_add_sin_sq theta)]
  exact hjet P theta

/-! ## The corrected residual -/

/-- **The corrected residual geometric datum of the bridge entry.**

Identical to `ConcreteConfigurationEntryRotationField.FrameJetRealization`
except that the distortion is required to be *positive definite* rather than
*near the identity*.  The recorded frame discrepancies of `F` are `ℤ/2`-null
(`discrepancyLoop_loopClassZ2_eq_zero`), so the `SO(m+2)` half of the datum is
already discharged; what remains is that the recorded discrepancy carries the
normal first jet of the harmonized endpoint onto that of the placed head up to
a positive-definite gauge — which is exactly the statement that the polar
decomposition of the transition automorphism has the recorded loop as its
orthogonal factor. -/
structure PositiveFrameJetRealization
    (hm : 0 < m)
    {M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign}
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) where
  /-- The distortion gauge: the positive factor of the transition. -/
  A : EuclideanSpace ℝ (Fin (m + 3)) →
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2))
  A_smooth : ContDiff ℝ ∞ A
  /-- The distortion is unobstructed: its quadratic form is positive definite,
  hence the straight-line path from the identity is a path of bijections and
  therefore a free cobordism leg.  **No norm bound is imposed.** -/
  A_positive : ∀ (x : EuclideanSpace ℝ (Fin (m + 3)))
    (v : EuclideanSpace ℝ (Fin (m + 2))), v ≠ 0 → 0 < ⟪A x v, v⟫
  /-- Spatial radius outside which the distortion is trivial. -/
  A_radius : ℝ
  A_eq_id_outside : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), A_radius ≤ ‖x‖ →
    A x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2)))
  /-- On every canonical circle the recorded frame discrepancy carries the
  normal first jet of the harmonized endpoint onto that of the placed head, up
  to the positive distortion. -/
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

namespace PositiveFrameJetRealization

/-- The exact form: the recorded discrepancies *are* the normal first-jet
transitions on the canonical circles, with no distortion.  The identity is
positive definite, so nothing available through
`FrameJetRealization.ofExact` is lost. -/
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
    PositiveFrameJetRealization hm F G where
  A := fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2)))
  A_smooth := contDiff_const
  A_positive := by
    intro _ v hv
    exact real_inner_self_pos.mpr hv
  A_radius := 0
  A_eq_id_outside := fun _ _ => rfl
  jet := by
    intro P theta
    rw [ContinuousLinearMap.id_comp]
    exact jet P theta

end PositiveFrameJetRealization

/-- **Bridge-entry connector from the frame match and a positive distortion.**
Given the corrected realization datum, no further geometric hypothesis is used:
the null gauges, the global normalizing `SO(m+2)` field and its compact support
are all constructed. -/
theorem nonempty_toFirstSource_of_positiveFrameMatch
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (real : PositiveFrameJetRealization hm F G)
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (firstSourcePlacement hm Z kind tail).endpointX.g x‖) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) :=
  nonempty_toFirstSource_of_circlePositiveJet hm M F G
    (fun P => F.discrepancyLoop P)
    (fun P => discrepancyLoop_loopClassZ2_eq_zero F P)
    real.A real.A_smooth real.A_positive real.A_radius
    real.A_eq_id_outside
    R eps eps_pos outer real.jet

/-- **The bridge entry, closed on the corrected residual.**  From the actual
signed/framed orbit matching `M`, its frame-loop match `F`, a background gauge
`G`, the positive-distortion realization datum, the undeformed outer bound and
a compact trace, the complete
`ConcreteConfigurationBridgeCobordismTrace.Data m B`. -/
def ofPositiveFrameMatchAndTrace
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
    (real : PositiveFrameJetRealization hm F G)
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
    (nonempty_toFirstSource_of_positiveFrameMatch hm M F G real R eps eps_pos
      outer)

/-- **The bridge entry, closed on the corrected residual (existence form).** -/
theorem nonempty_bridgeData_of_positiveFrameMatch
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
    (real : PositiveFrameJetRealization hm F G)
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
  ⟨ofPositiveFrameMatchAndTrace hm Z kind tail M F G real R eps eps_pos outer
    trace⟩

end BridgeEntryPositiveDistortion
end Submission
