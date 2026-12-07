import Mathlib
import Submission.ConcreteConfigurationHarmonizedSegmentExistence

/-!
# Native-currency constructors for the bridge-entry gauge alignment

`ConcreteConfigurationHarmonizedSegmentExistence` reduced the entire bridge
entry to one residual: `HarmonizedGaugeAlignment`, a smooth path of
pointwise-invertible codomain gauges from the identity whose endpoint carries
the background-harmonized gauge-endpoint value field literally onto the
placed literal first-head value field.  The abstract certificate asks for a
family of continuous linear maps together with separate joint-smoothness,
invertibility, and identity-joining obligations.

This module discharges those obligations for every certificate shape the
surrounding tower actually manufactures, so that the residual can be supplied
in the tower's native gauge currency:

* `Path.ofRotation` — a jointly smooth `SO`-valued field starting at the
  identity (the shape produced by `SOFrameGauge.homotopy` and the finite
  null-gauge products of `CanonicalFiniteGauge`).  Invertibility and CLM
  smoothness are theorems, not inputs.

* `Path.ofPositiveScalar` — a smooth positive rescale field starting at `1`.

* `Path.ofScaledRotation` — the general product shape
  `scale • toCLM ∘ rot` of `BridgeCompactBackgroundGauge.Data.gauge`, with
  both of the above as degenerate cases.  `ScaledRotationData` packages its
  fields as one record.

* `Path.ofNearIdentity` — the *pathless* certificate: one smooth gauge field
  `A` with `A x (X.g x) = Y.g x` whose distortion satisfies
  `‖1 - A x‖ < 1`.  The joining path is constructed here by the collar ramp
  `1 - normRamp s • (1 - A x)`, invertible by the Neumann series
  (`Units.oneSub`); no homotopy datum is requested at all.  This is the
  smooth-division form of the residual: near-identity division of the placed
  value field by the harmonized value field.

* `Path.ofEq` — literal pointwise equality of the value fields.

For the concrete harmonized pair, `HarmonizedScaledRotationAlignment` names
the scaled-rotation residual and the `nonempty_harmonizedGaugeAlignment_of_*`
theorems produce the bridge-entry alignment from each certificate shape;
`ofScaledRotationAlignmentAndTrace` and `ofNearIdentityAlignmentAndTrace`
produce the complete bridge cobordism-trace data directly.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission

namespace SameFiberGaugeAlignment

/-- One minus a continuous linear map of operator norm less than one is
bijective: it is a unit by the Neumann series. -/
theorem bijective_one_sub_of_norm_lt
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (T : G →L[ℝ] G) (h : ‖T‖ < 1) :
    Function.Bijective ((1 : G →L[ℝ] G) - T) := by
  let U : (G →L[ℝ] G)ˣ := Units.oneSub T h
  have hleft : Function.LeftInverse (↑U⁻¹ : G →L[ℝ] G)
      ((1 : G →L[ℝ] G) - T) := fun u => by
    exact congrArg (fun S : G →L[ℝ] G => S u) U.inv_mul
  have hright : Function.RightInverse (↑U⁻¹ : G →L[ℝ] G)
      ((1 : G →L[ℝ] G) - T) := fun u => by
    exact congrArg (fun S : G →L[ℝ] G => S u) U.mul_inv
  exact ⟨hleft.injective, hright.surjective⟩

variable {n : ℕ}

namespace Path

variable {X Y : FramedLevelSet n}

/-- Literal pointwise equality of the value fields is an alignment. -/
def ofEq (h : ∀ x, X.g x = Y.g x) : Path X Y where
  Q _ _ := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  smooth := contDiff_const
  zero _ := rfl
  bijective _ _ _ := by
    simpa [ContinuousLinearMap.coe_id'] using Function.bijective_id
  endpoint x := h x

/-- **The `SO`-field alignment constructor.**  A jointly smooth special
orthogonal field starting at the identity whose endpoint rotation carries the
first value field onto the second is a complete alignment path: invertibility
and joint CLM smoothness are automatic.  This is exactly the certificate
shape produced by `SOFrameGauge.homotopy` and by the finite null-gauge
products of `SmoothCartesianSOLoop.CanonicalFiniteGauge`. -/
def ofRotation
    (R : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → SOGroup n)
    (hR : ∀ i j, ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
        ((R p.1 p.2 : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) i j))
    (hRzero : ∀ x, R 0 x = 1)
    (hend : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      SOFrameGauge.toCLM (R 1 x) (X.g x) = Y.g x) :
    Path X Y where
  Q s x := SOFrameGauge.toCLM (R s x)
  smooth := SOFrameGauge.contDiff_toCLM hR
  zero x := by rw [hRzero x, SOFrameGauge.toCLM_one]
  bijective s _ x := SOFrameGauge.toCLM_bijective (R s x)
  endpoint x := hend x

/-- **The positive-rescale alignment constructor.**  A smooth positive scalar
field starting at `1` whose endpoint rescales the first value field onto the
second is a complete alignment path. -/
def ofPositiveScalar
    (a : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (ha : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => a p.1 p.2))
    (hpos : ∀ s x, 0 < a s x)
    (hazero : ∀ x, a 0 x = 1)
    (hend : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      a 1 x • X.g x = Y.g x) :
    Path X Y where
  Q s x := a s x • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  smooth := ha.smul contDiff_const
  zero x := by rw [hazero x, one_smul]
  bijective s _ x := by
    have ha' : a s x ≠ 0 := (hpos s x).ne'
    constructor
    · intro u v huv
      apply smul_right_injective (EuclideanSpace ℝ (Fin n)) ha'
      simpa using huv
    · intro y
      refine ⟨(a s x)⁻¹ • y, ?_⟩
      change a s x • ((a s x)⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ ha', one_smul]
  endpoint x := by
    change a 1 x • X.g x = Y.g x
    exact hend x

/-- **The scaled-rotation alignment constructor**, the general native gauge
currency of the tower (`BridgeCompactBackgroundGauge.Data.gauge` is its
spatially constant instance): a smooth positive rescale field times a jointly
smooth `SO` rotation field, both starting at the identity, whose endpoint
carries the first value field onto the second. -/
def ofScaledRotation
    (a : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → SOGroup n)
    (ha : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => a p.1 p.2))
    (hR : ∀ i j, ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
        ((R p.1 p.2 : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) i j))
    (hpos : ∀ s x, 0 < a s x)
    (hazero : ∀ x, a 0 x = 1)
    (hRzero : ∀ x, R 0 x = 1)
    (hend : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      a 1 x • SOFrameGauge.toCLM (R 1 x) (X.g x) = Y.g x) :
    Path X Y where
  Q s x := a s x • SOFrameGauge.toCLM (R s x)
  smooth := ha.smul (SOFrameGauge.contDiff_toCLM hR)
  zero x := by
    rw [hazero x, hRzero x, SOFrameGauge.toCLM_one, one_smul]
  bijective s _ x := by
    have ha' : a s x ≠ 0 := (hpos s x).ne'
    have hA := SOFrameGauge.toCLM_bijective (R s x)
    constructor
    · intro u v huv
      apply hA.1
      apply smul_right_injective (EuclideanSpace ℝ (Fin n)) ha'
      simpa using huv
    · intro y
      obtain ⟨u, hu⟩ := hA.2 ((a s x)⁻¹ • y)
      refine ⟨u, ?_⟩
      change a s x • SOFrameGauge.toCLM (R s x) u = y
      rw [hu, smul_smul, mul_inv_cancel₀ ha', one_smul]
  endpoint x := by
    change a 1 x • SOFrameGauge.toCLM (R 1 x) (X.g x) = Y.g x
    exact hend x

/-- **The pathless near-identity alignment constructor** (smooth division
with small distortion).  One smooth gauge field `A` carrying the first value
field pointwise onto the second, with operator-norm distortion `‖1 - A x‖ <
1`, produces the entire alignment path: the collar ramp joins it to the
identity and every slice is invertible by the Neumann series.  No homotopy
datum is requested. -/
def ofNearIdentity
    (A : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ContDiff ℝ ∞ A)
    (hnorm : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        - A x‖ < 1)
    (hend : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      A x (X.g x) = Y.g x) :
    Path X Y where
  Q s x := (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    - normRamp s •
      ((1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - A x)
  smooth := contDiff_const.sub
    ((contDiff_normRamp.comp contDiff_fst).smul
      (contDiff_const.sub (hA.comp contDiff_snd)))
  zero x := by
    rw [normRamp_of_le_quarter (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    ext u
    simp
  bijective s _ x := by
    refine bijective_one_sub_of_norm_lt _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (normRamp_nonneg s)]
    calc
      normRamp s *
          ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
            - A x‖ ≤
          1 * ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ]
            EuclideanSpace ℝ (Fin n)) - A x‖ :=
        mul_le_mul_of_nonneg_right (normRamp_le_one s) (norm_nonneg _)
      _ = ‖(1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
            - A x‖ := one_mul _
      _ < 1 := hnorm x
  endpoint x := by
    rw [normRamp_of_three_quarter_le (by norm_num : (3 : ℝ) / 4 ≤ 1),
      one_smul, sub_sub_cancel]
    exact hend x

end Path

/-- The native scaled-rotation alignment certificate as one record: a smooth
positive rescale field and a jointly smooth `SO` rotation field, both
starting at the identity, whose endpoint carries the first value field onto
the second.  Everything else in `Path` is a theorem. -/
structure ScaledRotationData (X Y : FramedLevelSet n) where
  /-- The positive rescale field. -/
  scale : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ
  /-- The special orthogonal rotation field. -/
  rot : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → SOGroup n
  /-- Joint smoothness of the rescale field. -/
  scale_smooth : ContDiff ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => scale p.1 p.2)
  /-- Joint entrywise smoothness of the rotation field. -/
  rot_smooth : ∀ i j, ContDiff ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
      ((rot p.1 p.2 : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) i j)
  /-- Positivity of the rescale field. -/
  scale_pos : ∀ s x, 0 < scale s x
  /-- The rescale field starts at one. -/
  scale_zero : ∀ x, scale 0 x = 1
  /-- The rotation field starts at the identity. -/
  rot_zero : ∀ x, rot 0 x = 1
  /-- The endpoint gauge carries the first value field onto the second. -/
  endpoint : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
    scale 1 x • SOFrameGauge.toCLM (rot 1 x) (X.g x) = Y.g x

namespace ScaledRotationData

variable {X Y : FramedLevelSet n}

/-- The scaled-rotation certificate is a complete alignment path. -/
def toPath (D : ScaledRotationData X Y) : Path X Y :=
  Path.ofScaledRotation D.scale D.rot D.scale_smooth D.rot_smooth
    D.scale_pos D.scale_zero D.rot_zero D.endpoint

end ScaledRotationData

end SameFiberGaugeAlignment

/-! ## The concrete harmonized pair -/

namespace ConcreteConfigurationGaugeAlignmentExistence

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationBridgeCobordismTrace
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeEntry
open ConcreteConfigurationStraightLineAdmissibilityExistence
open ConcreteConfigurationBridgeEntryChain
open ConcreteConfigurationHarmonizedSegmentExistence

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

/-- **The residual in the tower's native currency.**  A smooth positive
rescale field and a jointly smooth `SO` rotation field, both starting at the
identity, whose endpoint carries the background-harmonized gauge-endpoint
value field onto the placed literal first-head value field.  This is the
certificate shape actually manufactured by the tower's background-gauge and
finite null-gauge generators. -/
abbrev HarmonizedScaledRotationAlignment
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    Type :=
  SameFiberGaugeAlignment.ScaledRotationData
    (harmonizedEndpoint hm M F G)
    (firstSourcePlacement hm Z kind tail).endpointX

variable {hm : 0 < m}
variable {M : SignedFramedOrbitEquiv
  (ConcreteConfigurationConfigure.field m : TamedField B.fls)
  (firstSourceField Z kind tail)
  B.fiberSign (firstSourceFlat Z kind tail).sign}
variable {F : M.ActualFrameLoopMatch}
variable {G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)}

/-- The native scaled-rotation certificate produces the bridge-entry gauge
alignment. -/
theorem nonempty_harmonizedGaugeAlignment_of_scaledRotation
    (A : HarmonizedScaledRotationAlignment hm M F G) :
    Nonempty (HarmonizedGaugeAlignment hm M F G) :=
  ⟨A.toPath⟩

/-- The pathless near-identity certificate produces the bridge-entry gauge
alignment: one smooth gauge field with distortion below one carrying the
harmonized value field onto the placed value field. -/
theorem nonempty_harmonizedGaugeAlignment_of_nearIdentity
    (A : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hA : ContDiff ℝ ∞ A)
    (hnorm : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      ‖(1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) - A x‖ < 1)
    (hend : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      A x ((harmonizedEndpoint hm M F G).g x) =
        (firstSourcePlacement hm Z kind tail).endpointX.g x) :
    Nonempty (HarmonizedGaugeAlignment hm M F G) :=
  ⟨SameFiberGaugeAlignment.Path.ofNearIdentity A hA hnorm hend⟩

/-- The alignment residual splits legwise through any intermediate
presentation. -/
theorem nonempty_harmonizedGaugeAlignment_of_legs
    (C : FramedLevelSet (m + 2))
    (D₁ : SameFiberGaugeAlignment.Path (harmonizedEndpoint hm M F G) C)
    (D₂ : SameFiberGaugeAlignment.Path C
      (firstSourcePlacement hm Z kind tail).endpointX) :
    Nonempty (HarmonizedGaugeAlignment hm M F G) :=
  ⟨D₁.trans D₂⟩

/-- The native certificate chains through to the complete
gauge-endpoint-to-first-source bridge-entry connector. -/
theorem nonempty_toFirstSource_of_scaledRotation
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (A : HarmonizedScaledRotationAlignment hm M F G) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) :=
  nonempty_toFirstSource_of_alignment hm M F G A.toPath

/-- **Complete bridge entry from the native scaled-rotation residual.** -/
def ofScaledRotationAlignmentAndTrace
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
    (A : HarmonizedScaledRotationAlignment hm M F G)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ofHarmonizedAlignmentAndTrace hm Z kind tail M F G A.toPath trace

/-- **Complete bridge entry from the pathless near-identity residual.** -/
def ofNearIdentityAlignmentAndTrace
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
    (A : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hA : ContDiff ℝ ∞ A)
    (hnorm : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      ‖(1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) - A x‖ < 1)
    (hend : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      A x ((harmonizedEndpoint hm M F G).g x) =
        (firstSourcePlacement hm Z kind tail).endpointX.g x)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ofHarmonizedAlignmentAndTrace hm Z kind tail M F G
    (SameFiberGaugeAlignment.Path.ofNearIdentity A hA hnorm hend) trace

end ConcreteConfigurationGaugeAlignmentExistence
end Submission
