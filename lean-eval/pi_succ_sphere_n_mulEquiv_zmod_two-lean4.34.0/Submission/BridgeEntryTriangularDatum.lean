import Mathlib
import Submission.BridgeEntryStandardTarget
import Submission.PolarDecompositionCLM

/-!
# The bridge entry datum in the triangular currency

`BridgeEntryStandardTarget.StandardEntryDatum` asks for a smooth distortion
field `A` whose pointwise quadratic form is **positive definite**.  That is the
wrong currency for the construction that is supposed to supply it.

The distortion is the unobstructed factor of the canonical transition
automorphism

`Φ(p) = D Y(p) ∘ D X(p)⁻¹ ∈ GL(m+2)`

between the two presentations along a canonical round circle.  There are two
canonical ways to split off the obstructed `SO(m+2)` part of `Φ`:

* **polar**, `Φ = R · P` with `P = (Φᵀ Φ)^{1/2}` positive definite — but `P` is
  *not known to be smooth in the parameter* in this Mathlib.  There is no
  `Matrix.PosSemidef.sqrt`, and the continuous functional calculus carries no
  differentiability API, so `PolarDecompositionCLM.SmoothPositiveFactor` had to
  be isolated as an unproved obligation;
* **Gram--Schmidt (`QR`)**, `Φ = R · A` with `A` upper triangular with positive
  diagonal — and here *both* factors are smooth **unconditionally**
  (`PolarDecompositionCLM.contDiff_qrUpper`,
  `PolarDecompositionCLM.contDiff_qrSOMatrix_apply`), because Gram--Schmidt
  involves no functional calculus at all.

Crucially the connector does not care which currency is used: the only thing
`BridgeEntryStandardTarget.nonempty_toTarget_of_canonicalLoopPathJet` consumes
is a **path of bijections** from the identity to the distortion, and
`PolarDecompositionCLM.bijective_one_sub_smul_of_upperTriangular` supplies
exactly that from upper-triangularity with positive diagonal, with **no norm
bound**, exactly as
`PositiveDistortion.bijective_one_sub_smul_of_inner_pos` does from positive
definiteness.

So this file re-runs the whole `StandardEntryDatum` reduction with
`A_positive` replaced by `A_upper` + `A_diag_pos`, producing the primary
interface `TriangularEntryDatum`.  Nothing is lost: the identity distortion is
triangular with positive diagonal (`TriangularEntryDatum.ofExact`), and the
`QR` factorization produces a triangular distortion for *any* invertible
transition, with no analytic obligation whatsoever.

Contents:

* `IsTriangularDistortion` — the admissibility predicate;
* `nonempty_toTarget_of_canonicalLoopTriangularJet` /
  `nonempty_toTarget_of_circleTriangularJet` — the connector at an arbitrary
  target, routed through
  `BridgeEntryStandardTarget.nonempty_toTarget_of_canonicalLoopPathJet`;
* `TriangularEntryDatum`, `entrySupply_of_triangularEntryData`,
  `pi_succ_sphere_n_mulEquiv_zmod_two_of_triangularEntryData` — the top-level
  reduction;
* `TriangularEntryDatum.ofStandardEntryDatum` is deliberately *not* provided:
  the triangular datum is the primary interface, and the positive one is a
  strictly harder (and analytically unavailable) way of producing the same
  path of bijections.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace BridgeEntryTriangularDatum

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open BridgeEntryStandardTarget

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}

/-! ## The triangular admissibility predicate -/

/-- **Admissibility of a distortion field in the triangular currency.**

Upper-triangularity with positive diagonal, pointwise in the ambient variable.
No norm bound and no symmetry: this is exactly the hypothesis of
`PolarDecompositionCLM.bijective_one_sub_smul_of_upperTriangular`, and it is
what the Gram--Schmidt factor of the transition automorphism satisfies
unconditionally (`PolarDecompositionCLM.qrUpperMatrix_eq_zero_of_lt`,
`PolarDecompositionCLM.qrUpperMatrix_diag_pos`). -/
structure IsTriangularDistortion {m : ℕ}
    (A : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2))) :
    Prop where
  /-- Entries strictly below the diagonal vanish. -/
  upper : ∀ (x : EuclideanSpace ℝ (Fin (m + 3))) (i j : Fin (m + 2)), j < i →
    PolarDecompositionCLM.clmMatrix (A x) i j = 0
  /-- The diagonal is positive. -/
  diag_pos : ∀ (x : EuclideanSpace ℝ (Fin (m + 3))) (i : Fin (m + 2)),
    0 < PolarDecompositionCLM.clmMatrix (A x) i i

/-- The identity distortion is triangular with positive diagonal. -/
theorem isTriangularDistortion_id (m : ℕ) :
    IsTriangularDistortion
      (fun _ : EuclideanSpace ℝ (Fin (m + 3)) =>
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2)))) where
  upper := by
    intro _ i j hij
    have h : PolarDecompositionCLM.clmMatrix
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
        = (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :=
      PolarDecompositionCLM.clmMatrix_one
    rw [h]
    exact Matrix.one_apply_ne (ne_of_gt hij)
  diag_pos := by
    intro _ i
    have h : PolarDecompositionCLM.clmMatrix
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
        = (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :=
      PolarDecompositionCLM.clmMatrix_one
    rw [h, Matrix.one_apply_eq]
    exact one_pos

/-- **The `QR` factor of an invertible transition is admissible.**  No analytic
input at all; contrast `PolarDecompositionCLM.SmoothPositiveFactor`. -/
theorem isTriangularDistortion_qrUpper {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hdet : ∀ x, 0 < (PolarDecompositionCLM.clmMatrix (Φ x)).det) :
    IsTriangularDistortion (fun x => PolarDecompositionCLM.qrUpper (Φ x)) where
  upper := by
    intro x i j hij
    rw [PolarDecompositionCLM.clmMatrix_qrUpper]
    exact PolarDecompositionCLM.qrUpperMatrix_eq_zero_of_lt (Φ x) hij
  diag_pos := by
    intro x i
    rw [PolarDecompositionCLM.clmMatrix_qrUpper]
    exact PolarDecompositionCLM.qrUpperMatrix_diag_pos (hdet x) i

/-! ## The connector at an arbitrary target, in the triangular currency -/

/-- **The triangular-distortion form at an arbitrary target.**  A single smooth
distortion field which is upper triangular with positive diagonal, trivial
outside a ball, is joined to the identity by the straight-line path
(`PolarDecompositionCLM.bijective_one_sub_smul_of_upperTriangular`); no norm
bound is imposed, which is what the Gram--Schmidt factor of the transition
automorphism requires.

This is the exact analogue of
`BridgeEntryStandardTarget.nonempty_toTarget_of_canonicalLoopPositiveJet`, and
it is routed through the same
`BridgeEntryStandardTarget.nonempty_toTarget_of_canonicalLoopPathJet`. -/
theorem nonempty_toTarget_of_canonicalLoopTriangularJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (L₀ : (targetField m Y).OrbitIndex → SmoothCartesianSOLoop (m + 2))
    (D₀ : ∀ P : (targetField m Y).OrbitIndex, (L₀ P).NullGaugeData)
    (A₀ : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hA₀ : ContDiff ℝ ∞ A₀)
    (hA₀tri : IsTriangularDistortion A₀)
    (RA : ℝ)
    (hA₀out : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), RA ≤ ‖x‖ →
      A₀ x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (targetPlacement hm Y).endpointX.g x‖)
    (hjet : ∀ (P : (targetField m Y).OrbitIndex) (theta : ℝ),
      fderiv ℝ (targetPlacement hm Y).endpointX.g
          (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) =
        (SOFrameGauge.toCLM
          ((L₀ P).cartesian (Real.cos theta, Real.sin theta))).comp
          ((A₀ (CanonicalRoundOrbit.point
              (targetField m Y) (by omega) P theta)).comp
            (fderiv ℝ (harmonizedEndpoint hm M F G).g
              (CanonicalRoundOrbit.point
                (targetField m Y) (by omega) P theta)))) :
    Nonempty (SignedFramedLevelCobordism (gaugeEndpointSign hm M F) T) := by
  have hone : ∀ x : EuclideanSpace ℝ (Fin (m + 3)),
      (1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 2))) -
        (1 : ℝ) • ((1 : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 2))) - A₀ x) = A₀ x := by
    intro x
    rw [one_smul, sub_sub_cancel]
  refine nonempty_toTarget_of_canonicalLoopPathJet hm M F G L₀ D₀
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
    exact PolarDecompositionCLM.bijective_one_sub_smul_of_upperTriangular
      (fun i j hij => hA₀tri.upper x i j hij)
      (fun i => hA₀tri.diag_pos x i) hs.1 hs.2
  · intro x hx
    rw [hone x]
    exact hA₀out x hx
  · intro P theta
    rw [hone]
    exact hjet P theta

/-- **Bridge-entry connector at an arbitrary target from a slotwise family of
null loops and a triangular distortion.** -/
theorem nonempty_toTarget_of_circleTriangularJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (L : (targetField m Y).OrbitIndex → LocallySmoothCartesianSOLoop (m + 2))
    (hclass : ∀ P, loopClassZ2 (L P).loop (L P).closed = 0)
    (A₀ : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hA₀ : ContDiff ℝ ∞ A₀)
    (hA₀tri : IsTriangularDistortion A₀)
    (RA : ℝ)
    (hA₀out : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), RA ≤ ‖x‖ →
      A₀ x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm M F G).g x +
          r • (targetPlacement hm Y).endpointX.g x‖)
    (hjet : ∀ (P : (targetField m Y).OrbitIndex) (theta : ℝ),
      fderiv ℝ (targetPlacement hm Y).endpointX.g
          (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) =
        (SOFrameGauge.toCLM
          ((L P).cartesian (Real.cos theta, Real.sin theta))).comp
          ((A₀ (CanonicalRoundOrbit.point
              (targetField m Y) (by omega) P theta)).comp
            (fderiv ℝ (harmonizedEndpoint hm M F G).g
              (CanonicalRoundOrbit.point
                (targetField m Y) (by omega) P theta)))) :
    Nonempty (SignedFramedLevelCobordism (gaugeEndpointSign hm M F) T) := by
  refine nonempty_toTarget_of_canonicalLoopTriangularJet hm M F G
    (fun P => LocallySmoothCartesianSOLoop.smoothCartesianSOLoopOfClassZero
      (L P) (by omega) (hclass P))
    (fun P => LocallySmoothCartesianSOLoop.smoothNullGaugeDataOfClassZero
      (L P) (by omega) (hclass P))
    A₀ hA₀ hA₀tri RA hA₀out R eps eps_pos outer ?_
  intro P theta
  rw [CanonicalRotationField.cartesian_smoothCartesianSOLoopOfClassZero
    (L P) (by omega) (hclass P) (Real.cos_sq_add_sin_sq theta)]
  exact hjet P theta

/-! ## The residual datum and the standard-target supply -/

open ConcreteConfigurationBridgeOrbitMatching
open ConcreteConfigurationBridgeEntryChain (canonicalGaugeData)

/-- **The whole remaining bridge-side obligation, as one datum per bridge, in
the triangular currency.**

Identical to `BridgeEntryStandardTarget.StandardEntryDatum` except that the
distortion is required to be *upper triangular with positive diagonal* rather
than *positive definite*.  Both conditions serve only to produce a path of
bijections from the identity, but only the triangular one is realized by a
factorization whose dependence on the point is known to be smooth in this
Mathlib. -/
structure TriangularEntryDatum (I : SignedCobordismDeltaInvariant (m + 2))
    (hm : 0 < m) (B : BridgeData (m + 2) z) where
  /-- The distortion gauge: the Gram--Schmidt factor of the transition. -/
  A : EuclideanSpace ℝ (Fin (m + 3)) →
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2))
  A_smooth : ContDiff ℝ ∞ A
  /-- Upper triangular with positive diagonal.  **No norm bound.** -/
  A_triangular : IsTriangularDistortion A
  A_radius : ℝ
  A_eq_id_outside : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), A_radius ≤ ‖x‖ →
    A x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2)))
  /-- Uniform outer bound for the undeformed pair. -/
  R : ℝ
  eps : ℝ
  eps_pos : 0 < eps
  outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      eps ≤ ‖(1 - r) • (harmonizedEndpoint hm (standardMatch I hm B)
            (standardFrameMatch I hm B) (canonicalGaugeData B)).g x +
        r • (targetPlacement hm (standardTarget hm B).X).endpointX.g x‖
  /-- The circlewise first-jet equation with the recorded discrepancies. -/
  jet : ∀ (P : (targetField m (standardTarget hm B).X).OrbitIndex) (theta : ℝ),
    fderiv ℝ (targetPlacement hm (standardTarget hm B).X).endpointX.g
        (CanonicalRoundOrbit.point
          (targetField m (standardTarget hm B).X) (by omega) P theta) =
      (SOFrameGauge.toCLM
        (((standardFrameMatch I hm B).discrepancyLoop P).cartesian
          (Real.cos theta, Real.sin theta))).comp
        ((A (CanonicalRoundOrbit.point
            (targetField m (standardTarget hm B).X) (by omega) P theta)).comp
          (fderiv ℝ (harmonizedEndpoint hm (standardMatch I hm B)
              (standardFrameMatch I hm B) (canonicalGaugeData B)).g
            (CanonicalRoundOrbit.point
              (targetField m (standardTarget hm B).X)
              (by omega) P theta)))

namespace TriangularEntryDatum

variable {I : SignedCobordismDeltaInvariant (m + 2)}
variable {hm : 0 < m} {B : BridgeData (m + 2) z}

set_option maxHeartbeats 4000000 in
/-- The connector from the finite-gauge endpoint to the standard target. -/
theorem nonempty_toStandardTarget (D : TriangularEntryDatum I hm B) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm (standardMatch I hm B)
        (standardFrameMatch I hm B))
      (standardTarget hm B).sign) :=
  nonempty_toTarget_of_circleTriangularJet hm (standardMatch I hm B)
    (standardFrameMatch I hm B) (canonicalGaugeData B)
    (fun P => (standardFrameMatch I hm B).discrepancyLoop P)
    (fun P => discrepancyLoop_null (standardMatch I hm B)
      (standardFrameMatch I hm B) P)
    D.A D.A_smooth D.A_triangular D.A_radius D.A_eq_id_outside
    D.R D.eps D.eps_pos D.outer D.jet

set_option maxHeartbeats 4000000 in
/-- The entry connector of one bridge, onto the standard circle configuration
of its own ledgers. -/
theorem nonempty_entry (D : TriangularEntryDatum I hm B) :
    Nonempty (SignedFramedLevelCobordism B.fiberSign
      (standardTarget hm B).sign) :=
  SignedFramedLevelCobordism.nonempty_trans
    (nonempty_toGaugeEndpoint hm (standardMatch I hm B)
      (standardFrameMatch I hm B))
    D.nonempty_toStandardTarget

end TriangularEntryDatum

/-- **The entry supply from the triangular residual data.**  This is exactly
`SplitBridgeNormalizationAssembly.EntrySupply`, the sole bridge-side input of
the split-normal-form normalizer. -/
theorem entrySupply_of_triangularEntryData
    (I : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      TriangularEntryDatum I hm B) :
    SplitBridgeNormalizationAssembly.EntrySupply m hm :=
  fun B => (D B).nonempty_entry

/-- **The benchmark conclusion from the triangular residual data alone.** -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_triangularEntryData
    (I : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      TriangularEntryDatum I hm B)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  SplitBridgeNormalizationAssembly.pi_succ_sphere_n_mulEquiv_zmod_two_of_entryConnectors
    m hm I (entrySupply_of_triangularEntryData I hm D) x

end BridgeEntryTriangularDatum
end Submission
