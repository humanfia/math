import Mathlib
import Submission.BridgeEntryPositiveDistortion
import Submission.SplitBridgeNormalizationAssembly
import Submission.ConcreteConfigurationBridgeOrbitMatching

/-!
# The bridge entry against an arbitrary target, and the standard-target supply

The committed bridge-entry chain
(`ConcreteConfigurationBridgeEntryChain`, `…EntryClosure`, `…EntryFrameJet`,
`…EntryRotationField`) is stated against `firstSourceFlat Z kind tail`, the
literal source-with-tail of a compact head move.  Nothing in it uses the head
structure: `firstSourceFlat Z kind tail = (kind.model m Z).sourceWithTailFlat
tail` is *some* framed presentation and `firstSourceField Z kind tail =
ConcreteConfigurationConfigure.field m` is its canonical tamed field
(`ConcreteConfigurationSignedFramedActualGaugeBridgeEntry.lean:248,255`).  The
head only enters afterwards, through the `CobordismTrace` argument.

That trace is the problem.  Its only producer,
`StandardCircleLedgerCobordismTrace.cobordismTraceOfLedgers`, needs
`StandardCircleMoveKit.finish_connector`, hence `PieceKillInput`, whose
`splitToOne` field has no producer anywhere in the development
(`PieceKill.pieceKillInput_of_splitToOne` takes it as a bare hypothesis).  So
every `ofFrameMatchAndTrace`-style closure carries a second, unreachable
obligation.

This module removes it.  The whole chain is re-derived over an **arbitrary**
target `(Y, T)` with `W = ConcreteConfigurationConfigure.field m`, and then
instantiated at

`ConcreteConfigurationBridgeOrbitMatching.standardTarget hm B`
`  = StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm`
`      (positiveLedger m B.fiberSign) (negativeLedger m B.fiberSign)`,

which is exactly the target of `SplitBridgeNormalizationAssembly.EntrySupply`.
The signed/frame-preserving orbit matching and its actual frame-loop match at
that target are already built unconditionally
(`bridgeStandardOrbitEquivOfInvariant`, `bridgeStandardFrameLoopMatchOfInvariant`),
and the background gauge is `ConcreteConfigurationBridgeEntryChain.canonicalGaugeData`.

Consequently the *entire* bridge side of the benchmark reduces to one datum per
bridge — `StandardEntryDatum` — carrying only

* a positive-definite distortion field, trivial outside a ball,
* the circlewise first-jet equation with the recorded frame discrepancies, and
* one uniform outer bound on the undeformed pair,

with **no** compact move kit, **no** cobordism trace, **no** `PieceKillInput`
and **no** `splitToOne`.

Contents:

* `targetField` / `targetPlacement` / `harmonizedEndpoint` / `legOne` /
  `harmonizedSign` / `placedSign` — the chain objects at a general target;
* `placed_fiber_eq_harmonized_fiber`, `harmonized_fiber_eq_targetUnion`,
  `harmonized_mul_pos_on_fiber` — the automatic endpoint facts;
* `nonempty_toTarget_of_gaugePathJet` — the minimal gauge-path interface;
* `nonempty_toTarget_of_canonicalLoopPathJet` /
  `nonempty_toTarget_of_circlePositiveJet` — the canonical finite `SO(m+2)`
  gauge assembly with positive-definite distortion;
* `fderiv_harmonizedEndpoint_canonicalPoint` — where the recorded discrepancy
  sits inside the residual, the starting point for the polar-decomposition
  step;
* `StandardEntryDatum`, `entrySupply_of_standardEntryData`,
  `pi_succ_sphere_n_mulEquiv_zmod_two_of_standardEntryData` — the top-level
  reduction;
* `OrbitFrameClassTransport` — the exact statement of the remaining transport
  obligation, named for hand-off.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace BridgeEntryStandardTarget

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}

/-! ## The chain objects at an arbitrary target -/

/-- The canonical tamed field of an arbitrary target presentation.  This is
the exact analogue of `firstSourceField`, with the compact head forgotten. -/
abbrev targetField (m : ℕ) (Y : FramedLevelSet (m + 2)) : TamedField Y :=
  ConcreteConfigurationConfigure.field m

/-- Canonical placement of the target presentation.  Unconditional in
dimension at least three. -/
abbrev targetPlacement (hm : 0 < m) (Y : FramedLevelSet (m + 2)) :
    ConcreteConfigurationConfigure.ComponentPlacementData m Y :=
  ConcreteConfigurationConfigure.componentPlacementData m (by omega)

variable {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}

/-- The transported target label on its canonical placement. -/
def placedSign (hm : 0 < m) (Y : FramedLevelSet (m + 2)) (T : FiberSign Y) :
    FiberSign (targetPlacement hm Y).endpointX :=
  (targetPlacement hm Y).endpointSign T

/-- The background-gauge normal form of the finite discrepancy-gauge
endpoint. -/
def harmonizedEndpoint
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    FramedLevelSet (m + 2) :=
  FramedLevelSet.gaugeTransform
    (discrepancyHomotopy hm M F).toCobordism.X₁
    (G.gauge 1)
    (contDiff_gauge_slice G.gauge_smooth 1)
    (fun x => G.gauge_bijective 1 x)

@[simp] theorem harmonizedEndpoint_g
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (x : EuclideanSpace ℝ (Fin (m + 3))) :
    (harmonizedEndpoint hm M F G).g x =
      G.gauge 1 x ((discrepancyHomotopy hm M F).toCobordism.X₁.g x) :=
  rfl

/-- Harmonization is a codomain gauge, so it does not move the zero fiber. -/
theorem harmonizedEndpoint_fiber
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    (harmonizedEndpoint hm M F G).fiber =
      (discrepancyHomotopy hm M F).toCobordism.X₁.fiber :=
  FramedLevelSet.gaugeTransform_fiber
    (discrepancyHomotopy hm M F).toCobordism.X₁
    (G.gauge 1)
    (contDiff_gauge_slice G.gauge_smooth 1)
    (fun x => G.gauge_bijective 1 x)

/-- The discrepancy gauge does not move the matched canonical zero fiber. -/
theorem gaugeEndpoint_fiber
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch) :
    (discrepancyHomotopy hm M F).toCobordism.X₁.fiber =
      CanonicalRoundOrbit.targetUnion (targetField m Y) (by omega) := by
  let D := discrepancyHomotopy hm M F
  calc
    D.toCobordism.X₁.fiber = {x | D.H 1 x = 0} := by
      rw [D.H_one]
      rfl
    _ = (matchedPlacedX hm M).fiber :=
      D.fiber_eq 1 zero_le_one le_rfl
    _ = CanonicalRoundOrbit.targetUnion (targetField m Y) (by omega) :=
      matchedPlacedX_fiber hm M

/-- **The canonical fiber of the bridge-entry residual is a finite union of
round circles.** -/
theorem harmonized_fiber_eq_targetUnion
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    (harmonizedEndpoint hm M F G).fiber =
      CanonicalRoundOrbit.targetUnion (targetField m Y) (by omega) := by
  rw [harmonizedEndpoint_fiber hm M F G]
  exact gaugeEndpoint_fiber hm M F

/-- The harmonized fiber is the canonical placed fiber of the target; no
geometric hypothesis is needed. -/
theorem placed_fiber_eq_harmonized_fiber
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    (targetPlacement hm Y).endpointX.fiber =
      (harmonizedEndpoint hm M F G).fiber := by
  rw [harmonized_fiber_eq_targetUnion hm M F G]
  exact (targetPlacement hm Y).endpoint_fiber

/-- **The first leg, fully constructed.** -/
def legOne
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    DefiningMapHomotopy
      (discrepancyHomotopy hm M F).toCobordism.X₁
      (harmonizedEndpoint hm M F G) :=
  G.homotopy (discrepancyHomotopy hm M F).toCobordism.X₁

/-- The transported gauge-endpoint label on the background-harmonized
presentation. -/
def harmonizedSign
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    FiberSign (harmonizedEndpoint hm M F G) :=
  (gaugeEndpointSign hm M F).restrict (legOne hm M F G).fiber_subset

@[simp] theorem harmonizedSign_apply
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (x : EuclideanSpace ℝ (Fin (m + 3))) :
    harmonizedSign hm M F G x = gaugeEndpointSign hm M F x :=
  rfl

/-! ## Automatic sign comparison on the canonical circles -/

/-- The signed orbit equivalence makes the matched placed source label agree
in sign with the target placement label on every canonical circle. -/
theorem matchedPlacedSign_pos_iff_targetPlacement
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (P : (targetField m Y).OrbitIndex)
    {x : EuclideanSpace ℝ (Fin (m + 3))}
    (hx : x ∈ CanonicalRoundOrbit.target (targetField m Y) (by omega) P) :
    0 < matchedPlacedSign hm M x ↔ 0 < placedSign hm Y T x := by
  let O : (ConcreteConfigurationConfigure.field m :
      TamedField B.fls).OrbitIndex := M.orbitEquiv.symm P
  have hMO : M.orbitEquiv O = P := by simp [O]
  have hxImage : x ∈ (M.matchingAmbient hm).forward 1 ''
      CanonicalRoundOrbit.target
        (ConcreteConfigurationConfigure.field m : TamedField B.fls)
        (by omega) O := by
    rw [M.matchingAmbient_target hm O, hMO]
    exact hx
  obtain ⟨y, hy, rfl⟩ := hxImage
  calc
    0 < matchedPlacedSign hm M ((M.matchingAmbient hm).forward 1 y) ↔
        0 < (sourcePlacement (B := B) hm).endpointSign B.fiberSign y := by
      rw [matchedPlacedSign, SmoothAmbientIsotopy.pullbackSign_apply,
        (M.matchingAmbient hm).left_inv 1 ⟨zero_le_one, le_rfl⟩]
    _ ↔ (O : Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈
        B.fiberSign.positiveOrbitCollection
          (ConcreteConfigurationConfigure.field m : TamedField B.fls) :=
      (sourcePlacement (B := B) hm).endpointSign_pos_iff_of_mem_target
        B.fiberSign O hy
    _ ↔ (P : Set (EuclideanSpace ℝ (Fin (m + 3)))) ∈
        T.positiveOrbitCollection (targetField m Y) := by
      have h := M.orbitEquiv_positive_iff O
      rw [hMO] at h
      exact h
    _ ↔ 0 < placedSign hm Y T ((M.matchingAmbient hm).forward 1 y) := by
      apply ((targetPlacement hm Y).endpointSign_pos_iff_of_mem_target
        T P ?_).symm
      have htarget : (M.matchingAmbient hm).forward 1 y ∈
          CanonicalRoundOrbit.target
            (targetField m Y) (by omega) (M.orbitEquiv O) := by
        rw [← M.matchingAmbient_target hm O]
        exact ⟨y, hy, rfl⟩
      rw [hMO] at htarget
      exact htarget

set_option maxHeartbeats 4000000 in
/-- The finite gauge preserves the matched sign label. -/
theorem gaugeEndpointSign_pos_iff_targetPlacement
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (P : (targetField m Y).OrbitIndex)
    {x : EuclideanSpace ℝ (Fin (m + 3))}
    (hx : x ∈ CanonicalRoundOrbit.target (targetField m Y) (by omega) P) :
    0 < gaugeEndpointSign hm M F x ↔ 0 < placedSign hm Y T x := by
  first
    | exact matchedPlacedSign_pos_iff_targetPlacement (B := B) hm M P hx
    | simpa [gaugeEndpointSign] using
        matchedPlacedSign_pos_iff_targetPlacement (B := B) hm M P hx

/-- On the common canonical fiber the two labels strictly agree in sign. -/
theorem harmonized_mul_pos_on_fiber
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    ∀ x ∈ (harmonizedEndpoint hm M F G).fiber,
      0 < harmonizedSign hm M F G x * placedSign hm Y T x := by
  intro x hx
  have hxP : x ∈ (targetPlacement hm Y).endpointX.fiber := by
    rw [placed_fiber_eq_harmonized_fiber hm M F G]
    exact hx
  have hxU := hxP
  rw [(targetPlacement hm Y).endpoint_fiber] at hxU
  obtain ⟨P, hxPmem⟩ := Set.mem_iUnion.mp hxU
  have hiff : 0 < gaugeEndpointSign hm M F x ↔ 0 < placedSign hm Y T x :=
    gaugeEndpointSign_pos_iff_targetPlacement (B := B) hm M F P hxPmem
  have hSne : harmonizedSign hm M F G x ≠ 0 :=
    (harmonizedSign hm M F G).nonzero x hx
  have hTne : placedSign hm Y T x ≠ 0 := (placedSign hm Y T).nonzero x hxP
  rcases lt_or_gt_of_ne hSne with hSneg | hSpos
  · have hTnpos : ¬0 < placedSign hm Y T x := by
      intro hTpos
      have hpos : 0 < gaugeEndpointSign hm M F x := hiff.mpr hTpos
      rw [← harmonizedSign_apply hm M F G] at hpos
      linarith
    have hTneg : placedSign hm Y T x < 0 :=
      lt_of_le_of_ne (le_of_not_gt hTnpos) hTne
    exact mul_pos_of_neg_of_neg hSneg hTneg
  · have hTpos : 0 < placedSign hm Y T x := by
      apply hiff.mp
      rw [← harmonizedSign_apply hm M F G]
      exact hSpos
    exact mul_pos hSpos hTpos

/-- **The recorded discrepancies are null**, at an arbitrary target.  This is
the generic form of
`ConcreteConfigurationEntryRotationField.discrepancyLoop_loopClassZ2_eq_zero`,
which is stated only for `firstSourceField Z kind tail` and therefore cannot
be applied here without an unsolvable unification. -/
theorem discrepancyLoop_null
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch) (P : (targetField m Y).OrbitIndex) :
    loopClassZ2 (F.discrepancyLoop P).loop (F.discrepancyLoop P).closed = 0 :=
  LocallySmoothCartesianSOLoop.discrepancy_loopClassZ2_eq_zero
    (F.source (M.orbitEquiv.symm P)) (F.target P) (F.matched_frameClass P)

/-! ## The connector at an arbitrary target -/

/-- **The minimal gauge-path interface at an arbitrary target.**  A jointly
smooth path of invertible codomain gauges from the identity, whose time-one
value carries the first jet of the harmonized endpoint onto that of the placed
target on their common canonical fiber, produces the connector. -/
theorem nonempty_toTarget_of_gaugePathJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (Q : ℝ → EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hQ : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 3)) => Q p.1 p.2))
    (hQzero : ∀ x, Q 0 x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2))))
    (hQbij : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, Function.Bijective (Q s x))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • Q 1 x ((harmonizedEndpoint hm M F G).g x) +
          r • (targetPlacement hm Y).endpointX.g x‖)
    (hjet : ∀ p ∈ (harmonizedEndpoint hm M F G).fiber,
      fderiv ℝ (targetPlacement hm Y).endpointX.g p =
        (Q 1 p).comp (fderiv ℝ (harmonizedEndpoint hm M F G).g p)) :
    Nonempty (SignedFramedLevelCobordism (gaugeEndpointSign hm M F) T) := by
  refine SignedFramedLevelCobordism.nonempty_trans
    ⟨(legOne hm M F G).signedCobordism (gaugeEndpointSign hm M F)⟩
    (SignedFramedLevelCobordism.nonempty_trans
      (SameFiberFrameJetNormalization.nonempty_signedCobordism_of_gaugePathJet
        (harmonizedEndpoint hm M F G)
        (targetPlacement hm Y).endpointX
        (harmonizedSign hm M F G)
        (placedSign hm Y T)
        Q hQ hQzero hQbij
        (placed_fiber_eq_harmonized_fiber hm M F G)
        R eps eps_pos outer
        (harmonized_mul_pos_on_fiber hm M F G)
        hjet)
      (SignedFramedLevelCobordism.nonempty_symm
        ⟨(targetPlacement hm Y).signedCobordism T⟩))

/-- **The canonical finite `SO(m+2)` gauge assembly at an arbitrary target.**
The assembled field is jointly smooth, the identity at time `0` and outside a
ball, and equal on the canonical circle of slot `P` to the prescribed loop; so
the residual is the circlewise jet equation and the outer bound is needed only
for the undeformed pair. -/
theorem nonempty_toTarget_of_canonicalLoopPathJet
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (L₀ : (targetField m Y).OrbitIndex → SmoothCartesianSOLoop (m + 2))
    (D₀ : ∀ P : (targetField m Y).OrbitIndex, (L₀ P).NullGaugeData)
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
          r • (targetPlacement hm Y).endpointX.g x‖)
    (hjet : ∀ (P : (targetField m Y).OrbitIndex) (theta : ℝ),
      fderiv ℝ (targetPlacement hm Y).endpointX.g
          (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) =
        (SOFrameGauge.toCLM
          ((L₀ P).cartesian (Real.cos theta, Real.sin theta))).comp
          ((A 1 (CanonicalRoundOrbit.point
              (targetField m Y) (by omega) P theta)).comp
            (fderiv ℝ (harmonizedEndpoint hm M F G).g
              (CanonicalRoundOrbit.point
                (targetField m Y) (by omega) P theta)))) :
    Nonempty (SignedFramedLevelCobordism (gaugeEndpointSign hm M F) T) := by
  have hsmoothSO : ContDiff ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 3)) =>
        SOFrameGauge.toCLM
          (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
            (targetField m Y) L₀ D₀ p.1 p.2)) :=
    SOFrameGauge.contDiff_toCLM
      (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge_smooth
        (targetField m Y) L₀ D₀)
  refine nonempty_toTarget_of_gaugePathJet hm M F G
    (fun s x => (SOFrameGauge.toCLM
      (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
        (targetField m Y) L₀ D₀ s x)).comp (A s x))
    (hsmoothSO.clm_comp hA) ?_ ?_
    (max R (max (CanonicalRotationField.outerRadius (targetField m Y)) RA))
    eps eps_pos ?_ ?_
  · intro x
    rw [SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge_zero,
      SOFrameGauge.toCLM_one, hAzero x]
    exact ContinuousLinearMap.id_comp _
  · intro s hs x
    have hcoe : ⇑((SOFrameGauge.toCLM
        (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
          (targetField m Y) L₀ D₀ s x)).comp (A s x)) =
        ⇑(SOFrameGauge.toCLM
          (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
            (targetField m Y) L₀ D₀ s x)) ∘ ⇑(A s x) := rfl
    rw [hcoe]
    exact (SOFrameGauge.toCLM_bijective _).comp (hAbij s hs x)
  · refine SameFiberFrameJetNormalization.outer_of_gauge_eq_id_outside
      (harmonizedEndpoint hm M F G)
      (targetPlacement hm Y).endpointX
      (fun x => (SOFrameGauge.toCLM
        (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
          (targetField m Y) L₀ D₀ 1 x)).comp (A 1 x))
      R (max (CanonicalRotationField.outerRadius (targetField m Y)) RA)
      eps ?_ outer
    intro x hx
    rw [CanonicalRotationField.spatialGauge_eq_one_of_outerRadius_le
        (targetField m Y) L₀ D₀ 1
        (le_trans (le_max_left _ _) hx),
      SOFrameGauge.toCLM_one,
      hAout x (le_trans (le_max_right _ _) hx)]
    exact ContinuousLinearMap.id_comp _
  · intro p hp
    have hp' : p ∈ CanonicalRoundOrbit.targetUnion
        (targetField m Y) (by omega) := by
      rw [← harmonized_fiber_eq_targetUnion hm M F G]
      exact hp
    obtain ⟨P, theta, rfl⟩ :=
      CanonicalRotationField.exists_canonicalPoint_of_mem_targetUnion
        (targetField m Y) (by omega) hp'
    rw [CanonicalRotationField.spatialGauge_one_point
      (targetField m Y) L₀ D₀ (by omega) P theta,
      ContinuousLinearMap.comp_assoc]
    exact hjet P theta

/-- **The positive-distortion form at an arbitrary target.**  A single smooth
distortion field with positive-definite quadratic form, trivial outside a
ball, is joined to the identity by the straight-line path
(`PositiveDistortion.bijective_one_sub_smul_of_inner_pos`); no norm bound is
imposed, which is what the polar factor of the transition automorphism
requires. -/
theorem nonempty_toTarget_of_canonicalLoopPositiveJet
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
    (hA₀pos : ∀ (x : EuclideanSpace ℝ (Fin (m + 3)))
      (v : EuclideanSpace ℝ (Fin (m + 2))), v ≠ 0 → 0 < ⟪A₀ x v, v⟫)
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
    exact PositiveDistortion.bijective_one_sub_smul_of_inner_pos (A₀ x)
      (fun v hv => hA₀pos x v hv) hs.1 hs.2
  · intro x hx
    rw [hone x]
    exact hA₀out x hx
  · intro P theta
    rw [hone]
    exact hjet P theta

/-- **Bridge-entry connector at an arbitrary target from a slotwise family of
null loops and a positive-definite distortion.** -/
theorem nonempty_toTarget_of_circlePositiveJet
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
    (hA₀pos : ∀ (x : EuclideanSpace ℝ (Fin (m + 3)))
      (v : EuclideanSpace ℝ (Fin (m + 2))), v ≠ 0 → 0 < ⟪A₀ x v, v⟫)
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
  refine nonempty_toTarget_of_canonicalLoopPositiveJet hm M F G
    (fun P => LocallySmoothCartesianSOLoop.smoothCartesianSOLoopOfClassZero
      (L P) (by omega) (hclass P))
    (fun P => LocallySmoothCartesianSOLoop.smoothNullGaugeDataOfClassZero
      (L P) (by omega) (hclass P))
    A₀ hA₀ hA₀pos RA hA₀out R eps eps_pos outer ?_
  intro P theta
  rw [CanonicalRotationField.cartesian_smoothCartesianSOLoopOfClassZero
    (L P) (by omega) (hclass P) (Real.cos_sq_add_sin_sq theta)]
  exact hjet P theta

/-! ## Where the recorded discrepancy sits inside the residual -/

/-- **The harmonized first jet on a canonical circle, factored.**  On the
canonical circle of slot `P`, the first jet of the background-harmonized
discrepancy-gauge endpoint is the first jet of the matched placed source,
twisted by the recorded frame discrepancy of that slot and then by the
background gauge.  Both stages are codomain gauges, so the product-rule
correction dies on the fiber.

This is the starting point of the polar-decomposition step: it exhibits the
transition automorphism between the two presentations as
`(placed target jet) ∘ (matched placed source jet)⁻¹` twisted by an explicit
`SO(m+2)` loop and an explicit invertible background gauge. -/
theorem fderiv_harmonizedEndpoint_canonicalPoint
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (P : (targetField m Y).OrbitIndex) (theta : ℝ) :
    fderiv ℝ (harmonizedEndpoint hm M F G).g
        (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) =
      (G.gauge 1 (CanonicalRoundOrbit.point
          (targetField m Y) (by omega) P theta)).comp
        ((SOFrameGauge.toCLM
            ((F.discrepancyLoop P).cartesian
              (Real.cos theta, Real.sin theta))).comp
          (fderiv ℝ (matchedPlacedX hm M).g
            (CanonicalRoundOrbit.point
              (targetField m Y) (by omega) P theta))) := by
  have hmemUnion : CanonicalRoundOrbit.point
      (targetField m Y) (by omega) P theta ∈
      CanonicalRoundOrbit.targetUnion (targetField m Y) (by omega) :=
    Set.mem_iUnion.mpr
      ⟨P, CanonicalRotationField.point_mem_target _ _ P theta⟩
  have hmem₁ : CanonicalRoundOrbit.point
      (targetField m Y) (by omega) P theta ∈
      (discrepancyHomotopy hm M F).toCobordism.X₁.fiber := by
    rw [gaugeEndpoint_fiber hm M F]
    exact hmemUnion
  have hmem₀ : CanonicalRoundOrbit.point
      (targetField m Y) (by omega) P theta ∈ (matchedPlacedX hm M).fiber := by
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
        (targetField m Y)
        (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm) 1 x))
    (SOFrameGauge.contDiff_toCLM (fun i j =>
      ((SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge_smooth
        (targetField m Y)
        (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm) i j)).comp
        (contDiff_const.prodMk contDiff_id)))
    (fun x => SOFrameGauge.toCLM_bijective _)
    hmem₀
  have hloop : (F.smoothDiscrepancyLoop hm P).cartesian
      (Real.cos theta, Real.sin theta) =
      (F.discrepancyLoop P).cartesian (Real.cos theta, Real.sin theta) :=
    (F.nullGauge hm P).endpoint_circle _ (Real.cos_sq_add_sin_sq theta)
  have h₁' : fderiv ℝ (harmonizedEndpoint hm M F G).g
        (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) =
      (G.gauge 1 (CanonicalRoundOrbit.point
          (targetField m Y) (by omega) P theta)).comp
        (fderiv ℝ (discrepancyHomotopy hm M F).toCobordism.X₁.g
          (CanonicalRoundOrbit.point
            (targetField m Y) (by omega) P theta)) := h₁
  have h₂' : fderiv ℝ (discrepancyHomotopy hm M F).toCobordism.X₁.g
        (CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta) =
      (SOFrameGauge.toCLM
          (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
            (targetField m Y)
            (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm) 1
            (CanonicalRoundOrbit.point
              (targetField m Y) (by omega) P theta))).comp
        (fderiv ℝ (matchedPlacedX hm M).g
          (CanonicalRoundOrbit.point
            (targetField m Y) (by omega) P theta)) := h₂
  rw [h₁', h₂', CanonicalRotationField.spatialGauge_one_point
    (targetField m Y)
    (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm)
    (by omega) P theta, hloop]

/-! ## The residual datum and the standard-target supply -/

open ConcreteConfigurationBridgeOrbitMatching
open ConcreteConfigurationBridgeEntryChain (canonicalGaugeData)

/-- The signed/frame-preserving orbit matching of a bridge onto the standard
circle configuration of its own ledgers, built unconditionally from the global
signed-cobordism delta invariant. -/
abbrev standardMatch (I : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (B : BridgeData (m + 2) z) :
    SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m (standardTarget hm B).X)
      B.fiberSign (standardTarget hm B).sign :=
  bridgeStandardOrbitEquivOfInvariant I hm B

/-- Its actual frame-loop match. -/
abbrev standardFrameMatch (I : SignedCobordismDeltaInvariant (m + 2))
    (hm : 0 < m) (B : BridgeData (m + 2) z) :
    (standardMatch I hm B).ActualFrameLoopMatch :=
  bridgeStandardFrameLoopMatchOfInvariant I hm B

/-- **The whole remaining bridge-side obligation, as one datum per bridge.**

The `SO(m+2)` half is already discharged: the recorded frame discrepancies of
`standardFrameMatch` are `ℤ/2`-null.  What is left is that the recorded
discrepancy carries the normal first jet of the harmonized endpoint onto that
of the placed standard configuration, up to a positive-definite distortion —
i.e. that the polar decomposition of the transition automorphism has the
recorded loop as its orthogonal factor — together with one uniform outer bound
on the undeformed pair.

No compact move kit, no cobordism trace, no `PieceKillInput` and no
`splitToOne` occur anywhere in this datum. -/
structure StandardEntryDatum (I : SignedCobordismDeltaInvariant (m + 2))
    (hm : 0 < m) (B : BridgeData (m + 2) z) where
  /-- The distortion gauge: the positive factor of the transition. -/
  A : EuclideanSpace ℝ (Fin (m + 3)) →
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2))
  A_smooth : ContDiff ℝ ∞ A
  /-- Positive definiteness of the quadratic form.  **No norm bound.** -/
  A_positive : ∀ (x : EuclideanSpace ℝ (Fin (m + 3)))
    (v : EuclideanSpace ℝ (Fin (m + 2))), v ≠ 0 → 0 < ⟪A x v, v⟫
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

namespace StandardEntryDatum

variable {I : SignedCobordismDeltaInvariant (m + 2)}
variable {hm : 0 < m} {B : BridgeData (m + 2) z}

set_option maxHeartbeats 4000000 in
/-- The connector from the finite-gauge endpoint to the standard target. -/
theorem nonempty_toStandardTarget (D : StandardEntryDatum I hm B) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm (standardMatch I hm B)
        (standardFrameMatch I hm B))
      (standardTarget hm B).sign) :=
  nonempty_toTarget_of_circlePositiveJet hm (standardMatch I hm B)
    (standardFrameMatch I hm B) (canonicalGaugeData B)
    (fun P => (standardFrameMatch I hm B).discrepancyLoop P)
    (fun P => discrepancyLoop_null (standardMatch I hm B)
      (standardFrameMatch I hm B) P)
    D.A D.A_smooth D.A_positive D.A_radius D.A_eq_id_outside
    D.R D.eps D.eps_pos D.outer D.jet

set_option maxHeartbeats 4000000 in
/-- The entry connector of one bridge, onto the standard circle configuration
of its own ledgers. -/
theorem nonempty_entry (D : StandardEntryDatum I hm B) :
    Nonempty (SignedFramedLevelCobordism B.fiberSign
      (standardTarget hm B).sign) :=
  SignedFramedLevelCobordism.nonempty_trans
    (nonempty_toGaugeEndpoint hm (standardMatch I hm B)
      (standardFrameMatch I hm B))
    D.nonempty_toStandardTarget

end StandardEntryDatum

/-- **The entry supply from the residual data.**  This is exactly
`SplitBridgeNormalizationAssembly.EntrySupply`, the sole bridge-side input of
the split-normal-form normalizer. -/
theorem entrySupply_of_standardEntryData
    (I : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      StandardEntryDatum I hm B) :
    SplitBridgeNormalizationAssembly.EntrySupply m hm :=
  fun B => (D B).nonempty_entry

/-- **The benchmark conclusion from the residual data alone.**

The saddle side contributes `I`; the bridge side contributes one
`StandardEntryDatum` per bridge.  Everything else — placement, orbit and frame
matching, the finite discrepancy gauge, background harmonization, Sard-regular
interpolation, the ledger calculus, the four killable standard pieces and the
split normal form — is proved. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_standardEntryData
    (I : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      StandardEntryDatum I hm B)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  SplitBridgeNormalizationAssembly.pi_succ_sphere_n_mulEquiv_zmod_two_of_entryConnectors
    m hm I (entrySupply_of_standardEntryData I hm D) x

/-! ## Hand-off: the remaining transport obligation -/

/-- **The remaining transport obligation, named for hand-off.**

`TamedField.orbitFrameClass` is the `ℤ/2` class of the Gram--Schmidt frame
loop `frameLoop X (V.flow p)` built from `(τ, ∇g₀, …, ∇g_{m+1})`
(`LevelFrame.lean:319`, `Delta.lean:384`).  The polar-decomposition step
(2(a)/(b)) reduces the `jet` field of `StandardEntryDatum` to: the orthogonal
factor of the transition automorphism traces a null loop on each canonical
circle.  That in turn is equivalent to equality of the orbit frame classes of
the two presentations, which is *this* statement: the frame class is unchanged
by a pullback along an ambient isotopy and shifted by exactly the loop class of
an `SO(m+2)` codomain gauge.

Both fields are pure statements about `orbitFrameClass`; neither mentions the
bridge, the standard target, or any of the entry machinery. -/
structure OrbitFrameClassTransport (m : ℕ) : Prop where
  /-- Pullback along an ambient isotopy preserves the orbit frame class,
  along the induced orbit correspondence. -/
  isotopy : ∀ (X : FramedLevelSet (m + 2)) (Φ : SmoothAmbientIsotopy (m + 2))
    (O : (ConcreteConfigurationConfigure.field m : TamedField X).OrbitIndex),
    ∃ O' : (ConcreteConfigurationConfigure.field m :
        TamedField (Φ.pullback X)).OrbitIndex,
      (ConcreteConfigurationConfigure.field m :
          TamedField (Φ.pullback X)).orbitFrameClass O' =
        (ConcreteConfigurationConfigure.field m :
          TamedField X).orbitFrameClass O
  /-- An `SO(m+2)`-valued codomain gauge shifts the orbit frame class by the
  `ℤ/2` class of the loop it traces along that orbit. -/
  gauge : ∀ (X : FramedLevelSet (m + 2))
    (Q : EuclideanSpace ℝ (Fin (m + 3)) →
      EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)))
    (hQ : ContDiff ℝ ∞ Q) (hQbij : ∀ x, Function.Bijective (Q x))
    (L : LocallySmoothCartesianSOLoop (m + 2))
    (O : (ConcreteConfigurationConfigure.field m : TamedField X).OrbitIndex),
    ∃ O' : (ConcreteConfigurationConfigure.field m :
        TamedField (X.gaugeTransform Q hQ hQbij)).OrbitIndex,
      (ConcreteConfigurationConfigure.field m :
          TamedField (X.gaugeTransform Q hQ hQbij)).orbitFrameClass O' =
        (ConcreteConfigurationConfigure.field m :
            TamedField X).orbitFrameClass O +
          loopClassZ2 L.loop L.closed

end BridgeEntryStandardTarget
end Submission
