import Mathlib
import Submission.BridgeEntryTriangularAssembly
import Submission.ExplicitOrbitParam
import Submission.GaugeFrameTransport
import Submission.IntrinsicOrbitParam
import Submission.IsotopyFrameTransport

/-!
# The canonical round circle computes the intrinsic frame class

`BridgeEntryTriangularAssembly.CanonicalCircleFrameClassResidual` is stated in
terms of `FrameGaugeDictionary.frameSOLoop` along the *explicit* round circle

`u ↦ CanonicalRoundOrbit.point V h2 P (2 π u)`,

whereas the intrinsic invariants `TamedField.fundamentalFrameClass` and
`TamedField.orbitFrameClass` are defined along the *intrinsic flow*
`V.flow p` over its fundamental period.  The two presentations do not share a
parametrization, so the comparison lemma
`FrameGaugeDictionary.fundamentalFrameClass_eq_of_comparison` — which needs
literally equal flows and periods — cannot be applied.

This file supplies the missing reparametrization step.  The canonical circle is
an *embedded* circle contained in one flow orbit
(`TamedField.continuousCurve_mem_orbit`), and it is injective except for the
identified endpoints, so it is a `SimpleClosedOrbitParam`.  Then

`SimpleClosedOrbitParam.paramFrameClass_eq_fundamental`

— *any* simple closed parametrization of an orbit computes its class — gives

`loopClassZ2 (frameSOLoop W (circleLoop V h2 P) …) = U.fundamentalFrameClass hp`

for **every** framed presentation `W` whose fiber is the canonical target union
and **every** tamed field `U` on it (`loopClassZ2_frameSOLoop_circleLoop`).

Consequently the bridge-side residual collapses to a pure statement about the
intrinsic frame class of the two presentations at one canonical point
(`CircleFundamentalFrameClassResidual`), and *that* statement is then proved
outright by transporting along the four stages separating the two
presentations:

1. **placement** — `fundamentalFrameClass_circle_of_orbit`, from
   `SmoothAmbientIsotopy.orbitFrameClass_pullback` (`IsotopyFrameTransport`)
   in its point-level form `fundamentalFrameClass_transportParam`;
2. **rematching** — `fundamentalFrameClass_circle_of_circle`, combined with
   `SignedFramedOrbitEquiv.orbitEquiv_frameClass` in
   `fundamentalFrameClass_placed_eq_matchedPlaced`;
3. **the finite `SO(m+2)` discrepancy gauge** —
   `loopClassZ2_frameSOLoop_gaugeTransform`, whose shift is the recorded
   discrepancy loop, null by
   `BridgeEntryStandardTarget.discrepancyLoop_null`
   (`fundamentalFrameClass_gaugeEndpoint`);
4. **the compact background gauge** — spatially constant (a positive scalar
   times a fixed rotation), so the frame comparison matrix along the circle is
   constant and its class vanishes
   (`loopClassZ2_frameSOLoop_gaugeTransform_const`,
   `fundamentalFrameClass_harmonized`).

Main results:

* `loopClassZ2_frameSOLoop_circleLoop` — the reparametrization step;
* `canonicalCircleFrameClassResidual` —
  `BridgeEntryTriangularAssembly.CanonicalCircleFrameClassResidual` is a
  **theorem**;
* `pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData` — the benchmark
  conclusion from the signed-cobordism delta invariant and the Gram--Schmidt
  transition data alone.

The intermediate reductions `CircleFundamentalFrameClassResidual`,
`GaugeFrameClassResidual` and `BackgroundGaugeFrameClassResidual` are kept as
documented waypoints; each is now discharged.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace unitInterval

namespace Submission
namespace CanonicalCircleFrameClass

open InnerProductSpace
open FrameGaugeDictionary
open BridgeEntryTriangularAssembly

variable {n : ℕ} {Xf : FramedLevelSet n}

/-! ## Coordinates of the canonical circle -/

theorem point_apply_zero (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex)
    (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 P theta (⟨0, by omega⟩ : Fin (n + 1)) =
      Real.cos theta := by
  simp [CanonicalRoundOrbit.point, CanonicalRoundOrbit.center,
    CanonicalRoundOrbit.e₀, CanonicalRoundOrbit.e₁, CanonicalRoundOrbit.e₂,
    Fin.ext_iff]

theorem point_apply_one (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex)
    (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 P theta (⟨1, by omega⟩ : Fin (n + 1)) =
      Real.sin theta := by
  simp [CanonicalRoundOrbit.point, CanonicalRoundOrbit.center,
    CanonicalRoundOrbit.e₀, CanonicalRoundOrbit.e₁, CanonicalRoundOrbit.e₂,
    Fin.ext_iff]

theorem continuous_point (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex) :
    Continuous (CanonicalRoundOrbit.point V h2 P) :=
  ((continuous_const.add (Real.continuous_cos.smul continuous_const)).add
    (Real.continuous_sin.smul continuous_const))

/-- The canonical parametrization is injective modulo `2 π`. -/
theorem point_eq_iff_mod (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex)
    {theta theta' : ℝ}
    (h : CanonicalRoundOrbit.point V h2 P theta =
      CanonicalRoundOrbit.point V h2 P theta') :
    ∃ z : ℤ, theta' = theta + (z : ℝ) * (2 * Real.pi) := by
  have hcos : Real.cos theta = Real.cos theta' := by
    rw [← point_apply_zero V h2 P theta, ← point_apply_zero V h2 P theta', h]
  have hsin : Real.sin theta = Real.sin theta' := by
    rw [← point_apply_one V h2 P theta, ← point_apply_one V h2 P theta', h]
  have hone : Real.cos (theta' - theta) = 1 := by
    rw [Real.cos_sub, ← hcos, ← hsin]
    linear_combination Real.sin_sq_add_cos_sq theta
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).mp hone
  exact ⟨z, by linarith⟩

/-! ## The canonical circle as a simple closed orbit parametrization -/

theorem circleLoop_eq_cases (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex)
    {u v : I} (huv : circleLoop V h2 P u = circleLoop V h2 P v) :
    u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  obtain ⟨z, hz⟩ := point_eq_iff_mod V h2 P huv
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have huvZ : (v : ℝ) = (u : ℝ) + (z : ℝ) := by
    change 2 * Real.pi * (v : ℝ) =
      2 * Real.pi * (u : ℝ) + (z : ℝ) * (2 * Real.pi) at hz
    nlinarith
  have hzLowerR : (-1 : ℝ) ≤ (z : ℝ) := by
    nlinarith [u.2.2, v.2.1]
  have hzUpperR : (z : ℝ) ≤ 1 := by
    nlinarith [u.2.1, v.2.2]
  have hzLower : (-1 : ℤ) ≤ z := by exact_mod_cast hzLowerR
  have hzUpper : z ≤ (1 : ℤ) := by exact_mod_cast hzUpperR
  rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with hzv | hzv | hzv
  · right; right
    constructor <;> apply Subtype.ext
    · change (u : ℝ) = 1
      rw [hzv] at huvZ
      norm_num at huvZ
      nlinarith [u.2.2, v.2.1]
    · change (v : ℝ) = 0
      rw [hzv] at huvZ
      norm_num at huvZ
      nlinarith [u.2.2, v.2.1]
  · left
    apply Subtype.ext
    rw [hzv] at huvZ
    norm_num at huvZ
    exact huvZ.symm
  · right; left
    constructor <;> apply Subtype.ext
    · change (u : ℝ) = 0
      rw [hzv] at huvZ
      norm_num at huvZ
      nlinarith [u.2.1, v.2.2]
    · change (v : ℝ) = 1
      rw [hzv] at huvZ
      norm_num at huvZ
      nlinarith [u.2.1, v.2.2]

theorem point_mem_targetUnion (V : TamedField Xf) (h2 : 2 ≤ n)
    (P : V.OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 P theta ∈
      CanonicalRoundOrbit.targetUnion V h2 :=
  Set.mem_iUnion.mpr ⟨P, CanonicalRotationField.point_mem_target V h2 P theta⟩

theorem point_mem_fiber (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex)
    (W : FramedLevelSet n)
    (hfib : W.fiber = CanonicalRoundOrbit.targetUnion V h2) (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 P theta ∈ W.fiber := by
  rw [hfib]
  exact point_mem_targetUnion V h2 P theta

/-- **The canonical round circle, as a once-around parametrization of the flow
orbit it lies on.**  Only the fiber membership of the circle is used; the
orbit statement is the connectedness argument
`TamedField.continuousCurve_mem_orbit`. -/
def circleParam (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex)
    {W : FramedLevelSet n} (U : TamedField W)
    (hmem : ∀ theta : ℝ, CanonicalRoundOrbit.point V h2 P theta ∈ W.fiber) :
    SimpleClosedOrbitParam W U where
  p := CanonicalRoundOrbit.point V h2 P 0
  hp := hmem 0
  curve := ⟨circleLoop V h2 P, continuous_circleLoop V h2 P⟩
  curve_zero := by
    show CanonicalRoundOrbit.point V h2 P (2 * Real.pi * (((0 : I) : ℝ))) =
      CanonicalRoundOrbit.point V h2 P 0
    rw [show (((0 : I) : ℝ)) = 0 from rfl, mul_zero]
  curve_closed := circleLoop_closed V h2 P
  curve_mem_orbit := fun u => by
    have h := U.continuousCurve_mem_orbit (CanonicalRoundOrbit.point V h2 P)
      (continuous_point V h2 P) hmem (2 * Real.pi * ((u : ℝ)))
    rwa [show CanonicalRoundOrbit.point V h2 P 0 =
      CanonicalRoundOrbit.point V h2 P (0 : ℝ) from rfl] at h
  curve_eq_cases := fun {u v} huv => circleLoop_eq_cases V h2 P huv

/-! ## The frame class along the canonical circle -/

/-- **The Gram--Schmidt frame loop along the canonical round circle computes
the intrinsic frame class.**

This is the reparametrization step: the explicit circle and the intrinsic flow
are two simple closed parametrizations of the same orbit, so they carry the
same `ZMod 2` frame class, whatever the presentation `W` and the auxiliary
tamed field `U` are. -/
theorem loopClassZ2_frameSOLoop_circleLoop (V : TamedField Xf) (h2 : 2 ≤ n)
    (P : V.OrbitIndex) {W : FramedLevelSet n} (U : TamedField W)
    (hmem : ∀ theta : ℝ, CanonicalRoundOrbit.point V h2 P theta ∈ W.fiber)
    (hreg : ∀ u : I, circleLoop V h2 P u ∈ regularSet W.g) :
    loopClassZ2
        (frameSOLoop W (circleLoop V h2 P) (continuous_circleLoop V h2 P) hreg)
        (frameSOLoop_closed W (circleLoop V h2 P) (continuous_circleLoop V h2 P)
          hreg (circleLoop_closed V h2 P))
      = U.fundamentalFrameClass (hmem 0) := by
  set Q : SimpleClosedOrbitParam W U := circleParam V h2 P U hmem with hQ
  have hloop :
      frameSOLoop W (circleLoop V h2 P) (continuous_circleLoop V h2 P) hreg
        = Q.paramFrameLoop := by
    refine ContinuousMap.ext fun u => ?_
    apply Subtype.ext
    rw [frameSOLoop_coe]
    show rowsMatrix (gramSchmidtNormed ℝ (frameAt W (circleLoop V h2 P u)))
      = frameLoop W Q.realCurve ((u : ℝ))
    unfold frameLoop
    rw [Q.realCurve_coe]
    rfl
  rw [loopClassZ2_congr_fun
    (frameSOLoop_closed W (circleLoop V h2 P) (continuous_circleLoop V h2 P)
      hreg (circleLoop_closed V h2 P))
    Q.paramFrameLoop_closed hloop]
  exact Q.paramFrameClass_eq_fundamental

/-! ## Transporting the intrinsic class along an ambient isotopy -/

/-- **Point-level form of the ambient-isotopy invariance.**  The endpoint
diffeomorphism carries a once-around parametrization of an orbit to a
once-around parametrization of the image orbit, and both compute the intrinsic
class of their own base point. -/
theorem fundamentalFrameClass_transportParam (A : SmoothAmbientIsotopy n)
    {X : FramedLevelSet n} {V : TamedField X} (U : TamedField (A.pullback X))
    (Pm : SimpleClosedOrbitParam X V) :
    U.fundamentalFrameClass (A.transportParam U Pm).hp =
      V.fundamentalFrameClass Pm.hp := by
  rw [← (A.transportParam U Pm).paramFrameClass_eq_fundamental,
    A.loopClassZ2_transportParam U Pm, Pm.paramFrameClass_eq_fundamental]

/-- Every point of a canonical circle lies on the flow orbit of its base
point. -/
theorem point_mem_orbit (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex)
    {W : FramedLevelSet n} (U : TamedField W)
    (hmem : ∀ theta : ℝ, CanonicalRoundOrbit.point V h2 P theta ∈ W.fiber)
    (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 P theta ∈
      U.orbit (CanonicalRoundOrbit.point V h2 P 0) :=
  U.continuousCurve_mem_orbit (CanonicalRoundOrbit.point V h2 P)
    (continuous_point V h2 P) hmem theta

theorem mem_orbit_of_mem_target (V : TamedField Xf) (h2 : 2 ≤ n)
    (P : V.OrbitIndex) {W : FramedLevelSet n} (U : TamedField W)
    (hmem : ∀ theta : ℝ, CanonicalRoundOrbit.point V h2 P theta ∈ W.fiber)
    {q : EuclideanSpace ℝ (Fin (n + 1))}
    (hq : q ∈ CanonicalRoundOrbit.target V h2 P) :
    q ∈ U.orbit (CanonicalRoundOrbit.point V h2 P 0) := by
  obtain ⟨theta, rfl⟩ :=
    CanonicalRotationField.exists_theta_of_mem_target V h2 P hq
  exact point_mem_orbit V h2 P U hmem theta

/-- **Placement leg.**  An ambient isotopy carrying the orbit `O` onto its
canonical round circle transports the intrinsic class of `O` to the intrinsic
class of the circle. -/
theorem fundamentalFrameClass_circle_of_orbit {X : FramedLevelSet n}
    (V : TamedField X) (h2 : 2 ≤ n) (A : SmoothAmbientIsotopy n)
    (U : TamedField (A.pullback X))
    (hfib : (A.pullback X).fiber = CanonicalRoundOrbit.targetUnion V h2)
    (O : V.OrbitIndex)
    (himg : A.forward 1 '' (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      CanonicalRoundOrbit.target V h2 O) :
    U.fundamentalFrameClass (point_mem_fiber V h2 O (A.pullback X) hfib 0)
      = V.orbitFrameClass O := by
  have hmem := point_mem_fiber V h2 O (A.pullback X) hfib
  have hq : A.forward 1 (V.orbitPoint O) ∈ CanonicalRoundOrbit.target V h2 O := by
    rw [← himg]
    exact ⟨V.orbitPoint O, by
      rw [V.orbitPoint_orbit O]
      exact V.mem_orbit_self _, rfl⟩
  have hqorb := mem_orbit_of_mem_target V h2 O U hmem hq
  calc U.fundamentalFrameClass (hmem 0)
      = U.fundamentalFrameClass
          (A.transportParam U (V.intrinsicSimpleClosedOrbitParam O)).hp :=
        (U.fundamentalFrameClass_eq_of_mem_orbit (hmem 0) hqorb).symm
    _ = V.fundamentalFrameClass (V.intrinsicSimpleClosedOrbitParam O).hp :=
        fundamentalFrameClass_transportParam A U _
    _ = V.orbitFrameClass O := rfl

/-- **Matching leg.**  An ambient isotopy carrying one canonical circle onto
another transports the intrinsic class of the first to that of the second. -/
theorem fundamentalFrameClass_circle_of_circle {Xv : FramedLevelSet n}
    (V : TamedField Xv) (h2 : 2 ≤ n) {Xs : FramedLevelSet n}
    (Us : TamedField Xs)
    (hfibs : Xs.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (A : SmoothAmbientIsotopy n) {Xw : FramedLevelSet n} (V' : TamedField Xw)
    (h2' : 2 ≤ n) (Ut : TamedField (A.pullback Xs))
    (hfibt : (A.pullback Xs).fiber = CanonicalRoundOrbit.targetUnion V' h2')
    (O : V.OrbitIndex) (O' : V'.OrbitIndex)
    (himg : A.forward 1 '' CanonicalRoundOrbit.target V h2 O =
      CanonicalRoundOrbit.target V' h2' O') :
    Ut.fundamentalFrameClass
        (point_mem_fiber V' h2' O' (A.pullback Xs) hfibt 0)
      = Us.fundamentalFrameClass (point_mem_fiber V h2 O Xs hfibs 0) := by
  have hmems := point_mem_fiber V h2 O Xs hfibs
  have hmemt := point_mem_fiber V' h2' O' (A.pullback Xs) hfibt
  have hq : A.forward 1 (CanonicalRoundOrbit.point V h2 O 0) ∈
      CanonicalRoundOrbit.target V' h2' O' := by
    rw [← himg]
    exact ⟨CanonicalRoundOrbit.point V h2 O 0,
      CanonicalRotationField.point_mem_target V h2 O 0, rfl⟩
  have hqorb := mem_orbit_of_mem_target V' h2' O' Ut hmemt hq
  calc Ut.fundamentalFrameClass (hmemt 0)
      = Ut.fundamentalFrameClass
          (A.transportParam Ut (circleParam V h2 O Us hmems)).hp :=
        (Ut.fundamentalFrameClass_eq_of_mem_orbit (hmemt 0) hqorb).symm
    _ = Us.fundamentalFrameClass (circleParam V h2 O Us hmems).hp :=
        fundamentalFrameClass_transportParam A Ut _

/-! ## The `SO` gauge leg, in circle currency -/

/-- The `SO(n)` loop traced by a smooth gauge along a loop. -/
def gaugeCircleLoop (Gg : SmoothSOGauge n)
    {γ : I → EuclideanSpace ℝ (Fin (n + 1))} (hγc : Continuous γ) :
    C(I, SOGroup n) :=
  ⟨fun u => Gg.mat (γ u), Gg.continuous_mat.comp hγc⟩

theorem gaugeCircleLoop_closed (Gg : SmoothSOGauge n)
    {γ : I → EuclideanSpace ℝ (Fin (n + 1))} (hγc : Continuous γ)
    (hloop : γ 0 = γ 1) :
    gaugeCircleLoop Gg hγc 0 = gaugeCircleLoop Gg hγc 1 := by
  show Gg.mat (γ 0) = Gg.mat (γ 1)
  rw [hloop]

/-- **A smooth `SO(n)` codomain gauge shifts the Gram--Schmidt frame class
along any loop in the common fiber by the class of the loop it traces.**

Unlike `SmoothSOGauge.fundamentalFrameClass_transform`, which is stated along
the intrinsic flow, this is stated along an *arbitrary* loop, so it composes
directly with `loopClassZ2_frameSOLoop_circleLoop`. -/
theorem loopClassZ2_frameSOLoop_gaugeTransform (hn : 3 ≤ n)
    (Gg : SmoothSOGauge n) (X : FramedLevelSet n)
    (γ : I → EuclideanSpace ℝ (Fin (n + 1))) (hγc : Continuous γ)
    (hγfib : ∀ u, γ u ∈ X.fiber) (hloop : γ 0 = γ 1)
    (hregX : ∀ u, γ u ∈ regularSet X.g)
    (hregT : ∀ u, γ u ∈ regularSet (Gg.transform X).g) :
    loopClassZ2 (frameSOLoop (Gg.transform X) γ hγc hregT)
        (frameSOLoop_closed (Gg.transform X) γ hγc hregT hloop)
      = loopClassZ2 (gaugeCircleLoop Gg hγc)
          (gaugeCircleLoop_closed Gg hγc hloop)
        + loopClassZ2 (frameSOLoop X γ hγc hregX)
            (frameSOLoop_closed X γ hγc hregX hloop) := by
  set Gmat : I → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun u =>
    ((SmoothSOGauge.blockSO (Gg.mat (γ u)) : SOGroup (n + 1)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) with hGmatdef
  have hblockcont : Continuous fun u : I =>
      (SmoothSOGauge.blockSO (Gg.mat (γ u)) : SOGroup (n + 1)) :=
    SmoothSOGauge.continuous_blockSO.comp (Gg.continuous_mat.comp hγc)
  have hGcont : ∀ i j, Continuous fun u => Gmat u i j := fun i j =>
    (continuous_apply j).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp hblockcont))
  have hGdet : ∀ u, 0 < (Gmat u).det := fun u =>
    SOGroup_det_pos (SmoothSOGauge.blockSO (Gg.mat (γ u)))
  have hGloop : Gmat 0 = Gmat 1 := by
    show ((SmoothSOGauge.blockSO (Gg.mat (γ 0)) : SOGroup (n + 1)) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = _
    rw [hloop]
  have hGeq : ∀ u, rowsMatrix (frameAt (Gg.transform X) (γ u))
      = Gmat u * rowsMatrix (frameAt X (γ u)) := by
    intro u
    rw [Gg.frameAt_transform X (hγfib u), rowsMatrix_frameRowAction]
    rfl
  rw [loopClassZ2_frameSOLoop_of_comparison X (Gg.transform X) γ hγc hregX
    hregT hloop Gmat hGcont hGdet hGloop hGeq]
  congr 1
  have hsplit : gsQLoop Gmat hGcont hGdet
      = blockLoop (gaugeCircleLoop Gg hγc) := by
    refine ContinuousMap.ext fun u => ?_
    show gsSO (Gmat u) = SmoothSOGauge.blockSO (Gg.mat (γ u))
    exact gsSO_coe_SOGroup _
  rw [loopClassZ2_congr_fun (gsQLoop_closed Gmat hGcont hGdet hGloop)
    (blockLoop_closed (gaugeCircleLoop_closed Gg hγc hloop)) hsplit]
  exact loopClassZ2_blockLoop hn (gaugeCircleLoop Gg hγc)
    (gaugeCircleLoop_closed Gg hγc hloop)

/-- **The `SO` gauge leg on a canonical circle, in intrinsic currency.** -/
theorem fundamentalFrameClass_gaugeTransform_circle (hn : 3 ≤ n)
    (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex)
    (Gg : SmoothSOGauge n) (X : FramedLevelSet n)
    (hfib : X.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (UX : TamedField X) (UT : TamedField (Gg.transform X)) :
    UT.fundamentalFrameClass
        (point_mem_fiber V h2 P (Gg.transform X)
          ((Gg.transform_fiber X).trans hfib) 0)
      = loopClassZ2 (gaugeCircleLoop Gg (continuous_circleLoop V h2 P))
          (gaugeCircleLoop_closed Gg (continuous_circleLoop V h2 P)
            (circleLoop_closed V h2 P))
        + UX.fundamentalFrameClass (point_mem_fiber V h2 P X hfib 0) := by
  rw [← loopClassZ2_frameSOLoop_circleLoop V h2 P UT
      (point_mem_fiber V h2 P (Gg.transform X)
        ((Gg.transform_fiber X).trans hfib))
      (fun u => circleLoop_mem_regularSet V h2 P (Gg.transform X)
        ((Gg.transform_fiber X).trans hfib) u),
    ← loopClassZ2_frameSOLoop_circleLoop V h2 P UX
      (point_mem_fiber V h2 P X hfib)
      (fun u => circleLoop_mem_regularSet V h2 P X hfib u)]
  exact loopClassZ2_frameSOLoop_gaugeTransform hn Gg X
    (circleLoop V h2 P) (continuous_circleLoop V h2 P)
    (fun u => point_mem_fiber V h2 P X hfib _)
    (circleLoop_closed V h2 P) _ _

/-! ## Constant codomain gauges -/

/-- A positive multiple of a special-orthogonal gauge has positive
determinant. -/
theorem det_clmMatrix_smul_toCLM_pos {k : ℕ} (c : ℝ) (hc : 0 < c)
    (R : SOGroup k) :
    0 < (PolarDecompositionCLM.clmMatrix
      (c • SOFrameGauge.toCLM R :
        EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))).det := by
  have hmat : PolarDecompositionCLM.clmMatrix
      (c • SOFrameGauge.toCLM R :
        EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
      = c • ((R : Matrix (Fin k) (Fin k) ℝ)) := by
    ext i j
    rw [PolarDecompositionCLM.clmMatrix_apply]
    simp [Matrix.smul_apply, smul_eq_mul]
  rw [hmat, Matrix.det_smul,
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.property).2]
  positivity

/-- **A codomain gauge of positive determinant does not turn the unit kernel
field.** -/
theorem tauField_gaugeTransform_of_det_pos (X : FramedLevelSet n)
    (Q : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ContDiff ℝ ∞ Q) (hQbij : ∀ x, Function.Bijective (Q x))
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber)
    (hdet : 0 < (PolarDecompositionCLM.clmMatrix (Q p)).det) :
    tauField (X.gaugeTransform Q hQ hQbij).g p = (1 : ℝ) • tauField X.g p := by
  have hC := SameFiberFrameJetNormalization.fderiv_gaugeTransform_eq X Q hQ hQbij hp
  have hrow : (fun j => gradVec (X.gaugeTransform Q hQ hQbij).g j p)
      = normalRowAction (PolarDecompositionCLM.clmMatrix (Q p))
          (fun j => gradVec X.g j p) := by
    funext j
    exact gradVec_eq_sum_of_fderiv_comp X (X.gaugeTransform Q hQ hQbij) p
      (Q p) hC j
  have hker : kerCross (X.gaugeTransform Q hQ hQbij).g p
      = (PolarDecompositionCLM.clmMatrix (Q p)).det • kerCross X.g p := by
    show crossVec (fun j => gradVec (X.gaugeTransform Q hQ hQbij).g j p) = _
    rw [hrow]
    exact crossVec_frameRowAction_normals _ _
  set d : ℝ := (PolarDecompositionCLM.clmMatrix (Q p)).det with hd
  set kk : EuclideanSpace ℝ (Fin (n + 1)) := kerCross X.g p with hkk
  show ‖kerCross (X.gaugeTransform Q hQ hQbij).g p‖⁻¹ •
    kerCross (X.gaugeTransform Q hQ hQbij).g p = (1 : ℝ) • (‖kk‖⁻¹ • kk)
  rw [hker, one_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hdet, smul_smul,
    mul_inv, mul_comm d⁻¹ ‖kk‖⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt hdet),
    mul_one]

/-- **A spatially constant codomain gauge of positive determinant does not
change the Gram--Schmidt frame class along any loop in the fiber.**

The comparison matrix is then literally constant, and a constant loop is
null. -/
theorem loopClassZ2_frameSOLoop_gaugeTransform_const (X : FramedLevelSet n)
    (Q : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ContDiff ℝ ∞ Q) (hQbij : ∀ x, Function.Bijective (Q x))
    (hconst : ∀ x y, Q x = Q y)
    (hdet : ∀ x, 0 < (PolarDecompositionCLM.clmMatrix (Q x)).det)
    (γ : I → EuclideanSpace ℝ (Fin (n + 1))) (hγc : Continuous γ)
    (hγfib : ∀ u, γ u ∈ X.fiber) (hloop : γ 0 = γ 1)
    (hregX : ∀ u, γ u ∈ regularSet X.g)
    (hregT : ∀ u, γ u ∈ regularSet (X.gaugeTransform Q hQ hQbij).g) :
    loopClassZ2 (frameSOLoop (X.gaugeTransform Q hQ hQbij) γ hγc hregT)
        (frameSOLoop_closed (X.gaugeTransform Q hQ hQbij) γ hγc hregT hloop)
      = loopClassZ2 (frameSOLoop X γ hγc hregX)
          (frameSOLoop_closed X γ hγc hregX hloop) := by
  have hGeq : ∀ u, rowsMatrix (frameAt (X.gaugeTransform Q hQ hQbij) (γ u))
      = normalBlock 1 (PolarDecompositionCLM.clmMatrix (Q (γ 0))) *
        rowsMatrix (frameAt X (γ u)) := by
    intro u
    have h := rowsMatrix_frameAt_eq_normalBlock_mul X
      (X.gaugeTransform Q hQ hQbij) (γ u) (Q (γ u))
      (SameFiberFrameJetNormalization.fderiv_gaugeTransform_eq X Q hQ hQbij
        (hγfib u)) 1
      (tauField_gaugeTransform_of_det_pos X Q hQ hQbij (hγfib u) (hdet (γ u)))
    rw [h, hconst (γ u) (γ 0)]
  have hGdet : 0 < (normalBlock (1 : ℝ)
      (PolarDecompositionCLM.clmMatrix (Q (γ 0)))).det :=
    det_pos_of_rowsMatrix_frameAt_eq (hregX 0) (hregT 0) (hGeq 0)
  rw [loopClassZ2_frameSOLoop_of_comparison X (X.gaugeTransform Q hQ hQbij) γ
    hγc hregX hregT hloop
    (fun _ => normalBlock (1 : ℝ) (PolarDecompositionCLM.clmMatrix (Q (γ 0))))
    (fun _ _ => continuous_const) (fun _ => hGdet) rfl hGeq]
  have hconstloop : gsQLoop
      (fun _ : I =>
        normalBlock (1 : ℝ) (PolarDecompositionCLM.clmMatrix (Q (γ 0))))
      (fun _ _ => continuous_const) (fun _ => hGdet)
      = ContinuousMap.const I
        (gsSO (normalBlock (1 : ℝ)
          (PolarDecompositionCLM.clmMatrix (Q (γ 0))))) := rfl
  rw [loopClassZ2_congr_fun _ rfl hconstloop, loopClassZ2_const, zero_add]

/-- **The constant-gauge leg on a canonical circle, in intrinsic
currency.** -/
theorem fundamentalFrameClass_gaugeTransform_const_circle (V : TamedField Xf)
    (h2 : 2 ≤ n) (P : V.OrbitIndex) (X : FramedLevelSet n)
    (Q : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ContDiff ℝ ∞ Q) (hQbij : ∀ x, Function.Bijective (Q x))
    (hconst : ∀ x y, Q x = Q y)
    (hdet : ∀ x, 0 < (PolarDecompositionCLM.clmMatrix (Q x)).det)
    (hfib : X.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (UX : TamedField X) (UT : TamedField (X.gaugeTransform Q hQ hQbij)) :
    UT.fundamentalFrameClass
        (point_mem_fiber V h2 P (X.gaugeTransform Q hQ hQbij)
          ((X.gaugeTransform_fiber Q hQ hQbij).trans hfib) 0)
      = UX.fundamentalFrameClass (point_mem_fiber V h2 P X hfib 0) := by
  rw [← loopClassZ2_frameSOLoop_circleLoop V h2 P UT
      (point_mem_fiber V h2 P (X.gaugeTransform Q hQ hQbij)
        ((X.gaugeTransform_fiber Q hQ hQbij).trans hfib))
      (fun u => circleLoop_mem_regularSet V h2 P (X.gaugeTransform Q hQ hQbij)
        ((X.gaugeTransform_fiber Q hQ hQbij).trans hfib) u),
    ← loopClassZ2_frameSOLoop_circleLoop V h2 P UX
      (point_mem_fiber V h2 P X hfib)
      (fun u => circleLoop_mem_regularSet V h2 P X hfib u)]
  exact loopClassZ2_frameSOLoop_gaugeTransform_const X Q hQ hQbij hconst hdet
    (circleLoop V h2 P) (continuous_circleLoop V h2 P)
    (fun u => point_mem_fiber V h2 P X hfib _) (circleLoop_closed V h2 P) _ _

/-! ## The bridge-side residual in intrinsic currency -/

section Bridge

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open BridgeEntryStandardTarget
open ConcreteConfigurationBridgeOrbitMatching
open ConcreteConfigurationBridgeEntryChain (canonicalGaugeData)

variable {m : ℕ} {z : StableSpherePi (m + 2)} {B : BridgeData (m + 2) z}

/-- Canonical points lie on the placed target fiber. -/
theorem point_mem_placed_fiber (hm : 0 < m) (Y : FramedLevelSet (m + 2))
    (P : (targetField m Y).OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta ∈
      (targetPlacement hm Y).endpointX.fiber :=
  point_mem_fiber (targetField m Y) (by omega) P _
    (targetPlacement hm Y).endpoint_fiber theta

/-- Canonical points lie on the background-harmonized fiber. -/
theorem point_mem_harmonized_fiber (hm : 0 < m) {Y : FramedLevelSet (m + 2)}
    {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (P : (targetField m Y).OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta ∈
      (harmonizedEndpoint hm M F G).fiber :=
  point_mem_fiber (targetField m Y) (by omega) P _
    (harmonized_fiber_eq_targetUnion hm M F G) theta

/-- **The circle-level residual follows from the intrinsic one.**

Both circle frame classes are computed by
`loopClassZ2_frameSOLoop_circleLoop`, so the whole comparison happens between
two `fundamentalFrameClass` values at the *same* canonical point. -/
theorem canonicalCircle_frameClass_eq_of_fundamental (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (P : (targetField m Y).OrbitIndex)
    (hfund :
      (ConcreteConfigurationConfigure.field m :
          TamedField (targetPlacement hm Y).endpointX).fundamentalFrameClass
            (point_mem_placed_fiber hm Y P 0)
        = (ConcreteConfigurationConfigure.field m :
          TamedField (harmonizedEndpoint hm M F G)).fundamentalFrameClass
            (point_mem_harmonized_fiber hm M F G P 0)) :
    loopClassZ2
        (frameSOLoop (targetPlacement hm Y).endpointX
          (circleLoop (targetField m Y) (by omega) P)
          (continuous_circleLoop _ _ P)
          (fun u => circleLoop_mem_regularSet _ _ P _
            (targetPlacement hm Y).endpoint_fiber u))
        (frameSOLoop_closed _ _ _ _ (circleLoop_closed _ _ P))
      = loopClassZ2
        (frameSOLoop (harmonizedEndpoint hm M F G)
          (circleLoop (targetField m Y) (by omega) P)
          (continuous_circleLoop _ _ P)
          (fun u => circleLoop_mem_regularSet _ _ P _
            (harmonized_fiber_eq_targetUnion hm M F G) u))
        (frameSOLoop_closed _ _ _ _ (circleLoop_closed _ _ P)) := by
  rw [loopClassZ2_frameSOLoop_circleLoop (targetField m Y) (by omega) P
      (ConcreteConfigurationConfigure.field m)
      (fun theta => point_mem_placed_fiber hm Y P theta),
    loopClassZ2_frameSOLoop_circleLoop (targetField m Y) (by omega) P
      (ConcreteConfigurationConfigure.field m)
      (fun theta => point_mem_harmonized_fiber hm M F G P theta)]
  exact hfund

/-! ### The three geometric legs, discharged -/

/-- **Placement leg at the target.**  The intrinsic class of the canonical
circle of the placed target is the intrinsic class of the corresponding orbit
of the target itself. -/
theorem fundamentalFrameClass_placed (hm : 0 < m) (Y : FramedLevelSet (m + 2))
    (P : (targetField m Y).OrbitIndex) :
    (ConcreteConfigurationConfigure.field m :
        TamedField (targetPlacement hm Y).endpointX).fundamentalFrameClass
        (point_mem_placed_fiber hm Y P 0)
      = (targetField m Y).orbitFrameClass P :=
  fundamentalFrameClass_circle_of_orbit (targetField m Y) (by omega)
    (targetPlacement hm Y).unknotting.ambient
    (ConcreteConfigurationConfigure.field m)
    (targetPlacement hm Y).endpoint_fiber P
    ((targetPlacement hm Y).unknotting.ambient_endpoint_orbit P)

/-- **Placement leg at the source.** -/
theorem fundamentalFrameClass_sourcePlaced (hm : 0 < m)
    (O : (ConcreteConfigurationConfigure.field m :
      TamedField B.fls).OrbitIndex) :
    (ConcreteConfigurationConfigure.field m :
        TamedField (sourcePlacement (B := B) hm).endpointX).fundamentalFrameClass
        (point_mem_fiber
          (ConcreteConfigurationConfigure.field m : TamedField B.fls)
          (by omega) O (sourcePlacement (B := B) hm).endpointX
          (sourcePlacement (B := B) hm).endpoint_fiber 0)
      = (ConcreteConfigurationConfigure.field m :
        TamedField B.fls).orbitFrameClass O :=
  fundamentalFrameClass_circle_of_orbit
    (ConcreteConfigurationConfigure.field m : TamedField B.fls) (by omega)
    (sourcePlacement (B := B) hm).unknotting.ambient
    (ConcreteConfigurationConfigure.field m)
    (sourcePlacement (B := B) hm).endpoint_fiber O
    ((sourcePlacement (B := B) hm).unknotting.ambient_endpoint_orbit O)

/-- **Matching leg.**  The rematching ambient carries the source canonical
circle of `O` onto the target canonical circle of `M.orbitEquiv O`. -/
theorem fundamentalFrameClass_matchedPlaced (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (O : (ConcreteConfigurationConfigure.field m :
      TamedField B.fls).OrbitIndex) :
    (ConcreteConfigurationConfigure.field m :
        TamedField (matchedPlacedX hm M)).fundamentalFrameClass
        (point_mem_fiber (targetField m Y) (by omega) (M.orbitEquiv O)
          (matchedPlacedX hm M) (matchedPlacedX_fiber hm M) 0)
      = (ConcreteConfigurationConfigure.field m :
        TamedField (sourcePlacement (B := B) hm).endpointX).fundamentalFrameClass
        (point_mem_fiber
          (ConcreteConfigurationConfigure.field m : TamedField B.fls)
          (by omega) O (sourcePlacement (B := B) hm).endpointX
          (sourcePlacement (B := B) hm).endpoint_fiber 0) :=
  fundamentalFrameClass_circle_of_circle
    (ConcreteConfigurationConfigure.field m : TamedField B.fls) (by omega)
    (ConcreteConfigurationConfigure.field m)
    (sourcePlacement (B := B) hm).endpoint_fiber
    (M.matchingAmbient hm) (targetField m Y) (by omega)
    (ConcreteConfigurationConfigure.field m)
    (matchedPlacedX_fiber hm M) O (M.orbitEquiv O)
    (M.matchingAmbient_target hm O)

set_option maxHeartbeats 4000000 in
/-- **The isotopy side of the bridge residual is discharged.**

The placed target and the matched placed source have the *same* intrinsic
frame class on every canonical circle: both are the class of the matched pair
of orbits, which agree because `M` is a frame-preserving orbit
equivalence. -/
theorem fundamentalFrameClass_placed_eq_matchedPlaced (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (P : (targetField m Y).OrbitIndex) :
    (ConcreteConfigurationConfigure.field m :
        TamedField (targetPlacement hm Y).endpointX).fundamentalFrameClass
        (point_mem_placed_fiber hm Y P 0)
      = (ConcreteConfigurationConfigure.field m :
        TamedField (matchedPlacedX hm M)).fundamentalFrameClass
        (point_mem_fiber (targetField m Y) (by omega) P
          (matchedPlacedX hm M) (matchedPlacedX_fiber hm M) 0) := by
  obtain ⟨O, rfl⟩ := M.orbitEquiv.surjective P
  rw [fundamentalFrameClass_placed hm Y (M.orbitEquiv O),
    fundamentalFrameClass_matchedPlaced hm M O,
    fundamentalFrameClass_sourcePlaced hm O,
    M.orbitEquiv_frameClass O]

/-! ### The discrepancy gauge leg, discharged -/

theorem point_mem_matchedPlaced_fiber (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (P : (targetField m Y).OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta ∈
      (matchedPlacedX hm M).fiber :=
  point_mem_fiber (targetField m Y) (by omega) P _
    (matchedPlacedX_fiber hm M) theta

theorem point_mem_gaugeEndpoint_fiber (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (P : (targetField m Y).OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point (targetField m Y) (by omega) P theta ∈
      (discrepancyHomotopy hm M F).toCobordism.X₁.fiber :=
  point_mem_fiber (targetField m Y) (by omega) P _
    (gaugeEndpoint_fiber hm M F) theta

/-- The assembled finite discrepancy gauge, as a smooth `SO(m+2)` field. -/
def discrepancySOGauge (hm : 0 < m) {Y : FramedLevelSet (m + 2)}
    {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch) : SmoothSOGauge (m + 2) where
  mat x := SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
    (targetField m Y) (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm) 1 x
  smooth i j :=
    (SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge_smooth
      (targetField m Y) (F.smoothDiscrepancyLoop hm)
      (F.smoothNullGauge hm) i j).comp
      (contDiff_const.prodMk contDiff_id)

/-- On the canonical circle of slot `P` the assembled gauge traces exactly the
recorded discrepancy loop. -/
theorem gaugeCircleLoop_discrepancySOGauge (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch) (P : (targetField m Y).OrbitIndex) :
    gaugeCircleLoop (discrepancySOGauge hm M F)
        (continuous_circleLoop (targetField m Y) (by omega) P)
      = (F.discrepancyLoop P).loop := by
  refine ContinuousMap.ext fun u => ?_
  show SmoothCartesianSOLoop.CanonicalFiniteGauge.spatialGauge
      (targetField m Y) (F.smoothDiscrepancyLoop hm)
      (F.smoothNullGauge hm) 1
      (CanonicalRoundOrbit.point (targetField m Y) (by omega) P
        (2 * Real.pi * ((u : ℝ)))) = _
  have hloop : (F.smoothDiscrepancyLoop hm P).cartesian
      (Real.cos (2 * Real.pi * ((u : ℝ))),
        Real.sin (2 * Real.pi * ((u : ℝ)))) =
      (F.discrepancyLoop P).cartesian
        (Real.cos (2 * Real.pi * ((u : ℝ))),
          Real.sin (2 * Real.pi * ((u : ℝ)))) :=
    (F.nullGauge hm P).endpoint_circle _
      (Real.cos_sq_add_sin_sq (2 * Real.pi * ((u : ℝ))))
  rw [CanonicalRotationField.spatialGauge_one_point (targetField m Y)
      (F.smoothDiscrepancyLoop hm) (F.smoothNullGauge hm) (by omega) P
      (2 * Real.pi * ((u : ℝ))),
    hloop, (F.discrepancyLoop P).loop_eq_cartesian u,
    CanonicalRotationField.addCircleCartesian_coe_real ((u : ℝ))]

set_option maxHeartbeats 4000000 in
/-- **The discrepancy gauge leg is discharged.**

The finite `SO(m+2)` gauge traces the recorded discrepancy loop on every
canonical circle, and those loops are `ZMod 2`-null
(`BridgeEntryStandardTarget.discrepancyLoop_null`); so it does not move the
intrinsic frame class. -/
theorem fundamentalFrameClass_gaugeEndpoint (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch) (P : (targetField m Y).OrbitIndex) :
    (ConcreteConfigurationConfigure.field m :
        TamedField
          (discrepancyHomotopy hm M F).toCobordism.X₁).fundamentalFrameClass
        (point_mem_gaugeEndpoint_fiber hm M F P 0)
      = (ConcreteConfigurationConfigure.field m :
        TamedField (matchedPlacedX hm M)).fundamentalFrameClass
        (point_mem_matchedPlaced_fiber hm M P 0) := by
  have hz : loopClassZ2 (gaugeCircleLoop (discrepancySOGauge hm M F)
        (continuous_circleLoop (targetField m Y) (by omega) P))
      (gaugeCircleLoop_closed (discrepancySOGauge hm M F)
        (continuous_circleLoop (targetField m Y) (by omega) P)
        (circleLoop_closed (targetField m Y) (by omega) P)) = 0 := by
    rw [loopClassZ2_congr_fun _ (F.discrepancyLoop P).closed
      (gaugeCircleLoop_discrepancySOGauge hm M F P)]
    exact discrepancyLoop_null M F P
  have hmain := fundamentalFrameClass_gaugeTransform_circle (by omega)
    (targetField m Y) (by omega) P (discrepancySOGauge hm M F)
    (matchedPlacedX hm M) (matchedPlacedX_fiber hm M)
    (ConcreteConfigurationConfigure.field m)
    (ConcreteConfigurationConfigure.field m)
  rw [hz, zero_add] at hmain
  exact hmain

set_option maxHeartbeats 4000000 in
/-- **The background gauge leg is discharged.**

`BridgeCompactBackgroundGauge.Data.gauge` is *spatially constant* — a positive
scalar times a fixed `SO(m+2)` rotation — so the frame comparison matrix along
a canonical circle is constant, and a constant loop is null. -/
theorem fundamentalFrameClass_harmonized (hm : 0 < m)
    {Y : FramedLevelSet (m + 2)} {T : FiberSign Y}
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (targetField m Y) B.fiberSign T)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (P : (targetField m Y).OrbitIndex) :
    (ConcreteConfigurationConfigure.field m :
        TamedField (harmonizedEndpoint hm M F G)).fundamentalFrameClass
        (point_mem_harmonized_fiber hm M F G P 0)
      = (ConcreteConfigurationConfigure.field m :
        TamedField
          (discrepancyHomotopy hm M F).toCobordism.X₁).fundamentalFrameClass
        (point_mem_gaugeEndpoint_fiber hm M F P 0) :=
  fundamentalFrameClass_gaugeTransform_const_circle (targetField m Y)
    (by omega) P (discrepancyHomotopy hm M F).toCobordism.X₁
    (G.gauge 1) (contDiff_gauge_slice G.gauge_smooth 1)
    (fun x => G.gauge_bijective 1 x) (fun _ _ => rfl)
    (fun _ => det_clmMatrix_smul_toCLM_pos (G.scalar 1) (G.scalar_pos 1)
      (G.soPath.Q 1))
    (gaugeEndpoint_fiber hm M F)
    (ConcreteConfigurationConfigure.field m)
    (ConcreteConfigurationConfigure.field m)

end Bridge

/-! ## The single residual, and the benchmark conclusion -/

section Residual

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open BridgeEntryStandardTarget
open ConcreteConfigurationBridgeOrbitMatching
open ConcreteConfigurationBridgeEntryChain (canonicalGaugeData)

/-- **The bridge-side residual in intrinsic currency.**

On every canonical round circle of the standard configuration, the placed
standard configuration and the background-harmonized bridge endpoint have the
same *intrinsic* `ZMod 2` frame class at the base point of that circle.

No parametrization, no Gram--Schmidt loop and no distortion occurs here: both
sides are `TamedField.fundamentalFrameClass` of the two presentations at one
and the same fiber point.  This is the exact statement that the transport of
`SignedFramedOrbitEquiv.orbitEquiv_frameClass` through the placement pullback,
the matching ambient isotopy, the discrepancy gauge and the background gauge
produces. -/
def CircleFundamentalFrameClassResidual (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2)) : Prop :=
  ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z)
    (P : (targetField m (standardTarget hm B).X).OrbitIndex),
    (ConcreteConfigurationConfigure.field m :
        TamedField
          (targetPlacement hm (standardTarget hm B).X).endpointX).fundamentalFrameClass
        (point_mem_placed_fiber hm (standardTarget hm B).X P 0)
      = (ConcreteConfigurationConfigure.field m :
        TamedField (harmonizedEndpoint hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B)
          (canonicalGaugeData B))).fundamentalFrameClass
        (point_mem_harmonized_fiber hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B) (canonicalGaugeData B) P 0)

set_option maxHeartbeats 4000000 in
/-- **The committed circle-level residual follows from the intrinsic one.** -/
theorem canonicalCircleFrameClassResidual_of_fundamental (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2))
    (h : CircleFundamentalFrameClassResidual m hm Iv) :
    BridgeEntryTriangularAssembly.CanonicalCircleFrameClassResidual m hm Iv :=
  fun {_z} B P =>
    canonicalCircle_frameClass_eq_of_fundamental hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B) P (h B P)

set_option maxHeartbeats 4000000 in
/-- **The benchmark conclusion from the delta invariant, the Gram--Schmidt
transition data, and the intrinsic frame-class residual.** -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData_of_fundamental
    (m : ℕ) (Iv : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      BridgeEntryTriangularAssembly.TransitionEntryDatum Iv hm B)
    (h : CircleFundamentalFrameClassResidual m hm Iv)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  BridgeEntryTriangularAssembly.pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData
    Iv hm D (canonicalCircleFrameClassResidual_of_fundamental m hm Iv h) x

/-! ### Down to the two codomain gauges -/

/-- **The one remaining Prop.**

The matched placed source and the background-harmonized bridge endpoint have
the same intrinsic `ZMod 2` frame class at the base point of every canonical
circle.

The two presentations differ by exactly two *codomain gauges* — the finite
`SO(m+2)` discrepancy gauge (whose recorded loops are `ZMod 2`-null,
`BridgeEntryStandardTarget.discrepancyLoop_null`) and the compact background
gauge (a path of invertible gauges starting at the identity).  Nothing else
occurs: the placement isotopies and the rematching isotopy have already been
transported away by
`fundamentalFrameClass_placed_eq_matchedPlaced`, and the orbit correspondence
has already been used through
`SignedFramedOrbitEquiv.orbitEquiv_frameClass`. -/
def GaugeFrameClassResidual (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2)) : Prop :=
  ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z)
    (P : (targetField m (standardTarget hm B).X).OrbitIndex),
    (ConcreteConfigurationConfigure.field m :
        TamedField
          (matchedPlacedX hm (standardMatch Iv hm B))).fundamentalFrameClass
        (point_mem_fiber (targetField m (standardTarget hm B).X) (by omega) P
          (matchedPlacedX hm (standardMatch Iv hm B))
          (matchedPlacedX_fiber hm (standardMatch Iv hm B)) 0)
      = (ConcreteConfigurationConfigure.field m :
        TamedField (harmonizedEndpoint hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B)
          (canonicalGaugeData B))).fundamentalFrameClass
        (point_mem_harmonized_fiber hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B) (canonicalGaugeData B) P 0)

set_option maxHeartbeats 4000000 in
/-- The intrinsic residual follows from the gauge residual: the isotopy half
is proved. -/
theorem circleFundamentalFrameClassResidual_of_gauge (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2))
    (h : GaugeFrameClassResidual m hm Iv) :
    CircleFundamentalFrameClassResidual m hm Iv :=
  fun {_z} B P =>
    (fundamentalFrameClass_placed_eq_matchedPlaced hm
      (standardMatch Iv hm B) P).trans (h B P)

set_option maxHeartbeats 4000000 in
/-- **The committed circle-level residual from the gauge residual alone.** -/
theorem canonicalCircleFrameClassResidual_of_gauge (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2))
    (h : GaugeFrameClassResidual m hm Iv) :
    BridgeEntryTriangularAssembly.CanonicalCircleFrameClassResidual m hm Iv :=
  canonicalCircleFrameClassResidual_of_fundamental m hm Iv
    (circleFundamentalFrameClassResidual_of_gauge m hm Iv h)

set_option maxHeartbeats 4000000 in
/-- **The benchmark conclusion from the delta invariant, the Gram--Schmidt
transition data, and the two-gauge residual.** -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData_of_gauge
    (m : ℕ) (Iv : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      BridgeEntryTriangularAssembly.TransitionEntryDatum Iv hm B)
    (h : GaugeFrameClassResidual m hm Iv)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData_of_fundamental m Iv hm D
    (circleFundamentalFrameClassResidual_of_gauge m hm Iv h) x

/-! ### Down to the compact background gauge alone -/

/-- **The one remaining Prop.**

The finite-discrepancy-gauge endpoint and its background-harmonized normal
form have the same intrinsic `ZMod 2` frame class at the base point of every
canonical circle.

Everything else on the bridge side is now a theorem:

* the explicit round circle computes the intrinsic class
  (`loopClassZ2_frameSOLoop_circleLoop`);
* both placements and the rematching ambient preserve it
  (`fundamentalFrameClass_placed_eq_matchedPlaced`, using
  `SmoothAmbientIsotopy.orbitFrameClass_pullback` and
  `SignedFramedOrbitEquiv.orbitEquiv_frameClass`);
* the finite `SO(m+2)` discrepancy gauge preserves it
  (`fundamentalFrameClass_gaugeEndpoint`, using
  `BridgeEntryStandardTarget.discrepancyLoop_null`).

The background gauge `BridgeCompactBackgroundGauge.Data.gauge` is a jointly
smooth path of invertible codomain gauges starting at the identity, so the
loop it traces along a canonical circle is null-homotopic; that homotopy is
the content of this Prop. -/
def BackgroundGaugeFrameClassResidual (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2)) : Prop :=
  ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z)
    (P : (targetField m (standardTarget hm B).X).OrbitIndex),
    (ConcreteConfigurationConfigure.field m :
        TamedField (discrepancyHomotopy hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B)).toCobordism.X₁).fundamentalFrameClass
        (point_mem_gaugeEndpoint_fiber hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B) P 0)
      = (ConcreteConfigurationConfigure.field m :
        TamedField (harmonizedEndpoint hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B)
          (canonicalGaugeData B))).fundamentalFrameClass
        (point_mem_harmonized_fiber hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B) (canonicalGaugeData B) P 0)

set_option maxHeartbeats 4000000 in
/-- The two-gauge residual follows from the background-gauge one: the
discrepancy gauge half is proved. -/
theorem gaugeFrameClassResidual_of_background (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2))
    (h : BackgroundGaugeFrameClassResidual m hm Iv) :
    GaugeFrameClassResidual m hm Iv :=
  fun {_z} B P =>
    (fundamentalFrameClass_gaugeEndpoint hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) P).symm.trans (h B P)

set_option maxHeartbeats 4000000 in
/-- **The committed circle-level residual from the background-gauge residual
alone.** -/
theorem canonicalCircleFrameClassResidual_of_background (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2))
    (h : BackgroundGaugeFrameClassResidual m hm Iv) :
    BridgeEntryTriangularAssembly.CanonicalCircleFrameClassResidual m hm Iv :=
  canonicalCircleFrameClassResidual_of_gauge m hm Iv
    (gaugeFrameClassResidual_of_background m hm Iv h)

set_option maxHeartbeats 4000000 in
/-- **The benchmark conclusion from the delta invariant, the Gram--Schmidt
transition data, and the background-gauge residual.**

This is the strongest currently available form of the bridge side. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData_of_background
    (m : ℕ) (Iv : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      BridgeEntryTriangularAssembly.TransitionEntryDatum Iv hm B)
    (h : BackgroundGaugeFrameClassResidual m hm Iv)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData_of_gauge m Iv hm D
    (gaugeFrameClassResidual_of_background m hm Iv h) x

/-! ### The residual is a theorem -/

set_option maxHeartbeats 4000000 in
/-- **The background-gauge residual holds.** -/
theorem backgroundGaugeFrameClassResidual (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2)) :
    BackgroundGaugeFrameClassResidual m hm Iv :=
  fun {_z} B P =>
    (fundamentalFrameClass_harmonized hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B) P).symm

set_option maxHeartbeats 4000000 in
/-- **The committed bridge-side residual
`BridgeEntryTriangularAssembly.CanonicalCircleFrameClassResidual` is a
theorem.** -/
theorem canonicalCircleFrameClassResidual (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2)) :
    BridgeEntryTriangularAssembly.CanonicalCircleFrameClassResidual m hm Iv :=
  canonicalCircleFrameClassResidual_of_background m hm Iv
    (backgroundGaugeFrameClassResidual m hm Iv)

set_option maxHeartbeats 4000000 in
/-- **The benchmark conclusion from the signed-cobordism delta invariant and
the Gram--Schmidt transition data alone.**

The bridge-side frame-class obligation is gone: the canonical-circle frame
classes agree on the nose. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData
    (m : ℕ) (Iv : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      BridgeEntryTriangularAssembly.TransitionEntryDatum Iv hm B)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData_of_background m Iv hm D
    (backgroundGaugeFrameClassResidual m hm Iv) x

end Residual

end CanonicalCircleFrameClass
end Submission
