import Mathlib
import Submission.BridgeEntryTriangularDatum
import Submission.BridgeEntryTriangularTransition
import Submission.ConcreteConfigurationEntryRotationField

/-!
# Assembling the bridge entry from the Gram--Schmidt transition

`BridgeEntryTriangularDatum` closes the bridge entry from

* a slotwise family `L` of circle-local `SO(m+2)` loops with vanishing `ℤ/2`
  class, and
* one smooth, compactly-supported, upper-triangular-with-positive-diagonal
  distortion field `A`

solving the circlewise first-jet equation.  Both are exactly what the
Gram--Schmidt factorization of the transition automorphism

`Φ(p) = D Y(p) ∘ D X(p)⁻¹`

produces, and — unlike the polar factorization — both factors of `QR` are
smooth in `p` unconditionally
(`PolarDecompositionCLM.contDiff_qrSOMatrix_apply`,
`PolarDecompositionCLM.contDiff_qrUpper`).

`BridgeEntryTriangularTransition` computed the `ℤ/2` class of the `SO` factor:
along a canonical circle it is the *difference of the intrinsic frame classes
of the two presentations*, the triangular factor contributing nothing.  This
file wires that computation to the entry.

The result is that the bridge side of the benchmark reduces to one datum per
bridge — a smooth triangular distortion, the circlewise jet factorization, the
tangent-field agreement and one outer bound — plus the **single** residual

`CanonicalCircleFrameClassResidual`,

which says that on every canonical circle the background-harmonized endpoint
and the placed standard configuration have the same intrinsic Gram--Schmidt
frame class.  That is a pure statement about `frameSOLoop`; it mentions no
distortion, no gauge, no cobordism and no move kit, and it is exactly what
`OrbitFrameClassTransportCorrected` (`OrbitFrameClassTransportExistence`) is
designed to transport from `SignedFramedOrbitEquiv.orbitEquiv_frameClass`.

Contents:

* `circleLoop` and its regularity — the canonical circle run once, as a loop;
* `loopClassZ2_eq_zero_of_circleTriangularJet` — the `SO` factor of a
  circlewise triangular jet factorization is null as soon as the two frame
  loop classes agree;
* `TransitionEntryDatum` — the residual datum with a free `SO` loop family;
* `CanonicalCircleFrameClassResidual` — **the one remaining Prop**;
* `pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData` — the benchmark
  conclusion from the delta invariant, the transition data and that Prop.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace BridgeEntryTriangularAssembly

open Matrix FrameGaugeDictionary BridgeEntryTriangularTransition
open ConcreteConfigurationMorseReduction
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open BridgeEntryStandardTarget BridgeEntryTriangularDatum

/-! ## The canonical circle, run once, as a loop -/

section Circle

open scoped unitInterval

variable {n : ℕ} {Xf : FramedLevelSet n}

/-- The canonical round circle of slot `P`, run once, as a loop in the
ambient space. -/
def circleLoop (V : TamedField Xf) (h2 : 2 ≤ n) (P : V.OrbitIndex) (u : I) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  CanonicalRoundOrbit.point V h2 P (2 * Real.pi * (u : ℝ))

theorem continuous_circleLoop (V : TamedField Xf) (h2 : 2 ≤ n)
    (P : V.OrbitIndex) : Continuous (circleLoop V h2 P) := by
  have hθ : Continuous fun u : I => 2 * Real.pi * (u : ℝ) :=
    continuous_const.mul continuous_subtype_val
  have hrw : circleLoop V h2 P
      = fun u : I => CanonicalRoundOrbit.center V h2 P +
          Real.cos (2 * Real.pi * (u : ℝ)) • CanonicalRoundOrbit.e₀ h2 +
          Real.sin (2 * Real.pi * (u : ℝ)) • CanonicalRoundOrbit.e₁ h2 := rfl
  rw [hrw]
  exact ((continuous_const.add
    ((Real.continuous_cos.comp hθ).smul continuous_const)).add
      ((Real.continuous_sin.comp hθ).smul continuous_const))

theorem circleLoop_closed (V : TamedField Xf) (h2 : 2 ≤ n)
    (P : V.OrbitIndex) : circleLoop V h2 P 0 = circleLoop V h2 P 1 := by
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  have h1 : ((1 : I) : ℝ) = 1 := rfl
  show CanonicalRoundOrbit.point V h2 P (2 * Real.pi * ((0 : I) : ℝ))
    = CanonicalRoundOrbit.point V h2 P (2 * Real.pi * ((1 : I) : ℝ))
  rw [h0, h1, mul_zero, mul_one]
  show CanonicalRoundOrbit.center V h2 P +
      Real.cos (0 : ℝ) • CanonicalRoundOrbit.e₀ h2 +
      Real.sin (0 : ℝ) • CanonicalRoundOrbit.e₁ h2
    = CanonicalRoundOrbit.center V h2 P +
      Real.cos (2 * Real.pi) • CanonicalRoundOrbit.e₀ h2 +
      Real.sin (2 * Real.pi) • CanonicalRoundOrbit.e₁ h2
  rw [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]

theorem circleLoop_mem_regularSet (V : TamedField Xf) (h2 : 2 ≤ n)
    (P : V.OrbitIndex) (W : FramedLevelSet n)
    (hfib : W.fiber = CanonicalRoundOrbit.targetUnion V h2) (u : I) :
    circleLoop V h2 P u ∈ regularSet W.g := by
  apply W.fiber_subset_regularSet
  rw [hfib]
  exact Set.mem_iUnion.mpr
    ⟨P, CanonicalRotationField.point_mem_target V h2 P _⟩

end Circle

/-! ## Continuity of the matrix of a continuous gauge field -/

section Matrices

variable {k : ℕ} {T : Type*} [TopologicalSpace T]

theorem continuous_clmMatrix_apply
    {Ψ : T → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hΨ : Continuous Ψ) (i j : Fin k) :
    Continuous fun t => PolarDecompositionCLM.clmMatrix (Ψ t) i j := by
  have hrw : (fun t => PolarDecompositionCLM.clmMatrix (Ψ t) i j)
      = fun t => (EuclideanSpace.proj i)
          (Ψ t (EuclideanSpace.single j (1 : ℝ))) := by
    funext t
    exact PolarDecompositionCLM.clmMatrix_apply (Ψ t) i j
  rw [hrw]
  exact (EuclideanSpace.proj i).continuous.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k))
      (EuclideanSpace.single j (1 : ℝ))).continuous.comp hΨ)

end Matrices

/-! ## Nullity of the `SO` factor from equality of the frame classes -/

section Nullity

open scoped unitInterval

variable {n : ℕ} {Xf : FramedLevelSet n}

/-- **The `SO` factor of a circlewise triangular jet factorization is null as
soon as the two presentations have the same frame class on that circle.**

This is the whole geometric content of the bridge entry, with the distortion
eliminated: the triangular Gram--Schmidt factor contributes nothing to the
`ℤ/2` class (`loopClassZ2_gsQLoop_eq_zero_of_upperTriangular`), so the class of
the `SO` factor is exactly the difference of the two intrinsic frame classes
along the circle. -/
theorem loopClassZ2_eq_zero_of_circleTriangularJet (hn : 3 ≤ n) (h2 : 2 ≤ n)
    (V : TamedField Xf) (P : V.OrbitIndex)
    (Xh Yt : FramedLevelSet n)
    (hXfib : Xh.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (hYfib : Yt.fiber = CanonicalRoundOrbit.targetUnion V h2)
    (L : LocallySmoothCartesianSOLoop n)
    (A : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hAcont : Continuous A)
    (hAupper : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (i j : Fin n), j < i →
      PolarDecompositionCLM.clmMatrix (A x) i j = 0)
    (hAdiag : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n),
      0 < PolarDecompositionCLM.clmMatrix (A x) i i)
    (htau : ∀ theta : ℝ,
      tauField Yt.g (CanonicalRoundOrbit.point V h2 P theta) =
        tauField Xh.g (CanonicalRoundOrbit.point V h2 P theta))
    (hjet : ∀ theta : ℝ,
      fderiv ℝ Yt.g (CanonicalRoundOrbit.point V h2 P theta) =
        (SOFrameGauge.toCLM
            (L.cartesian (Real.cos theta, Real.sin theta))).comp
          ((A (CanonicalRoundOrbit.point V h2 P theta)).comp
            (fderiv ℝ Xh.g (CanonicalRoundOrbit.point V h2 P theta))))
    (hclass : loopClassZ2
        (frameSOLoop Yt (circleLoop V h2 P) (continuous_circleLoop V h2 P)
          (fun u => circleLoop_mem_regularSet V h2 P Yt hYfib u))
        (frameSOLoop_closed Yt (circleLoop V h2 P)
          (continuous_circleLoop V h2 P)
          (fun u => circleLoop_mem_regularSet V h2 P Yt hYfib u)
          (circleLoop_closed V h2 P))
      = loopClassZ2
        (frameSOLoop Xh (circleLoop V h2 P) (continuous_circleLoop V h2 P)
          (fun u => circleLoop_mem_regularSet V h2 P Xh hXfib u))
        (frameSOLoop_closed Xh (circleLoop V h2 P)
          (continuous_circleLoop V h2 P)
          (fun u => circleLoop_mem_regularSet V h2 P Xh hXfib u)
          (circleLoop_closed V h2 P))) :
    loopClassZ2 L.loop L.closed = 0 := by
  set γ : I → EuclideanSpace ℝ (Fin (n + 1)) := circleLoop V h2 P with hγdef
  have hγc : Continuous γ := continuous_circleLoop V h2 P
  have hγX : ∀ u, γ u ∈ regularSet Xh.g := fun u =>
    circleLoop_mem_regularSet V h2 P Xh hXfib u
  have hγY : ∀ u, γ u ∈ regularSet Yt.g := fun u =>
    circleLoop_mem_regularSet V h2 P Yt hYfib u
  have hγloop : γ 0 = γ 1 := circleLoop_closed V h2 P
  -- the cartesian formula of the loop at the canonical parameter
  have hLcart : ∀ u : I, L.loop u =
      L.cartesian (Real.cos (2 * Real.pi * (u : ℝ)),
        Real.sin (2 * Real.pi * (u : ℝ))) := by
    intro u
    rw [L.loop_eq_cartesian u,
      CanonicalRotationField.addCircleCartesian_coe_real ((u : ℝ))]
  -- the triangular matrix loop
  set Amat : I → Matrix (Fin n) (Fin n) ℝ := fun u =>
    PolarDecompositionCLM.clmMatrix (A (γ u)) with hAmatdef
  have hAmatcont : ∀ i j, Continuous fun u => Amat u i j := fun i j =>
    continuous_clmMatrix_apply (hAcont.comp hγc) i j
  have hAmatupper : ∀ (u : I) (i j : Fin n), j < i → Amat u i j = 0 :=
    fun u i j hij => hAupper (γ u) i j hij
  have hAmatdiag : ∀ (u : I) (i : Fin n), 0 < Amat u i i :=
    fun u i => hAdiag (γ u) i
  have hAmatloop : Amat 0 = Amat 1 := by
    show PolarDecompositionCLM.clmMatrix (A (γ 0))
      = PolarDecompositionCLM.clmMatrix (A (γ 1))
    rw [hγloop]
  -- the frame comparison along the loop
  have hcomp : ∀ u : I, rowsMatrix (frameAt Yt (γ u))
      = normalBlock (1 : ℝ)
          (((L.loop u : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) * Amat u) *
        rowsMatrix (frameAt Xh (γ u)) := by
    intro u
    have hpt : γ u = CanonicalRoundOrbit.point V h2 P
        (2 * Real.pi * (u : ℝ)) := rfl
    have hjetu : fderiv ℝ Yt.g (γ u) =
        ((SOFrameGauge.toCLM (L.loop u)).comp (A (γ u))).comp
          (fderiv ℝ Xh.g (γ u)) := by
      rw [hpt, hLcart u, ContinuousLinearMap.comp_assoc]
      exact hjet (2 * Real.pi * (u : ℝ))
    have htauu : tauField Yt.g (γ u) = tauField Xh.g (γ u) := by
      rw [hpt]
      exact htau (2 * Real.pi * (u : ℝ))
    exact rowsMatrix_frameAt_eq_of_triangularJet Xh Yt (γ u) (L.loop u)
      (A (γ u)) hjetu htauu
  exact loopClassZ2_eq_zero_of_triangularComparison hn Xh Yt γ hγc hγX hγY
    hγloop L.loop L.closed Amat hAmatcont hAmatupper hAmatdiag hAmatloop
    hcomp hclass

end Nullity

/-! ## The residual datum at the standard target -/

open ConcreteConfigurationBridgeOrbitMatching
open ConcreteConfigurationBridgeEntryChain (canonicalGaugeData)

variable {m : ℕ} {z : StableSpherePi (m + 2)}

/-- **The bridge-side datum in Gram--Schmidt currency.**

The `SO` loop family `L` is *free* — no relation to the recorded frame
discrepancies is imposed — and the distortion is the triangular Gram--Schmidt
factor.  This is exactly the shape produced by factoring the transition
automorphism, and the nullity of `L` is left as a separate hypothesis, which
is the only genuinely geometric residual. -/
structure TransitionEntryDatum (I : SignedCobordismDeltaInvariant (m + 2))
    (hm : 0 < m) (B : BridgeData (m + 2) z) where
  /-- The Gram--Schmidt (triangular) factor of the transition. -/
  A : EuclideanSpace ℝ (Fin (m + 3)) →
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2))
  A_smooth : ContDiff ℝ ∞ A
  A_triangular : IsTriangularDistortion A
  A_radius : ℝ
  A_eq_id_outside : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), A_radius ≤ ‖x‖ →
    A x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2)))
  /-- The `SO(m+2)` factor of the transition, slotwise. -/
  L : (targetField m (standardTarget hm B).X).OrbitIndex →
    LocallySmoothCartesianSOLoop (m + 2)
  /-- Uniform outer bound for the undeformed pair. -/
  R : ℝ
  eps : ℝ
  eps_pos : 0 < eps
  outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      eps ≤ ‖(1 - r) • (harmonizedEndpoint hm (standardMatch I hm B)
            (standardFrameMatch I hm B) (canonicalGaugeData B)).g x +
        r • (targetPlacement hm (standardTarget hm B).X).endpointX.g x‖
  /-- The circlewise first-jet factorization. -/
  jet : ∀ (P : (targetField m (standardTarget hm B).X).OrbitIndex) (theta : ℝ),
    fderiv ℝ (targetPlacement hm (standardTarget hm B).X).endpointX.g
        (CanonicalRoundOrbit.point
          (targetField m (standardTarget hm B).X) (by omega) P theta) =
      (SOFrameGauge.toCLM
        ((L P).cartesian (Real.cos theta, Real.sin theta))).comp
        ((A (CanonicalRoundOrbit.point
            (targetField m (standardTarget hm B).X) (by omega) P theta)).comp
          (fderiv ℝ (harmonizedEndpoint hm (standardMatch I hm B)
              (standardFrameMatch I hm B) (canonicalGaugeData B)).g
            (CanonicalRoundOrbit.point
              (targetField m (standardTarget hm B).X)
              (by omega) P theta)))
  /-- The two presentations induce the same unit tangent along every canonical
  circle.  Both circles are the *same* round circle, so this only fixes the
  orientation of the common tangent. -/
  tau : ∀ (P : (targetField m (standardTarget hm B).X).OrbitIndex) (theta : ℝ),
    tauField (targetPlacement hm (standardTarget hm B).X).endpointX.g
        (CanonicalRoundOrbit.point
          (targetField m (standardTarget hm B).X) (by omega) P theta) =
      tauField (harmonizedEndpoint hm (standardMatch I hm B)
          (standardFrameMatch I hm B) (canonicalGaugeData B)).g
        (CanonicalRoundOrbit.point
          (targetField m (standardTarget hm B).X) (by omega) P theta)

namespace TransitionEntryDatum

variable {I : SignedCobordismDeltaInvariant (m + 2)}
variable {hm : 0 < m} {B : BridgeData (m + 2) z}

set_option maxHeartbeats 4000000 in
/-- The entry connector of one bridge, given nullity of the `SO` factor. -/
theorem nonempty_entry_of_null (D : TransitionEntryDatum I hm B)
    (hnull : ∀ P, loopClassZ2 (D.L P).loop (D.L P).closed = 0) :
    Nonempty (SignedFramedLevelCobordism B.fiberSign
      (standardTarget hm B).sign) :=
  SignedFramedLevelCobordism.nonempty_trans
    (nonempty_toGaugeEndpoint hm (standardMatch I hm B)
      (standardFrameMatch I hm B))
    (nonempty_toTarget_of_circleTriangularJet hm (standardMatch I hm B)
      (standardFrameMatch I hm B) (canonicalGaugeData B)
      D.L hnull D.A D.A_smooth D.A_triangular D.A_radius D.A_eq_id_outside
      D.R D.eps D.eps_pos D.outer D.jet)

end TransitionEntryDatum

/-! ## The single residual -/

/-- **The one remaining Prop.**

On every canonical round circle of the standard configuration, the
background-harmonized bridge endpoint and the placed standard configuration
have the same intrinsic Gram--Schmidt frame class.

Nothing about the distortion, the gauge, the cobordism or the move kit occurs
here: it is a statement about `frameSOLoop` alone.  It is the circlewise form
of `SignedFramedOrbitEquiv.orbitEquiv_frameClass`, transported through the
placement pullback, the matching ambient isotopy, the discrepancy gauge and the
background gauge — which is precisely what
`BridgeEntryStandardTarget.OrbitFrameClassTransportCorrected` provides. -/
def CanonicalCircleFrameClassResidual (m : ℕ) (hm : 0 < m)
    (I : SignedCobordismDeltaInvariant (m + 2)) : Prop :=
  ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z)
    (P : (targetField m (standardTarget hm B).X).OrbitIndex),
    loopClassZ2
        (frameSOLoop (targetPlacement hm (standardTarget hm B).X).endpointX
          (circleLoop (targetField m (standardTarget hm B).X) (by omega) P)
          (continuous_circleLoop _ _ P)
          (fun u => circleLoop_mem_regularSet _ _ P _
            (targetPlacement hm (standardTarget hm B).X).endpoint_fiber u))
        (frameSOLoop_closed _ _ _ _ (circleLoop_closed _ _ P))
      = loopClassZ2
        (frameSOLoop (harmonizedEndpoint hm (standardMatch I hm B)
            (standardFrameMatch I hm B) (canonicalGaugeData B))
          (circleLoop (targetField m (standardTarget hm B).X) (by omega) P)
          (continuous_circleLoop _ _ P)
          (fun u => circleLoop_mem_regularSet _ _ P _
            (harmonized_fiber_eq_targetUnion hm (standardMatch I hm B)
              (standardFrameMatch I hm B) (canonicalGaugeData B)) u))
        (frameSOLoop_closed _ _ _ _ (circleLoop_closed _ _ P))

set_option maxHeartbeats 4000000 in
/-- **The `SO` factor of the transition is null**, from the residual alone. -/
theorem loopClassZ2_L_eq_zero
    {I : SignedCobordismDeltaInvariant (m + 2)} {hm : 0 < m}
    {B : BridgeData (m + 2) z} (D : TransitionEntryDatum I hm B)
    (hres : CanonicalCircleFrameClassResidual m hm I)
    (P : (targetField m (standardTarget hm B).X).OrbitIndex) :
    loopClassZ2 (D.L P).loop (D.L P).closed = 0 :=
  loopClassZ2_eq_zero_of_circleTriangularJet (by omega) (by omega)
    (targetField m (standardTarget hm B).X) P
    (harmonizedEndpoint hm (standardMatch I hm B)
      (standardFrameMatch I hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpointX
    (harmonized_fiber_eq_targetUnion hm (standardMatch I hm B)
      (standardFrameMatch I hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpoint_fiber
    (D.L P) D.A D.A_smooth.continuous
    (fun x i j hij => D.A_triangular.upper x i j hij)
    (fun x i => D.A_triangular.diag_pos x i)
    (D.tau P) (D.jet P) (hres B P)

set_option maxHeartbeats 4000000 in
/-- **The entry supply from the transition data and the residual.** -/
theorem entrySupply_of_transitionData
    (I : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      TransitionEntryDatum I hm B)
    (hres : CanonicalCircleFrameClassResidual m hm I) :
    SplitBridgeNormalizationAssembly.EntrySupply m hm :=
  fun B => (D B).nonempty_entry_of_null
    (fun P => loopClassZ2_L_eq_zero (D B) hres P)

set_option maxHeartbeats 4000000 in
/-- **The benchmark conclusion from the delta invariant, the Gram--Schmidt
transition data, and the single frame-class residual.** -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData
    (I : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      TransitionEntryDatum I hm B)
    (hres : CanonicalCircleFrameClassResidual m hm I)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  SplitBridgeNormalizationAssembly.pi_succ_sphere_n_mulEquiv_zmod_two_of_entryConnectors
    m hm I (entrySupply_of_transitionData I hm D hres) x

end BridgeEntryTriangularAssembly
end Submission
