-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/MetricLimit.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/SmoothLimit.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/Subsequence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights.Convergence
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Transition.Subsequence
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/MetricLimit.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem exists_joint_normal_metric_transition_limit
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r rho : Real)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hovlJ : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      NormalOverlapOn (I := I) (X.obj (L.φ k)) (beta k)
        (seqCenterD hd P L k (gamma.1 : Nat)) U)
    (hUmetric : ∀ᶠ k in Filter.atTop,
      U ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k) (beta k)))
    (hUexp : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta k)))
    (hmapsJ : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U
        ((fun v : E => expMap (I := I) (X.obj (L.φ k)).metric
          (seqCenterD hd P L k (gamma.1 : Nat))
          (show TangentSpace I (seqCenterD hd P L k (gamma.1 : Nat)) from v)) ''
            Metric.ball (0 : E) rho))
    (hVmetric : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k)
          (seqCenterD hd P L k (gamma.1 : Nat))))
    (hVexp : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric
          (seqCenterD hd P L k (gamma.1 : Nat)))) :
    ∃ (psi : Nat → Nat)
        (gInf : E → (LiveSlot L pb r → (E →L[Real] E →L[Real] Real)))
        (Jinf : LiveSlot L pb r → E → E),
      StrictMono psi ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
      MapCInfConvergenceOnCompacts Set.univ
        (fun k _ gamma => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0) gInf ∧
      ∀ gamma : LiveSlot L pb r,
        ContDiffOn Real (∞ : WithTop ℕ∞) (Jinf gamma) U ∧
        MapCInfConvergenceOnCompacts U
          (fun k => normalTransition (I := I) (X.obj (L.φ (psi k)))
            (beta (psi k)) (seqCenterD hd P L (psi k) (gamma.1 : Nat)))
          (Jinf gamma) ∧
        (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞)
          (normalTransition (I := I) (X.obj (L.φ (psi k)))
            (beta (psi k)) (seqCenterD hd P L (psi k) (gamma.1 : Nat))) U) ∧
        (∀ k, NormalOverlapOn (I := I) (X.obj (L.φ (psi k)))
          (beta (psi k)) (seqCenterD hd P L (psi k) (gamma.1 : Nat)) U) ∧
        (∀ k, seqCenter hd D P (L.φ (psi k)) (gamma.1 : Nat) =
          some (seqCenterD hd P L (psi k) (gamma.1 : Nat))) := by
  classical
  obtain ⟨psi1, gInf, hpsi1, hginf, hg⟩ :=
    existsLiveMetric0 (I := I) metricInput P L pb r
  have htail : ∀ᶠ k in Filter.atTop, ∀ gamma : LiveSlot L pb r,
      NormalOverlapOn (I := I) (X.obj (L.φ (psi1 k))) (beta (psi1 k))
          (seqCenterD hd P L (psi1 k) (gamma.1 : Nat)) U ∧
        U ⊆ Metric.ball (0 : E)
          (metricInput.radius (L.φ (psi1 k)) (beta (psi1 k))) ∧
        (letI : TopologicalSpace (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).topology
         letI : ChartedSpace H (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).charted
         letI : IsManifold I ∞ (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).smooth
         letI : T2Space (TangentBundle I (X.obj (L.φ (psi1 k))).M) :=
            (X.obj (L.φ (psi1 k))).t2TangentBundle
         U ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I)
            (X.obj (L.φ (psi1 k))).metric (beta (psi1 k)))) ∧
        (letI : TopologicalSpace (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).topology
         letI : ChartedSpace H (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).charted
         letI : IsManifold I ∞ (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).smooth
         letI : T2Space (TangentBundle I (X.obj (L.φ (psi1 k))).M) :=
            (X.obj (L.φ (psi1 k))).t2TangentBundle
         Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi1 k))).metric
              (beta (psi1 k)) z) U
            ((fun v : E => expMap (I := I) (X.obj (L.φ (psi1 k))).metric
              (seqCenterD hd P L (psi1 k) (gamma.1 : Nat))
              (show TangentSpace I
                (seqCenterD hd P L (psi1 k) (gamma.1 : Nat)) from v)) ''
                Metric.ball (0 : E) rho)) ∧
        Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
          (metricInput.radius (L.φ (psi1 k))
            (seqCenterD hd P L (psi1 k) (gamma.1 : Nat))) ∧
        (letI : TopologicalSpace (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).topology
         letI : ChartedSpace H (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).charted
         letI : IsManifold I ∞ (X.obj (L.φ (psi1 k))).M :=
            (X.obj (L.φ (psi1 k))).smooth
         letI : T2Space (TangentBundle I (X.obj (L.φ (psi1 k))).M) :=
            (X.obj (L.φ (psi1 k))).t2TangentBundle
         Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
          (expMapC2Radius (I := I) (X.obj (L.φ (psi1 k))).metric
            (seqCenterD hd P L (psi1 k) (gamma.1 : Nat)))) ∧
        seqCenter hd D P (L.φ (psi1 k)) (gamma.1 : Nat) =
          some (seqCenterD hd P L (psi1 k) (gamma.1 : Nat)) := by
    filter_upwards
      [Filter.eventually_all.mpr (fun gamma =>
          hpsi1.tendsto_atTop.eventually (hovlJ gamma)),
        hpsi1.tendsto_atTop.eventually hUmetric,
        hpsi1.tendsto_atTop.eventually hUexp,
        Filter.eventually_all.mpr (fun gamma =>
          hpsi1.tendsto_atTop.eventually (hmapsJ gamma)),
        Filter.eventually_all.mpr (fun gamma =>
          hpsi1.tendsto_atTop.eventually (hVmetric gamma)),
        Filter.eventually_all.mpr (fun gamma =>
          hpsi1.tendsto_atTop.eventually (hVexp gamma)),
        Filter.eventually_all.mpr (fun gamma : LiveSlot L pb r =>
          hpsi1.tendsto_atTop.eventually
            (seqCenterD_live hd P L (gamma.1 : Nat) gamma.2))]
      with k hkOvl hkUmetric hkUexp hkMaps hkVmetric hkVexp hkLive
    exact fun gamma => ⟨hkOvl gamma, hkUmetric, hkUexp, hkMaps gamma,
      hkVmetric gamma, hkVexp gamma, hkLive gamma⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htail
  let tau : Nat → Nat := fun k => k + N
  have htau : StrictMono tau := by
    intro a b hab
    simpa only [tau, Nat.add_lt_add_iff_right] using hab
  have hgeom (k : Nat) (gamma : LiveSlot L pb r) :=
    hN (tau k) (by simpa only [tau] using Nat.le_add_left N k) gamma
  have hOvl k gamma := (hgeom k gamma).1
  have hUMetric k gamma := (hgeom k gamma).2.1
  have hUExp k gamma := (hgeom k gamma).2.2.1
  have hMaps k gamma := (hgeom k gamma).2.2.2.1
  have hVMetric k gamma := (hgeom k gamma).2.2.2.2.1
  have hVExp k gamma := (hgeom k gamma).2.2.2.2.2.1
  have hLive k gamma := (hgeom k gamma).2.2.2.2.2.2
  let J : Nat → E → (LiveSlot L pb r → E) := fun k z gamma =>
    normalTransition (I := I) (X.obj (L.φ (psi1 (tau k))))
      (beta (psi1 (tau k)))
      (seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat)) z
  have hsmooth : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (J k) U := by
    intro k
    refine contDiffOn_pi.mpr fun gamma => ?_
    exact normalTransition_contDiffOn (I := I) (X.obj (L.φ (psi1 (tau k))))
      (beta (psi1 (tau k)))
      (seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat))
      (hUExp k gamma)
      ((hMaps k gamma).mono_right (Set.image_mono (hVExp k gamma)))
  have hcoord (k : Nat) (gamma : LiveSlot L pb r) : Set.MapsTo
      (normalTransition (I := I) (X.obj (L.φ (psi1 (tau k))))
        (beta (psi1 (tau k)))
        (seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat)))
      U (Metric.ball (0 : E) rho) := by
    exact normalTransition_mapsTo (I := I) (X.obj (L.φ (psi1 (tau k))))
      (beta (psi1 (tau k)))
      (seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat))
      (hVExp k gamma) (hMaps k gamma)
  have hbddComp (gamma : LiveSlot L pb r) : iteratedFDerivBoundsOnCompactsWithin U
      (fun k z => normalTransition (I := I) (X.obj (L.φ (psi1 (tau k))))
        (beta (psi1 (tau k)))
        (seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat)) z) := by
    let f : Nat → Nat := fun k => L.φ (psi1 (tau k))
    have hbound := MetricIsometry.normal_bounds_on (I := I)
      (X.subseq f) (NormalCoordMetricBounds.subseq (I := I) metricInput f)
      (fun k => beta (psi1 (tau k)))
      (fun k => seqCenterD hd P L (psi1 (tau k)) (gamma.1 : Nat))
      U (Metric.ball (0 : E) rho) hU Metric.isOpen_ball
      ⟨max rho 0, fun z hz =>
        (le_of_lt (mem_ball_zero_iff.mp hz)).trans (le_max_left _ _)⟩
      (fun k => by
        simpa only [NormalCoordMetricBounds.subseq, f] using hUMetric k gamma)
      (fun k => by
        simpa only [NormalCoordMetricBounds.subseq, f] using hVMetric k gamma)
      (fun k => by
        simpa only [PointedRiemannianSeq.subseq, f] using hUExp k gamma)
      (fun k => by
        simpa only [PointedRiemannianSeq.subseq, f] using hVExp k gamma)
      (fun k => by
        simpa only [PointedRiemannianSeq.subseq, f] using
          (contDiffOn_pi.mp (hsmooth k) gamma))
      (fun k => by
        intro z hz
        have hov := hOvl k gamma z hz
        exact ⟨hov.1, hov.2⟩)
      (fun k => by
        simpa only [PointedRiemannianSeq.subseq, f] using hcoord k gamma)
    simpa only [PointedRiemannianSeq.subseq, f] using hbound
  have hbdd : iteratedFDerivBoundsOnCompactsWithin U J := by
    apply iteratedFDerivBoundsOnCompactsWithin.pi hU
    · intro k gamma
      exact contDiffOn_pi.mp (hsmooth k) gamma
    · intro gamma
      simpa only [J] using hbddComp gamma
  obtain ⟨psi2, Jhat, hpsi2, hJhat, hJconv⟩ :=
    exists_c_inf_convergent_subsequence_on hU J hsmooth hbdd
  refine ⟨psi1 ∘ tau ∘ psi2, gInf, fun gamma z => Jhat z gamma,
    hpsi1.comp (htau.comp hpsi2), hginf, ?_, ?_⟩
  · simpa only [Function.comp_apply] using hg.comp_subseq (htau.comp hpsi2)
  · intro gamma
    refine ⟨contDiffOn_pi.mp hJhat gamma, ?_, ?_, ?_, ?_⟩
    · have hcomponent := mapCInf_apply hU hJconv
        (fun k => hsmooth (psi2 k)) hJhat gamma
      simpa only [J, Function.comp_apply] using hcomponent
    · intro k
      simpa only [Function.comp_apply] using
        (contDiffOn_pi.mp (hsmooth (psi2 k)) gamma)
    · intro k
      simpa only [Function.comp_apply] using hOvl (psi2 k) gamma
    · intro k
      simpa only [Function.comp_apply] using hLive (psi2 k) gamma

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/MetricLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/SmoothLimit.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

theorem atomWeightOn_of_atoms
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (chart : NormalChartFamily (I := I) X)
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hcoverU : ∀ k,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma))
    (aInf : Fin (pb.A r) → E → Real)
    (hdead : ∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0)
    (hatom : ∀ gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts U
        (fun k => seqAtomOn (I := I) chart hd hD P L pb r beta gamma k)
        (aInf gamma))
    (hatomSmooth : ∀ k (gamma : Fin (pb.A r)),
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (seqAtomOn (I := I) chart hd hD P L pb r beta gamma k) U)
    (hatomInfSmooth : ∀ gamma : Fin (pb.A r),
      ContDiffOn Real (∞ : WithTop ℕ∞) (aInf gamma) U) :
    let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
      seqAtomOn (I := I) chart hd hD P L pb r beta gamma k
    let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
    let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
    let i0 := baseIndex hd hre pb hr
    let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
      rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma
    let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
      rawWeights (cutRaw (aInf i0) aInf i0) z gamma
    (∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0) ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
    MapCInfConvergenceOnCompacts U atomPi atomInf ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
    MapCInfConvergenceOnCompacts U weight weightInf := by
  classical
  let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
    seqAtomOn (I := I) chart hd hD P L pb r beta gamma k
  let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
  let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
  have hatomPi : MapCInfConvergenceOnCompacts U atomPi atomInf :=
    mapCInfConvergence_pi (E' := E) (Q := Real) hU hatom
      (fun gamma k => hatomSmooth k gamma) hatomInfSmooth
  have hatomPiSmooth (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U :=
    contDiffOn_pi.mpr fun gamma => hatomSmooth k gamma
  have hatomInfPiSmooth :
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U :=
    contDiffOn_pi.mpr hatomInfSmooth
  let i0 := baseIndex hd hre pb hr
  have hcover (k : Nat) (z : E) (hz : z ∈ U) :
      ∃ gamma, atom k gamma z = 1 := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    obtain ⟨gamma, hgamma⟩ := Set.mem_iUnion.mp (hcoverU k hz)
    refine ⟨gamma, ?_⟩
    change seqAtom hd hD P L pb r k gamma
      ((chart (L.φ k) (beta k)).hom z) = 1
    exact seqAtom_one hd hD P L pb r k gamma hgamma
  have hbase (k : Nat) (z : E) (_hz : z ∈ U) :
      atom k i0 z ∈ Set.Icc (0 : Real) 1 := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    change seqAtom hd hD P L pb r k i0
      ((chart (L.φ k) (beta k)).hom z) ∈
        Set.Icc (0 : Real) 1
    exact seqAtom_Icc hd hD P L pb r k i0 _
  have hnn (k : Nat) (z : E) (_hz : z ∈ U) :
      ∀ gamma, 0 ≤ atom k gamma z := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    intro gamma
    change 0 ≤ seqAtom hd hD P L pb r k gamma
      ((chart (L.φ k) (beta k)).hom z)
    exact seqAtom_nonneg hd hD P L pb r k gamma _
  have hweight (gamma : Fin (pb.A r)) :=
    cutWeights_convergence hU hatom (fun k gamma => hatomSmooth k gamma)
      hatomInfSmooth i0 hbase hnn hcover gamma
  have hraw (gamma : Fin (pb.A r)) :=
    cutRaw_convergence hU hatom (fun k gamma => hatomSmooth k gamma)
      hatomInfSmooth i0 gamma
  have hrawc (k : Nat) (gamma : Fin (pb.A r)) :=
    cutRaw_contDiffOn (fun q => hatomSmooth k q) i0 gamma
  have hrawcinf (gamma : Fin (pb.A r)) :=
    cutRaw_contDiffOn hatomInfSmooth i0 gamma
  have hden (k : Nat) (z : E) (hz : z ∈ U) :
      (∑ gamma, cutRaw (atom k i0) (atom k) i0 gamma z) ≠ 0 := by
    have hh := cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz)
    linarith
  have hdenInf (z : E) (hz : z ∈ U) :
      (∑ gamma, cutRaw (aInf i0) aInf i0 gamma z) ≠ 0 := by
    have hsum : Filter.Tendsto
        (fun k => ∑ gamma, cutRaw (atom k i0) (atom k) i0 gamma z)
        Filter.atTop (nhds (∑ gamma, cutRaw (aInf i0) aInf i0 gamma z)) :=
      tendsto_finsetSum Finset.univ fun gamma _ => tendsto_of_cInf (hraw gamma) hz
    have hh : (1 / 2 : Real) ≤ ∑ gamma, cutRaw (aInf i0) aInf i0 gamma z :=
      ge_of_tendsto hsum (Filter.Eventually.of_forall fun k =>
        cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz))
    linarith
  have hweightSmooth (k : Nat) (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z => rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (normWeights (cutRaw (atom k i0) (atom k) i0) gamma) U
    exact normWeights_contDiffOn (fun q => hrawc k q) (fun z hz => hden k z hz) gamma
  have hweightInfSmooth (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z => rawWeights (cutRaw (aInf i0) aInf i0) z gamma) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (normWeights (cutRaw (aInf i0) aInf i0) gamma) U
    exact normWeights_contDiffOn hrawcinf hdenInf gamma
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    rawWeights (cutRaw (aInf i0) aInf i0) z gamma
  have hweightPi : MapCInfConvergenceOnCompacts U weight weightInf :=
    mapCInfConvergence_pi (E' := E) (Q := Real) hU hweight
      (fun gamma k => hweightSmooth k gamma) hweightInfSmooth
  have hweightPiSmooth (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U :=
    contDiffOn_pi.mpr fun gamma => hweightSmooth k gamma
  have hweightInfPiSmooth :
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U :=
    contDiffOn_pi.mpr hweightInfSmooth
  dsimp only
  exact ⟨hdead, hatomPiSmooth, hatomInfPiSmooth, hatomPi,
    hweightPiSmooth, hweightInfPiSmooth, hweightPi⟩

theorem atomWeight_of_atoms
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hcoverU : ∀ k,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma))
    (aInf : Fin (pb.A r) → E → Real)
    (hdead : ∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0)
    (hatom : ∀ gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts U
        (fun k => seqAtomChart (I := I) hd hD P L pb r beta gamma k)
        (aInf gamma))
    (hatomSmooth : ∀ k (gamma : Fin (pb.A r)),
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (seqAtomChart (I := I) hd hD P L pb r beta gamma k) U)
    (hatomInfSmooth : ∀ gamma : Fin (pb.A r),
      ContDiffOn Real (∞ : WithTop ℕ∞) (aInf gamma) U) :
    let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
      seqAtomChart (I := I) hd hD P L pb r beta gamma k
    let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
    let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
    let i0 := baseIndex hd hre pb hr
    let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
      rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma
    let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
      rawWeights (cutRaw (aInf i0) aInf i0) z gamma
    (∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0) ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
    MapCInfConvergenceOnCompacts U atomPi atomInf ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
    MapCInfConvergenceOnCompacts U weight weightInf := by
  classical
  let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
    seqAtomChart (I := I) hd hD P L pb r beta gamma k
  let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
  let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
  have hatomPi : MapCInfConvergenceOnCompacts U atomPi atomInf :=
    mapCInfConvergence_pi (E' := E) (Q := Real) hU hatom
      (fun gamma k => hatomSmooth k gamma) hatomInfSmooth
  have hatomPiSmooth (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U :=
    contDiffOn_pi.mpr fun gamma => hatomSmooth k gamma
  have hatomInfPiSmooth :
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U :=
    contDiffOn_pi.mpr hatomInfSmooth
  let i0 := baseIndex hd hre pb hr
  have hcover (k : Nat) (z : E) (hz : z ∈ U) :
      ∃ gamma, atom k gamma z = 1 := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    obtain ⟨gamma, hgamma⟩ := Set.mem_iUnion.mp (hcoverU k hz)
    refine ⟨gamma, ?_⟩
    change seqAtom hd hD P L pb r k gamma
      (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) = 1
    exact seqAtom_one hd hD P L pb r k gamma hgamma
  have hbase (k : Nat) (z : E) (_hz : z ∈ U) :
      atom k i0 z ∈ Set.Icc (0 : Real) 1 := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    change seqAtom hd hD P L pb r k i0
      (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) ∈
        Set.Icc (0 : Real) 1
    exact seqAtom_Icc hd hD P L pb r k i0 _
  have hnn (k : Nat) (z : E) (_hz : z ∈ U) :
      ∀ gamma, 0 ≤ atom k gamma z := by
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    intro gamma
    change 0 ≤ seqAtom hd hD P L pb r k gamma
      (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
    exact seqAtom_nonneg hd hD P L pb r k gamma _
  have hweight (gamma : Fin (pb.A r)) :=
    cutWeights_convergence hU hatom (fun k gamma => hatomSmooth k gamma)
      hatomInfSmooth i0 hbase hnn hcover gamma
  have hraw (gamma : Fin (pb.A r)) :=
    cutRaw_convergence hU hatom (fun k gamma => hatomSmooth k gamma)
      hatomInfSmooth i0 gamma
  have hrawc (k : Nat) (gamma : Fin (pb.A r)) :=
    cutRaw_contDiffOn (fun q => hatomSmooth k q) i0 gamma
  have hrawcinf (gamma : Fin (pb.A r)) :=
    cutRaw_contDiffOn hatomInfSmooth i0 gamma
  have hden (k : Nat) (z : E) (hz : z ∈ U) :
      (∑ gamma, cutRaw (atom k i0) (atom k) i0 gamma z) ≠ 0 := by
    have hh := cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz)
    linarith
  have hdenInf (z : E) (hz : z ∈ U) :
      (∑ gamma, cutRaw (aInf i0) aInf i0 gamma z) ≠ 0 := by
    have hsum : Filter.Tendsto
        (fun k => ∑ gamma, cutRaw (atom k i0) (atom k) i0 gamma z)
        Filter.atTop (nhds (∑ gamma, cutRaw (aInf i0) aInf i0 gamma z)) :=
      tendsto_finsetSum Finset.univ fun gamma _ => tendsto_of_cInf (hraw gamma) hz
    have hh : (1 / 2 : Real) ≤ ∑ gamma, cutRaw (aInf i0) aInf i0 gamma z :=
      ge_of_tendsto hsum (Filter.Eventually.of_forall fun k =>
        cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz))
    linarith
  have hweightSmooth (k : Nat) (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z => rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (normWeights (cutRaw (atom k i0) (atom k) i0) gamma) U
    exact normWeights_contDiffOn (fun q => hrawc k q) (fun z hz => hden k z hz) gamma
  have hweightInfSmooth (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun z => rawWeights (cutRaw (aInf i0) aInf i0) z gamma) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (normWeights (cutRaw (aInf i0) aInf i0) gamma) U
    exact normWeights_contDiffOn hrawcinf hdenInf gamma
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    rawWeights (cutRaw (aInf i0) aInf i0) z gamma
  have hweightPi : MapCInfConvergenceOnCompacts U weight weightInf :=
    mapCInfConvergence_pi (E' := E) (Q := Real) hU hweight
      (fun gamma k => hweightSmooth k gamma) hweightInfSmooth
  have hweightPiSmooth (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U :=
    contDiffOn_pi.mpr fun gamma => hweightSmooth k gamma
  have hweightInfPiSmooth :
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U :=
    contDiffOn_pi.mpr hweightInfSmooth
  dsimp only
  exact ⟨hdead, hatomPiSmooth, hatomInfPiSmooth, hatomPi,
    hweightPiSmooth, hweightInfPiSmooth, hweightPi⟩

private theorem existsAtomWeightCore
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (hgp : ExponentialRadiusScaleTail (I := I) hd D P L pb r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hUx : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta k)))
    (hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma))
    (hjoint :
      ∃ (psi : Nat → Nat)
          (gInf : E → (LiveSlot L pb r → (E →L[Real] E →L[Real] Real)))
          (Jinf : LiveSlot L pb r → E → E),
        StrictMono psi ∧
        ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
        MapCInfConvergenceOnCompacts Set.univ
          (fun k _ gamma => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
            (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0) gInf ∧
        ∀ gamma : LiveSlot L pb r,
          ContDiffOn Real (∞ : WithTop ℕ∞) (Jinf gamma) U ∧
          MapCInfConvergenceOnCompacts U
            (fun k => normalTransition (I := I) (X.obj (L.φ (psi k)))
              (beta (psi k)) (seqCenterD hd P L (psi k) (gamma.1 : Nat)))
            (Jinf gamma) ∧
          (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞)
            (normalTransition (I := I) (X.obj (L.φ (psi k)))
              (beta (psi k)) (seqCenterD hd P L (psi k) (gamma.1 : Nat))) U) ∧
          (∀ k, NormalOverlapOn (I := I) (X.obj (L.φ (psi k)))
            (beta (psi k)) (seqCenterD hd P L (psi k) (gamma.1 : Nat)) U) ∧
          (∀ k, seqCenter hd D P (L.φ (psi k)) (gamma.1 : Nat) =
            some (seqCenterD hd P L (psi k) (gamma.1 : Nat)))) :
    ∃ (psi : Nat -> Nat) (hpsi : StrictMono psi)
        (aInf : Fin (pb.A r) -> E -> Real),
      let Lpsi := L.subseq hpsi
      let betapsi : ∀ k, (X.obj (Lpsi.φ k)).M := fun k => beta (psi k)
      let atom : Nat -> Fin (pb.A r) -> E -> Real := fun k gamma =>
        seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k
      let atomPi : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma => atom k gamma z
      let atomInf : E -> (Fin (pb.A r) -> Real) := fun z gamma => aInf gamma z
      let i0 := baseIndex hd hre pb hr
      let weight : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma =>
        rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma
      let weightInf : E -> (Fin (pb.A r) -> Real) := fun z gamma =>
        rawWeights (cutRaw (aInf i0) aInf i0) z gamma
      (∀ gamma : Fin (pb.A r),
        Lpsi.alive (gamma : Nat) = false -> aInf gamma = 0) ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
      MapCInfConvergenceOnCompacts U atomPi atomInf ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
      MapCInfConvergenceOnCompacts U weight weightInf := by
  classical
  obtain ⟨psi0, gInf, Jinf, hpsi0, hginf, hg, hJ⟩ :=
    hjoint
  have htail : ∀ᶠ k in Filter.atTop,
      (letI : TopologicalSpace (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).topology
       letI : ChartedSpace H (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).charted
       letI : IsManifold I ∞ (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).smooth
       letI : T2Space (TangentBundle I (X.obj (L.φ (psi0 k))).M) :=
          (X.obj (L.φ (psi0 k))).t2TangentBundle
       U ⊆ Metric.ball (0 : E)
          (expMapC2Radius (I := I) (X.obj (L.φ (psi0 k))).metric
            (beta (psi0 k)))) ∧
      (letI : TopologicalSpace (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).topology
       letI : ChartedSpace H (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).charted
       letI : IsManifold I ∞ (X.obj (L.φ (psi0 k))).M :=
          (X.obj (L.φ (psi0 k))).smooth
       letI : T2Space (TangentBundle I (X.obj (L.φ (psi0 k))).M) :=
          (X.obj (L.φ (psi0 k))).t2TangentBundle
       Set.MapsTo
          (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi0 k))).metric
            (beta (psi0 k)) z)
          U (⋃ gamma : Fin (pb.A r),
            L.innerBall hd D P pb r (psi0 k) gamma)) ∧
      ExponentialRadiusScaleAt (I := I) hd D P L pb r (psi0 k) := by
    filter_upwards
      [hpsi0.tendsto_atTop.eventually hUx,
        hpsi0.tendsto_atTop.eventually hcoverU,
        hpsi0.tendsto_atTop.eventually hgp]
      with k hkUx hkcover hkgp
    exact ⟨hkUx, hkcover, hkgp⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htail
  let tau : Nat -> Nat := fun k => k + N
  have htau : StrictMono tau := by
    intro a b hab
    simpa only [tau, Nat.add_lt_add_iff_right] using hab
  let psi : Nat -> Nat := psi0 ∘ tau
  have hpsi : StrictMono psi := by
    simpa only [psi] using hpsi0.comp htau
  have htailAt (k : Nat) :=
    hN (tau k) (by simpa only [tau] using Nat.le_add_left N k)
  let Lpsi := L.subseq hpsi
  let Xpsi := X.subseq Lpsi.φ
  let betapsi : ∀ k, (Xpsi.obj k).M := fun k => beta (psi k)
  let center : LiveSlot L pb r -> ∀ k, (Xpsi.obj k).M := fun gamma k =>
    seqCenterD hd P Lpsi k (gamma.1 : Nat)
  have hgsub := hg.comp_subseq htau
  have hgpsi : MapCInfConvergenceOnCompacts U
      (fun k (_ : E) (gamma : LiveSlot L pb r) =>
        normalCoordMetric (I := I) (Xpsi.obj k) (center gamma k) 0) gInf := by
    change MapCInfConvergenceOnCompacts U
      (fun k (_ : E) (gamma : LiveSlot L pb r) =>
        normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0) gInf
    intro K hK hKU p
    simpa only [psi, Function.comp_apply] using
      hgsub K hK (hKU.trans (Set.subset_univ U)) p
  have hginfU : ContDiffOn Real (∞ : WithTop ℕ∞) gInf U :=
    hginf.mono (Set.subset_univ U)
  have hJpsi (gamma : LiveSlot L pb r) :
      MapCInfConvergenceOnCompacts U
        (fun k => normalTransition (I := I) (Xpsi.obj k)
          (betapsi k) (center gamma k)) (Jinf gamma) := by
    change MapCInfConvergenceOnCompacts U
      (fun k => normalTransition (I := I) (X.obj (L.φ (psi k)))
        (beta (psi k)) (seqCenterD hd P L (psi k) (gamma.1 : Nat)))
      (Jinf gamma)
    simpa only [psi, Function.comp_apply] using (hJ gamma).2.1.comp_subseq htau
  have hJcpsi (gamma : LiveSlot L pb r) (k : Nat) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (normalTransition (I := I) (Xpsi.obj k)
          (betapsi k) (center gamma k)) U := by
    change ContDiffOn Real (∞ : WithTop ℕ∞)
      (normalTransition (I := I) (X.obj (L.φ (psi k)))
        (beta (psi k)) (seqCenterD hd P L (psi k) (gamma.1 : Nat))) U
    simpa only [psi, Function.comp_apply] using (hJ gamma).2.2.1 (tau k)
  have hsrcpsi (gamma : LiveSlot L pb r) (k : Nat) (z : E) (hz : z ∈ U) :
      letI : TopologicalSpace (Xpsi.obj k).M := (Xpsi.obj k).topology
      letI : ChartedSpace H (Xpsi.obj k).M := (Xpsi.obj k).charted
      letI : IsManifold I ∞ (Xpsi.obj k).M := (Xpsi.obj k).smooth
      letI : T2Space (Xpsi.obj k).M := (Xpsi.obj k).t2
      letI : T2Space (TangentBundle I (Xpsi.obj k).M) :=
        (Xpsi.obj k).t2TangentBundle
      expMapDiffeo (I := I) (Xpsi.obj k).metric (betapsi k) z ∈
        (normalChartAt (I := I) (Xpsi.obj k).metric (center gamma k)).source := by
    let : TopologicalSpace (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).topology
    let : ChartedSpace H (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).charted
    let : IsManifold I ∞ (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).smooth
    let : T2Space (X.obj (L.φ (psi k))).M := (X.obj (L.φ (psi k))).t2
    let : T2Space (TangentBundle I (X.obj (L.φ (psi k))).M) :=
      (X.obj (L.φ (psi k))).t2TangentBundle
    change expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
        (beta (psi k)) z ∈
      (normalChartAt (I := I) (X.obj (L.φ (psi k))).metric
        (seqCenterD hd P L (psi k) (gamma.1 : Nat))).source
    simpa only [psi, Function.comp_apply] using
      (((hJ gamma).2.2.2.1 (tau k)) z hz).2
  have hliveAtom (gamma : LiveSlot L pb r) :=
    gluing_atom_converges (I := I) (X := Xpsi) center betapsi
      (fun gamma => Lpsi.lamInf (gamma.1 : Nat))
      (fun gamma => hd.lambda_pos hD (Lpsi.rInf (gamma.1 : Nat)))
      hU hgpsi hginfU hJpsi hJcpsi (fun gamma => (hJ gamma).1) hsrcpsi gamma
  let aInf : Fin (pb.A r) -> E -> Real := fun gamma =>
    if hgamma : Lpsi.alive (gamma : Nat) = true then
      fun z => gluingBump (Lpsi.lamInf (gamma : Nat))
        (hd.lambda_pos hD (Lpsi.rInf (gamma : Nat)))
        (gInf z (⟨gamma, hgamma⟩ : LiveSlot L pb r)
          (Jinf ⟨gamma, hgamma⟩ z) (Jinf ⟨gamma, hgamma⟩ z))
    else fun _ => 0
  have hliveForSeq : ∀ gamma : Fin (pb.A r),
      Lpsi.alive (gamma : Nat) = true ->
      MapCInfConvergenceOnCompacts U
        (fun k => gluingAtomChart (I := I) (X.obj (Lpsi.φ k))
          (betapsi k) (seqCenterD hd P Lpsi k (gamma : Nat))
          (Lpsi.lamInf (gamma : Nat))
          (hd.lambda_pos hD (Lpsi.rInf (gamma : Nat))))
        (aInf gamma) := by
    intro gamma hgamma
    have h := hliveAtom (⟨gamma, hgamma⟩ : LiveSlot L pb r)
    simpa only [Xpsi, center, PointedRiemannianSeq.subseq, aInf,
      dite_eq_left hgamma] using h
  have hgpPsi (k : Nat) : ExponentialRadiusScaleAt (I := I) hd D P Lpsi pb r k := by
    exact (htailAt k).2.2
  have hatom0 :=
    seqAtoms_convergence (I := I) hd hD P Lpsi pb r hgpPsi betapsi hU aInf hliveForSeq
  have hatom : ∀ gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts U
        (fun k => seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k)
        (aInf gamma) := by
    intro gamma
    by_cases hgamma : Lpsi.alive (gamma : Nat) = true
    · simpa [aInf, hgamma] using hatom0 gamma
    · simpa [aInf, hgamma] using hatom0 gamma
  have hdead : ∀ gamma : Fin (pb.A r),
      Lpsi.alive (gamma : Nat) = false -> aInf gamma = 0 := by
    intro gamma hgamma
    simp only [aInf, hgamma, Bool.false_eq_true, ↓reduceDIte]
    funext x
    rfl
  have hUxPsi (k : Nat) :
      letI : TopologicalSpace (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).topology
      letI : ChartedSpace H (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).charted
      letI : IsManifold I ∞ (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (Lpsi.φ k)).M) :=
        (X.obj (Lpsi.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (Lpsi.φ k)).metric (betapsi k)) := by
    let : TopologicalSpace (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).topology
    let : ChartedSpace H (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).charted
    let : IsManifold I ∞ (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).smooth
    let : T2Space (TangentBundle I (X.obj (L.φ (psi k))).M) :=
      (X.obj (L.φ (psi k))).t2TangentBundle
    change U ⊆ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj (L.φ (psi k))).metric (beta (psi k)))
    exact (htailAt k).1
  have hatomSmooth (k : Nat) (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k) U :=
    seqAtomChart_smooth (I := I) hd hD P Lpsi pb r k (hgpPsi k)
      betapsi gamma (hUxPsi k)
  have hatomInfSmooth (gamma : Fin (pb.A r)) :
      ContDiffOn Real (∞ : WithTop ℕ∞) (aInf gamma) U := by
    by_cases hgamma : Lpsi.alive (gamma : Nat) = true
    · let live : LiveSlot L pb r := ⟨gamma, hgamma⟩
      have hquad : ContDiffOn Real (∞ : WithTop ℕ∞)
          (fun z => gInf z live (Jinf live z) (Jinf live z)) U :=
        ((contDiffOn_pi.mp hginfU live).clm_apply (hJ live).1).clm_apply
          (hJ live).1
      have haInf : aInf gamma = fun z => gluingBump (Lpsi.lamInf (gamma : Nat))
          (hd.lambda_pos hD (Lpsi.rInf (gamma : Nat)))
            (gInf z live (Jinf live z) (Jinf live z)) := by
        funext z
        simp only [aInf, dite_eq_left hgamma, live]
      rw [haInf]
      intro z hz
      exact ((gluingBump (Lpsi.lamInf (gamma : Nat))
        (hd.lambda_pos hD (Lpsi.rInf (gamma : Nat)))).contDiff.comp_contDiffOn hquad) z hz
    · simpa [aInf, hgamma] using
        (contDiffOn_const :
          ContDiffOn Real (∞ : WithTop ℕ∞) (fun _ : E => (0 : Real)) U)
  have hcoverPsi (k : Nat) :
      letI : TopologicalSpace (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).topology
      letI : ChartedSpace H (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).charted
      letI : IsManifold I ∞ (X.obj (Lpsi.φ k)).M := (X.obj (Lpsi.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (Lpsi.φ k)).M) :=
        (X.obj (Lpsi.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (Lpsi.φ k)).metric (betapsi k) z)
        U (⋃ gamma : Fin (pb.A r), Lpsi.innerBall hd D P pb r k gamma) := by
    let : TopologicalSpace (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).topology
    let : ChartedSpace H (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).charted
    let : IsManifold I ∞ (X.obj (L.φ (psi k))).M :=
      (X.obj (L.φ (psi k))).smooth
    let : T2Space (TangentBundle I (X.obj (L.φ (psi k))).M) :=
      (X.obj (L.φ (psi k))).t2TangentBundle
    intro z hz
    have hm : expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
          (beta (psi k)) z ∈
        ⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r (psi k) gamma := by
      simpa only [psi, Function.comp_apply] using (htailAt k).2.1 hz
    obtain ⟨gamma, hgamma⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨gamma, by
      simpa only [Lpsi, betapsi, NetLimitData.subseq_phi, Function.comp_apply,
        NetLimitData.innerBall_subseq]⟩
  refine ⟨psi, hpsi, aInf, ?_⟩
  exact atomWeight_of_atoms (I := I) hD P Lpsi hre pb r hr betapsi U hU
    hcoverPsi aInf hdead hatom hatomSmooth hatomInfSmooth

theorem exists_smooth_atom_weight_limit_of_inner_cover
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (hgp : ExponentialRadiusScaleTail (I := I) hd D P L pb r)
    (rho : Real) (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hovlJ : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      NormalOverlapOn (I := I) (X.obj (L.φ k)) (beta k)
        (seqCenterD hd P L k (gamma.1 : Nat)) U)
    (hUmetric : ∀ᶠ k in Filter.atTop,
      U ⊆ Metric.ball (0 : E) (metricInput.radius (L.φ k) (beta k)))
    (hUexp : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta k)))
    (hmapsJ : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) U
        ((fun v : E => (expMap (I := I) (X.obj (L.φ k)).metric
            (seqCenterD hd P L k (gamma.1 : Nat))
            (show TangentSpace I (seqCenterD hd P L k (gamma.1 : Nat)) from v) :
              (X.obj (L.φ k)).M)) '' Metric.ball (0 : E) rho))
    (hVmetric : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k) (seqCenterD hd P L k (gamma.1 : Nat))))
    (hVexp : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric
          (seqCenterD hd P L k (gamma.1 : Nat))))
    (hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)) :
    ∃ (psi : Nat -> Nat) (hpsi : StrictMono psi)
        (aInf : Fin (pb.A r) -> E -> Real),
      let Lpsi := L.subseq hpsi
      let betapsi : ∀ k, (X.obj (Lpsi.φ k)).M := fun k => beta (psi k)
      let atom : Nat -> Fin (pb.A r) -> E -> Real := fun k gamma =>
        seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k
      let atomPi : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma => atom k gamma z
      let atomInf : E -> (Fin (pb.A r) -> Real) := fun z gamma => aInf gamma z
      let i0 := baseIndex hd hre pb hr
      let weight : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma =>
        rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma
      let weightInf : E -> (Fin (pb.A r) -> Real) := fun z gamma =>
        rawWeights (cutRaw (aInf i0) aInf i0) z gamma
      (∀ gamma : Fin (pb.A r),
        Lpsi.alive (gamma : Nat) = false -> aInf gamma = 0) ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
      MapCInfConvergenceOnCompacts U atomPi atomInf ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
      MapCInfConvergenceOnCompacts U weight weightInf := by
  exact existsAtomWeightCore (I := I) hD P L hre pb r hr hgp beta U hU
    hUexp hcoverU
    (exists_joint_normal_metric_transition_limit (I := I) metricInput P L pb r rho beta U hU
      hovlJ hUmetric hUexp hmapsJ hVmetric hVexp)

theorem exists_smooth_atom_weight_limit
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (hgp : ExponentialRadiusScaleTail (I := I) hd D P L pb r)
    (rho : Real) (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hovlJ : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      NormalOverlapOn (I := I) (X.obj (L.φ k)) (beta k)
        (seqCenterD hd P L k (gamma.1 : Nat)) U)
    (hUmetric : ∀ᶠ k in Filter.atTop,
      U ⊆ Metric.ball (0 : E) (metricInput.radius (L.φ k) (beta k)))
    (hUexp : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta k)))
    (hmapsJ : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) U
        ((fun v : E => (expMap (I := I) (X.obj (L.φ k)).metric
            (seqCenterD hd P L k (gamma.1 : Nat))
            (show TangentSpace I (seqCenterD hd P L k (gamma.1 : Nat)) from v) :
              (X.obj (L.φ k)).M)) '' Metric.ball (0 : E) rho))
    (hVmetric : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k) (seqCenterD hd P L k (gamma.1 : Nat))))
    (hVexp : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric
          (seqCenterD hd P L k (gamma.1 : Nat))))
    (hbetaU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (L.hatSourceBall hd P r k)) :
    ∃ (psi : Nat -> Nat) (hpsi : StrictMono psi)
        (aInf : Fin (pb.A r) -> E -> Real),
      let Lpsi := L.subseq hpsi
      let betapsi : ∀ k, (X.obj (Lpsi.φ k)).M := fun k => beta (psi k)
      let atom : Nat -> Fin (pb.A r) -> E -> Real := fun k gamma =>
        seqAtomChart (I := I) hd hD P Lpsi pb r betapsi gamma k
      let atomPi : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma => atom k gamma z
      let atomInf : E -> (Fin (pb.A r) -> Real) := fun z gamma => aInf gamma z
      let i0 := baseIndex hd hre pb hr
      let weight : Nat -> E -> (Fin (pb.A r) -> Real) := fun k z gamma =>
        rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma
      let weightInf : E -> (Fin (pb.A r) -> Real) := fun z gamma =>
        rawWeights (cutRaw (aInf i0) aInf i0) z gamma
      (∀ gamma : Fin (pb.A r),
        Lpsi.alive (gamma : Nat) = false -> aInf gamma = 0) ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
      MapCInfConvergenceOnCompacts U atomPi atomInf ∧
      (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
      MapCInfConvergenceOnCompacts U weight weightInf := by
  have hcover := L.innerBall_cover hd hD P hre pb r
  have hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma) := by
    filter_upwards [hbetaU, hcover] with k hmap hinner
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    intro z hz
    apply hinner
    simpa only [NetLimitData.hatSourceBall] using hmap hz
  exact exists_smooth_atom_weight_limit_of_inner_cover (I := I) metricInput hD P L hre pb r hr
    hgp rho beta U hU hovlJ hUmetric hUexp hmapsJ hVmetric hVexp hcoverU

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/SmoothLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/Subsequence.lean ======
section



open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH uι

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def HasAtomWeightLim
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (U : Set E)
    (aInf : Fin (pb.A r) → E → Real) : Prop :=
  let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
    seqAtomChart (I := I) hd hD P L pb r beta gamma k
  let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
  let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
  let i0 := baseIndex hd hre pb hr
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    rawWeights (cutRaw (aInf i0) aInf i0) z gamma
  (∀ gamma : Fin (pb.A r), L.alive (gamma : Nat) = false → aInf gamma = 0) ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
    MapCInfConvergenceOnCompacts U atomPi atomInf ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
    MapCInfConvergenceOnCompacts U weight weightInf

theorem HasAtomWeightLim.of_atoms
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hcoverU : ∀ k,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma))
    (aInf : Fin (pb.A r) → E → Real)
    (hdead : ∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0)
    (hatom : ∀ gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts U
        (fun k => seqAtomChart (I := I) hd hD P L pb r beta gamma k)
        (aInf gamma))
    (hatomSmooth : ∀ k (gamma : Fin (pb.A r)),
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (seqAtomChart (I := I) hd hD P L pb r beta gamma k) U)
    (hatomInfSmooth : ∀ gamma : Fin (pb.A r),
      ContDiffOn Real (∞ : WithTop ℕ∞) (aInf gamma) U) :
    HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf := by
  exact atomWeight_of_atoms (I := I) hD P L hre pb r hr beta U hU hcoverU
    aInf hdead hatom hatomSmooth hatomInfSmooth

theorem HasAtomWeightLim.subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (h : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    HasAtomWeightLim (I := I) hd hD P (L.subseq hψ) hre pb r hr
      (fun k => beta (ψ k)) U aInf := by
  classical
  dsimp only [HasAtomWeightLim] at h ⊢
  rcases h with
    ⟨hdead, hatomSmooth, hatomInfSmooth, hatomConvergence,
      hweightSmooth, hweightInfSmooth, hweightConvergence⟩
  refine ⟨hdead, ?_, hatomInfSmooth, ?_, ?_, hweightInfSmooth, ?_⟩
  · intro k
    simpa only [seqAtomChart_subseq] using hatomSmooth (ψ k)
  · simpa only [seqAtomChart_subseq] using hatomConvergence.comp_subseq hψ
  · intro k
    simpa only [seqAtomChart_subseq] using hweightSmooth (ψ k)
  · simpa only [seqAtomChart_subseq] using hweightConvergence.comp_subseq hψ

theorem HasAtomWeightLim.weight_ne_tail
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    {z : E} (hz : z ∈ U) {gamma : Fin (pb.A r)}
    (hweight : rawWeights
      (cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
      z gamma ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      rawWeights
        (cutRaw
          (seqAtomChart (I := I) hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomChart (I := I) hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma ≠ 0 := by
  dsimp only [HasAtomWeightLim] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  exact
    ((tendsto_pi_nhds.mp (tendsto_of_cInf hweightConvergence hz)) gamma).eventually_ne
      hweight

theorem HasAtomWeightLim.weightDataOn_of_innerCover
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    (hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)) :
    centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ)
      (fun z gamma => rawWeights
        (cutRaw (aInf (baseIndex hd hre pb hr)) aInf
          (baseIndex hd hre pb hr)) z gamma) := by
  classical
  let i0 := baseIndex hd hre pb hr
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    rawWeights
      (cutRaw
        (seqAtomChart (I := I) hd hD P L pb r beta i0 k)
        (fun target => seqAtomChart (I := I) hd hD P L pb r beta target k)
        i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    rawWeights (cutRaw (aInf i0) aInf i0) z gamma
  have hstage : ∀ᶠ k in Filter.atTop,
      centerAverage.WeightDataOn
        (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)
        (fun gamma : Fin (pb.A r) => L.hatBall hd D P pb r k gamma)
        (rawWeights
          (cutRaw (seqAtom hd hD P L pb r k i0)
            (seqAtom hd hD P L pb r k) i0)) := by
    exact Filter.Eventually.of_forall fun k =>
      seqWeights_weightDataOn hd hD P L pb r k i0 Set.Subset.rfl
  dsimp only [HasAtomWeightLim] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  have hconv (z : E) (hz : z ∈ U) (gamma : Fin (pb.A r)) :
      Filter.Tendsto (fun k => weight k z gamma) Filter.atTop
        (nhds (weightInf z gamma)) := by
    simpa only [weight, weightInf] using
      (tendsto_pi_nhds.mp (tendsto_of_cInf hweightConvergence hz)) gamma
  have hnonneg (z : E) (hz : z ∈ U) (gamma : Fin (pb.A r)) :
      0 ≤ weightInf z gamma := by
    apply ge_of_tendsto (hconv z hz gamma)
    filter_upwards [hcoverU, hstage] with k hmap hdata
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    change 0 ≤ rawWeights
      (cutRaw (seqAtom hd hD P L pb r k i0) (seqAtom hd hD P L pb r k) i0)
        (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) gamma
    exact hdata.nonneg
      (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
      (hmap hz) gamma
  have hsum (z : E) (hz : z ∈ U) : ∑ gamma, weightInf z gamma = 1 := by
    have hsumConvergence : Filter.Tendsto (fun k => ∑ gamma, weight k z gamma)
        Filter.atTop (nhds (∑ gamma, weightInf z gamma)) :=
      tendsto_finsetSum Finset.univ fun gamma _ => hconv z hz gamma
    have hsumStage : ∀ᶠ k in Filter.atTop, ∑ gamma, weight k z gamma = 1 := by
      filter_upwards [hcoverU, hstage] with k hmap hdata
      let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
      let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      change (∑ gamma, rawWeights
        (cutRaw (seqAtom hd hD P L pb r k i0) (seqAtom hd hD P L pb r k) i0)
          (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) gamma) = 1
      exact hdata.sum_one
        (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        (hmap hz)
    have hsumOne : Filter.Tendsto (fun k => ∑ gamma, weight k z gamma)
        Filter.atTop (nhds (1 : Real)) :=
      tendsto_const_nhds.congr' (hsumStage.mono fun _ hk => hk.symm)
    exact tendsto_nhds_unique hsumConvergence hsumOne
  change centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ) weightInf
  refine
    { nonneg := hnonneg
      pos := ?_
      sum_one := hsum
      active_mem := ?_ }
  · intro z hz
    by_contra hpos
    have hle : ∀ gamma, weightInf z gamma ≤ 0 := by
      intro gamma
      exact le_of_not_gt (fun hgt => hpos ⟨gamma, hgt⟩)
    have hsumNonpos : ∑ gamma, weightInf z gamma ≤ 0 :=
      Finset.sum_nonpos fun gamma _ => hle gamma
    rw [hsum z hz] at hsumNonpos
    norm_num at hsumNonpos
  · intro _z _hz _gamma _hweight
    exact Set.mem_univ _

theorem HasAtomWeightLim.weightDataOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    (hsource : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (L.hatSourceBall hd P r k)) :
    centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ)
      (fun z gamma => rawWeights
        (cutRaw (aInf (baseIndex hd hre pb hr)) aInf
          (baseIndex hd hre pb hr)) z gamma) := by
  have hinner := L.innerBall_cover hd hD P hre pb r
  have hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma) := by
    filter_upwards [hsource, hinner] with k hmap hcover
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    intro z hz
    apply hcover
    simpa only [NetLimitData.hatSourceBall] using hmap hz
  exact hlim.weightDataOn_of_innerCover hcoverU

theorem HasAtomWeightLim.binter_of_weight
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLim (I := I) hd hD P L hre pb r hr beta U aInf)
    (alpha gamma : Fin (pb.A r)) {z : E} (hz : z ∈ U)
    (hsource : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun w => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) w)
        U (L.hatBall hd D P pb r k alpha))
    (hweight : rawWeights
      (cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
      z gamma ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      BInter hd D P L.lamInf (alpha : Nat) (gamma : Nat) (L.φ k) := by
  dsimp only [HasAtomWeightLim] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  have hweightTendsto : Tendsto
      (fun k => rawWeights
        (cutRaw
          (seqAtomChart (I := I) hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomChart (I := I) hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma)
      Filter.atTop
      (𝓝 (rawWeights
        (cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
        z gamma)) :=
    (tendsto_pi_nhds.mp (tendsto_of_cInf hweightConvergence hz)) gamma
  have hweightEventually : ∀ᶠ k in Filter.atTop,
      rawWeights
        (cutRaw
          (seqAtomChart (I := I) hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomChart (I := I) hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma ≠ 0 :=
    hweightTendsto.eventually_ne hweight
  filter_upwards [hsource, hweightEventually] with k hsourceK hweightK
  exact L.binter_of_mem_hat hd hD P pb r k (hsourceK hz)
    (seqAtom_mem_hat hd hD P L pb r k gamma (by
      simpa only [seqAtomChart] using
        (num_ne_of_cut_ne (num_ne_of_raw_ne hweightK))))

theorem exists_atom_lim
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (hgp : ExponentialRadiusScaleTail (I := I) hd D P L pb r)
    (rho : Real) (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hovlJ : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      NormalOverlapOn (I := I) (X.obj (L.φ k)) (beta k)
        (seqCenterD hd P L k (gamma.1 : Nat)) U)
    (hUmetric : ∀ᶠ k in Filter.atTop,
      U ⊆ Metric.ball (0 : E) (metricInput.radius (L.φ k) (beta k)))
    (hUexp : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta k)))
    (hmapsJ : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U
        ((fun v : E => (expMap (I := I) (X.obj (L.φ k)).metric
            (seqCenterD hd P L k (gamma.1 : Nat))
            (show TangentSpace I (seqCenterD hd P L k (gamma.1 : Nat)) from v) :
              (X.obj (L.φ k)).M)) ''
          Metric.ball (0 : E) rho))
    (hVmetric : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k) (seqCenterD hd P L k (gamma.1 : Nat))))
    (hVexp : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric
          (seqCenterD hd P L k (gamma.1 : Nat))))
    (hbetaU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (L.hatSourceBall hd P r k)) :
    ∃ (ψ : Nat → Nat) (hψ : StrictMono ψ)
        (aInf : Fin (pb.A r) → E → Real),
      HasAtomWeightLim (I := I) hd hD P (L.subseq hψ) hre pb r hr
        (fun k => beta (ψ k)) U aInf := by
  simpa only [HasAtomWeightLim] using
    exists_smooth_atom_weight_limit (I := I) metricInput hD P L hre pb r hr hgp rho
      beta U hU hovlJ hUmetric hUexp hmapsJ hVmetric hVexp hbetaU

theorem exists_atom_fin
    {ι : Type uι} (s : Finset ι)
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (hgp : ExponentialRadiusScaleTail (I := I) hd D P L pb r)
    (rho : Real) (beta : ι → ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : ι → Set E)
    (hU : ∀ i, i ∈ s → IsOpen (U i))
    (hovlJ : ∀ i, i ∈ s → ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      NormalOverlapOn (I := I) (X.obj (L.φ k)) (beta i k)
        (seqCenterD hd P L k (gamma.1 : Nat)) (U i))
    (hUmetric : ∀ i, i ∈ s → ∀ᶠ k in Filter.atTop,
      U i ⊆ Metric.ball (0 : E) (metricInput.radius (L.φ k) (beta i k)))
    (hUexp : ∀ i, i ∈ s → ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta i k)))
    (hmapsJ : ∀ i, i ∈ s → ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta i k) z)
        (U i)
        ((fun v : E => (expMap (I := I) (X.obj (L.φ k)).metric
            (seqCenterD hd P L k (gamma.1 : Nat))
            (show TangentSpace I (seqCenterD hd P L k (gamma.1 : Nat)) from v) :
              (X.obj (L.φ k)).M)) ''
          Metric.ball (0 : E) rho))
    (hVmetric : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (metricInput.radius (L.φ k) (seqCenterD hd P L k (gamma.1 : Nat))))
    (hVexp : ∀ gamma : LiveSlot L pb r, ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric
          (seqCenterD hd P L k (gamma.1 : Nat))))
    (hbetaU : ∀ i, i ∈ s → ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta i k) z)
        (U i) (L.hatSourceBall hd P r k)) :
    ∃ (ψ : Nat → Nat) (hψ : StrictMono ψ),
      ∀ i, i ∈ s → ∃ aInf : Fin (pb.A r) → E → Real,
        HasAtomWeightLim (I := I) hd hD P (L.subseq hψ) hre pb r hr
          (fun k => beta i (ψ k)) (U i) aInf := by
  classical
  revert hU hovlJ hUmetric hUexp hmapsJ hbetaU
  induction s using Finset.induction with
  | empty =>
      intro _hU _hovlJ _hUmetric _hUexp _hmapsJ _hbetaU
      exact ⟨id, strictMono_id, fun i hi => by simp at hi⟩
  | @insert a s ha ih =>
      intro hU hovlJ hUmetric hUexp hmapsJ hbetaU
      obtain ⟨ψ₀, hψ₀, hprev⟩ := ih
        (fun i hi => hU i (Finset.mem_insert_of_mem hi))
        (fun i hi => hovlJ i (Finset.mem_insert_of_mem hi))
        (fun i hi => hUmetric i (Finset.mem_insert_of_mem hi))
        (fun i hi => hUexp i (Finset.mem_insert_of_mem hi))
        (fun i hi => hmapsJ i (Finset.mem_insert_of_mem hi))
        (fun i hi => hbetaU i (Finset.mem_insert_of_mem hi))
      let L₀ := L.subseq hψ₀
      have hgp₀ : ExponentialRadiusScaleTail (I := I) hd D P L₀ pb r :=
        hgp.subseq hd D P L pb r hψ₀
      have hovl₀ (gamma : LiveSlot L₀ pb r) : ∀ᶠ k in Filter.atTop,
          NormalOverlapOn (I := I) (X.obj (L₀.φ k)) (beta a (ψ₀ k))
            (seqCenterD hd P L₀ k (gamma.1 : Nat)) (U a) := by
        simpa only [L₀, NetLimitData.subseq_phi, Function.comp_apply, seqCenterD_subseq] using
          hψ₀.tendsto_atTop.eventually
            (hovlJ a (Finset.mem_insert_self a s) gamma)
      have hUmetric₀ : ∀ᶠ k in Filter.atTop,
          U a ⊆ Metric.ball (0 : E)
            (metricInput.radius (L₀.φ k) (beta a (ψ₀ k))) := by
        simpa only [L₀, NetLimitData.subseq_phi, Function.comp_apply] using
          hψ₀.tendsto_atTop.eventually
            (hUmetric a (Finset.mem_insert_self a s))
      have hUexp₀ : ∀ᶠ k in Filter.atTop,
          letI : TopologicalSpace (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).topology
          letI : ChartedSpace H (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).charted
          letI : IsManifold I ∞ (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).smooth
          letI : T2Space (TangentBundle I (X.obj (L₀.φ k)).M) :=
            (X.obj (L₀.φ k)).t2TangentBundle
          U a ⊆ Metric.ball (0 : E)
            (expMapC2Radius (I := I) (X.obj (L₀.φ k)).metric
              (beta a (ψ₀ k))) := by
        simpa only [L₀, NetLimitData.subseq_phi, Function.comp_apply] using
          hψ₀.tendsto_atTop.eventually (hUexp a (Finset.mem_insert_self a s))
      have hmaps₀ (gamma : LiveSlot L₀ pb r) : ∀ᶠ k in Filter.atTop,
          letI : TopologicalSpace (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).topology
          letI : ChartedSpace H (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).charted
          letI : IsManifold I ∞ (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).smooth
          letI : T2Space (TangentBundle I (X.obj (L₀.φ k)).M) :=
            (X.obj (L₀.φ k)).t2TangentBundle
          Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L₀.φ k)).metric
              (beta a (ψ₀ k)) z)
            (U a)
            ((fun v : E => (expMap (I := I) (X.obj (L₀.φ k)).metric
                (seqCenterD hd P L₀ k (gamma.1 : Nat))
                (show TangentSpace I (seqCenterD hd P L₀ k (gamma.1 : Nat)) from v) :
                  (X.obj (L₀.φ k)).M)) ''
              Metric.ball (0 : E) rho) := by
        simpa only [L₀, NetLimitData.subseq_phi, Function.comp_apply, seqCenterD_subseq] using
          hψ₀.tendsto_atTop.eventually
            (hmapsJ a (Finset.mem_insert_self a s) gamma)
      have hVmetric₀ (gamma : LiveSlot L₀ pb r) : ∀ᶠ k in Filter.atTop,
          Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
            (metricInput.radius (L₀.φ k)
              (seqCenterD hd P L₀ k (gamma.1 : Nat))) := by
        simpa only [L₀, NetLimitData.subseq_phi, Function.comp_apply, seqCenterD_subseq] using
          hψ₀.tendsto_atTop.eventually (hVmetric gamma)
      have hVexp₀ (gamma : LiveSlot L₀ pb r) : ∀ᶠ k in Filter.atTop,
          letI : TopologicalSpace (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).topology
          letI : ChartedSpace H (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).charted
          letI : IsManifold I ∞ (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).smooth
          letI : T2Space (TangentBundle I (X.obj (L₀.φ k)).M) :=
            (X.obj (L₀.φ k)).t2TangentBundle
          Metric.ball (0 : E) rho ⊆ Metric.ball (0 : E)
            (expMapC2Radius (I := I) (X.obj (L₀.φ k)).metric
              (seqCenterD hd P L₀ k (gamma.1 : Nat))) := by
        simpa only [L₀, NetLimitData.subseq_phi, Function.comp_apply, seqCenterD_subseq] using
          hψ₀.tendsto_atTop.eventually (hVexp gamma)
      have hbeta₀ : ∀ᶠ k in Filter.atTop,
          letI : TopologicalSpace (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).topology
          letI : ChartedSpace H (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).charted
          letI : IsManifold I ∞ (X.obj (L₀.φ k)).M := (X.obj (L₀.φ k)).smooth
          letI : T2Space (TangentBundle I (X.obj (L₀.φ k)).M) :=
            (X.obj (L₀.φ k)).t2TangentBundle
          Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L₀.φ k)).metric
              (beta a (ψ₀ k)) z)
            (U a) (L₀.hatSourceBall hd P r k) := by
        simpa only [L₀, NetLimitData.subseq_phi, Function.comp_apply,
          NetLimitData.hatSourceBall_subseq] using
          hψ₀.tendsto_atTop.eventually (hbetaU a (Finset.mem_insert_self a s))
      obtain ⟨ψ₁, hψ₁, aInf, haInf⟩ :=
        exists_atom_lim (I := I) metricInput hD P L₀ hre pb r hr hgp₀ rho
          (fun k => beta a (ψ₀ k)) (U a) (hU a (Finset.mem_insert_self a s))
          hovl₀ hUmetric₀ hUexp₀ hmaps₀ hVmetric₀ hVexp₀ hbeta₀
      let ψ := ψ₀ ∘ ψ₁
      have hψ : StrictMono ψ := hψ₀.comp hψ₁
      refine ⟨ψ, hψ, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · refine ⟨aInf, ?_⟩
        change HasAtomWeightLim (I := I) hd hD P (L₀.subseq hψ₁) hre pb r hr
          (fun k => beta i (ψ₀ (ψ₁ k))) (U i) aInf
        exact haInf
      · obtain ⟨prevInf, hprevInf⟩ := hprev i his
        refine ⟨prevInf, ?_⟩
        have hsub := hprevInf.subseq hψ₁
        change HasAtomWeightLim (I := I) hd hD P (L₀.subseq hψ₁) hre pb r hr
          (fun k => beta i (ψ₀ (ψ₁ k))) (U i) prevInf
        exact hsub

def HasAtomWeightLimOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (chart : NormalChartFamily (I := I) X)
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (U : Set E)
    (aInf : Fin (pb.A r) → E → Real) : Prop :=
  let atom : Nat → Fin (pb.A r) → E → Real := fun k gamma =>
    seqAtomOn (I := I) chart hd hD P L pb r beta gamma k
  let atomPi : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma => atom k gamma z
  let atomInf : E → (Fin (pb.A r) → Real) := fun z gamma => aInf gamma z
  let i0 := baseIndex hd hre pb hr
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    rawWeights (cutRaw (atom k i0) (atom k) i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    rawWeights (cutRaw (aInf i0) aInf i0) z gamma
  (∀ gamma : Fin (pb.A r), L.alive (gamma : Nat) = false → aInf gamma = 0) ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (atomPi k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) atomInf U ∧
    MapCInfConvergenceOnCompacts U atomPi atomInf ∧
    (∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (weight k) U) ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) weightInf U ∧
    MapCInfConvergenceOnCompacts U weight weightInf

theorem HasAtomWeightLimOn.of_atoms
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (chart : NormalChartFamily (I := I) X)
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance)
    (pb : hd.PackingBound D) (r : Real) (hr : 0 ≤ r)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M)
    (U : Set E) (hU : IsOpen U)
    (hcoverU : ∀ k,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma))
    (aInf : Fin (pb.A r) → E → Real)
    (hdead : ∀ gamma : Fin (pb.A r),
      L.alive (gamma : Nat) = false → aInf gamma = 0)
    (hatom : ∀ gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts U
        (fun k => seqAtomOn (I := I) chart hd hD P L pb r beta gamma k)
        (aInf gamma))
    (hatomSmooth : ∀ k (gamma : Fin (pb.A r)),
      ContDiffOn Real (∞ : WithTop ℕ∞)
        (seqAtomOn (I := I) chart hd hD P L pb r beta gamma k) U)
    (hatomInfSmooth : ∀ gamma : Fin (pb.A r),
      ContDiffOn Real (∞ : WithTop ℕ∞) (aInf gamma) U) :
    HasAtomWeightLimOn (I := I) chart hd hD P L hre pb r hr beta U aInf := by
  exact atomWeightOn_of_atoms (I := I) chart hD P L hre pb r hr beta U hU
    hcoverU aInf hdead hatom hatomSmooth hatomInfSmooth

theorem HasAtomWeightLimOn.subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalChartFamily (I := I) X}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (h : HasAtomWeightLimOn (I := I) chart hd hD P L hre pb r hr beta U aInf)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    HasAtomWeightLimOn (I := I) chart hd hD P (L.subseq hψ) hre pb r hr
      (fun k => beta (ψ k)) U aInf := by
  classical
  dsimp only [HasAtomWeightLimOn] at h ⊢
  rcases h with
    ⟨hdead, hatomSmooth, hatomInfSmooth, hatomConvergence,
      hweightSmooth, hweightInfSmooth, hweightConvergence⟩
  refine ⟨hdead, ?_, hatomInfSmooth, ?_, ?_, hweightInfSmooth, ?_⟩
  · intro k
    simpa only [seqAtomOn_subseq] using hatomSmooth (ψ k)
  · simpa only [seqAtomOn_subseq] using hatomConvergence.comp_subseq hψ
  · intro k
    simpa only [seqAtomOn_subseq] using hweightSmooth (ψ k)
  · simpa only [seqAtomOn_subseq] using hweightConvergence.comp_subseq hψ


theorem HasAtomWeightLimOn.weight_ne_tail
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalChartFamily (I := I) X}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLimOn (I := I) chart hd hD P L hre pb r hr beta U aInf)
    {z : E} (hz : z ∈ U) {gamma : Fin (pb.A r)}
    (hweight : rawWeights
      (cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
      z gamma ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      rawWeights
        (cutRaw
          (seqAtomOn (I := I) chart hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomOn (I := I) chart
            hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma ≠ 0 := by
  dsimp only [HasAtomWeightLimOn] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  exact
    ((tendsto_pi_nhds.mp (tendsto_of_cInf hweightConvergence hz)) gamma).eventually_ne
      hweight

theorem HasAtomWeightLimOn.raw_weightDataOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalChartFamily (I := I) X}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLimOn (I := I) chart
      hd hD P L hre pb r hr beta U aInf)
    (hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)) :
    centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ)
      (fun z gamma => rawWeights
        (cutRaw (aInf (baseIndex hd hre pb hr)) aInf
          (baseIndex hd hre pb hr)) z gamma) := by
  classical
  let i0 := baseIndex hd hre pb hr
  let weight : Nat → E → (Fin (pb.A r) → Real) := fun k z gamma =>
    rawWeights
      (cutRaw
        (seqAtomOn (I := I) chart hd hD P L pb r beta i0 k)
        (fun target => seqAtomOn (I := I) chart
          hd hD P L pb r beta target k)
        i0) z gamma
  let weightInf : E → (Fin (pb.A r) → Real) := fun z gamma =>
    rawWeights (cutRaw (aInf i0) aInf i0) z gamma
  have hstage : ∀ᶠ k in Filter.atTop,
      centerAverage.WeightDataOn
        (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)
        (fun gamma : Fin (pb.A r) => L.hatBall hd D P pb r k gamma)
        (rawWeights
          (cutRaw (seqAtom hd hD P L pb r k i0)
            (seqAtom hd hD P L pb r k) i0)) := by
    exact Filter.Eventually.of_forall fun k =>
      seqWeights_weightDataOn hd hD P L pb r k i0 Set.Subset.rfl
  dsimp only [HasAtomWeightLimOn] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  have hconv (z : E) (hz : z ∈ U) (gamma : Fin (pb.A r)) :
      Filter.Tendsto (fun k => weight k z gamma) Filter.atTop
        (nhds (weightInf z gamma)) := by
    simpa only [weight, weightInf] using
      (tendsto_pi_nhds.mp (tendsto_of_cInf hweightConvergence hz)) gamma
  have hnonneg (z : E) (hz : z ∈ U) (gamma : Fin (pb.A r)) :
      0 ≤ weightInf z gamma := by
    apply ge_of_tendsto (hconv z hz gamma)
    filter_upwards [hcoverU, hstage] with k hmap hdata
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    change 0 ≤ rawWeights
      (cutRaw (seqAtom hd hD P L pb r k i0) (seqAtom hd hD P L pb r k) i0)
        ((chart (L.φ k) (beta k)).hom z) gamma
    exact hdata.nonneg ((chart (L.φ k) (beta k)).hom z) (hmap hz) gamma
  have hsum (z : E) (hz : z ∈ U) : ∑ gamma, weightInf z gamma = 1 := by
    have hsumConvergence : Filter.Tendsto (fun k => ∑ gamma, weight k z gamma)
        Filter.atTop (nhds (∑ gamma, weightInf z gamma)) :=
      tendsto_finsetSum Finset.univ fun gamma _ => hconv z hz gamma
    have hsumStage : ∀ᶠ k in Filter.atTop, ∑ gamma, weight k z gamma = 1 := by
      filter_upwards [hcoverU, hstage] with k hmap hdata
      let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
      let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      change (∑ gamma, rawWeights
        (cutRaw (seqAtom hd hD P L pb r k i0) (seqAtom hd hD P L pb r k) i0)
          ((chart (L.φ k) (beta k)).hom z) gamma) = 1
      exact hdata.sum_one ((chart (L.φ k) (beta k)).hom z) (hmap hz)
    have hsumOne : Filter.Tendsto (fun k => ∑ gamma, weight k z gamma)
        Filter.atTop (nhds (1 : Real)) :=
      tendsto_const_nhds.congr' (hsumStage.mono fun _ hk => hk.symm)
    exact tendsto_nhds_unique hsumConvergence hsumOne
  change centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ) weightInf
  refine
    { nonneg := hnonneg
      pos := ?_
      sum_one := hsum
      active_mem := ?_ }
  · intro z hz
    by_contra hpos
    have hle : ∀ gamma, weightInf z gamma ≤ 0 := by
      intro gamma
      exact le_of_not_gt (fun hgt => hpos ⟨gamma, hgt⟩)
    have hsumNonpos : ∑ gamma, weightInf z gamma ≤ 0 :=
      Finset.sum_nonpos fun gamma _ => hle gamma
    rw [hsum z hz] at hsumNonpos
    norm_num at hsumNonpos
  · intro _z _hz _gamma _hweight
    exact Set.mem_univ _

theorem HasAtomWeightLimOn.weightDataOn_of_innerCover
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalChartFamily (I := I) X}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLimOn (I := I) chart
      hd hD P L hre pb r hr beta U aInf)
    (hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma)) :
    centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ)
      (fun z gamma => rawWeights
        (cutRaw (aInf (baseIndex hd hre pb hr)) aInf
          (baseIndex hd hre pb hr)) z gamma) := by
  exact hlim.raw_weightDataOn hcoverU

theorem HasAtomWeightLimOn.weightDataOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalChartFamily (I := I) X}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLimOn (I := I) chart
      hd hD P L hre pb r hr beta U aInf)
    (hsource : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (L.hatSourceBall hd P r k)) :
    centerAverage.WeightDataOn U (fun _ : Fin (pb.A r) => Set.univ)
      (fun z gamma => rawWeights
        (cutRaw (aInf (baseIndex hd hre pb hr)) aInf
          (baseIndex hd hre pb hr)) z gamma) := by
  have hinner := L.innerBall_cover hd hD P hre pb r
  have hcoverU : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => (chart (L.φ k) (beta k)).hom z)
        U (⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma) := by
    filter_upwards [hsource, hinner] with k hmap hcover
    let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    intro z hz
    apply hcover
    simpa only [NetLimitData.hatSourceBall] using hmap hz
  exact hlim.weightDataOn_of_innerCover hcoverU

theorem HasAtomWeightLimOn.binter_of_weight
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {chart : NormalChartFamily (I := I) X}
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real} {hD : 0 < D}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    {L : NetLimitData hd D P} {hre : hd.RealizesDistance}
    {pb : hd.PackingBound D} {r : Real} {hr : 0 ≤ r}
    {beta : ∀ k : Nat, (X.obj (L.φ k)).M} {U : Set E}
    {aInf : Fin (pb.A r) → E → Real}
    (hlim : HasAtomWeightLimOn (I := I) chart
      hd hD P L hre pb r hr beta U aInf)
    (alpha gamma : Fin (pb.A r)) {z : E} (hz : z ∈ U)
    (hsource : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun w => (chart (L.φ k) (beta k)).hom w)
        U (L.hatBall hd D P pb r k alpha))
    (hweight : rawWeights
      (cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
      z gamma ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      BInter hd D P L.lamInf (alpha : Nat) (gamma : Nat) (L.φ k) := by
  dsimp only [HasAtomWeightLimOn] at hlim
  rcases hlim with
    ⟨_hdead, _hatomSmooth, _hatomInfSmooth, _hatomConvergence,
      _hweightSmooth, _hweightInfSmooth, hweightConvergence⟩
  have hweightTendsto : Tendsto
      (fun k => rawWeights
        (cutRaw
          (seqAtomOn (I := I) chart hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomOn (I := I) chart
            hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma)
      Filter.atTop
      (𝓝 (rawWeights
        (cutRaw (aInf (baseIndex hd hre pb hr)) aInf (baseIndex hd hre pb hr))
        z gamma)) :=
    (tendsto_pi_nhds.mp (tendsto_of_cInf hweightConvergence hz)) gamma
  have hweightEventually : ∀ᶠ k in Filter.atTop,
      rawWeights
        (cutRaw
          (seqAtomOn (I := I) chart hd hD P L pb r beta
            (baseIndex hd hre pb hr) k)
          (fun target => seqAtomOn (I := I) chart
            hd hD P L pb r beta target k)
          (baseIndex hd hre pb hr)) z gamma ≠ 0 :=
    hweightTendsto.eventually_ne hweight
  filter_upwards [hsource, hweightEventually] with k hsourceK hweightK
  exact L.binter_of_mem_hat hd hD P pb r k (hsourceK hz)
    (seqAtom_mem_hat hd hD P L pb r k gamma (by
      simpa only [seqAtomOn] using
        (num_ne_of_cut_ne (num_ne_of_raw_ne hweightK))))

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/Subsequence.lean ======
