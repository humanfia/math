-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/QuadraticControl.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/AmbientQuadraticControl.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import Submission.DG.Geometry.Metric.Convergence.Metric.UniformEquivalence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/QuadraticControl.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ} {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}

local instance pointedControlTopology : TopologicalSpace L.M := L.topology
local instance pointedControlCharted : ChartedSpace H L.M := L.charted
local instance pointedControlSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedControlT2 : T2Space L.M := L.t2
local instance pointedControlSigmaCompact : SigmaCompactSpace L.M := L.sigmaCompact

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_pointed_quadratic_control
    (C : MetricConvergenceData (I := I) Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (K : Set L.M) (hK : IsCompact K) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → K ⊆ Φ.source k ∧
      (let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := (C.domain k).topology
       let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := (C.domain k).charted
       let _ : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := (C.domain k).smooth
       ∀ x : MetricSourceDomain (I := I) Φ k, (x : L.M) ∈ K →
         ∀ v : TangentSpace I x,
           |(C.domain k).pullbackMetric.inner x v v - (C.domain k).limitMetric.inner x v v| ≤
             epsilon * (C.domain k).limitMetric.inner x v v) := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have htol : 0 < epsilon / (n + 1) := div_pos hepsilon (by linarith)
  obtain ⟨k0, hk0⟩ := C.converges K hK 0 (epsilon / (n + 1)) htol
  refine ⟨k0, fun k hk => ?_⟩
  obtain ⟨hsource, hsup⟩ := hk0 k hk
  refine ⟨hsource, ?_⟩
  let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := (C.domain k).topology
  let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := (C.domain k).charted
  let _ : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := (C.domain k).smooth
  let _ : T2Space (MetricSourceDomain (I := I) Φ k) := (C.domain k).t2
  let _ : SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) := (C.domain k).sigmaCompact
  dsimp only
  intro x hx v
  have hcompact : IsCompact (metricSourceCompactSet (I := I) Φ k K) :=
    (C.domain k).compact_preimage K hK hsource
  have hpoint := derivNorm_le_sup (I := I) hcompact (a := 0) (p := 0) le_rfl
    (C.domain k).pullbackMetric (C.domain k).limitMetric (C.domain k).referenceMetric
    (x := x) hx
  have hsmall : metricDerivNorm (I := I) 0 (C.domain k).pullbackMetric
      (C.domain k).limitMetric (C.domain k).referenceMetric x ≤ epsilon / (n + 1) :=
    hpoint.trans hsup.le
  rw [hreference k] at hsmall
  have hcoef : n * metricDerivNorm (I := I) 0 (C.domain k).pullbackMetric
      (C.domain k).limitMetric (C.domain k).limitMetric x ≤ epsilon := by
    calc
      _ ≤ n * (epsilon / (n + 1)) := mul_le_mul_of_nonneg_left hsmall hn
      _ ≤ epsilon := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by linarith : 0 < n + 1)).2
        nlinarith [hepsilon.le]
  have hquad := metricQuadFormDiff_le_metricDerivNorm (I := I)
    (C.domain k).pullbackMetric (C.domain k).limitMetric (C.domain k).limitMetric x v
  have hnonneg : 0 ≤ (C.domain k).limitMetric.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((C.domain k).limitMetric.pos x v hv).le
  exact hquad.trans (mul_le_mul_of_nonneg_right hcoef hnonneg)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_pointed_ambient_quadratic_control
    (C : MetricConvergenceData (I := I) Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (K : Set L.M) (hK : IsCompact K) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → K ⊆ Φ.source k ∧
      (let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := (C.domain k).topology
       let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := (C.domain k).charted
       let _ : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := (C.domain k).smooth
       let _ : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
       let _ : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
       let _ : IsManifold I ∞ (X.obj (subseq k)).M := (X.obj (subseq k)).smooth
       ∀ x : MetricSourceDomain (I := I) Φ k, (x : L.M) ∈ K →
         ∀ v : TangentSpace I x,
           |(X.obj (subseq k)).metric.inner (Φ.map k (x : L.M))
               (mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k =>
                 Φ.map k (y : L.M)) x v)
               (mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k =>
                 Φ.map k (y : L.M)) x v) -
             L.metric.inner (x : L.M)
               (mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) x v)
               (mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) x v)| ≤
             epsilon * L.metric.inner (x : L.M)
               (mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) x v)
               (mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) x v)) := by
  obtain ⟨k0, hk0⟩ := exists_pointed_quadratic_control C hreference K hK epsilon hepsilon
  refine ⟨k0, fun k hk => ⟨(hk0 k hk).1, ?_⟩⟩
  let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := (C.domain k).topology
  let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := (C.domain k).charted
  let _ : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := (C.domain k).smooth
  let _ : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
  let _ : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
  let _ : IsManifold I ∞ (X.obj (subseq k)).M := (X.obj (subseq k)).smooth
  let _ : T2Space (X.obj (subseq k)).M := (X.obj (subseq k)).t2
  let _ : SigmaCompactSpace (X.obj (subseq k)).M := (X.obj (subseq k)).sigmaCompact
  dsimp only
  intro x hx v
  have h := (hk0 k hk).2 x hx v
  simpa only [(C.domain k).pullback_inner, (C.domain k).limit_inner] using h

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/QuadraticControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/AmbientQuadraticControl.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ} {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}

local instance fullAmbientControlTopology : TopologicalSpace L.M := L.topology
local instance fullAmbientControlCharted : ChartedSpace H L.M := L.charted
local instance fullAmbientControlSmooth : IsManifold I ∞ L.M := L.smooth
local instance fullAmbientControlT2 : T2Space L.M := L.t2
local instance fullAmbientControlSigmaCompact : SigmaCompactSpace L.M := L.sigmaCompact

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [I.Boundaryless] in
theorem metricSource_inclusion_mfderiv_injective
    (k : ℕ) (D : MetricSourceData (I := I) Φ k) :
    let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := D.topology
    let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := D.charted
    ∀ x : MetricSourceDomain (I := I) Φ k,
      Function.Injective
        (mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) x) := by
  let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := D.topology
  let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := D.charted
  let _ : IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := D.smooth
  dsimp only
  intro x
  let A := mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) x
  have hzero (v : TangentSpace I x) (hv : A v = 0) : v = 0 := by
    by_contra hne
    have hpos := D.limitMetric.pos x v hne
    have hinner := D.limit_inner x v v
    change D.limitMetric.inner x v v = L.metric.inner (x : L.M) (A v) (A v) at hinner
    rw [hv] at hinner
    have hvanish : D.limitMetric.inner x v v = 0 := by simpa using hinner
    linarith
  intro v w hvw
  apply sub_eq_zero.mp
  apply hzero (v - w)
  rw [map_sub, hvw, sub_self]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] in
theorem metricSource_inclusion_mfderiv_surjective
    (k : ℕ) (D : MetricSourceData (I := I) Φ k) :
    let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := D.topology
    let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := D.charted
    ∀ x : MetricSourceDomain (I := I) Φ k,
      Function.Surjective
        (mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) x) := by
  let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := D.topology
  let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := D.charted
  dsimp only
  intro x
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  let _ : FiniteDimensional ℝ (TangentSpace I (x : L.M)) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rfl : Module.finrank ℝ (TangentSpace I x) =
      Module.finrank ℝ (TangentSpace I (x : L.M)))
    (f := (mfderiv I I
      (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) x).toLinearMap)).1
    (metricSource_inclusion_mfderiv_injective k D x)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
theorem metricSource_inclusion_mdifferentiableAt
    (k : ℕ) (D : MetricSourceData (I := I) Φ k) :
    let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := D.topology
    let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := D.charted
    ∀ x : MetricSourceDomain (I := I) Φ k,
      MDifferentiableAt I I
        (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) x := by
  let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := D.topology
  let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := D.charted
  dsimp only
  intro x
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  let _ : Nontrivial (TangentSpace I x) := inferInstanceAs (Nontrivial E)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  by_contra hnot
  have hzero := mfderiv_zero_of_not_mdifferentiableAt hnot
  apply hv
  apply metricSource_inclusion_mfderiv_injective k D x
  simp only [hzero, zero_apply]

omit [I.Boundaryless] in
theorem exists_pointed_full_ambient_quadratic_control
    (C : MetricConvergenceData (I := I) Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (K : Set L.M) (hK : IsCompact K) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → K ⊆ Φ.source k ∧
      (let _ : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
       let _ : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
       ∀ x : L.M, x ∈ K → ∀ v : TangentSpace I x,
         |(X.obj (subseq k)).metric.inner (Φ.map k x)
             (mfderiv I I (Φ.map k) x v) (mfderiv I I (Φ.map k) x v) -
           L.metric.inner x v v| ≤ epsilon * L.metric.inner x v v) := by
  obtain ⟨k0, hk0⟩ := exists_pointed_ambient_quadratic_control
    C hreference K hK epsilon hepsilon
  refine ⟨k0, fun k hk => ⟨(hk0 k hk).1, ?_⟩⟩
  let _ : TopologicalSpace (MetricSourceDomain (I := I) Φ k) := (C.domain k).topology
  let _ : ChartedSpace H (MetricSourceDomain (I := I) Φ k) := (C.domain k).charted
  let _ : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
  let _ : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
  dsimp only
  intro x hx v
  let z : MetricSourceDomain (I := I) Φ k := ⟨x, (hk0 k hk).1 hx⟩
  obtain ⟨w, hw⟩ := metricSource_inclusion_mfderiv_surjective k (C.domain k) z v
  have hIncl := metricSource_inclusion_mdifferentiableAt k (C.domain k) z
  have hMap : MDifferentiableAt I I (Φ.map k) x :=
    (Φ.partialDiffeomorph k).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) ((hk0 k hk).1 hx)
  have hchain : mfderiv I I
      (fun y : MetricSourceDomain (I := I) Φ k => Φ.map k (y : L.M)) z w =
      mfderiv I I (Φ.map k) x v := by
    calc
      _ = mfderiv I I (Φ.map k) x
          (mfderiv I I (fun y : MetricSourceDomain (I := I) Φ k => (y : L.M)) z w) :=
        mfderiv_comp_apply z hMap hIncl w
      _ = _ := by rw [hw]
  have h := (hk0 k hk).2 z hx w
  rw [hchain, hw] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

noncomputable section
namespace DifferentialGeometry.CheegerGromovCompactness
open Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ} {Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private theorem tendsto_pullback_inner_self
    [NeZero (Module.finrank ℝ E)]
    (C : MetricConvergenceData Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (x : L.M) (v : TangentSpace I x) :
    Tendsto (fun k => (X.obj (subseq k)).metric.inner (Φ.map k x)
      (mfderiv I I (Φ.map k) x v) (mfderiv I I (Φ.map k) x v)) atTop
        (𝓝 (L.metric.inner x v v)) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hv : 0 ≤ L.metric.inner x v v := by
    by_cases h : v = 0
    · simp only [h, map_zero, le_refl]
    · exact (L.metric.pos x v h).le
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  obtain ⟨N, hN⟩ :=
    PDE.RicciFlow.Perelman.KappaSolutions.exists_pointed_full_ambient_quadratic_control
      C hreference {x} isCompact_singleton (epsilon / (L.metric.inner x v v + 1))
        (div_pos hepsilon (by linarith))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  refine ((hN n hn).2 x (mem_singleton x) v).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < L.metric.inner x v v + 1)]
  nlinarith

theorem MetricConvergenceData.tendsto_pullback_inner
    (C : MetricConvergenceData Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (x : L.M) (v w : TangentSpace I x) :
    Tendsto (fun k => (X.obj (subseq k)).metric.inner (Φ.map k x)
      (mfderiv I I (Φ.map k) x v) (mfderiv I I (Φ.map k) x w)) atTop
        (𝓝 (L.metric.inner x v w)) := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hsub := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hn
    let _ : Subsingleton (TangentSpace I x) := hsub
    have hv : v = 0 := Subsingleton.elim _ _
    have hw : w = 0 := Subsingleton.elim _ _
    simp only [hv, hw, map_zero]
    exact tendsto_const_nhds
  · let _ : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    have h := (((tendsto_pullback_inner_self C hreference x (v + w)).sub
      (tendsto_pullback_inner_self C hreference x v)).sub
      (tendsto_pullback_inner_self C hreference x w)).div_const 2
    have heq (k : ℕ) :
        ((X.obj (subseq k)).metric.inner (Φ.map k x)
          (mfderiv I I (Φ.map k) x (v + w)) (mfderiv I I (Φ.map k) x (v + w)) -
          (X.obj (subseq k)).metric.inner (Φ.map k x)
            (mfderiv I I (Φ.map k) x v) (mfderiv I I (Φ.map k) x v) -
          (X.obj (subseq k)).metric.inner (Φ.map k x)
            (mfderiv I I (Φ.map k) x w) (mfderiv I I (Φ.map k) x w)) / 2 =
          (X.obj (subseq k)).metric.inner (Φ.map k x)
            (mfderiv I I (Φ.map k) x v) (mfderiv I I (Φ.map k) x w) := by
      rw [map_add, metric_add_self]
      ring
    have heqlim : (L.metric.inner x (v + w) (v + w) -
        L.metric.inner x v v - L.metric.inner x w w) / 2 = L.metric.inner x v w := by
      rw [metric_add_self]
      ring
    simpa only [heq, heqlim] using h
end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/AmbientQuadraticControl.lean ======
