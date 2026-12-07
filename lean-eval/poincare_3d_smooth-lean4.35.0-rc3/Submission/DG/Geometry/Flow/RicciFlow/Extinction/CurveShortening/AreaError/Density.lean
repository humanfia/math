-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Family/OpenSubtypeCoefficients.lean, DifferentialGeometry/Geometry/Curve/NormalVelocityErrorDensity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Density.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
import Submission.DG.Geometry.Geodesic.Chart.OpenSubtype
import Submission.DG.Topology.Manifold.OpenSubtypeModel
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Submission.DG.Topology.UniformConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ChartEquation
import Submission.DG.Geometry.Submanifold.SecondFundamentalForm.Pointwise

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/OpenSubtypeCoefficients.lean ======
section


noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem localFrame_opens_model (U : TopologicalSpace.Opens F) (a z : U)
    (i : Fin (Module.finrank ℝ F)) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) a).localFrame
      (Module.finBasis ℝ F) i z = Module.finBasis ℝ F i := by
  have hz : z ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) a).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓘(ℝ, F)),
      DifferentialGeometry.extChartAt_opens_source]
    trivial
  rw [(trivializationAt F (TangentSpace 𝓘(ℝ, F)) a).localFrame_apply_of_mem_baseSet
    (Module.finBasis ℝ F) hz]
  rw [Trivialization.basisAt, Module.Basis.map_apply]
  change ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) a).linearEquivAt ℝ z hz).symm
      (Module.finBasis ℝ F i) = _
  have h := congrArg (fun L : F →L[ℝ] F => L (Module.finBasis ℝ F i))
    (DifferentialGeometry.symmL_opens_model U a z)
  rw [Trivialization.linearEquivAt_symm_apply]
  exact (Trivialization.symmL_apply (R := ℝ) _ hz _).symm.trans h

theorem inner_opens_continuousAt
    {U : TopologicalSpace.Opens F} {D : RealTimeInterval}
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U}
    (hG : MetricFamilySmoothOn D G) {q : ℝ × U} (hq : q.1 ∈ D.regular) :
    ContinuousAt (show ℝ × U → F →L[ℝ] F →L[ℝ] ℝ from fun p => (G p.1).inner p.2) q := by
  classical
  let e := trivializationAt F (TangentSpace 𝓘(ℝ, F)) q.2
  let b := Module.finBasis ℝ F
  have hframe : IsLocalFrameOn 𝓘(ℝ, F) F ∞ (e.localFrame b) e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, F) ∞ b
  have hnb : (D.regular ×ˢ e.baseSet : Set (ℝ × U)) ∈ 𝓝 q :=
    prod_mem_nhds (D.regular_isOpen.mem_nhds hq)
      (e.open_baseSet.mem_nhds (by simp [e]))
  have hc (i j : Fin (Module.finrank ℝ F)) :
      ContinuousAt (fun p : ℝ × U => (G p.1).inner p.2 (b i) (b j)) q := by
    have h := ((hG.frameCompSmooth (e.localFrame b) hframe i j).continuousOn).continuousAt hnb
    simpa only [e, b, localFrame_opens_model] using h
  apply continuousAt_clm_apply.mpr
  intro v
  apply continuousAt_clm_apply.mpr
  intro w
  have hs : ContinuousAt (fun p : ℝ × U =>
      ∑ i, ∑ j, b.repr v i * b.repr w j * (G p.1).inner p.2 (b i) (b j)) q :=
    tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      continuousAt_const.mul (hc i j)
  apply hs.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro p
  let A : F →L[ℝ] F →L[ℝ] ℝ := (G p.1).inner p.2
  have hbase (i j : Fin (Module.finrank ℝ F)) :
      A (b i) (b j) = (G p.1).inner p.2 (b i) (b j) := by rfl
  change A v w = _
  calc
    A v w = A (∑ i, b.repr v i • b i) (∑ j, b.repr w j • b j) := by
      rw [b.sum_repr, b.sum_repr]
    _ = ∑ i, ∑ j, (b.repr v i * b.repr w j) *
        (G p.1).inner p.2 (b i) (b j) := by
      simp only [map_sum, map_smul, sum_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum, hbase]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring

theorem inner_opens_continuousOn
    {U : TopologicalSpace.Opens F} {D : RealTimeInterval}
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U}
    (hG : MetricFamilySmoothOn D G) :
    ContinuousOn (show ℝ × U → F →L[ℝ] F →L[ℝ] ℝ from fun p => (G p.1).inner p.2)
      (D.regular ×ˢ Set.univ) :=
  fun _ hp => (inner_opens_continuousAt hG hp.1).continuousWithinAt

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic

theorem chartChristoffelContraction_opens_continuousAt
    {U : TopologicalSpace.Opens F} {D : RealTimeInterval}
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U}
    (hG : MetricFamilySmoothOn D G) {q : ℝ × U × F} (hq : q.1 ∈ D.regular) :
    ContinuousAt (fun p : ℝ × U × F =>
      chartChristoffelContraction (G p.1) p.2.1 p.2.2 p.2.2 (p.2.1 : F)) q := by
  classical
  let a := q.2.1
  have hbase : Continuous (fun p : ℝ × U × F => (p.1, (p.2.1 : F))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hc (i j k : Fin (Module.finrank ℝ F)) :
      ContinuousAt (fun p : ℝ × U × F => chartChristoffel (G p.1) a i j k (p.2.1 : F)) q := by
    have h : ContinuousOn
        (fun p : ℝ × F => chartChristoffel (G p.1) a i j k p.2)
        (D.regular ×ˢ interior (extChartAt 𝓘(ℝ, F) a).target) :=
      MetricFamilySmoothOn.chartChristoffelOnE_continuousOn
        (I := 𝓘(ℝ, F)) (M := U) (g_fam := G) hG (J := D.regular)
        (fun _ h => h) D.regular_isOpen.uniqueDiffOn a i j k
    have hat : ContinuousAt
        (fun p : ℝ × F => chartChristoffel (G p.1) a i j k p.2) (q.1, (q.2.1 : F)) :=
      h.continuousAt ((D.regular_isOpen.prod isOpen_interior).mem_nhds
        ⟨hq, DifferentialGeometry.mem_interior_extChartAt_opens_target U a q.2.1⟩)
    exact ContinuousAt.comp (f := fun p : ℝ × U × F => (p.1, (p.2.1 : F)))
      (x := q) hat hbase.continuousAt
  have hp (i : Fin (Module.finrank ℝ F)) :
      ContinuousAt (fun p : ℝ × U × F => chartCoord (E := F) i p.2.2) q :=
    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis F).coord i).toContinuousLinearMap.continuous.continuousAt.comp
      (continuous_snd.comp continuous_snd).continuousAt
  change ContinuousAt (fun p : ℝ × U × F =>
    chartChristoffelContraction (G p.1) a p.2.2 p.2.2 (p.2.1 : F)) q
  unfold chartChristoffelContraction
  exact tendsto_finsetSum Finset.univ fun k _ =>
    (tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => ((hc i j k).mul (hp i)).mul (hp j)).smul
        (continuousAt_const)

theorem chartChristoffelContraction_opens_continuousOn
    {U : TopologicalSpace.Opens F} {D : RealTimeInterval}
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U}
    (hG : MetricFamilySmoothOn D G) :
    ContinuousOn (fun p : ℝ × U × F =>
      chartChristoffelContraction (G p.1) p.2.1 p.2.2 p.2.2 (p.2.1 : F))
      (D.regular ×ˢ Set.univ) :=
  fun _ hp => (chartChristoffelContraction_opens_continuousAt hG hp.1).continuousWithinAt

end DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/OpenSubtypeCoefficients.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curve/NormalVelocityErrorDensity.lean ======
section


noncomputable section
open Set
open scoped Topology
namespace DifferentialGeometry.Geometry.Curve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normalVelocityErrorDensity
    (q : (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E) : ℝ :=
  let G := q.1
  let X := q.2.1
  let A := q.2.2.1
  let V := q.2.2.2
  let σ := G X X
  let H := σ⁻¹ • A - (σ⁻¹ ^ 2 * G A X) • X
  let W := V - H
  let N := W - (σ⁻¹ * G W X) • X
  Real.sqrt (G N N) * Real.sqrt (G X X)

theorem normalVelocityErrorDensity_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (G' : F →L[ℝ] F →L[ℝ] ℝ) (L : E →ₗ[ℝ] F)
    (hG : ∀ X Y, G' (L X) (L Y) = G X Y) (X A V : E) :
    normalVelocityErrorDensity (G', L X, L A, L V) =
      normalVelocityErrorDensity (G, X, A, V) := by
  simp only [normalVelocityErrorDensity, hG, ← L.map_smul, ← L.map_sub]


theorem normalVelocityErrorDensity_continuousAt
    (q : (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E)
    (hσ : q.1 q.2.1 q.2.1 ≠ 0) :
    ContinuousAt normalVelocityErrorDensity q := by
  unfold normalVelocityErrorDensity
  dsimp only
  have hG : ContinuousAt (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E => p.1) q :=
    continuousAt_fst
  have hX : ContinuousAt (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E => p.2.1) q :=
    continuousAt_fst.comp continuousAt_snd
  have hA : ContinuousAt (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E => p.2.2.1) q :=
    continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)
  have hV : ContinuousAt (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E => p.2.2.2) q :=
    continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)
  have hσ' : ContinuousAt
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E => p.1 p.2.1 p.2.1) q :=
    (hG.clm_apply hX).clm_apply hX
  have hi : ContinuousAt
      (fun p : (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E => (p.1 p.2.1 p.2.1)⁻¹) q :=
    hσ'.inv₀ hσ
  fun_prop

theorem normalVelocityErrorDensity_continuousOn :
    ContinuousOn (normalVelocityErrorDensity (E := E))
      {q | q.1 q.2.1 q.2.1 ≠ 0} :=
  fun q hq => (normalVelocityErrorDensity_continuousAt q hq).continuousWithinAt

theorem normalVelocityErrorDensity_tendstoUniformlyOn
    {α ι : Type*} {l : Filter ι} {s : Set α}
    {F : ι → α → (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E}
    {f : α → (E →L[ℝ] E →L[ℝ] ℝ) × E × E × E}
    {K : Set ((E →L[ℝ] E →L[ℝ] ℝ) × E × E × E)}
    (hK : IsCompact K) (hσ : ∀ q ∈ K, q.1 q.2.1 q.2.1 ≠ 0)
    (hF : ∀ᶠ i in l, MapsTo (F i) s K) (hf : MapsTo f s K)
    (hconv : TendstoUniformlyOn F f l s) :
    TendstoUniformlyOn (fun i x => normalVelocityErrorDensity (F i x))
      (fun x => normalVelocityErrorDensity (f x)) l s := by
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hF hf
    (hK.uniformContinuousOn_of_continuous
      (normalVelocityErrorDensity_continuousOn.mono hσ)) hconv

end DifferentialGeometry.Geometry.Curve

end

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curve

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {U : TopologicalSpace.Opens F}

def covariantCurveJet (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U)
    (q : ℝ × U × F × F × F) : (F →L[ℝ] F →L[ℝ] ℝ) × F × F × F :=
  ((G q.1).inner q.2.1, q.2.2.1,
    q.2.2.2.1 + chartChristoffelContraction (G q.1) q.2.1 q.2.2.1 q.2.2.1 (q.2.1 : F),
    q.2.2.2.2)

theorem covariantCurveJet_continuousAt
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U}
    (hG : MetricFamilySmoothOn D G) {q : ℝ × U × F × F × F}
    (hq : q.1 ∈ D.regular) : ContinuousAt (covariantCurveJet G) q := by
  have hz : ContinuousAt (fun p : ℝ × U × F × F × F => (p.1, p.2.1)) q :=
    continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
  have hX : ContinuousAt (fun p : ℝ × U × F × F × F => p.2.2.1) q :=
    continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)
  have hxx : ContinuousAt (fun p : ℝ × U × F × F × F => p.2.2.2.1) q :=
    continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd))
  have hV : ContinuousAt (fun p : ℝ × U × F × F × F => p.2.2.2.2) q :=
    continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd))
  have hmetric : ContinuousAt (show (ℝ × U × F × F × F) → F →L[ℝ] F →L[ℝ] ℝ from
      fun p => (G p.1).inner p.2.1) q :=
    ContinuousAt.comp (f := fun p : ℝ × U × F × F × F => (p.1, p.2.1))
      (x := q) (hG.inner_opens_continuousAt (q := (q.1, q.2.1)) hq) hz
  have hΓ : ContinuousAt (fun p : ℝ × U × F × F × F =>
      chartChristoffelContraction (G p.1) p.2.1 p.2.2.1 p.2.2.1 (p.2.1 : F)) q :=
    ContinuousAt.comp (f := fun p : ℝ × U × F × F × F => (p.1, p.2.1, p.2.2.1))
      (x := q) (hG.chartChristoffelContraction_opens_continuousAt
        (q := (q.1, q.2.1, q.2.2.1)) hq)
      (continuousAt_fst.prodMk ((continuousAt_fst.comp continuousAt_snd).prodMk hX))
  exact hmetric.prodMk (hX.prodMk ((hxx.add hΓ).prodMk hV))

theorem normalVelocityErrorDensity_covariantCurveJet_continuousAt
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U}
    (hG : MetricFamilySmoothOn D G) {q : ℝ × U × F × F × F}
    (hq : q.1 ∈ D.regular) (hX : q.2.2.1 ≠ 0) :
    ContinuousAt (fun p => normalVelocityErrorDensity (covariantCurveJet G p)) q := by
  exact (normalVelocityErrorDensity_continuousAt (covariantCurveJet G q)
    (ne_of_gt ((G q.1).pos q.2.1 q.2.2.1 hX))).comp
      (covariantCurveJet_continuousAt hG hq)

theorem normalVelocityErrorDensity_covariantCurveJet_tendstoUniformlyOn
    {α ι : Type*} [TopologicalSpace α] {l : Filter ι} {K : Set α}
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U}
    {J : ι → α → ℝ × U × F × F × F} {j : α → ℝ × U × F × F × F}
    (hG : MetricFamilySmoothOn D G) (hK : IsCompact K)
    (hj : ContinuousOn j K) (hreg : ∀ x ∈ K, (j x).1 ∈ D.regular)
    (hX : ∀ x ∈ K, (j x).2.2.1 ≠ 0) (hconv : TendstoUniformlyOn J j l K) :
    TendstoUniformlyOn (fun i x => normalVelocityErrorDensity (covariantCurveJet G (J i x)))
      (fun x => normalVelocityErrorDensity (covariantCurveJet G (j x))) l K := by
  let _ : LocallyCompactSpace F := inferInstance
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let V : Set (ℝ × U × F × F × F) := {q | q.1 ∈ D.regular ∧ q.2.2.1 ≠ 0}
  have hV : IsOpen V :=
    (D.regular_isOpen.preimage continuous_fst).inter
      (isOpen_ne_fun (continuous_fst.comp (continuous_snd.comp continuous_snd)) continuous_const)
  have hjV : MapsTo j K V := fun x hx => ⟨hreg x hx, hX x hx⟩
  obtain ⟨L, hL, hLV, hjL, hJL⟩ :=
    hconv.exists_isCompact_eventually_mapsTo_of_isCompact hK hj hV hjV
  have hΦ : ContinuousOn (fun q => normalVelocityErrorDensity (covariantCurveJet G q)) L :=
    fun q hq => (normalVelocityErrorDensity_covariantCurveJet_continuousAt hG
      (hLV hq).1 (hLV hq).2).continuousWithinAt
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hJL
    (fun x hx => interior_subset (hjL hx))
    (hL.uniformContinuousOn_of_continuous hΦ) hconv

end DifferentialGeometry.Geometry.Curve

end
end
-- ====== end DifferentialGeometry/Geometry/Curve/NormalVelocityErrorDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Density.lean ======
section


noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curve
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem areaError_integrand_eq_normalVelocityErrorDensity
    (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (x t : ℝ)
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun y => c.lift y t) x) :
    Real.sqrt (c.normSq g (c.normalVelocityError g J) x t) * c.speed g x t =
      normalVelocityErrorDensity
        ((g t).inner (c.lift x t), c.X x t, c.Dx g c.X x t, c.velocity J x t) := by
  have hnonneg : 0 ≤ (g t).inner (c.lift x t) (c.X x t) (c.X x t) :=
    DifferentialGeometry.metric_inner_self_nonneg (g t) _ _
  have hs : c.speed g x t ^ 2 =
      (g t).inner (c.lift x t) (c.X x t) (c.X x t) := Real.sq_sqrt hnonneg
  have hK := curvatureVector_eq_speed_inv_sq_Dx_sub_tangent g c x t hc
  have hK' : c.curvatureVector g x t =
      ((g t).inner (c.lift x t) (c.X x t) (c.X x t))⁻¹ • c.Dx g c.X x t -
        (((g t).inner (c.lift x t) (c.X x t) (c.X x t))⁻¹ ^ 2 *
          (g t).inner (c.lift x t) (c.Dx g c.X x t) (c.X x t)) • c.X x t := by
    rw [hK, zpow_neg, zpow_ofNat, hs]
    congr 1
    congr 1
    rw [(g t).symm (c.lift x t) (c.X x t) (c.Dx g c.X x t)]
    rw [show c.speed g x t ^ 4 = (c.speed g x t ^ 2) ^ 2 by ring, hs]
    rw [div_eq_mul_inv, inv_pow, mul_comm]
  have hN : c.normalVelocityError g J x t =
      (c.velocity J x t - c.curvatureVector g x t) -
        (((g t).inner (c.lift x t) (c.X x t) (c.X x t))⁻¹ *
          (g t).inner (c.lift x t) (c.velocity J x t - c.curvatureVector g x t)
            (c.X x t)) • c.X x t := by
    unfold normalVelocityError unitTangent
    simp only [map_smul, smul_eq_mul, smul_smul]
    rw [← hs, ← inv_pow]
    congr 1
    congr 1
    ring
  unfold normalVelocityErrorDensity
  dsimp only
  rw [normSq, hN, hK']
  rfl

theorem areaError_eq_integral_normalVelocityErrorDensity
    (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (t : ℝ)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I 2 (fun y => c.lift y t)) :
    c.areaError g J t = ∫ x in (0 : ℝ)..1,
      normalVelocityErrorDensity
        ((g t).inner (c.lift x t), c.X x t, c.Dx g c.X x t, c.velocity J x t) := by
  unfold areaError integral
  exact intervalIntegral.integral_congr fun x _ =>
    areaError_integrand_eq_normalVelocityErrorDensity c g J x t (hc x)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curve
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {U : TopologicalSpace.Opens F}

omit [FiniteDimensional ℝ F] in
theorem X_opens_eq_deriv (c : CurveMap U) (x t : ℝ) :
    c.X (I := 𝓘(ℝ, F)) x t = deriv (fun y => (c.lift y t : F)) x := by
  have h := DifferentialGeometry.mfderiv_subtypeVal_comp (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, F))
    (fun y => c.lift y t) x
  have he := congrArg (fun L : ℝ →L[ℝ] F => L (1 : ℝ)) h
  change @Eq F _ _ at he ⊢
  rw [mfderiv_eq_fderiv] at he
  exact he.symm

omit [FiniteDimensional ℝ F] in
theorem velocity_opens_eq_derivWithin (c : CurveMap U) (J : Set ℝ) (x t : ℝ)
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (c.lift x) J t)
    (hJ : UniqueDiffWithinAt ℝ J t) :
    c.velocity (I := 𝓘(ℝ, F)) J x t = derivWithin (fun y => (c.lift x y : F)) J t := by
  have h := mfderiv_comp_mfderivWithin t
    ((contMDiff_subtype_val (I := 𝓘(ℝ, F)) (U := U) (n := ∞)).mdifferentiableAt (by simp)) hc
    hJ.uniqueMDiffWithinAt
  have he := congrArg (fun L : ℝ →L[ℝ] F => L (1 : ℝ)) h
  change @Eq F _ _ at he ⊢
  change (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun y => (c.lift x y : F)) J t) 1 =
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) (c.lift x t)
      ((mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (c.lift x) J t) 1) at he
  rw [DifferentialGeometry.mfderiv_subtype_val_apply] at he
  rw [mfderivWithin_eq_fderivWithin] at he
  exact he.symm

theorem Dx_X_opens_eq_deriv_deriv_add (c : CurveMap U)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U) (x t : ℝ)
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 (fun y => c.lift y t) x) :
    c.Dx g c.X x t = deriv (deriv (fun y => (c.lift y t : F))) x +
      chartChristoffelContraction (g t) (c.lift x t)
        (deriv (fun y => (c.lift y t : F)) x)
        (deriv (fun y => (c.lift y t : F)) x) (c.lift x t) := by
  have h := covariantAcceleration_modelCoord_of_contMDiffAt (g t) (fun y => c.lift y t) x hc
  have hchart : chartCurve (I := 𝓘(ℝ, F)) (c.lift x t) (fun y => c.lift y t) =
      fun y => (c.lift y t : F) := rfl
  rw [hchart] at h
  change @Eq F (c.Dx g c.X x t)
    (deriv (deriv (fun y => (c.lift y t : F))) x +
      chartChristoffelContraction (g t) (c.lift x t)
        (deriv (fun y => (c.lift y t : F)) x)
        (deriv (fun y => (c.lift y t : F)) x) (c.lift x t))
  simpa only [tangentSpaceModelContinuousLinearEquiv_apply, DifferentialGeometry.extChartAt_opens_apply,
    Dx, X, covariantAcceleration_def] using h

theorem areaError_integrand_opens_eq_normalVelocityErrorDensity
    (c : CurveMap U) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U) (J : Set ℝ) (x t : ℝ)
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 2 (fun y => c.lift y t) x)
    (hv : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (c.lift x) J t)
    (hJ : UniqueDiffWithinAt ℝ J t) :
    Real.sqrt (c.normSq g (c.normalVelocityError g J) x t) * c.speed g x t =
      normalVelocityErrorDensity
        ((g t).inner (c.lift x t), deriv (fun y => (c.lift y t : F)) x,
          deriv (deriv (fun y => (c.lift y t : F))) x +
            chartChristoffelContraction (g t) (c.lift x t)
              (deriv (fun y => (c.lift y t : F)) x)
              (deriv (fun y => (c.lift y t : F)) x) (c.lift x t),
          derivWithin (fun y => (c.lift x y : F)) J t) := by
  rw [areaError_integrand_eq_normalVelocityErrorDensity c g J x t hc,
    X_opens_eq_deriv c x t,
    Dx_X_opens_eq_deriv_deriv_add c g x t hc,
    velocity_opens_eq_derivWithin c J x t hv hJ]
  rfl

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Density.lean ======
