-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Volume/Intrinsic/Ratio.lean, DifferentialGeometry/Geometry/Comparison/Volume/Segment/Polar/Pole.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Volume.Bishop.Intrinsic
import Submission.DG.Geometry.Metric.OrthogonalComplement
import Submission.DG.Geometry.Comparison.Variation.NoConjugatePoints.MinimizingSegment
import Submission.DG.Geometry.Exponential.NormalCoordinates.Framed

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Intrinsic/Ratio.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace VolumeComparison

open CovariantDerivativeAlong
open Exponential
open Geodesic
open Variation
open BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [riemannianBundle : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [pseudoEMetricSpace : PseudoEMetricSpace M]
  [riemannianManifold : IsRiemannianManifold I M]
  [completeSpaceM : CompleteSpace M]
  [continuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [CompleteSpace E] in
theorem intrinsicCross_anti
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      LinearIndependent Real v ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      ∀ s t, s ∈ Set.Ioo (0 : Real) b → t ∈ Set.Ioo (0 : Real) b → s ≤ t →
        curveDensity (I := I) g γ V t *
            hyperbolicDensity (q * ell) (Module.finrank Real E - 1) s ≤
          curveDensity (I := I) g γ V s *
            hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t := by
  obtain ⟨v, hv, hperp, hanti⟩ :=
    exists_intrRatio (I := I) g hEnorm p u q b hq hd hu hno hRic
  refine ⟨v, hv, hperp, ?_⟩
  intro γ V ell s t hs ht hst
  have hqell : 0 ≤ q * ell := mul_nonneg hq (Real.sqrt_nonneg _)
  have hps : 0 < hyperbolicDensity (q * ell) (Module.finrank Real E - 1) s :=
    hyperbolicDensity_pos hqell hs.1
  have hpt : 0 < hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t :=
    hyperbolicDensity_pos hqell ht.1
  have hR : curveDensity (I := I) g γ V t /
        hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t ≤
      curveDensity (I := I) g γ V s /
        hyperbolicDensity (q * ell) (Module.finrank Real E - 1) s :=
    hanti hs ht hst
  rw [div_le_div_iff₀ hpt hps] at hR
  exact hR

omit riemannianBundle
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [CompleteSpace E]
  [I.Boundaryless]
  [T2Space M]
  [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  pseudoEMetricSpace
  riemannianManifold
  completeSpaceM
  continuousRiemannianBundle in
theorem densUB_of_pole
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : Real → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) {q' : Real} {d : ℕ} {b N : Real}
    (hq' : 0 ≤ q')
    (hanti : AntitoneOn
      (fun t => curveDensity (I := I) g γ V t / hyperbolicDensity q' d t)
      (Set.Ioo (0 : Real) b))
    (hcap : ∀ᶠ t in 𝓝[>] (0 : Real),
      curveDensity (I := I) g γ V t / hyperbolicDensity q' d t ≤ N) :
    ∀ t ∈ Set.Ioo (0 : Real) b,
      curveDensity (I := I) g γ V t ≤ N * hyperbolicDensity q' d t := by
  intro t ht
  have hev : ∀ᶠ s in 𝓝[>] (0 : Real),
      curveDensity (I := I) g γ V s / hyperbolicDensity q' d s ≤ N ∧
        s ∈ Set.Ioo (0 : Real) t := by
    filter_upwards [hcap, Ioo_mem_nhdsGT ht.1] with s hsN hsIoo
    exact ⟨hsN, hsIoo⟩
  obtain ⟨s, hsN, hs⟩ := hev.exists
  have hsb : s ∈ Set.Ioo (0 : Real) b := ⟨hs.1, hs.2.trans ht.2⟩
  have hRt : curveDensity (I := I) g γ V t / hyperbolicDensity q' d t ≤ N :=
    le_trans (hanti hsb ht hs.2.le) hsN
  have hpt : 0 < hyperbolicDensity q' d t := hyperbolicDensity_pos hq' ht.1
  rwa [div_le_iff₀ hpt] at hRt


private lemma hyperbolicSn_ge_id {q : Real} (hq : 0 ≤ q) {t : Real} (ht : 0 ≤ t) :
    t ≤ hyperbolicSn q t := by
  by_cases hq0 : q = 0
  · simp [hyperbolicSn, hq0]
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    rw [hyperbolicSn, ite_eq_right hq0, le_div_iff₀ hqpos]
    calc t * q = q * t := mul_comm _ _
      _ ≤ Real.sinh (q * t) := Real.self_le_sinh_iff.mpr (mul_nonneg hq ht)

private lemma hyperbolicDens_ge_pow {q : Real} (hq : 0 ≤ q) {d : ℕ} {t : Real}
    (ht : 0 ≤ t) : t ^ d ≤ hyperbolicDensity q d t := by
  rw [hyperbolicDensity]
  exact pow_le_pow_left₀ ht (hyperbolicSn_ge_id hq ht) d

private theorem intrinsicPoleCap
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q : Real) (hq : 0 ≤ q)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I p)
    (hv : LinearIndependent Real v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hu : 0 < g.inner p u u) :
    ∃ N : Real, 0 < N ∧ ∀ᶠ t in 𝓝[>] (0 : Real),
      curveDensity (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) t /
        hyperbolicDensity (q * Real.sqrt (g.inner p u u))
          (Module.finrank Real E - 1) t ≤ N := by
  classical
  obtain ⟨B, hBnone, hBsome⟩ := exists_perp_basis (I := I) g p u v hv hperp hu
  let ue : E := (u : E)
  set ell : Real := Real.sqrt (g.inner p u u) with hell_def
  have hqell : 0 ≤ q * ell := mul_nonneg hq (Real.sqrt_nonneg _)
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h] at hu
    simp at hu
  have hue_ne : ue ≠ 0 := hu_ne
  have hunorm : 0 < ‖ue‖ := norm_pos_iff.mpr hue_ne
  set b₀ : Real := expMapC2Radius (I := I) g p / ‖ue‖ with hb₀_def
  have hb₀ : 0 < b₀ :=
    div_pos (expMapC2Radius_pos (I := I) g p) hunorm
  have hrad : ∀ r ∈ Set.Ioo (0 : Real) b₀,
      ‖r • ue‖ < expMapC2Radius (I := I) g p := by
    intro r hr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, ← lt_div_iff₀ hunorm]
    exact hr.2
  have hsrc : Set.MapsTo (fun r : Real => r • ue) (Set.Ioo (0 : Real) b₀)
      (expMapDiffeo (I := I) g p).source := by
    intro r hr
    change r • ue ∈ (expMapDiffeo (I := I) g p).source
    exact mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p (hrad r hr)
  have hBperp : ∀ i, g.inner p ue (B (some i)) = 0 := by
    intro i
    rw [hBsome i]
    exact hperp i
  obtain ⟨c, hc, _hcval, hdensity⟩ :=
    normalDensity_curve (I := I) g p ue B hBnone hBperp hsrc hrad
  have hcontAt : ContinuousAt (normalChartDensity (I := I) g p) 0 := by
    have hcont : ContinuousOn (normalChartDensity (I := I) g p)
        (expMapDiffeo (I := I) g p).source := by
      simpa only [normalChartDensity] using
        paramDensity_contOn (I := I) g (expMapDiffeo (I := I) g p)
    exact hcont.continuousAt ((expMapDiffeo (I := I) g p).open_source.mem_nhds
      (zero_mem_expMapDiffeo_source (I := I) g p))
  have hncd0 : 0 < normalChartDensity (I := I) g p 0 := by
    simpa only [normalChartDensity] using
      paramDensity_pos (I := I) g (expMapDiffeo (I := I) g p)
        (zero_mem_expMapDiffeo_source (I := I) g p)
  set M₀ : Real := normalChartDensity (I := I) g p 0 + 1 with hM₀_def
  have hM₀pos : 0 < M₀ := by rw [hM₀_def]; linarith [hncd0]
  have htend : Tendsto (fun r : Real => r • ue)
      (𝓝[>] (0 : Real)) (𝓝 (0 : E)) := by
    have hcont : Continuous fun r : Real => r • ue :=
      continuous_id.smul continuous_const
    have hzero : Tendsto (fun r : Real => r • ue)
        (𝓝 (0 : Real)) (𝓝 (0 : E)) := by
      simpa using (hcont.continuousAt (x := (0 : Real))).tendsto
    exact hzero.mono_left inf_le_left
  have hncd_t : ∀ᶠ t in 𝓝[>] (0 : Real),
      normalChartDensity (I := I) g p (t • ue) < M₀ := by
    have hbnd : ∀ᶠ w in 𝓝 (0 : E),
        normalChartDensity (I := I) g p w < M₀ :=
      hcontAt (Iio_mem_nhds (show normalChartDensity (I := I) g p 0 < M₀ by
        rw [hM₀_def]; exact lt_add_one _))
    exact htend.eventually hbnd
  have hcurveEq : ∀ᶠ t in 𝓝[>] (0 : Real),
      curveDensity (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) t =
        curveDensity (I := I) g (radialCurve (I := I) g p ue)
          (fun i => radialJacobiField (I := I) g p ue (B (some i))) t := by
    have hcurve : ∀ᶠ t in 𝓝[>] (0 : Real),
        intrinsicGeodesic (I := I) g hEnorm p u t =
          radialCurve (I := I) g p ue t := by
      filter_upwards [intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p ue (0 : E)]
        with t ht using ht.1
    have hfields : ∀ᶠ t in 𝓝[>] (0 : Real), ∀ i,
        (intrinsicJacobi (I := I) g hEnorm p u (v i) t : E) =
          (radialJacobiField (I := I) g p ue (B (some i)) t : E) := by
      refine Filter.eventually_all.2 (fun i => ?_)
      filter_upwards [intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p ue (v i : E)]
        with t ht
      rw [hBsome i]
      exact ht.2
    filter_upwards [hcurve, hfields] with t hct hft
    have hgram :
        curveGram (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
            (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) t =
          curveGram (I := I) g (radialCurve (I := I) g p ue)
            (fun i => radialJacobiField (I := I) g p ue (B (some i))) t := by
      ext i j
      simp only [curveGram, Matrix.of_apply]
      rw [hct, hft i, hft j]
    simp only [curveDensity, hgram]
  refine ⟨M₀ / c, div_pos hM₀pos hc, ?_⟩
  have hwin : Set.Ioo (0 : Real) b₀ ∈ 𝓝[>] (0 : Real) :=
    Ioo_mem_nhdsGT hb₀
  filter_upwards [hncd_t, hcurveEq, self_mem_nhdsWithin, hwin]
    with t hncdt hcurvet htpos htwin
  have ht0 : 0 < t := htpos
  set CDr : Real := curveDensity (I := I) g (radialCurve (I := I) g p ue)
    (fun i => radialJacobiField (I := I) g p ue (B (some i))) t with hCDr_def
  have hdens_t : t ^ (Module.finrank Real E - 1) *
      normalChartDensity (I := I) g p (t • ue) = c * CDr := by
    have := hdensity t htwin
    rwa [Fintype.card_fin] at this
  have hHDpos : 0 < hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t :=
    hyperbolicDensity_pos hqell ht0
  have hHDge : t ^ (Module.finrank Real E - 1) ≤
      hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t :=
    hyperbolicDens_ge_pow hqell ht0.le
  rw [hcurvet, div_le_div_iff₀ hHDpos hc]
  have hCDrc : CDr * c = t ^ (Module.finrank Real E - 1) *
      normalChartDensity (I := I) g p (t • ue) := by
    rw [mul_comm CDr c, ← hdens_t]
  rw [hCDrc]
  calc t ^ (Module.finrank Real E - 1) *
        normalChartDensity (I := I) g p (t • ue)
      ≤ t ^ (Module.finrank Real E - 1) * M₀ :=
        mul_le_mul_of_nonneg_left hncdt.le (pow_nonneg ht0.le _)
    _ = M₀ * t ^ (Module.finrank Real E - 1) := by ring
    _ ≤ M₀ * hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t :=
        mul_le_mul_of_nonneg_left hHDge hM₀pos.le

theorem intrinsicDens_le_hyperbolic
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      LinearIndependent Real v ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      ∃ N : Real, 0 < N ∧ ∀ t ∈ Set.Ioo (0 : Real) b,
        curveDensity (I := I) g γ V t ≤
          N * hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t := by
  obtain ⟨v, hv, hperp, hanti⟩ :=
    exists_intrRatio (I := I) g hEnorm p u q b hq hd hu hno hRic
  refine ⟨v, hv, hperp, ?_⟩
  intro γ V ell
  obtain ⟨N, hN, hcap⟩ := intrinsicPoleCap (I := I) g hEnorm p u q hq v hv hperp hu
  exact ⟨N, hN,
    densUB_of_pole (I := I) g γ V (mul_nonneg hq (Real.sqrt_nonneg _)) hanti hcap⟩

omit [T2Space (TangentBundle I M)] [CompleteSpace E] in
theorem intrinsicNoConj_min
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} (v : TangentSpace I O)
    (hexp : expMapIntrinsic (I := I) g hEnorm O v = x)
    (hlen : Real.sqrt (g.inner O v v) = (riemannianEDist I O x).toReal)
    (hr : 0 < (riemannianEDist I O x).toReal)
    {s₀ : Real} (hs₀ : s₀ ∈ Set.Ioo (0 : Real) 1) :
    let z := intrinsicVelocityLift (I := I) g hEnorm O v s₀
    let uTail : TangentSpace I z.proj := (1 - s₀) • z.snd
    ∀ t ∈ Set.Ioo (0 : Real) 1,
      ¬ IsConjVec (I := I) g hEnorm z.proj
        ((t • uTail : TangentSpace I z.proj) : E) := by
  intro z uTail t ht
  exact tail_no_conj (I := I) g hEnorm v hexp hlen hr hs₀ t
    (Set.Ioo_subset_Ioc_self ht)

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Intrinsic/Ratio.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Segment/Polar/Pole.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Function Manifold Set Matrix
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace VolumeComparison

open CovariantDerivativeAlong
open Exponential
open Geodesic
open Variation
open BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma hyperbolicSn_div_tendsto (q : Real) :
    Tendsto (fun t => hyperbolicSn q t / t) (𝓝[>] (0 : Real)) (𝓝 1) := by
  have hzero : hyperbolicSn q 0 = 0 := by
    by_cases hq : q = 0 <;> simp [hyperbolicSn, hq]
  have hval : hyperbolicSnDeriv q 0 = 1 := by
    by_cases hq : q = 0 <;> simp [hyperbolicSnDeriv, hq]
  have hderiv : HasDerivAt (hyperbolicSn q) (hyperbolicSnDeriv q 0) 0 := hasDerivAt_hyperbolicSn q 0
  have hslope := (hasDerivAt_iff_tendsto_slope).mp hderiv
  rw [hval] at hslope
  have hfun : slope (hyperbolicSn q) 0 = fun t => hyperbolicSn q t / t := by
    funext t
    rw [slope_def_field, hzero, sub_zero, sub_zero]
  rw [hfun] at hslope
  exact hslope.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))

private lemma hyperbolicDensity_div_tendsto (q : Real) (d : ℕ) :
    Tendsto (fun t => hyperbolicDensity q d t / t ^ d) (𝓝[>] (0 : Real)) (𝓝 1) := by
  have hpow := (hyperbolicSn_div_tendsto q).pow d
  rw [one_pow] at hpow
  have hfun : (fun t : Real => hyperbolicDensity q d t / t ^ d)
      = fun t : Real => (hyperbolicSn q t / t) ^ d := by
    funext t
    simp only [hyperbolicDensity, div_pow]
  rw [hfun]
  exact hpow

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem curveDensity_pole
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto
      (fun t => curveDensity (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) t /
        t ^ (Module.finrank Real E - 1))
      (𝓝[>] (0 : Real)) (𝓝 1) := by
  classical
  let ιp : TangentSpace I p ≃L[Real] E :=
    tangentSpaceModelContinuousLinearEquiv (I := I) p
  let uE : E := ιp u
  let vE : Fin (Module.finrank Real E - 1) → E := fun i => ιp (v i)
  let C : Matrix (Fin (Module.finrank Real E))
      (Fin (Module.finrank Real E - 1)) Real :=
    fun k i => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (vE i) k
  let A : Real → Matrix (Fin (Module.finrank Real E - 1))
      (Fin (Module.finrank Real E - 1)) Real :=
    fun t => Cᵀ * normalGramMatrix (I := I) g p (t • uE) * C
  have hvE (i : Fin (Module.finrank Real E - 1)) :
      vE i = ∑ k, C k i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
    dsimp only [C, vE]
    exact ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr (ιp (v i))).symm
  have hv (i : Fin (Module.finrank Real E - 1)) :
      v i = ∑ k, C k i • ιp.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) := by
    apply ιp.injective
    simpa only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply] using hvE i
  have hG0 (k l : Fin (Module.finrank Real E)) :
      normalGramMatrix (I := I) g p (0 : E) k l =
        g.inner p (ιp.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k))
          (ιp.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l)) := by
    rw [normalGram_apply, expMapDiffeo_zero]
    change
      g.inner p
          (mfderiv 𝓘(Real, E) I (normalChartAt (I := I) g p).symm (0 : E)
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k))
          (mfderiv 𝓘(Real, E) I (normalChartAt (I := I) g p).symm (0 : E)
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l)) =
        g.inner p (ιp.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k))
          (ιp.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l))
    simpa only [ιp, tangentSpaceModelContinuousLinearEquiv_symm_apply] using
      normalChartAt_metric_pullback_at_origin (I := I) g p
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l)
  have hC0 :
      Cᵀ * normalGramMatrix (I := I) g p (0 : E) * C =
        (1 : Matrix (Fin (Module.finrank Real E - 1))
          (Fin (Module.finrank Real E - 1)) Real) := by
    have hbase0 :
        curveGram (I := I) g (fun _ : Real => p)
            (fun k (_ : Real) => ιp.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) 0 =
          normalGramMatrix (I := I) g p (0 : E) := by
      ext k l
      simpa only [curveGram, Matrix.of_apply] using (hG0 k l).symm
    have hrect0 :=
      curveGram_rect (I := I) g (fun _ : Real => p)
        (fun k (_ : Real) => ιp.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k))
        (fun i (_ : Real) => v i) 0 C hv
    rw [← hbase0, ← hrect0]
    ext i j
    simpa only [curveGram, Matrix.of_apply, Matrix.one_apply] using hON i j
  have hA0 :
      A 0 =
        (1 : Matrix (Fin (Module.finrank Real E - 1))
          (Fin (Module.finrank Real E - 1)) Real) := by
    with_unfolding_all
      simpa only [A, zero_smul] using hC0
  have htx :
      Tendsto (fun t : Real => t • uE) (𝓝[>] (0 : Real)) (𝓝 (0 : E)) := by
    have hcont : Continuous fun t : Real => t • uE :=
      continuous_id.smul continuous_const
    have hzero :
        Tendsto (fun t : Real => t • uE) (𝓝 (0 : Real)) (𝓝 (0 : E)) := by
      simpa using (hcont.continuousAt (x := (0 : Real))).tendsto
    exact hzero.mono_left inf_le_left
  have hnormal :
      Tendsto
        (fun t : Real => normalGramMatrix (I := I) g p (t • uE))
        (𝓝[>] (0 : Real))
        (𝓝 (normalGramMatrix (I := I) g p (0 : E))) :=
    (normalGram_contAt (I := I) g p).tendsto.comp htx
  have hA :
      Tendsto A (𝓝[>] (0 : Real))
        (𝓝 (1 : Matrix (Fin (Module.finrank Real E - 1))
          (Fin (Module.finrank Real E - 1)) Real)) := by
    rw [← hA0]
    have hmul : ContinuousAt
        (fun G : Matrix (Fin (Module.finrank Real E)) (Fin (Module.finrank Real E)) Real =>
          Cᵀ * G * C)
        (normalGramMatrix (I := I) g p (0 : E)) := by
      have hleft : Continuous
          (fun G : Matrix (Fin (Module.finrank Real E))
              (Fin (Module.finrank Real E)) Real => Cᵀ * G) :=
        continuous_const.matrix_mul continuous_id
      have hright : Continuous
          (fun G : Matrix (Fin (Module.finrank Real E))
              (Fin (Module.finrank Real E)) Real => C) :=
        continuous_const
      exact (hleft.matrix_mul hright).continuousAt
    dsimp only [A]
    convert hmul.tendsto.comp hnormal using 1
    all_goals first | rfl | simp only [zero_smul]
  have hsrc : ∀ᶠ t in 𝓝[>] (0 : Real),
      t • uE ∈ (expMapDiffeo (I := I) g p).source :=
    htx.eventually ((expMapDiffeo (I := I) g p).open_source.mem_nhds
      (zero_mem_expMapDiffeo_source (I := I) g p))
  have hrad : ∀ᶠ t in 𝓝[>] (0 : Real),
      ‖t • uE‖ < expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hraw0 :=
    intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p uE (0 : E)
  have hraw : ∀ᶠ t in 𝓝[>] (0 : Real), ∀ i,
      intrinsicGeodesic (I := I) g hEnorm p u t =
          radialCurve (I := I) g p uE t ∧
        (intrinsicJacobi (I := I) g hEnorm p u (v i) t : E) =
          (radialJacobiField (I := I) g p uE (vE i) t : E) :=
    Filter.eventually_all.mpr fun i =>
      intrinsic_geodesic_and_jacobi_eventually_eq_radial (I := I) g hEnorm p uE (vE i)
  have hgram : ∀ᶠ t in 𝓝[>] (0 : Real),
      curveGram (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) t =
        (t ^ 2) • A t := by
    filter_upwards [hraw0, hraw, hsrc, hrad] with t hraw0t hrawt hsrct hradt
    have hγ :
        intrinsicGeodesic (I := I) g hEnorm p u t =
          radialCurve (I := I) g p uE t :=
      hraw0t.1
    have hrecomb (i : Fin (Module.finrank Real E - 1)) :
        radialJacobiField (I := I) g p (t • uE) (vE i) 1 =
          ∑ k, C k i • radialJacobiField (I := I) g p (t • uE)
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) 1 := by
      calc
        radialJacobiField (I := I) g p (t • uE) (vE i) 1 =
            radialJacobiField (I := I) g p (t • uE)
              (∑ k, C k i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) 1 := by rw [hvE i]
        _ = _ := radialJacobi_sum (I := I) g p (t • uE)
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (fun k => C k i) hradt
    have hbase :
        curveGram (I := I) g (radialCurve (I := I) g p uE)
            (fun k t => radialJacobiField (I := I) g p (t • uE)
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) 1) t =
          normalGramMatrix (I := I) g p (t • uE) := by
      rw [normalGram_radialMat (I := I) g p hsrct hradt]
      rfl
    have hrect :
        curveGram (I := I) g (radialCurve (I := I) g p uE)
            (fun i t => radialJacobiField (I := I) g p (t • uE) (vE i) 1) t =
          A t := by
      rw [curveGram_rect (I := I) g (radialCurve (I := I) g p uE)
        (fun k t => radialJacobiField (I := I) g p (t • uE)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) 1)
        (fun i t => radialJacobiField (I := I) g p (t • uE) (vE i) 1)
        t C hrecomb, hbase]
    calc
      curveGram (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) t =
          (t ^ 2) •
            curveGram (I := I) g (radialCurve (I := I) g p uE)
              (fun i t => radialJacobiField (I := I) g p (t • uE)
                (vE i) 1) t := by
        ext i j
        simp only [curveGram, Matrix.of_apply, Matrix.smul_apply]
        rw [hγ]
        change
          g.inner (radialCurve (I := I) g p uE t)
              (intrinsicJacobi (I := I) g hEnorm p u (v i) t : E)
              (intrinsicJacobi (I := I) g hEnorm p u (v j) t : E) =
            t ^ 2 *
              g.inner (radialCurve (I := I) g p uE t)
                (radialJacobiField (I := I) g p (t • uE) (vE i) 1)
                (radialJacobiField (I := I) g p (t • uE) (vE j) 1)
        have hi :
            radialJacobiField (I := I) g p uE (vE i) t =
              t • radialJacobiField (I := I) g p (t • uE) (vE i) 1 := by
          rw [radialJacobi_scale (I := I) g p uE (vE i) t]
          convert radialJacobi_one_smul (I := I) g p (t • uE) (vE i) t hradt using 1
          all_goals rfl
        have hj :
            radialJacobiField (I := I) g p uE (vE j) t =
              t • radialJacobiField (I := I) g p (t • uE) (vE j) 1 := by
          rw [radialJacobi_scale (I := I) g p uE (vE j) t]
          convert radialJacobi_one_smul (I := I) g p (t • uE) (vE j) t hradt using 1
          all_goals rfl
        rw [(hrawt i).2, (hrawt j).2, hi, hj]
        let β : E →L[Real] E →L[Real] Real :=
          g.inner (radialCurve (I := I) g p uE t)
        let X : E :=
          (radialJacobiField (I := I) g p (t • uE) (vE i) 1 : E)
        let Y : E :=
          (radialJacobiField (I := I) g p (t • uE) (vE j) 1 : E)
        change β (t • X) (t • Y) = t ^ 2 * β X Y
        have hleft : β (t • X) (t • Y) = t * β X (t • Y) := by
          have h := congrArg (fun L : _ →L[Real] Real => L (t • Y)) (β.map_smul t X)
          with_unfolding_all
            simpa only [_root_.smul_apply, smul_eq_mul] using h
        have hright : β X (t • Y) = t * β X Y := by
          simpa only [smul_eq_mul] using (β X).map_smul t Y
        rw [hleft, hright, pow_two]
        ring
      _ = (t ^ 2) • A t := congrArg ((t ^ 2) • ·) hrect
  have hdet :
      Tendsto (fun t => (A t).det) (𝓝[>] (0 : Real)) (𝓝 1) := by
    change Tendsto ((fun G : Matrix (Fin (Module.finrank Real E - 1))
      (Fin (Module.finrank Real E - 1)) Real => G.det) ∘ A)
      (𝓝[>] (0 : Real)) (𝓝 1)
    simpa only [id_eq, Matrix.det_one] using
      continuous_id.matrix_det.continuousAt.tendsto.comp hA
  have hsqrt :
      Tendsto (fun t => Real.sqrt (A t).det) (𝓝[>] (0 : Real)) (𝓝 1) := by
    change Tendsto ((fun x : Real => Real.sqrt x) ∘ fun t => (A t).det)
      (𝓝[>] (0 : Real)) (𝓝 1)
    simpa only [Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hdet
  refine hsqrt.congr' ?_
  filter_upwards [hgram, self_mem_nhdsWithin] with t hgramt ht
  have ht0 : (0 : Real) < t := ht
  have htpow : 0 < t ^ (Module.finrank Real E - 1) := pow_pos ht0 _
  simp only [curveDensity]
  rw [hgramt, Matrix.det_smul, Fintype.card_fin]
  have hpow :
      (t ^ 2) ^ (Module.finrank Real E - 1) =
        (t ^ (Module.finrank Real E - 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  rw [hpow, Real.sqrt_mul (sq_nonneg (t ^ (Module.finrank Real E - 1))),
    Real.sqrt_sq_eq_abs, abs_of_pos htpow,
    mul_div_cancel_left₀ _ htpow.ne']

omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem poleLimit
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q : Real) (hq : 0 ≤ q)
    (v : Fin (Module.finrank Real E - 1) → TangentSpace I p)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto
      (fun t => curveDensity (I := I) g (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) t /
        hyperbolicDensity (q * Real.sqrt (g.inner p u u)) (Module.finrank Real E - 1) t)
      (𝓝[>] (0 : Real)) (𝓝 1) := by
  have hcd := curveDensity_pole (I := I) g hEnorm p u v hON
  have hmd := hyperbolicDensity_div_tendsto (q * Real.sqrt (g.inner p u u))
    (Module.finrank Real E - 1)
  have hcombine := hcd.div hmd one_ne_zero
  rw [div_one] at hcombine
  refine hcombine.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : Real) < t := ht
  have hpow : (0 : Real) < t ^ (Module.finrank Real E - 1) := pow_pos ht0 _
  have hmdpos : 0 < hyperbolicDensity (q * Real.sqrt (g.inner p u u))
      (Module.finrank Real E - 1) t :=
    hyperbolicDensity_pos (mul_nonneg hq (Real.sqrt_nonneg _)) ht0
  simp only [Pi.div_apply]
  field_simp [hpow.ne', hmdpos.ne']

omit [CompleteSpace E] in
theorem transDens_le_hyperbolic
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      (∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      ∀ t ∈ Set.Ioo (0 : Real) b,
        curveDensity (I := I) g γ V t ≤
          hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t := by
  obtain ⟨v, hON, hperp'⟩ := exists_perp_pos (I := I) g p u hu
  have hperp : ∀ i, g.inner p u (v i) = 0 := by
    intro i; rw [g.symm p u (v i)]; exact hperp' i
  have hanti := intrinsicRatioOfFrame (I := I) g hEnorm p u q b hq hd hu v hON hperp hno hRic
  have hlim := poleLimit (I := I) g hEnorm p u q hq v hON
  refine ⟨v, hON, hperp, ?_⟩
  intro γ V ell t ht
  have hpos : 0 < hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t :=
    hyperbolicDensity_pos (mul_nonneg hq (Real.sqrt_nonneg _)) ht.1
  have hRatioLE :
      curveDensity (I := I) g γ V t /
        hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t ≤ 1 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : Real),
        curveDensity (I := I) g γ V t /
            hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t ≤
          curveDensity (I := I) g γ V s /
            hyperbolicDensity (q * ell) (Module.finrank Real E - 1) s := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hsb : s ∈ Set.Ioo (0 : Real) b := ⟨hs.1, hs.2.trans ht.2⟩
      exact hanti hsb ht hs.2.le
    exact ge_of_tendsto hlim hev
  rwa [div_le_one hpos] at hRatioLE

omit [CompleteSpace E] in
theorem transDens_le_one
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) 1,
      ¬ IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      (∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      curveDensity (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) 1 ≤
        hyperbolicDensity (q * Real.sqrt (g.inner p u u))
          (Module.finrank Real E - 1) 1 := by
  obtain ⟨v, hON, hperp, hbound⟩ :=
    transDens_le_hyperbolic (I := I) g hEnorm p u q 1 hq hd hu hno hRic
  refine ⟨v, hON, hperp, ?_⟩
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin (Module.finrank Real E - 1) →
      ∀ t, TangentSpace I (γ t) :=
    fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)
  let ell : Real := Real.sqrt (g.inner p u u)
  have hγ :
      ContMDiffAt 𝓘(Real, Real) I (1 : WithTop ℕ∞) γ 1 := by
    simpa only [γ] using
      (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p u).contMDiffAt
        Filter.univ_mem
  have hVdiff : ∀ i,
      DifferentiableAt Real (chartRepAt (I := I) γ (V i) 1) 1 := by
    intro i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) 1).1
  have hcurve :
      Tendsto (curveDensity (I := I) g γ V) (𝓝[<] (1 : Real))
        (𝓝 (curveDensity (I := I) g γ V 1)) :=
    (curveDensity_cont (I := I) (n := (1 : WithTop ℕ∞)) le_rfl
      g γ V 1 hγ hVdiff).tendsto.mono_left inf_le_left
  have hmodel :
      Tendsto (hyperbolicDensity (q * ell) (Module.finrank Real E - 1))
        (𝓝[<] (1 : Real))
        (𝓝 (hyperbolicDensity (q * ell) (Module.finrank Real E - 1) 1)) :=
    (hyperbolicDen_continuous (q * ell) (Module.finrank Real E - 1)).continuousAt.tendsto
      |>.mono_left inf_le_left
  apply le_of_tendsto_of_tendsto hcurve hmodel
  filter_upwards [Ioo_mem_nhdsLT (show (0 : Real) < 1 by norm_num)] with t ht
  simpa only [γ, V, ell] using hbound t ht

open DifferentialGeometry.Geometry.Curvature in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem transDens_le_hyperbolic_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q b : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) b,
      ¬ IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : ∀ t ∈ Set.Ioo (0 : Real) b,
      -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
          g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
            (curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t)
            (curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t) ≤
        ricciTensor (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      (∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      let γ := intrinsicGeodesic (I := I) g hEnorm p u
      let V := fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)
      let ell := Real.sqrt (g.inner p u u)
      ∀ t ∈ Set.Ioo (0 : Real) b,
        curveDensity (I := I) g γ V t ≤
          hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t := by
  obtain ⟨v, hON, hperp'⟩ := exists_perp_pos (I := I) g p u hu
  have hperp : ∀ i, g.inner p u (v i) = 0 := by
    intro i; rw [g.symm p u (v i)]; exact hperp' i
  have hanti := intrinsicRatioOfFrame_on (I := I) g hEnorm p u q b hq hd hu v hON hperp hno hRic
  have hlim := poleLimit (I := I) g hEnorm p u q hq v hON
  refine ⟨v, hON, hperp, ?_⟩
  intro γ V ell t ht
  have hpos : 0 < hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t :=
    hyperbolicDensity_pos (mul_nonneg hq (Real.sqrt_nonneg _)) ht.1
  have hRatioLE :
      curveDensity (I := I) g γ V t /
        hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t ≤ 1 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : Real),
        curveDensity (I := I) g γ V t /
            hyperbolicDensity (q * ell) (Module.finrank Real E - 1) t ≤
          curveDensity (I := I) g γ V s /
            hyperbolicDensity (q * ell) (Module.finrank Real E - 1) s := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hsb : s ∈ Set.Ioo (0 : Real) b := ⟨hs.1, hs.2.trans ht.2⟩
      exact hanti hsb ht hs.2.le
    exact ge_of_tendsto hlim hev
  rwa [div_le_one hpos] at hRatioLE

open DifferentialGeometry.Geometry.Curvature in
omit [CompleteSpace E] [T2Space (TangentBundle I M)] in
theorem transDens_le_one_on
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (w : TangentSpace I y),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y w w)))
    (p : M) (u : TangentSpace I p) (q : Real)
    (hq : 0 ≤ q)
    (hd : 0 < Module.finrank Real E - 1)
    (hu : 0 < g.inner p u u)
    (hno : ∀ t ∈ Set.Ioo (0 : Real) 1,
      ¬ IsConjVec (I := I) g hEnorm p
        ((t • u : TangentSpace I p) : E))
    (hRic : ∀ t ∈ Set.Ioo (0 : Real) 1,
      -(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2) *
          g.inner (intrinsicGeodesic (I := I) g hEnorm p u t)
            (curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t)
            (curveVelocity (I := I)
              (intrinsicGeodesic (I := I) g hEnorm p u) t) ≤
        ricciTensor (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u t)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)
          (curveVelocity (I := I)
            (intrinsicGeodesic (I := I) g hEnorm p u) t)) :
    ∃ v : Fin (Module.finrank Real E - 1) → TangentSpace I p,
      (∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, g.inner p u (v i) = 0) ∧
      curveDensity (I := I) g
          (intrinsicGeodesic (I := I) g hEnorm p u)
          (fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)) 1 ≤
        hyperbolicDensity (q * Real.sqrt (g.inner p u u))
          (Module.finrank Real E - 1) 1 := by
  obtain ⟨v, hON, hperp, hbound⟩ :=
    transDens_le_hyperbolic_on (I := I) g hEnorm p u q 1 hq hd hu hno hRic
  refine ⟨v, hON, hperp, ?_⟩
  let γ : Real → M := intrinsicGeodesic (I := I) g hEnorm p u
  let V : Fin (Module.finrank Real E - 1) →
      ∀ t, TangentSpace I (γ t) :=
    fun i => intrinsicJacobi (I := I) g hEnorm p u (v i)
  let ell : Real := Real.sqrt (g.inner p u u)
  have hγ :
      ContMDiffAt 𝓘(Real, Real) I (1 : WithTop ℕ∞) γ 1 := by
    simpa only [γ] using
      (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p u).contMDiffAt
        Filter.univ_mem
  have hVdiff : ∀ i,
      DifferentiableAt Real (chartRepAt (I := I) γ (V i) 1) 1 := by
    intro i
    simpa only [γ, V] using
      (intrinsicJacobi_diff (I := I) g hEnorm p u (v i) 1).1
  have hcurve :
      Tendsto (curveDensity (I := I) g γ V) (𝓝[<] (1 : Real))
        (𝓝 (curveDensity (I := I) g γ V 1)) :=
    (curveDensity_cont (I := I) (n := (1 : WithTop ℕ∞)) le_rfl
      g γ V 1 hγ hVdiff).tendsto.mono_left inf_le_left
  have hmodel :
      Tendsto (hyperbolicDensity (q * ell) (Module.finrank Real E - 1))
        (𝓝[<] (1 : Real))
        (𝓝 (hyperbolicDensity (q * ell) (Module.finrank Real E - 1) 1)) :=
    (hyperbolicDen_continuous (q * ell) (Module.finrank Real E - 1)).continuousAt.tendsto
      |>.mono_left inf_le_left
  apply le_of_tendsto_of_tendsto hcurve hmodel
  filter_upwards [Ioo_mem_nhdsLT (show (0 : Real) < 1 by norm_num)] with t ht
  simpa only [γ, V, ell] using hbound t ht

private lemma clm_smul_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    (B : F →L[Real] F →L[Real] Real) (c : Real) (v w : F) :
    B (c • v) w = c * B v w := by
  have h := congrArg (fun L : F →L[Real] Real => L w) (B.map_smul c v)
  simpa only [_root_.smul_apply, smul_eq_mul] using h

private lemma clm_sum_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
    {κ : Type*} [Fintype κ]
    (B : F →L[Real] F →L[Real] Real) (v : κ → F) (w : F) :
    B (∑ i, v i) w = ∑ i, B (v i) w := by
  rw [map_sum, _root_.sum_apply]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
omit [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem linIndep_of_ortho
    (g : SmoothRiemannianMetric I M) (x : M)
    (e : Fin (Module.finrank Real E - 1) → TangentSpace I x)
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    LinearIndependent Real e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hpair := congrArg (fun z : TangentSpace I x => g.inner x z (e j)) hc
  change g.inner x (∑ i, c i • e i) (e j) = g.inner x 0 (e j) at hpair
  rw [clm_sum_apply, map_zero, _root_.zero_apply] at hpair
  rw [Finset.sum_eq_single j] at hpair
  · calc
      c j = c j * 1 := by rw [mul_one]
      _ = c j * g.inner x (e j) (e j) := by rw [hON j j, ite_eq_left rfl]
      _ = g.inner x (c j • e j) (e j) :=
        (clm_smul_apply (g.inner x) (c j) (e j) (e j)).symm
      _ = 0 := hpair
  · intro i _ hij
    calc
      g.inner x (c i • e i) (e j) = c i * g.inner x (e i) (e j) :=
        clm_smul_apply (g.inner x) (c i) (e i) (e j)
      _ = c i * (if i = j then 1 else 0) := by rw [hON i j]
      _ = c i * 0 := by rw [ite_eq_right (by simpa using hij)]
      _ = 0 := mul_zero _
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Segment/Polar/Pole.lean ======
