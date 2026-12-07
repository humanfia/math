-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Volume/JacobiRiccati/Local.lean, DifferentialGeometry/Geometry/Comparison/Volume/Bishop/Jacobi.lean, DifferentialGeometry/Geometry/Comparison/Volume/Bishop/JacobiLocal.lean, DifferentialGeometry/Geometry/Comparison/Volume/Radial/Gram.lean, DifferentialGeometry/Geometry/Comparison/Volume/Bishop/Radial.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Volume.JacobiRiccati.Basic
import Submission.DG.Geometry.Comparison.Volume.HyperbolicModel
import Submission.DG.Geometry.Comparison.Volume.JacobianBounds
import Submission.DG.Geometry.Comparison.Variation.PerpendicularFrame.Basic
import Submission.DG.Geometry.Comparison.Variation.Jacobi.Gram
import Submission.DG.Geometry.Comparison.Volume.Radial.Gronwall

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/JacobiRiccati/Local.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Matrix Set
open scoped Matrix Manifold ContDiff Topology Matrix.Norms.Operator

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Volume

open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem mean_riccati_on
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (t q a : ℝ)
    (u : TangentSpace I (γ t))
    (huvel : curveVelocity (I := I) γ t = u)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (ha : 0 < a)
    (hu : g.inner (γ t) u u = a ^ 2)
    (hVperp : ∀ i, g.inner (γ t) u (V i t) = 0)
    (hDVperp : ∀ i,
      g.inner (γ t) u (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : LinearIndependent ℝ fun i => V i t)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ i, IsJacobiAt (I := I) g γ (V i) t)
    (e : Fin (Module.finrank ℝ E - 1) → TangentSpace I (γ t))
    (hON : ∀ i j, g.inner (γ t) (e i) (e j) = if i = j then 1 else 0)
    (hEperp : ∀ i, g.inner (γ t) (e i) u = 0)
    (hRic :
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (γ t) u u ≤
        ricciTensor (I := I) g (γ t) u u) :
    HasDerivAt (curveMean (I := I) g γ V)
        (-trace ((curveGram (I := I) g γ V t)⁻¹ *
            curveCurvGram (I := I) g γ V t) -
          trace ((curveShape (I := I) g γ V t) ^ 2)) t ∧
      -trace ((curveGram (I := I) g γ V t)⁻¹ *
          curveCurvGram (I := I) g γ V t) -
        trace ((curveShape (I := I) g γ V t) ^ 2) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (q * a) ^ 2 -
        (curveMean (I := I) g γ V t) ^ 2 /
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
  have hupos : 0 < g.inner (γ t) u u := by
    rw [hu]
    positivity
  have hderiv := hasDerivAt_mean_perp (I := I) hn g γ V t u hcard hupos
    hVperp hDVperp hγ hVdiff hDVdiff hLI hW hJ
  refine ⟨hderiv, ?_⟩
  have hcurv := curvTrace_eq_ricci (I := I) g γ V t u huvel hcard hupos
    hVperp hLI e hON hEperp
  have hshape := mean_sq_le_shape (I := I) g γ V t u hcard hupos hVperp
    hDVperp hLI hW e hON hEperp
  have hric := hRic
  rw [hu] at hric
  have hdR : (0 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    exact_mod_cast hd
  have hshapeDiv :
      (curveMean (I := I) g γ V t) ^ 2 /
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) ≤
        trace ((curveShape (I := I) g γ V t) ^ 2) := by
    rw [div_le_iff₀ hdR]
    simpa only [mul_comm] using hshape
  rw [hcurv]
  nlinarith

end Volume
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/JacobiRiccati/Local.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Bishop/Jacobi.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Filter Matrix Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace VolumeComparison

open BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.Volume
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem hasDerivAt_denRatio
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q t : ℝ) (d : ℕ)
    (hq : 0 ≤ q) (ht : 0 < t)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hpos : 0 < (curveGram (I := I) g γ V t).det)
    (hW : ∀ i j, jacobiWronskian g γ (V i) (V j) t = 0) :
    HasDerivAt
      (fun r => curveDensity (I := I) g γ V r / hyperbolicDensity q d r)
      ((curveDensity (I := I) g γ V t / hyperbolicDensity q d t) *
        (curveMean (I := I) g γ V t - hyperbolicMeanCurv q d t)) t := by
  have hden : HasDerivAt (curveDensity (I := I) g γ V)
      (curveMean (I := I) g γ V t * curveDensity (I := I) g γ V t) t := by
    refine (hasDerivAt_symmDen (I := I) hn g γ V t hγ hVdiff hpos hW).congr_deriv ?_
    rw [curveMean, curveShape]
  exact hasDerivAt_hyperbolicRatio
    (j' := fun r => curveMean (I := I) g γ V r *
      curveDensity (I := I) g γ V r)
    (m := curveMean (I := I) g γ V) hq ht hden rfl

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
theorem denRatio_ge_of_dir
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q B : ℝ)
    (hq : 0 ≤ q) (hB : 0 < B)
    (hLI : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      LinearIndependent ℝ fun i => V i t)
    (hdir : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 →
        (B * t) ^ 2 ≤
          g.inner (γ t) (∑ i, v i • V i t) (∑ i, v i • V i t)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ curveDensity (I := I) g γ V t /
          hyperbolicDensity q (Fintype.card ι) t := by
  refine ⟨(B / 2) ^ Fintype.card ι,
    pow_pos (div_pos hB (by norm_num)) _, ?_⟩
  filter_upwards [hLI, hdir, hyperbolicSn_le_two q, self_mem_nhdsWithin]
    with t hLIt hdirT hsn ht
  change 0 < t at ht
  have hgram := curveGram_posDef (I := I) g γ V t hLIt
  have hray : ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 →
      (B * t) ^ 2 ≤ RCLike.re
        (dotProduct (star ⇑v) (Matrix.mulVec (curveGram (I := I) g γ V t) ⇑v)) := by
    intro v hv
    have hquad := curveGram_dotVec (I := I) g γ V t (⇑v)
    change (B * t) ^ 2 ≤
      dotProduct (star ⇑v) (Matrix.mulVec (curveGram (I := I) g γ V t) ⇑v)
    rw [hquad]
    exact hdirT v hv
  have hdet := sqrt_pow_le_sqrt_det_of_rayleigh
    (A := curveGram (I := I) g γ V t) (a := (B * t) ^ 2)
    hgram.posSemidef (sq_nonneg _) hray
  have hsqrt :
      Real.sqrt (((B * t) ^ 2) ^ Fintype.card ι) =
        (B * t) ^ Fintype.card ι := by
    calc
      Real.sqrt (((B * t) ^ 2) ^ Fintype.card ι) =
          Real.sqrt (((B * t) ^ Fintype.card ι) ^ 2) := by
            congr 1
            rw [← pow_mul, ← pow_mul]
            congr 1
            omega
      _ = |(B * t) ^ Fintype.card ι| := Real.sqrt_sq_eq_abs _
      _ = (B * t) ^ Fintype.card ι :=
        abs_of_nonneg (pow_nonneg (mul_nonneg hB.le ht.le) _)
  have hcurve :
      (B * t) ^ Fintype.card ι ≤ curveDensity (I := I) g γ V t := by
    rw [← hsqrt]
    simpa only [curveDensity] using hdet
  have hmodel : hyperbolicDensity q (Fintype.card ι) t ≤
      (2 * t) ^ Fintype.card ι := by
    exact pow_le_pow_left₀ (hyperbolicSn_pos hq ht).le hsn _
  rw [le_div_iff₀ (hyperbolicDensity_pos hq ht)]
  calc
    (B / 2) ^ Fintype.card ι * hyperbolicDensity q (Fintype.card ι) t ≤
        (B / 2) ^ Fintype.card ι * (2 * t) ^ Fintype.card ι :=
      mul_le_mul_of_nonneg_left hmodel (pow_nonneg (div_nonneg hB.le (by norm_num)) _)
    _ = (B * t) ^ Fintype.card ι := by
      rw [← mul_pow]
      congr 1
      ring
    _ ≤ curveDensity (I := I) g γ V t := hcurve

omit [NeZero (Module.finrank ℝ E)]
  [T2Space M]
  [SigmaCompactSpace M] in
theorem curveRatio_anti
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q b : ℝ) (d : ℕ)
    (hq : 0 ≤ q)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hLI : ∀ t ∈ Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t)
    (hW : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian g γ (V i) (V j) t = 0)
    (hmean : ∀ t ∈ Ioo (0 : ℝ) b,
      curveMean (I := I) g γ V t ≤ hyperbolicMeanCurv q d t) :
    AntitoneOn
      (fun t => curveDensity (I := I) g γ V t / hyperbolicDensity q d t)
      (Ioo (0 : ℝ) b) := by
  let R : ℝ → ℝ := fun t =>
    curveDensity (I := I) g γ V t / hyperbolicDensity q d t
  have hR : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt R
        (R t * (curveMean (I := I) g γ V t - hyperbolicMeanCurv q d t)) t := by
    intro t ht
    simpa only [R] using
      hasDerivAt_denRatio (I := I) hn g γ V q t d hq ht.1 (hγ t ht)
        (hVdiff t ht) (curveGram_det_pos (I := I) g γ V t (hLI t ht))
        (hW t ht)
  have hRpos : ∀ t ∈ Ioo (0 : ℝ) b, 0 < R t := by
    intro t ht
    exact div_pos (curveDensity_pos (I := I) g γ V t (hLI t ht))
      (hyperbolicDensity_pos hq ht.1)
  have hdiff : DifferentiableOn ℝ R (Ioo (0 : ℝ) b) := by
    intro t ht
    exact (hR t ht).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) b,
      R t * (curveMean (I := I) g γ V t - hyperbolicMeanCurv q d t) ≤ 0 := by
    intro t ht
    exact mul_nonpos_of_nonneg_of_nonpos (hRpos t ht).le
      (sub_nonpos.mpr (hmean t ht))
  have hanti : AntitoneOn R (Ioo (0 : ℝ) b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 b) hdiff.continuousOn ?_ ?_
    · simpa using hdiff
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) b := by simpa using ht
      rw [(hR t ht').deriv]
      exact hderiv t ht'
  simpa only [R] using hanti

omit [SigmaCompactSpace M] in
theorem curveMean_le_hyperbolic
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q a b : ℝ)
    (hq : 0 ≤ q)
    (ha : 0 < a)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hspeed : ∀ t ∈ Ioo (0 : ℝ) b,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) = a ^ 2)
    (hVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0)
    (hDVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : ∀ t ∈ Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t)
    (hW : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t)
    (hRic : RicciBoundedBelow (I := I) g
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)))
    (hRatioLower : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ curveDensity (I := I) g γ V t /
          hyperbolicDensity (q * a) (Module.finrank ℝ E - 1) t) :
    ∀ t ∈ Ioo (0 : ℝ) b,
      curveMean (I := I) g γ V t ≤
        hyperbolicMeanCurv (q * a) (Module.finrank ℝ E - 1) t := by
  let d : ℕ := Module.finrank ℝ E - 1
  have hqa : 0 ≤ q * a := mul_nonneg hq ha.le
  let m' : ℝ → ℝ := fun t =>
    -trace ((curveGram (I := I) g γ V t)⁻¹ *
        curveCurvGram (I := I) g γ V t) -
      trace ((curveShape (I := I) g γ V t) ^ 2)
  have hm : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (curveMean (I := I) g γ V) (m' t) t := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := exists_perp_pos (I := I) g (γ t)
      (curveVelocity (I := I) γ t) hupos
    exact (mean_riccati_le (I := I) hn g γ V t q a
      (curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp
      hRic).1
  have hmle : ∀ t ∈ Ioo (0 : ℝ) b,
      m' t ≤ (d : ℝ) * (q * a) ^ 2 -
        curveMean (I := I) g γ V t ^ 2 / (d : ℝ) := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := exists_perp_pos (I := I) g (γ t)
      (curveVelocity (I := I) γ t) hupos
    exact (mean_riccati_le (I := I) hn g γ V t q a
      (curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp
      hRic).2
  let R : ℝ → ℝ := fun t =>
    curveDensity (I := I) g γ V t / hyperbolicDensity (q * a) d t
  have hR : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt R
        (R t * (curveMean (I := I) g γ V t - hyperbolicMeanCurv (q * a) d t)) t := by
    intro t ht
    simpa only [R, d] using
      hasDerivAt_denRatio (I := I) hn g γ V (q * a) t d hqa ht.1 (hγ t ht)
        (hVdiff t ht) (curveGram_det_pos (I := I) g γ V t (hLI t ht))
        (hW t ht)
  have hRpos : ∀ t ∈ Ioo (0 : ℝ) b, 0 < R t := by
    intro t ht
    exact div_pos (curveDensity_pos (I := I) g γ V t (hLI t ht))
      (hyperbolicDensity_pos hqa ht.1)
  apply mean_le_hyperbolic_of_ratio hqa hd hm hmle hR hRpos
  simpa only [R, d] using hRatioLower

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Bishop/Jacobi.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Bishop/JacobiLocal.lean ======
section


open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Filter Matrix Set
open scoped ContDiff Manifold Matrix Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace VolumeComparison

open BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.Volume
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem curveMean_le_on
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (V : ι → ∀ t, TangentSpace I (γ t)) (q a b : ℝ)
    (hq : 0 ≤ q)
    (ha : 0 < a)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (hd : 0 < Module.finrank ℝ E - 1)
    (hγ : ∀ t ∈ Ioo (0 : ℝ) b,
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ t)
    (hspeed : ∀ t ∈ Ioo (0 : ℝ) b,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) = a ^ 2)
    (hVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0)
    (hDVperp : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      g.inner (γ t) (curveVelocity (I := I) γ t)
        (covDerivAlong (I := I) g γ (V i) t) = 0)
    (hVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hDVdiff : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      DifferentiableAt ℝ
        (chartRepAt (I := I) γ
          (fun s => covDerivAlong (I := I) g γ (V i) s) t) t)
    (hLI : ∀ t ∈ Ioo (0 : ℝ) b,
      LinearIndependent ℝ fun i => V i t)
    (hW : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i j,
      jacobiWronskian g γ (V i) (V j) t = 0)
    (hJ : ∀ t ∈ Ioo (0 : ℝ) b, ∀ i,
      IsJacobiAt (I := I) g γ (V i) t)
    (hRic : ∀ t ∈ Ioo (0 : ℝ) b,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (γ t) (curveVelocity (I := I) γ t)
            (curveVelocity (I := I) γ t) ≤
        ricciTensor (I := I) g (γ t)
          (curveVelocity (I := I) γ t)
          (curveVelocity (I := I) γ t))
    (hRatioLower : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ curveDensity (I := I) g γ V t /
          hyperbolicDensity (q * a) (Module.finrank ℝ E - 1) t) :
    ∀ t ∈ Ioo (0 : ℝ) b,
      curveMean (I := I) g γ V t ≤
        hyperbolicMeanCurv (q * a) (Module.finrank ℝ E - 1) t := by
  let d : ℕ := Module.finrank ℝ E - 1
  have hqa : 0 ≤ q * a := mul_nonneg hq ha.le
  let m' : ℝ → ℝ := fun t =>
    -trace ((curveGram (I := I) g γ V t)⁻¹ *
        curveCurvGram (I := I) g γ V t) -
      trace ((curveShape (I := I) g γ V t) ^ 2)
  have hm : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (curveMean (I := I) g γ V) (m' t) t := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := exists_perp_pos (I := I) g (γ t)
      (curveVelocity (I := I) γ t) hupos
    exact (mean_riccati_on (I := I) hn g γ V t q a
      (curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp
      (hRic t ht)).1
  have hmle : ∀ t ∈ Ioo (0 : ℝ) b,
      m' t ≤ (d : ℝ) * (q * a) ^ 2 -
        curveMean (I := I) g γ V t ^ 2 / (d : ℝ) := by
    intro t ht
    have hupos : 0 < g.inner (γ t) (curveVelocity (I := I) γ t)
        (curveVelocity (I := I) γ t) := by rw [hspeed t ht]; positivity
    obtain ⟨e, hON, hEperp⟩ := exists_perp_pos (I := I) g (γ t)
      (curveVelocity (I := I) γ t) hupos
    exact (mean_riccati_on (I := I) hn g γ V t q a
      (curveVelocity (I := I) γ t) rfl hcard hd ha (hspeed t ht)
      (hVperp t ht) (hDVperp t ht) (hγ t ht) (hVdiff t ht) (hDVdiff t ht)
      (hLI t ht) (hW t ht) (hJ t ht) e hON hEperp
      (hRic t ht)).2
  let R : ℝ → ℝ := fun t =>
    curveDensity (I := I) g γ V t / hyperbolicDensity (q * a) d t
  have hR : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt R
        (R t * (curveMean (I := I) g γ V t - hyperbolicMeanCurv (q * a) d t)) t := by
    intro t ht
    simpa only [R, d] using
      hasDerivAt_denRatio (I := I) hn g γ V (q * a) t d hqa ht.1 (hγ t ht)
        (hVdiff t ht) (curveGram_det_pos (I := I) g γ V t (hLI t ht))
        (hW t ht)
  have hRpos : ∀ t ∈ Ioo (0 : ℝ) b, 0 < R t := by
    intro t ht
    exact div_pos (curveDensity_pos (I := I) g γ V t (hLI t ht))
      (hyperbolicDensity_pos hqa ht.1)
  apply mean_le_hyperbolic_of_ratio hqa hd hm hmle hR hRpos
  simpa only [R, d] using hRatioLower

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Bishop/JacobiLocal.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Radial/Gram.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Set Bundle
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace VolumeComparison

open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Radial

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma radialJacobi_li
    {ι : Type*} {v : ι → E}
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) {t : ℝ}
    (hv : LinearIndependent ℝ v) (ht : t ≠ 0)
    (htx_source : t • x ∈ (expMapDiffeo (I := I) g p).source)
    (htx_rad : ‖t • x‖ < expMapC2Radius (I := I) g p) :
    LinearIndependent ℝ fun i ↦
      radialJacobiField (I := I) g p x (v i) t := by
  let L := mfderiv 𝓘(ℝ, E) I
    (fun b : E ↦ (expMap (I := I) g p
      (show TangentSpace I p from b) : M)) (t • x)
  have hlocal := PartialDiffeomorph.isLocalDiffeomorphAt
    (I := 𝓘(ℝ, E)) (J := I) (n := 1) (expMapDiffeo (I := I) g p) htx_source
  have hLinj : Function.Injective L := by
    dsimp only [L]
    rw [← expDiffeo_mfderiv (I := I) g p htx_source]
    exact (hlocal.mfderivToContinuousLinearEquiv (by norm_num)).injective
  exact linearIndependent_radialJacobiField (I := I) g p x hv ht
    (mem_expDomain_of_norm_lt_radius (I := I) g p htx_rad) hLinj

end Radial

section PolarDensity

variable [I.Boundaryless] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def basisGram
    {V κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (f : κ → V) : Matrix κ κ ℝ :=
  Matrix.of fun i j => β (f i) (f j)

private lemma gram_basis_change
    {U V κ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (L : U →L[ℝ] V)
    (e B : Module.Basis κ ℝ U) :
    basisGram β (fun i => L (B i)) =
      (e.toMatrix B).transpose * basisGram β (fun i => L (e i)) * e.toMatrix B := by
  classical
  ext i j
  change β (L (B i)) (L (B j)) = _
  rw [show B i = ∑ k, (e.repr (B i)) k • e k from (e.sum_repr (B i)).symm]
  rw [show B j = ∑ l, (e.repr (B j)) l • e l from (e.sum_repr (B j)).symm]
  simp only [basisGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Module.Basis.toMatrix_apply, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring_nf

private lemma gram_det_change
    {U V κ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] [DecidableEq κ]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (L : U →L[ℝ] V)
    (e B : Module.Basis κ ℝ U) :
    (basisGram β (fun i => L (B i))).det =
      (e.det B) ^ 2 * (basisGram β (fun i => L (e i))).det := by
  rw [gram_basis_change β L e B, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Module.Basis.det_apply]
  ring

noncomputable def basisIndexEquiv
    (B : Module.Basis (Option ι) ℝ E) :
    Option ι ≃ Fin (Module.finrank ℝ E) :=
  Fintype.equivOfCardEq (by
    simpa using (Module.finrank_eq_card_basis B).symm)

noncomputable def modelBasisFor
    (B : Module.Basis (Option ι) ℝ E) : Module.Basis (Option ι) ℝ E :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).reindex (basisIndexEquiv B).symm

private noncomputable def endpointGram
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    {κ : Type*} (v : κ → E) : Matrix κ κ ℝ :=
  Matrix.of fun i j =>
    g.inner (expMap (I := I) g p (show TangentSpace I p from x))
      (radialJacobiField (I := I) g p x (v i) 1)
      (radialJacobiField (I := I) g p x (v j) 1)

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma endpoint_det_basis
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hxrad : ‖x‖ < expMapC2Radius (I := I) g p) :
    (endpointGram (I := I) g p x B).det =
      ((modelBasisFor B).det B) ^ 2 *
        (radialJacobiGram (I := I) g p x).det := by
  let q : M := expMap (I := I) g p (show TangentSpace I p from x)
  let L : E →L[ℝ] TangentSpace I q := mfderiv 𝓘(ℝ, E) I
    (fun z : E => (expMap (I := I) g p
      (show TangentSpace I p from z) : M)) x
  have hB : endpointGram (I := I) g p x B =
      basisGram (g.inner q) (fun i => L (B i)) := by
    ext i j
    simp only [endpointGram, basisGram, Matrix.of_apply]
    rw [radialJacobi_one (I := I) g p x (B i) hxrad,
      radialJacobi_one (I := I) g p x (B j) hxrad]
    rfl
  have hmodel : endpointGram (I := I) g p x (modelBasisFor B) =
      Matrix.reindex (basisIndexEquiv B).symm (basisIndexEquiv B).symm
        (radialJacobiGram (I := I) g p x) := by
    ext i j
    simp only [endpointGram, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, radialJacobiGram_apply, modelBasisFor,
      Module.Basis.reindex_apply, Equiv.symm_symm]
  have hmodelDet : (endpointGram (I := I) g p x (modelBasisFor B)).det =
      (radialJacobiGram (I := I) g p x).det := by
    rw [hmodel, Matrix.det_reindex_self]
  have hmodelGram :
      basisGram (g.inner q) (fun i => L ((modelBasisFor B) i)) =
        endpointGram (I := I) g p x (modelBasisFor B) := by
    ext i j
    simp only [basisGram, endpointGram, Matrix.of_apply]
    rw [radialJacobi_one (I := I) g p x ((modelBasisFor B) i) hxrad,
      radialJacobi_one (I := I) g p x ((modelBasisFor B) j) hxrad]
    rfl
  rw [hB]
  rw [gram_det_change (g.inner q) L (modelBasisFor B) B]
  rw [hmodelGram, hmodelDet]

private noncomputable def transverseEndGram
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (r : ℝ)
    (B : Module.Basis (Option ι) ℝ E) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    g.inner (radialCurve (I := I) g p u r)
      (radialJacobiField (I := I) g p (r • u) (B (some i)) 1)
      (radialJacobiField (I := I) g p (r • u) (B (some j)) 1)

private lemma bilin_smul_left
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (a : ℝ) (x y : V) :
    β (a • x) y = a * β x y := by
  have h := congrArg (fun A : V →L[ℝ] ℝ => A y) (β.map_smul a x)
  simpa only [smul_apply, smul_eq_mul] using h

private lemma bilin_smul_both
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (a : ℝ) (x y : V) :
    β (a • x) (a • y) = a ^ 2 * β x y := by
  rw [bilin_smul_left, (β x).map_smul]
  simp only [smul_eq_mul, pow_two]
  ring

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
open scoped Matrix in
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis) in
theorem tendsto_curveDensity_radialJacobiField_div_abs_pow
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E) :
    Tendsto
      (fun t => curveDensity (I := I) g (radialCurve (I := I) g p u)
          (fun i => radialJacobiField (I := I) g p u (v i)) t /
        |t| ^ Fintype.card ι)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0)) := by
  classical
  let D : Matrix ι ι ℝ := curveGram (I := I) g (fun _ : ℝ => p)
    (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0
  let C : Matrix (Fin (Module.finrank ℝ E)) ι ℝ :=
    fun k i => (chartModelBasis E).repr (v i) k
  let A : ℝ → Matrix ι ι ℝ :=
    fun t => Cᵀ * normalGramMatrix (I := I) g p (t • u) * C
  have hv (i : ι) :
      v i = ∑ k, C k i • (chartModelBasis E) k := by
    dsimp only [C]
    exact ((chartModelBasis E).sum_repr (v i)).symm
  have hG0 (k l : Fin (Module.finrank ℝ E)) :
      normalGramMatrix (I := I) g p (0 : E) k l =
        g.inner p ((chartModelBasis E) k) ((chartModelBasis E) l) := by
    rw [normalGram_apply, expMapDiffeo_zero]
    change
      g.inner p
          (mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E)
            ((chartModelBasis E) k))
          (mfderiv 𝓘(ℝ, E) I (normalChartAt (I := I) g p).symm (0 : E)
            ((chartModelBasis E) l)) =
        g.inner p ((chartModelBasis E) k) ((chartModelBasis E) l)
    exact normalChartAt_metric_pullback_at_origin (I := I) g p
      ((chartModelBasis E) k) ((chartModelBasis E) l)
  have hC0 :
      Cᵀ * normalGramMatrix (I := I) g p (0 : E) * C =
        D := by
    have hbase0 :
        curveGram (I := I) g (fun _ : ℝ => p)
            (fun k (_ : ℝ) => (show TangentSpace I p from (chartModelBasis E) k)) 0 =
          normalGramMatrix (I := I) g p (0 : E) := by
      ext k l
      simpa only [curveGram, Matrix.of_apply] using (hG0 k l).symm
    have hrect0 :=
      curveGram_rect (I := I) g (fun _ : ℝ => p)
        (fun k (_ : ℝ) => (show TangentSpace I p from (chartModelBasis E) k))
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 C hv
    rw [← hbase0, ← hrect0]
  have hA0 : A 0 = D := by
    simpa only [A, zero_smul] using hC0
  have htx : Tendsto (fun t : ℝ => t • u) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hcont : Continuous fun t : ℝ => t • u :=
      continuous_id.smul continuous_const
    have hzero : Tendsto (fun t : ℝ => t • u) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    exact hzero.mono_left inf_le_left
  have hnormal :
      Tendsto
        (fun t : ℝ => normalGramMatrix (I := I) g p (t • u))
        (𝓝[≠] (0 : ℝ))
        (𝓝 (normalGramMatrix (I := I) g p (0 : E))) :=
    (normalGram_contAt (I := I) g p).tendsto.comp htx
  have hA : Tendsto A (𝓝[≠] (0 : ℝ)) (𝓝 D) := by
    rw [← hA0]
    have hmul : ContinuousAt
        (fun G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ =>
          Cᵀ * G * C)
        (normalGramMatrix (I := I) g p (0 : E)) := by
      have hleft : Continuous
          (fun G : Matrix (Fin (Module.finrank ℝ E))
              (Fin (Module.finrank ℝ E)) ℝ => Cᵀ * G) :=
        continuous_const.matrix_mul continuous_id
      have hright : Continuous
          (fun _ : Matrix (Fin (Module.finrank ℝ E))
              (Fin (Module.finrank ℝ E)) ℝ => C) :=
        continuous_const
      exact (hleft.matrix_mul hright).continuousAt
    simpa only [A, Function.comp_def, zero_smul] using hmul.tendsto.comp hnormal
  have hsrc : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      t • u ∈ (expMapDiffeo (I := I) g p).source :=
    htx.eventually ((expMapDiffeo (I := I) g p).open_source.mem_nhds
      (zero_mem_expMapDiffeo_source (I := I) g p))
  have hrad : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖(t • u : E)‖ < expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hgram : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      curveGram (I := I) g (radialCurve (I := I) g p u)
          (fun i => radialJacobiField (I := I) g p u (v i)) t =
        (t ^ 2) • A t := by
    filter_upwards [hsrc, hrad] with t hsrct hradt
    have hrecomb (i : ι) :
        radialJacobiField (I := I) g p (t • u) (v i) 1 =
          ∑ k, C k i • radialJacobiField (I := I) g p (t • u)
            ((chartModelBasis E) k) 1 := by
      calc
        radialJacobiField (I := I) g p (t • u) (v i) 1 =
            radialJacobiField (I := I) g p (t • u)
              (∑ k, C k i • (chartModelBasis E) k) 1 := by rw [hv i]
        _ = _ := radialJacobi_sum (I := I) g p (t • u)
          (chartModelBasis E) (fun k => C k i) hradt
    have hbase :
        curveGram (I := I) g (radialCurve (I := I) g p u)
            (fun k t => radialJacobiField (I := I) g p (t • u)
              ((chartModelBasis E) k) 1) t =
          normalGramMatrix (I := I) g p (t • u) := by
      rw [normalGram_radialMat (I := I) g p hsrct hradt]
      rfl
    have hrect :
        curveGram (I := I) g (radialCurve (I := I) g p u)
            (fun i t => radialJacobiField (I := I) g p (t • u) (v i) 1) t =
          A t := by
      rw [curveGram_rect (I := I) g (radialCurve (I := I) g p u)
        (fun k t => radialJacobiField (I := I) g p (t • u)
          ((chartModelBasis E) k) 1)
        (fun i t => radialJacobiField (I := I) g p (t • u) (v i) 1)
        t C hrecomb, hbase]
    calc
      curveGram (I := I) g (radialCurve (I := I) g p u)
          (fun i => radialJacobiField (I := I) g p u (v i)) t =
          (t ^ 2) •
            curveGram (I := I) g (radialCurve (I := I) g p u)
              (fun i t => radialJacobiField (I := I) g p (t • u) (v i) 1) t := by
        ext i j
        simp only [curveGram, Matrix.of_apply, Matrix.smul_apply]
        have hi :
            radialJacobiField (I := I) g p u (v i) t =
              t • radialJacobiField (I := I) g p (t • u) (v i) 1 := by
          exact (radialJacobi_scale (I := I) g p u (v i) t).trans
            (radialJacobi_one_smul (I := I) g p (t • u) (v i) t hradt)
        have hj :
            radialJacobiField (I := I) g p u (v j) t =
              t • radialJacobiField (I := I) g p (t • u) (v j) 1 := by
          exact (radialJacobi_scale (I := I) g p u (v j) t).trans
            (radialJacobi_one_smul (I := I) g p (t • u) (v j) t hradt)
        rw [hi, hj]
        exact bilin_smul_both
          (g.inner (radialCurve (I := I) g p u t)) t
          (radialJacobiField (I := I) g p (t • u) (v i) 1)
          (radialJacobiField (I := I) g p (t • u) (v j) 1)
      _ = (t ^ 2) • A t := congrArg ((t ^ 2) • ·) hrect
  have hdet : Tendsto (fun t => (A t).det) (𝓝[≠] (0 : ℝ)) (𝓝 D.det) := by
    simpa only [Function.comp_def, id_eq] using
      (continuous_id.matrix_det.continuousAt.tendsto.comp hA)
  have hsqrt : Tendsto (fun t => Real.sqrt (A t).det) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt D.det)) := by
    simpa only [Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hdet)
  refine hsqrt.congr' ?_
  filter_upwards [hgram, self_mem_nhdsWithin] with t hgramt ht
  have ht0 : t ≠ 0 := ht
  have htpow : 0 < |t| ^ Fintype.card ι := pow_pos (abs_pos.mpr ht0) _
  simp only [curveDensity]
  rw [hgramt, Matrix.det_smul]
  have hpow : (t ^ 2) ^ Fintype.card ι = (t ^ Fintype.card ι) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  rw [hpow, Real.sqrt_mul (sq_nonneg (t ^ Fintype.card ι)),
    Real.sqrt_sq_eq_abs, abs_pow, mul_div_cancel_left₀ _ htpow.ne']

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_pow
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (v : ι → E) :
    Tendsto (fun t => curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => radialJacobiField (I := I) g p u (v i)) t / t ^ Fintype.card ι)
      (𝓝[>] (0 : ℝ)) (𝓝 (curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0)) := by
  apply ((tendsto_curveDensity_radialJacobiField_div_abs_pow (I := I) g p u v).mono_left
    (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_of_pos (show 0 < t from ht)]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_hyperbolicDensity
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E) (q : ℝ) :
    Tendsto (fun t => curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => radialJacobiField (I := I) g p u (v i)) t /
          hyperbolicDensity q (Fintype.card ι) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0)) := by
  have hcd := tendsto_curveDensity_radialJacobiField_div_pow (I := I) g p u v
  have hmd := (tendsto_hyperbolicDensity_div_pow q (Fintype.card ι)).mono_left
    (nhdsGT_le_nhdsNE 0)
  have hcombine := hcd.div hmd one_ne_zero
  rw [div_one] at hcombine
  refine hcombine.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (show 0 < t from ht).ne') _ _

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem exists_pos_eventually_le_curveDensity_radialJacobiField_div_hyperbolicDensity
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E) (q : ℝ) (hv : LinearIndependent ℝ v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ curveDensity (I := I) g (radialCurve (I := I) g p u)
            (fun i => radialJacobiField (I := I) g p u (v i)) t /
          hyperbolicDensity q (Fintype.card ι) t := by
  let D : ℝ := curveDensity (I := I) g (fun _ : ℝ => p)
    (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0
  have hD : 0 < D := curveDensity_pos (I := I) g (fun _ : ℝ => p)
    (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 hv
  refine ⟨D / 2, half_pos hD, ?_⟩
  filter_upwards [(tendsto_curveDensity_radialJacobiField_div_hyperbolicDensity
    (I := I) g p u v q).eventually (Ioi_mem_nhds (half_lt_self hD))] with t ht
  exact le_of_lt ht

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_abs_pow_of_orthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto
      (fun t => curveDensity (I := I) g (radialCurve (I := I) g p u)
          (fun i => radialJacobiField (I := I) g p u (v i)) t /
        |t| ^ Fintype.card ι)
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hG : curveGram (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 = (1 : Matrix ι ι ℝ) := by
    ext i j
    simpa only [curveGram, Matrix.of_apply, Matrix.one_apply] using hON i j
  have hD : curveDensity (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 = 1 := by
    rw [curveDensity, hG, Matrix.det_one, Real.sqrt_one]
  simpa only [hD] using
    (tendsto_curveDensity_radialJacobiField_div_abs_pow (I := I) g p u v)

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_pow_of_orthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (v : ι → E)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto (fun t => curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => radialJacobiField (I := I) g p u (v i)) t / t ^ Fintype.card ι)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply ((tendsto_curveDensity_radialJacobiField_div_abs_pow_of_orthonormal (I := I) g p u v hON).mono_left
    (nhdsGT_le_nhdsNE 0)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_of_pos (show 0 < t from ht)]

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M]
    [NeZero (Module.finrank ℝ E)] in
open Filter in
theorem tendsto_curveDensity_radialJacobiField_div_hyperbolicDensity_of_orthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (v : ι → E) (q : ℝ)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0) :
    Tendsto (fun t => curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => radialJacobiField (I := I) g p u (v i)) t /
          hyperbolicDensity q (Fintype.card ι) t)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcd := tendsto_curveDensity_radialJacobiField_div_pow_of_orthonormal (I := I) g p u v hON
  have hmd := (tendsto_hyperbolicDensity_div_pow q (Fintype.card ι)).mono_left
    (nhdsGT_le_nhdsNE 0)
  have hcombine := hcd.div hmd one_ne_zero
  rw [div_one] at hcombine
  refine hcombine.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (show 0 < t from ht).ne') _ _

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma endpoint_det_split
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u) (hperp : ∀ i, g.inner p u (B (some i)) = 0)
    {r : ℝ} (hr : 0 < r)
    (hrad : ‖r • u‖ < expMapC2Radius (I := I) g p) :
    (endpointGram (I := I) g p (r • u) B).det =
      g.inner p u u * (transverseEndGram (I := I) g p u r B).det := by
  let q : M := expMap (I := I) g p (show TangentSpace I p from r • u)
  let L := mfderiv 𝓘(ℝ, E) I
    (fun z : E => (expMap (I := I) g p
      (show TangentSpace I p from z) : M)) (r • u)
  have hfield : ∀ o : Option ι,
      radialJacobiField (I := I) g p (r • u) (B o) 1 = L (B o) := by
    intro o
    simpa only [L, tangentSpaceModelContinuousLinearEquiv_symm_apply] using
      radialJacobi_one (I := I) g p (r • u) (B o) hrad
  have hgauss := gauss_lemma_pullback (I := I) g p hrad
  have hLru : L (r • u) = r • L u := L.map_smul r u
  have hdiagRaw : g.inner q (L (r • u)) (L (r • u)) =
      g.inner p (r • u) (r • u) := by
    simpa only [q, L] using hgauss.1
  have hdiagScaled : r ^ 2 * g.inner q (L u) (L u) =
      r ^ 2 * g.inner p u u := by
    rw [hLru] at hdiagRaw
    rw [bilin_smul_both] at hdiagRaw
    have hbaseScale : g.inner p (r • u) (r • u) =
        r ^ 2 * g.inner p u u :=
      bilin_smul_both (g.inner p) r u u
    rw [hbaseScale] at hdiagRaw
    exact hdiagRaw
  have hdiag : g.inner q (L u) (L u) = g.inner p u u := by
    nlinarith [sq_pos_of_pos hr]
  have hcross : ∀ i, g.inner q (L u) (L (B (some i))) = 0 := by
    intro i
    have horth : g.inner p (r • u) (B (some i)) = 0 := by
      calc
        g.inner p (r • u) (B (some i)) =
            r * g.inner p u (B (some i)) :=
          bilin_smul_left (g.inner p) r u (B (some i))
        _ = 0 := by rw [hperp i, mul_zero]
    have hs := hgauss.2 horth
    have hsRaw : g.inner q (L (r • u)) (L (B (some i))) = 0 := by
      simpa only [q, L] using hs
    have hs' : r * g.inner q (L u) (L (B (some i))) = 0 := by
      rw [hLru] at hsRaw
      rw [bilin_smul_left] at hsRaw
      exact hsRaw
    exact (mul_eq_zero.mp hs').resolve_left hr.ne'
  let e : Option ι ≃ ι ⊕ PUnit.{1} :=
    Equiv.optionEquivSumPUnit.{0} ι
  let D : Matrix PUnit.{1} PUnit.{1} ℝ :=
    Matrix.of fun _ _ => g.inner p u u
  have hblock :
      Matrix.reindex e e (endpointGram (I := I) g p (r • u) B) =
        Matrix.fromBlocks (transverseEndGram (I := I) g p u r B)
          0 0 D := by
    ext a b
    rcases a with i | a
    · rcases b with j | b
      · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
          endpointGram, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
          transverseEndGram, radialCurve]
        rfl
      · cases b
        simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.optionEquivSumPUnit_symm_inl,
          Equiv.optionEquivSumPUnit_symm_inr, endpointGram, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₂, hfield, hBu]
        rw [g.symm]
        exact hcross i
    · cases a
      rcases b with j | b
      · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.optionEquivSumPUnit_symm_inr,
          Equiv.optionEquivSumPUnit_symm_inl, endpointGram, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₁, hfield, hBu]
        exact hcross j
      · cases b
        simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.optionEquivSumPUnit_symm_inr, endpointGram, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₂, D, hfield, hBu]
        exact hdiag
  have hreindexDet :
      (Matrix.reindex e e (endpointGram (I := I) g p (r • u) B)).det =
        (endpointGram (I := I) g p (r • u) B).det :=
    Matrix.det_reindex_self e _
  have hDdet : D.det = g.inner p u u := by
    rw [Matrix.det_unique]
    rfl
  have hdet : (endpointGram (I := I) g p (r • u) B).det =
      (transverseEndGram (I := I) g p u r B).det * D.det := by
    rw [← hreindexDet, hblock, Matrix.det_fromBlocks_zero₂₁]
  rw [hDdet] at hdet
  simpa only [mul_comm] using hdet

omit [Fintype ι] [DecidableEq ι] in
omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma curveGram_end
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E) {r : ℝ}
    (hrad : ‖r • u‖ < expMapC2Radius (I := I) g p) :
    curveGram (I := I) g (radialCurve (I := I) g p u)
        (fun i => radialJacobiField (I := I) g p u (B (some i))) r =
      (r ^ 2) • transverseEndGram (I := I) g p u r B := by
  ext i j
  have hi : radialJacobiField (I := I) g p u (B (some i)) r =
      r • radialJacobiField (I := I) g p (r • u) (B (some i)) 1 := by
    rw [radialJacobi_scale (I := I) g p u (B (some i)) r]
    convert radialJacobi_one_smul
      (I := I) g p (r • u) (B (some i)) r hrad using 1
    all_goals rfl
  have hj : radialJacobiField (I := I) g p u (B (some j)) r =
      r • radialJacobiField (I := I) g p (r • u) (B (some j)) 1 := by
    rw [radialJacobi_scale (I := I) g p u (B (some j)) r]
    convert radialJacobi_one_smul
      (I := I) g p (r • u) (B (some j)) r hrad using 1
    all_goals rfl
  simp only [curveGram, Matrix.of_apply, Matrix.smul_apply, transverseEndGram]
  rw [hi, hj]
  convert bilin_smul_both
      (g.inner (radialCurve (I := I) g p u r)) r
      (radialJacobiField (I := I) g p (r • u) (B (some i)) 1)
      (radialJacobiField (I := I) g p (r • u) (B (some j)) 1) using 1
  all_goals rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma curveGram_det_scale
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E) {r : ℝ}
    (hrad : ‖r • u‖ < expMapC2Radius (I := I) g p) :
    (curveGram (I := I) g (radialCurve (I := I) g p u)
      (fun i => radialJacobiField (I := I) g p u (B (some i))) r).det =
        r ^ (2 * Fintype.card ι) *
          (transverseEndGram (I := I) g p u r B).det := by
  rw [curveGram_end (I := I) g p u B hrad, Matrix.det_smul]
  rw [← pow_mul]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
private lemma model_det_ne
    (B : Module.Basis (Option ι) ℝ E) :
    (modelBasisFor B).det B ≠ 0 :=
  ((modelBasisFor B).isUnit_det B).ne_zero

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma density_det_eq
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u) (hperp : ∀ i, g.inner p u (B (some i)) = 0)
    {r : ℝ} (hr : 0 < r)
    (hrad : ‖r • u‖ < expMapC2Radius (I := I) g p) :
    r ^ (2 * Fintype.card ι) * ((modelBasisFor B).det B) ^ 2 *
        (radialJacobiGram (I := I) g p (r • u)).det =
      g.inner p u u *
        (curveGram (I := I) g (radialCurve (I := I) g p u)
          (fun i => radialJacobiField (I := I) g p u (B (some i))) r).det := by
  have hbasis := endpoint_det_basis (I := I) g p (r • u) B hrad
  have hsplit := endpoint_det_split (I := I) g p u B hBu hperp hr hrad
  have hcurve := curveGram_det_scale (I := I) g p u B hrad
  calc
    r ^ (2 * Fintype.card ι) * ((modelBasisFor B).det B) ^ 2 *
          (radialJacobiGram (I := I) g p (r • u)).det =
        r ^ (2 * Fintype.card ι) *
          (endpointGram (I := I) g p (r • u) B).det := by
      rw [hbasis]
      ring
    _ = r ^ (2 * Fintype.card ι) *
          (g.inner p u u * (transverseEndGram (I := I) g p u r B).det) := by
      rw [hsplit]
    _ = g.inner p u u *
          (r ^ (2 * Fintype.card ι) *
            (transverseEndGram (I := I) g p u r B).det) := by ring
    _ = g.inner p u u *
        (curveGram (I := I) g (radialCurve (I := I) g p u)
          (fun i => radialJacobiField (I := I) g p u (B (some i))) r).det := by
      rw [hcurve]

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem normalDensity_curve
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u)
    (hperp : ∀ i : ι, g.inner p u (B (some i)) = 0)
    {b : ℝ}
    (hsrc : MapsTo (fun r : ℝ => r • u) (Ioo (0 : ℝ) b)
      (expMapDiffeo (I := I) g p).source)
    (hrad : ∀ r ∈ Ioo (0 : ℝ) b,
      ‖r • u‖ < expMapC2Radius (I := I) g p) :
    ∃ c : ℝ, 0 < c ∧
      c = Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B| ∧
      ∀ r ∈ Ioo (0 : ℝ) b,
        r ^ Fintype.card ι * normalChartDensity (I := I) g p (r • u) =
          c * curveDensity (I := I) g (radialCurve (I := I) g p u)
            (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r := by
  let a : ℝ := |(modelBasisFor B).det B|
  let s : ℝ := Real.sqrt (g.inner p u u)
  have hu : u ≠ 0 := by
    rw [← hBu]
    exact B.ne_zero none
  have hguu : 0 < g.inner p u u := g.pos p u hu
  have ha : 0 < a := by
    simpa only [a, abs_pos] using model_det_ne (B := B)
  have hs : 0 < s := Real.sqrt_pos.2 hguu
  refine ⟨s / a, div_pos hs ha, rfl, ?_⟩
  intro r hrIoo
  have hr : 0 < r := hrIoo.1
  have hxsrc : r • u ∈ (expMapDiffeo (I := I) g p).source := hsrc hrIoo
  have hxrad : ‖r • u‖ < expMapC2Radius (I := I) g p := hrad r hrIoo
  have htransLI : LinearIndependent ℝ fun i : ι => B (some i) :=
    B.linearIndependent.comp (fun i : ι => some i) (Option.some_injective ι)
  have hcurveLI : LinearIndependent ℝ fun i : ι =>
      radialJacobiField (I := I) g p u (B (some i)) r :=
    radialJacobi_li (I := I) g p u htransLI hr.ne' hxsrc hxrad
  have hcurvePos : 0 <
      (curveGram (I := I) g (radialCurve (I := I) g p u)
        (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r).det :=
    curveGram_det_pos (I := I) g (radialCurve (I := I) g p u)
      (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r hcurveLI
  have hnormalPos : 0 < (normalGramMatrix (I := I) g p (r • u)).det := by
    simpa only [normalGramMatrix] using
      paramGramMatrix_det_pos (I := I) g (expMapDiffeo (I := I) g p) hxsrc
  have hradialPos : 0 < (radialJacobiGram (I := I) g p (r • u)).det := by
    rw [← normalGram_radialMat (I := I) g p hxsrc hxrad]
    exact hnormalPos
  have hdet := density_det_eq (I := I) g p u B hBu hperp hr hxrad
  have hrpowSq : (r ^ Fintype.card ι) ^ 2 =
      r ^ (2 * Fintype.card ι) := by
    rw [← pow_mul]
    congr 1
    omega
  have haSq : a ^ 2 = ((modelBasisFor B).det B) ^ 2 := by
    simp only [a, sq_abs]
  have hsquares :
      (r ^ Fintype.card ι * a *
          Real.sqrt (radialJacobiGram (I := I) g p (r • u)).det) ^ 2 =
        (s * curveDensity (I := I) g (radialCurve (I := I) g p u)
          (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r) ^ 2 := by
    calc
      (r ^ Fintype.card ι * a *
          Real.sqrt (radialJacobiGram (I := I) g p (r • u)).det) ^ 2 =
          r ^ (2 * Fintype.card ι) * ((modelBasisFor B).det B) ^ 2 *
            (radialJacobiGram (I := I) g p (r • u)).det := by
        rw [mul_pow, mul_pow, hrpowSq, haSq, Real.sq_sqrt hradialPos.le]
      _ = g.inner p u u *
          (curveGram (I := I) g (radialCurve (I := I) g p u)
            (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r).det :=
        hdet
      _ = (s * curveDensity (I := I) g (radialCurve (I := I) g p u)
          (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r) ^ 2 := by
        simp only [s, curveDensity]
        rw [mul_pow, Real.sq_sqrt hguu.le, Real.sq_sqrt hcurvePos.le]
  have hleftNonneg : 0 ≤ r ^ Fintype.card ι * a *
      Real.sqrt (radialJacobiGram (I := I) g p (r • u)).det :=
    mul_nonneg (mul_nonneg (pow_nonneg hr.le _) ha.le) (Real.sqrt_nonneg _)
  have hrightNonneg : 0 ≤ s *
      curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r :=
    mul_nonneg hs.le (Real.sqrt_nonneg _)
  have hroot : r ^ Fintype.card ι * a *
        Real.sqrt (radialJacobiGram (I := I) g p (r • u)).det =
      s * curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r :=
    (sq_eq_sq₀ hleftNonneg hrightNonneg).1 hsquares
  rw [normalDensity_radial (I := I) g p hxsrc hxrad]
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff ha.ne').2
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hroot

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem normalChartDensity_zero_of_perpOrthonormal
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u)
    (hperp : ∀ i, g.inner p u (B (some i)) = 0)
    (hON : ∀ i j, g.inner p (B (some i)) (B (some j)) = if i = j then 1 else 0) :
    normalChartDensity (I := I) g p 0 =
      Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B| := by
  classical
  have hguu_nonneg : 0 ≤ g.inner p u u := by
    rcases eq_or_ne u 0 with hu | hu
    · rw [hu]
      change 0 ≤ g.inner p (0 : TangentSpace I p) (0 : TangentSpace I p)
      have hz : (g.inner p) (0 : TangentSpace I p) = 0 := map_zero (g.inner p)
      rw [hz]
      rfl
    · exact (g.pos p u hu).le
  have ha_ne : (modelBasisFor B).det B ≠ 0 := model_det_ne (B := B)
  have hmfd0 : mfderiv 𝓘(ℝ, E) I (expMapDiffeo (I := I) g p) (0 : E) =
      ContinuousLinearMap.id ℝ E := by
    have h_eventually : expMapDiffeo (I := I) g p =ᶠ[nhds (0 : E)]
        (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)) := by
      refine Filter.eventuallyEq_of_mem
        ((expMapDiffeo (I := I) g p).open_source.mem_nhds
          (zero_mem_expMapDiffeo_source (I := I) g p)) ?_
      intro v hv
      exact expMapDiffeo_apply_eq (I := I) g p hv
    rw [h_eventually.mfderiv_eq]
    exact mfderiv_expMap_at_zero (I := I) g p
  have hparam0 :
      paramGramMatrix (I := I) g (expMapDiffeo (I := I) g p) 0 =
        Matrix.reindex (basisIndexEquiv B) (basisIndexEquiv B)
          (basisGram (g.inner p) (modelBasisFor B)) := by
    ext i j
    simp only [paramGramMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      basisGram, Matrix.of_apply]
    rw [hmfd0, expMapDiffeo_zero]
    rw [show modelBasisFor B ((basisIndexEquiv B).symm i) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i by
      dsimp [modelBasisFor]
      rw [Module.Basis.reindex_apply]
      simp]
    rw [show modelBasisFor B ((basisIndexEquiv B).symm j) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis E j by
      dsimp [modelBasisFor]
      rw [Module.Basis.reindex_apply]
      simp]
    rfl
  have hdet0 :
      (paramGramMatrix (I := I) g (expMapDiffeo (I := I) g p) 0).det =
        (basisGram (g.inner p) (modelBasisFor B)).det := by
    rw [hparam0, Matrix.det_reindex_self]
  have hGramB : (basisGram (g.inner p) B).det = g.inner p u u := by
    let e : Option ι ≃ ι ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit.{0} ι
    let D : Matrix PUnit.{1} PUnit.{1} ℝ := Matrix.of fun _ _ => g.inner p u u
    have hblock :
        Matrix.reindex e e (basisGram (g.inner p) B) =
          Matrix.fromBlocks (1 : Matrix ι ι ℝ) 0 0 D := by
      ext a b
      rcases a with i | a
      · rcases b with j | b
        · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
            basisGram, Matrix.of_apply, Matrix.fromBlocks_apply₁₁]
          exact hON i j
        · cases b
          simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr,
            basisGram, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, hBu, D]
          rw [g.symm p (B (some i)) u]
          exact hperp i
      · cases a
        rcases b with j | b
        · simp only [e, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.optionEquivSumPUnit_symm_inr, Equiv.optionEquivSumPUnit_symm_inl,
            basisGram, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, hBu]
          exact hperp j
        · cases b
          rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
          change g.inner p (B none) (B none) = D PUnit.unit PUnit.unit
          rw [hBu]
          rfl
    have hreindexDet : (Matrix.reindex e e (basisGram (g.inner p) B)).det =
        (basisGram (g.inner p) B).det := Matrix.det_reindex_self e _
    have hDdet : D.det = g.inner p u u := by
      rw [Matrix.det_unique]
      rfl
    rw [← hreindexDet, hblock, Matrix.det_fromBlocks_zero₂₁]
    simp
    rfl
  have hdetrel : (basisGram (g.inner p) B).det =
      ((modelBasisFor B).det B) ^ 2 * (basisGram (g.inner p) (modelBasisFor B)).det := by
    have h := gram_det_change (β := g.inner p) (L := ContinuousLinearMap.id ℝ E)
      (e := modelBasisFor B) (B := B)
    have hleft : basisGram (g.inner p) (fun i => (ContinuousLinearMap.id ℝ E) (B i)) =
        basisGram (g.inner p) B := by
      ext i j
      rfl
    have hright : basisGram (g.inner p)
        (fun i => (ContinuousLinearMap.id ℝ E) ((modelBasisFor B) i)) =
        basisGram (g.inner p) (modelBasisFor B) := by
      ext i j
      rfl
    exact (congrArg Matrix.det hleft).symm.trans
      (h.trans (congrArg (fun A => ((modelBasisFor B).det B) ^ 2 * A.det) hright))
  have hXeq : (basisGram (g.inner p) (modelBasisFor B)).det =
      g.inner p u u / ((modelBasisFor B).det B) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 ha_ne)]
    rw [mul_comm]
    exact ((hGramB.symm).trans hdetrel).symm
  have hXnonneg : 0 ≤ (basisGram (g.inner p) (modelBasisFor B)).det := by
    rw [hXeq]
    exact div_nonneg hguu_nonneg (sq_nonneg _)
  have hmain :
      Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B| =
        Real.sqrt ((basisGram (g.inner p) (modelBasisFor B)).det) := by
    have hsq :
        (Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B|) ^ 2 =
          (Real.sqrt ((basisGram (g.inner p) (modelBasisFor B)).det)) ^ 2 := by
      calc
        (Real.sqrt (g.inner p u u) / |(modelBasisFor B).det B|) ^ 2 =
            g.inner p u u / ((modelBasisFor B).det B) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hguu_nonneg, sq_abs]
        _ = (basisGram (g.inner p) (modelBasisFor B)).det := hXeq.symm
        _ = (Real.sqrt ((basisGram (g.inner p) (modelBasisFor B)).det)) ^ 2 :=
          (Real.sq_sqrt hXnonneg).symm
    exact (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      (Real.sqrt_nonneg _)).1 hsq
  rw [normalChartDensity_apply, paramDensity_apply, hdet0]
  exact hmain.symm

end PolarDensity

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Radial/Gram.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Bishop/Radial.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Filter Set Bundle
open scoped ContDiff Manifold Matrix.Norms.Elementwise Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace VolumeComparison

open BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

private noncomputable def familyCoeffMap
    {ι : Type*} [Fintype ι] (v : ι → E) :
    EuclideanSpace ℝ ι →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (toEuclidean (E := E)).toLinearEquiv.toLinearMap.comp
    ((Fintype.linearCombination ℝ v).comp
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)

omit [NeZero (Module.finrank ℝ E)] in
private lemma familyCoeffMap_apply
    {ι : Type*} [Fintype ι] (v : ι → E)
    (c : EuclideanSpace ℝ ι) :
    familyCoeffMap (E := E) v c =
      toEuclidean (E := E) (∑ i, c i • v i) := by
  change toEuclidean (E := E) (∑ i, c i • v i) =
    toEuclidean (E := E) (∑ i, c i • v i)
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_coeff_ge
    {ι : Type*} [Fintype ι]
    (v : ι → E) (hv : LinearIndependent ℝ v) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c : EuclideanSpace ℝ ι, ‖c‖ = 1 →
        δ ≤ ‖familyCoeffMap (E := E) v c‖ := by
  have hinj : Function.Injective (familyCoeffMap (E := E) v) := by
    intro c d hcd
    apply (WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective
    apply hv.fintypeLinearCombination_injective
    apply (toEuclidean (E := E)).injective
    exact hcd
  rcases (familyCoeffMap (E := E) v).injective_iff_antilipschitz.mp hinj with
    ⟨K, _hK, hanti⟩
  refine ⟨1 / ((K : ℝ) + 1), by positivity, ?_⟩
  intro c hc
  have hdist := hanti.le_mul_dist c 0
  have hone : 1 ≤ (K : ℝ) * ‖familyCoeffMap (E := E) v c‖ := by
    simpa only [dist_zero_right, hc, map_zero, norm_zero] using hdist
  have hK_le : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
  have hone' : 1 ≤ ((K : ℝ) + 1) * ‖familyCoeffMap (E := E) v c‖ :=
    hone.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))
  exact (div_le_iff₀ (by positivity : 0 < (K : ℝ) + 1)).2 (by
    simpa only [one_mul, mul_comm] using hone')

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartCoeff_sum
    (w : E) :
    (∑ i, (toEuclidean (E := E) w) i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) = w := by
  let b :=
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
  have hsum :
      toEuclidean (E := E) w =
        ∑ i, (toEuclidean (E := E) w) i •
          EuclideanSpace.single i (1 : ℝ) := by
    simpa [b, EuclideanSpace.basisFun_apply] using
      (b.sum_repr (toEuclidean (E := E) w)).symm
  calc
    (∑ i, (toEuclidean (E := E) w) i • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) =
        (toEuclidean (E := E)).symm
          (∑ i, (toEuclidean (E := E) w) i •
            EuclideanSpace.single i (1 : ℝ)) := by
      rw [map_sum]
      simp only [map_smul, DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply]
    _ = (toEuclidean (E := E)).symm (toEuclidean (E := E) w) :=
      congrArg (toEuclidean (E := E)).symm hsum.symm
    _ = w := (toEuclidean (E := E)).symm_apply_apply w

omit [NeZero (Module.finrank ℝ E)] in
private lemma abs_quad_sub_le
    {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (hc : ‖c‖ = 1) :
    |dotProduct (⇑c) (Matrix.mulVec (A - B) (⇑c))| ≤
      (Fintype.card ι : ℝ) ^ 2 * ‖A - B‖ := by
  classical
  have hc_le (i : ι) : |c i| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← hc]
    exact PiLp.norm_apply_le c i
  have hentry (i j : ι) : |(A - B) i j| ≤ ‖A - B‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm ((A - B) i) j).trans
      (norm_le_pi_norm (A - B) i)
  have hexpand :
      dotProduct (⇑c) (Matrix.mulVec (A - B) (⇑c)) =
        ∑ i, ∑ j, c i * ((A - B) i j * c j) := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hexpand]
  calc
    |∑ i, ∑ j, c i * ((A - B) i j * c j)| ≤
        ∑ i, |∑ j, c i * ((A - B) i j * c j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |c i * ((A - B) i j * c j)| := by
      exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, ∑ _j : ι, ‖A - B‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      rw [← mul_assoc]
      have hpair : |c i| * |(A - B) i j| ≤ 1 * ‖A - B‖ :=
        mul_le_mul (hc_le i) (hentry i j) (abs_nonneg _) zero_le_one
      exact (mul_le_mul hpair (hc_le j) (abs_nonneg _)
        (mul_nonneg zero_le_one (norm_nonneg _))).trans_eq (by ring)
    _ = (Fintype.card ι : ℝ) ^ 2 * ‖A - B‖ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma quad_sub
    {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) (c : ι → ℝ) :
    dotProduct c (Matrix.mulVec (A - B) c) =
      dotProduct c (Matrix.mulVec A c) -
        dotProduct c (Matrix.mulVec B c) := by
  classical
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum :
      ∑ j, (A i j - B i j) * c j =
        (∑ j, A i j * c j) - ∑ j, B i j * c j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  ring

omit [T2Space M]
  [SigmaCompactSpace M] in
theorem exists_radial_base
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    ∃ B : ℝ, 0 < B ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ d : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖d‖ = 1 →
          B ^ 2 ≤
            g.inner (radialCurve (I := I) g p x t)
              (radialJacobiField (I := I) g p (t • x)
                (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1)
              (radialJacobiField (I := I) g p (t • x)
                (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  have hn : 0 < n := NeZero.pos n
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨B₀, hB₀, hunit⟩ := exists_unitCoeff_ge (I := I) g p
  let ε : ℝ := B₀ ^ 2 / (2 * (n : ℝ) ^ 2)
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  let A₀ := normalGramMatrix (I := I) g p 0
  have hclose0 : ∀ᶠ y in 𝓝 (0 : E),
      normalGramMatrix (I := I) g p y ∈ Metric.ball A₀ ε :=
    (normalGram_contAt (I := I) g p)
      (Metric.ball_mem_nhds A₀ hε)
  have htx : Tendsto (fun t : ℝ => t • x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hc : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hc0 : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 (0 : E)) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    change Tendsto (fun t : ℝ => t • x) (𝓝 0 ⊓ 𝓟 (Ioi 0)) (𝓝 (0 : E))
    exact hc0.mono_left inf_le_left
  have hclose : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      normalGramMatrix (I := I) g p (t • x) ∈ Metric.ball A₀ ε :=
    htx.eventually hclose0
  have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t • x ∈ (expMapDiffeo (I := I) g p).source :=
    htx.eventually ((expMapDiffeo (I := I) g p).open_source.mem_nhds
      (zero_mem_expMapDiffeo_source (I := I) g p))
  have hrad : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖t • x‖ < expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hzeroRad : ‖(0 : E)‖ < expMapC2Radius (I := I) g p := by
    simpa using expMapC2Radius_pos (I := I) g p
  have hzeroSource : (0 : E) ∈ (expMapDiffeo (I := I) g p).source :=
    zero_mem_expMapDiffeo_source (I := I) g p
  have hbaseQuad
      (d : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      dotProduct (⇑d) (Matrix.mulVec A₀ (⇑d)) =
        g.inner p (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
          (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := by
    dsimp only [A₀]
    rw [normalGram_radialMat (I := I) g p hzeroSource hzeroRad]
    rw [radialJacobiGram_quadratic (I := I) g p]
    have hpoint :
        (expMap (I := I) g p
          (show TangentSpace I p from (0 : E)) : M) = p :=
      expMap_zero (I := I) g p
    rw [hpoint]
    have hJzero (j : Fin (Module.finrank ℝ E)) :
        radialJacobiField (I := I) g p 0 ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1 =
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j := by
      rw [radialJacobi_one (I := I) g p 0 _ hzeroRad]
      simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply]
      rw [mfderiv_expMap_at_zero (I := I) g p]
      rfl
    simp_rw [hJzero]
    rfl
  have hscale : (n : ℝ) ^ 2 * ε = B₀ ^ 2 / 2 := by
    dsimp only [ε]
    field_simp [ne_of_gt hnR]
  refine ⟨B₀ / 2, div_pos hB₀ (by norm_num), ?_⟩
  filter_upwards [hclose, hsrc, hrad] with t hcloseT hsrcT hradT
  intro d hd
  let A := normalGramMatrix (I := I) g p (t • x)
  have hnorm : ‖A - A₀‖ < ε := by
    simpa only [A, Metric.mem_ball, dist_eq_norm] using hcloseT
  have hpert := abs_quad_sub_le A A₀ d hd
  have hpertN :
      |dotProduct (⇑d) (Matrix.mulVec (A - A₀) (⇑d))| ≤
        (n : ℝ) ^ 2 * ‖A - A₀‖ := by
    simpa only [Fintype.card_fin, n] using hpert
  have hpert' :
      |dotProduct (⇑d) (Matrix.mulVec A (⇑d)) -
          dotProduct (⇑d) (Matrix.mulVec A₀ (⇑d))| < B₀ ^ 2 / 2 := by
    rw [← quad_sub A A₀ (⇑d)]
    exact hpertN.trans_lt
      ((mul_lt_mul_of_pos_left hnorm (sq_pos_of_pos hnR)).trans_eq hscale)
  have hbaseNonneg : 0 ≤
      g.inner p (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
        (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := by
    have hself (w : E) : 0 ≤ g.inner p w w := by
      by_cases hw : w = 0
      · subst w
        have hz : g.inner p (0 : E) = (0 : E →L[ℝ] ℝ) :=
          (g.inner p).map_zero
        have hz' : g.inner p (0 : E) (0 : E) = 0 := by
          calc
            g.inner p (0 : E) (0 : E) = (0 : E →L[ℝ] ℝ) (0 : E) :=
              congrArg (fun L : E →L[ℝ] ℝ => L (0 : E)) hz
            _ = 0 := rfl
        exact hz'.ge
      · exact (g.pos p w hw).le
    exact hself _
  have hbaseLower : B₀ ^ 2 ≤
      dotProduct (⇑d) (Matrix.mulVec A₀ (⇑d)) := by
    rw [hbaseQuad d]
    have hsqrt := hunit d hd
    nlinarith [Real.sq_sqrt hbaseNonneg]
  have hquadLower : (B₀ / 2) ^ 2 ≤
      dotProduct (⇑d) (Matrix.mulVec A (⇑d)) := by
    rcases abs_lt.mp hpert' with ⟨hlo, _⟩
    nlinarith [sq_pos_of_pos hB₀]
  have hAt : dotProduct (⇑d) (Matrix.mulVec A (⇑d)) =
      g.inner (radialCurve (I := I) g p x t)
        (radialJacobiField (I := I) g p (t • x)
          (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1)
        (radialJacobiField (I := I) g p (t • x)
          (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1) := by
    dsimp only [A]
    rw [normalGram_radialMat (I := I) g p hsrcT hradT]
    rw [radialJacobiGram_quadratic (I := I) g p]
    change g.inner (radialCurve (I := I) g p x t)
        (∑ i, d i • radialJacobiField (I := I) g p (t • x)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) 1)
        (∑ i, d i • radialJacobiField (I := I) g p (t • x)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) 1) = _
    have hsum :
        (∑ i, d i • radialJacobiField (I := I) g p (t • x)
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) 1) =
          radialJacobiField (I := I) g p (t • x)
            (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1 :=
      (radialJacobi_one_sum (I := I) g p (t • x) (⇑d) hradT).symm
    exact congrArg
      (fun z => g.inner (radialCurve (I := I) g p x t) z z) hsum
  rwa [hAt] at hquadLower

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialRatio_ge
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (v : ι → E)
    (q B : ℝ) (hq : 0 ≤ q) (hB : 0 < B)
    (hv : LinearIndependent ℝ v)
    (hone : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ c : EuclideanSpace ℝ ι, ‖c‖ = 1 →
        B ^ 2 ≤
          g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p (t • x)
              (∑ i, c i • v i) 1)
            (radialJacobiField (I := I) g p (t • x)
              (∑ i, c i • v i) 1)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ curveDensity (I := I) g (radialCurve (I := I) g p x)
            (fun i => radialJacobiField (I := I) g p x (v i)) t /
          hyperbolicDensity q (Fintype.card ι) t := by
  have htx : Tendsto (fun t : ℝ => t • x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hc : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hc0 : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 (0 : E)) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    change Tendsto (fun t : ℝ => t • x) (𝓝 0 ⊓ 𝓟 (Ioi 0)) (𝓝 (0 : E))
    exact hc0.mono_left inf_le_left
  have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t • x ∈ (expMapDiffeo (I := I) g p).source := by
    exact htx.eventually ((expMapDiffeo (I := I) g p).open_source.mem_nhds
      (zero_mem_expMapDiffeo_source (I := I) g p))
  have hrad : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖t • x‖ < expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hLI : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      LinearIndependent ℝ fun i =>
        radialJacobiField (I := I) g p x (v i) t := by
    filter_upwards [hsrc, hrad, self_mem_nhdsWithin] with t htsrc htrad ht
    change 0 < t at ht
    exact radialJacobi_li (I := I) g p x hv ht.ne' htsrc htrad
  have hdir : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ c : EuclideanSpace ℝ ι, ‖c‖ = 1 →
        (B * t) ^ 2 ≤
          g.inner (radialCurve (I := I) g p x t)
            (∑ i, c i • radialJacobiField (I := I) g p x (v i) t)
            (∑ i, c i • radialJacobiField (I := I) g p x (v i) t) := by
    filter_upwards [hone, hrad, self_mem_nhdsWithin] with t honeT htrad ht
    change 0 < t at ht
    intro c hc
    let J := radialJacobiField (I := I) g p (t • x) (∑ i, c i • v i) 1
    have hsum :
        (∑ i, c i • radialJacobiField (I := I) g p x (v i) t) = t • J := by
      rw [← radialJacobi_sum_at (I := I) g p x v (⇑c) t htrad]
      rw [radialJacobi_scale (I := I) g p x (∑ i, c i • v i) t]
      dsimp only [J]
      rw [radialJacobi_one_smul (I := I) g p (t • x)
        (∑ i, c i • v i) t htrad]
    have hscale_aux (z : TangentSpace I (radialCurve (I := I) g p x t)) :
        g.inner (radialCurve (I := I) g p x t) (t • z) (t • z) =
          t ^ 2 * g.inner (radialCurve (I := I) g p x t) z z := by
      rw [map_smul (g.inner _), smul_apply,
        map_smul (g.inner _ z), smul_eq_mul, smul_eq_mul]
      ring
    have hscale : g.inner (radialCurve (I := I) g p x t) (t • J) (t • J) =
        t ^ 2 * g.inner (radialCurve (I := I) g p x t) J J := hscale_aux J
    calc
      (B * t) ^ 2 ≤
          g.inner (radialCurve (I := I) g p x t) (t • J) (t • J) := by
            rw [hscale]
            calc
              (B * t) ^ 2 = t ^ 2 * B ^ 2 := by ring
              _ ≤ t ^ 2 * g.inner (radialCurve (I := I) g p x t) J J :=
                mul_le_mul_of_nonneg_left (honeT c hc) (sq_nonneg t)
      _ = g.inner (radialCurve (I := I) g p x t)
          (∑ i, c i • radialJacobiField (I := I) g p x (v i) t)
          (∑ i, c i • radialJacobiField (I := I) g p x (v i) t) := by
            exact (congrArg (fun z =>
              g.inner (radialCurve (I := I) g p x t) z z) hsum).symm
  exact denRatio_ge_of_dir (I := I) g (radialCurve (I := I) g p x)
    (fun i => radialJacobiField (I := I) g p x (v i)) q B hq hB hLI hdir

omit [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem radialRatio_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (v : ι → E)
    (q B : ℝ) (hq : 0 ≤ q) (hB : 0 < B)
    (hv : LinearIndependent ℝ v)
    (hbase : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ d : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)), ‖d‖ = 1 →
        B ^ 2 ≤
          g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p (t • x)
              (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1)
            (radialJacobiField (I := I) g p (t • x)
              (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) 1)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ curveDensity (I := I) g (radialCurve (I := I) g p x)
            (fun i => radialJacobiField (I := I) g p x (v i)) t /
          hyperbolicDensity q (Fintype.card ι) t := by
  rcases exists_coeff_ge (E := E) v hv with ⟨δ, hδ, hcoeff⟩
  have htx : Tendsto (fun t : ℝ => t • x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hc : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hc0 : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 (0 : E)) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    change Tendsto (fun t : ℝ => t • x) (𝓝 0 ⊓ 𝓟 (Ioi 0)) (𝓝 (0 : E))
    exact hc0.mono_left inf_le_left
  have hrad : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖t • x‖ < expMapC2Radius (I := I) g p := by
    have hball := htx.eventually
      (Metric.ball_mem_nhds (0 : E) (expMapC2Radius_pos (I := I) g p))
    filter_upwards [hball] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hone : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ c : EuclideanSpace ℝ ι, ‖c‖ = 1 →
        (δ * B) ^ 2 ≤
          g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p (t • x)
              (∑ i, c i • v i) 1)
            (radialJacobiField (I := I) g p (t • x)
              (∑ i, c i • v i) 1) := by
    filter_upwards [hbase, hrad] with t hbaseT htrad
    intro c hc
    let w : E := ∑ i, c i • v i
    let d : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      familyCoeffMap (E := E) v c
    have hdge : δ ≤ ‖d‖ := by
      exact hcoeff c hc
    have hdpos : 0 < ‖d‖ := hδ.trans_le hdge
    let u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := ‖d‖⁻¹ • d
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hdpos)]
      exact inv_mul_cancel₀ hdpos.ne'
    let z : E := ∑ j, u j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j
    have hd : d = toEuclidean (E := E) w := by
      simpa only [d, w] using familyCoeffMap_apply (E := E) v c
    have hdsum : (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) = w := by
      rw [hd]
      exact chartCoeff_sum (E := E) w
    have hdu : d = ‖d‖ • u := by
      dsimp only [u]
      rw [smul_smul]
      simp only [mul_inv_cancel₀ hdpos.ne', one_smul]
    have hsumdu :
        (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) = ‖d‖ • z := by
      calc
        (∑ j, d j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) =
            ∑ j, (‖d‖ • u) j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j :=
          congrArg (fun a : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
            ∑ j, a j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) hdu
        _ = ‖d‖ • z := by
          dsimp only [z]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change (‖d‖ * u j) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j =
            ‖d‖ • (u j • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
          rw [mul_smul]
    have hw : w = ‖d‖ • z := by
      rw [← hdsum]
      exact hsumdu
    have hmodel : B ^ 2 ≤
        g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p (t • x) z 1)
          (radialJacobiField (I := I) g p (t • x) z 1) := by
      exact hbaseT u hu
    have hJ :
        radialJacobiField (I := I) g p (t • x) w 1 =
          ‖d‖ • radialJacobiField (I := I) g p (t • x) z 1 := by
      rw [hw]
      exact radialJacobi_one_smul (I := I) g p (t • x) z ‖d‖ htrad
    have hscale :
        g.inner (radialCurve (I := I) g p x t)
            (‖d‖ • radialJacobiField (I := I) g p (t • x) z 1)
            (‖d‖ • radialJacobiField (I := I) g p (t • x) z 1) =
          ‖d‖ ^ 2 *
            g.inner (radialCurve (I := I) g p x t)
              (radialJacobiField (I := I) g p (t • x) z 1)
              (radialJacobiField (I := I) g p (t • x) z 1) := by
      have hscale_aux
          (y : TangentSpace I (radialCurve (I := I) g p x t)) :
          g.inner (radialCurve (I := I) g p x t) (‖d‖ • y) (‖d‖ • y) =
            ‖d‖ ^ 2 * g.inner (radialCurve (I := I) g p x t) y y := by
        rw [map_smul (g.inner _), smul_apply,
          map_smul (g.inner _ y), smul_eq_mul, smul_eq_mul]
        ring
      exact hscale_aux (radialJacobiField (I := I) g p (t • x) z 1)
    have hδsq : δ ^ 2 ≤ ‖d‖ ^ 2 :=
      (sq_le_sq₀ hδ.le (norm_nonneg d)).2 hdge
    calc
      (δ * B) ^ 2 = δ ^ 2 * B ^ 2 := by ring
      _ ≤ ‖d‖ ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_right hδsq (sq_nonneg B)
      _ ≤ ‖d‖ ^ 2 *
          g.inner (radialCurve (I := I) g p x t)
            (radialJacobiField (I := I) g p (t • x) z 1)
            (radialJacobiField (I := I) g p (t • x) z 1) :=
        mul_le_mul_of_nonneg_left hmodel (sq_nonneg ‖d‖)
      _ = g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p (t • x) w 1)
          (radialJacobiField (I := I) g p (t • x) w 1) := by
        rw [hJ, hscale]
      _ = g.inner (radialCurve (I := I) g p x t)
          (radialJacobiField (I := I) g p (t • x)
            (∑ i, c i • v i) 1)
          (radialJacobiField (I := I) g p (t • x)
            (∑ i, c i • v i) 1) := by rfl
  exact radialRatio_ge (I := I) g p x v q (δ * B) hq (mul_pos hδ hB) hv hone

omit [T2Space M] [SigmaCompactSpace M] in
theorem radialRatio_auto
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (x : E) (v : ι → E)
    (q : ℝ) (hq : 0 ≤ q) (hv : LinearIndependent ℝ v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ curveDensity (I := I) g (radialCurve (I := I) g p x)
            (fun i => radialJacobiField (I := I) g p x (v i)) t /
          hyperbolicDensity q (Fintype.card ι) t := by
  obtain ⟨B, hB, hbase⟩ := exists_radial_base (I := I) g p x
  exact radialRatio_basis (I := I) g p x v q B hq hB hv hbase

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem curveMean_radialJacobiField_le_hyperbolicMeanCurv
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (hu : u ≠ 0)
    (v : ι → E) (hv : LinearIndependent ℝ v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (q L : ℝ) (hq : 0 ≤ q)
    (hdom : ∀ t ∈ Ioo (0 : ℝ) L,
      (show TangentSpace I p from t • u) ∈ expDomain (I := I) g p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) L,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun x : E => expMap (I := I) g p (show TangentSpace I p from x)) (t • u)))
    (hRic : ∀ t ∈ Ioo (0 : ℝ) L,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (radialCurve (I := I) g p u t)
            (curveVelocity (I := I) (radialCurve (I := I) g p u) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p u) t) ≤
        ricciTensor (I := I) g (radialCurve (I := I) g p u t)
          (curveVelocity (I := I) (radialCurve (I := I) g p u) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p u) t)) :
    ∀ t ∈ Ioo (0 : ℝ) L,
      curveMean (I := I) g (radialCurve (I := I) g p u)
        (fun i => radialJacobiField (I := I) g p u (v i)) t ≤
      hyperbolicMeanCurv (q * Real.sqrt (g.inner p u u)) (Module.finrank ℝ E - 1) t := by
  by_cases hd0 : Module.finrank ℝ E - 1 = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (hcard.trans hd0)
    intro t ht
    simp [curveMean, Matrix.trace, hyperbolicMeanCurv, hd0]
  have hd : 0 < Module.finrank ℝ E - 1 := Nat.pos_of_ne_zero hd0
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let γ := radialCurve (I := I) g p u
  let V : ι → ∀ t, TangentSpace I (γ t) := fun i => radialJacobiField (I := I) g p u (v i)
  let a : ℝ := Real.sqrt (g.inner p u u)
  have ha : 0 < a := Real.sqrt_pos.mpr (g.pos p u hu)
  have hγ t (ht : t ∈ Ioo (0 : ℝ) L) : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
    ((contMDiffAt_expMap (I := I) g p (hdom t ht)).comp t
      (contMDiff_id.smul (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun _ : ℝ => u))).contMDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hspeed t (ht : t ∈ Ioo (0 : ℝ) L) :
      g.inner (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) = a ^ 2 :=
    (inner_curveVelocity_expMap_smul (I := I) g p u (hdom t ht)).trans
      (Real.sq_sqrt (g.pos p u hu).le).symm
  have hVperp t (ht : t ∈ Ioo (0 : ℝ) L) i :
      g.inner (γ t) (curveVelocity (I := I) γ t) (V i t) = 0 := by
    have h := inner_curveVelocity_radialJacobiField (I := I) g p u (v i) (hdom t ht)
    dsimp only at h
    rw [hperp i, mul_zero] at h
    exact h
  have hDVperp t (ht : t ∈ Ioo (0 : ℝ) L) i :
      g.inner (γ t) (curveVelocity (I := I) γ t) (covDerivAlong (I := I) g γ (V i) t) = 0 :=
    (inner_curveVelocity_covDerivAlong_radialJacobiField (I := I) g p u (v i)
      (hdom t ht)).trans (hperp i)
  have hVdiff t (ht : t ∈ Ioo (0 : ℝ) L) i :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t :=
    differentiableAt_chartRep_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hDVdiff t (ht : t ∈ Ioo (0 : ℝ) L) i :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (covDerivAlong (I := I) g γ (V i)) t) t :=
    differentiableAt_chartRep_covDerivAlong_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hLI t (ht : t ∈ Ioo (0 : ℝ) L) : LinearIndependent ℝ (fun i => V i t) :=
    linearIndependent_radialJacobiField (I := I) g p u hv ht.1.ne' (hdom t ht) (hinj t ht)
  have hW t (ht : t ∈ Ioo (0 : ℝ) L) i j :
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 :=
    jacobiWronskian_radialJacobiField_eq_zero (I := I) g p u (v i) (v j) (hdom t ht)
  have hJ t (ht : t ∈ Ioo (0 : ℝ) L) i : IsJacobiAt (I := I) g γ (V i) t :=
    isJacobiAt_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hRatioLower : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        C ≤ curveDensity (I := I) g γ V t /
          hyperbolicDensity (q * a) (Module.finrank ℝ E - 1) t := by
    simpa only [hcard] using!
      (exists_pos_eventually_le_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
        g p u v (q * a) hv)
  exact curveMean_le_on (I := I) (n := 1) le_rfl g γ V q a L hq ha hcard hd hγ hspeed
    hVperp hDVperp hVdiff hDVdiff hLI hW hJ hRic hRatioLower

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (hu : u ≠ 0)
    (v : ι → E) (hv : LinearIndependent ℝ v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (q L : ℝ) (hq : 0 ≤ q)
    (hdom : ∀ t ∈ Ioo (0 : ℝ) L,
      (show TangentSpace I p from t • u) ∈ expDomain (I := I) g p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) L,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun x : E => expMap (I := I) g p (show TangentSpace I p from x)) (t • u)))
    (hRic : ∀ t ∈ Ioo (0 : ℝ) L,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (radialCurve (I := I) g p u t)
            (curveVelocity (I := I) (radialCurve (I := I) g p u) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p u) t) ≤
        ricciTensor (I := I) g (radialCurve (I := I) g p u t)
          (curveVelocity (I := I) (radialCurve (I := I) g p u) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p u) t)) :
    AntitoneOn
      (fun t => curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => radialJacobiField (I := I) g p u (v i)) t /
          hyperbolicDensity (q * Real.sqrt (g.inner p u u)) (Module.finrank ℝ E - 1) t)
      (Ioo (0 : ℝ) L) := by
  let γ := radialCurve (I := I) g p u
  let V : ι → ∀ t, TangentSpace I (γ t) := fun i => radialJacobiField (I := I) g p u (v i)
  have hγ t (ht : t ∈ Ioo (0 : ℝ) L) : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t :=
    ((contMDiffAt_expMap (I := I) g p (hdom t ht)).comp t
      (contMDiff_id.smul (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun _ : ℝ => u))).contMDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hVdiff t (ht : t ∈ Ioo (0 : ℝ) L) i :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t :=
    differentiableAt_chartRep_radialJacobiField (I := I) g p u (v i) (hdom t ht)
  have hLI t (ht : t ∈ Ioo (0 : ℝ) L) : LinearIndependent ℝ (fun i => V i t) :=
    linearIndependent_radialJacobiField (I := I) g p u hv ht.1.ne' (hdom t ht) (hinj t ht)
  have hW t (ht : t ∈ Ioo (0 : ℝ) L) i j :
      jacobiWronskian (I := I) g γ (V i) (V j) t = 0 :=
    jacobiWronskian_radialJacobiField_eq_zero (I := I) g p u (v i) (v j) (hdom t ht)
  exact curveRatio_anti (I := I) (n := 1) le_rfl g γ V
    (q * Real.sqrt (g.inner p u u)) L (Module.finrank ℝ E - 1)
    (mul_nonneg hq (Real.sqrt_nonneg _)) hγ hVdiff hLI hW
    (curveMean_radialJacobiField_le_hyperbolicMeanCurv (I := I) g p u hu v hv hperp
      hcard q L hq hdom hinj hRic)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem curveDensity_radialJacobiField_le_mul_hyperbolicDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) (hu : u ≠ 0)
    (v : ι → E) (hv : LinearIndependent ℝ v)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (q L : ℝ) (hq : 0 ≤ q)
    (hdom : ∀ t ∈ Ioo (0 : ℝ) L,
      (show TangentSpace I p from t • u) ∈ expDomain (I := I) g p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) L,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun x : E => expMap (I := I) g p (show TangentSpace I p from x)) (t • u)))
    (hRic : ∀ t ∈ Ioo (0 : ℝ) L,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (radialCurve (I := I) g p u t)
            (curveVelocity (I := I) (radialCurve (I := I) g p u) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p u) t) ≤
        ricciTensor (I := I) g (radialCurve (I := I) g p u t)
          (curveVelocity (I := I) (radialCurve (I := I) g p u) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p u) t)) :
    ∀ t ∈ Ioo (0 : ℝ) L,
      curveDensity (I := I) g (radialCurve (I := I) g p u)
        (fun i => radialJacobiField (I := I) g p u (v i)) t ≤
      curveDensity (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0 *
      hyperbolicDensity (q * Real.sqrt (g.inner p u u)) (Module.finrank ℝ E - 1) t := by
  let γ := radialCurve (I := I) g p u
  let V : ι → ∀ t, TangentSpace I (γ t) := fun i => radialJacobiField (I := I) g p u (v i)
  let R : ℝ → ℝ := fun t => curveDensity (I := I) g γ V t /
    hyperbolicDensity (q * Real.sqrt (g.inner p u u)) (Module.finrank ℝ E - 1) t
  let D : ℝ := curveDensity (I := I) g (fun _ : ℝ => p)
    (fun i (_ : ℝ) => (show TangentSpace I p from v i)) 0
  have hlim : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 D) := by
    simpa only [hcard] using!
      (tendsto_curveDensity_radialJacobiField_div_hyperbolicDensity
        (I := I) g p u v (q * Real.sqrt (g.inner p u u)))
  have hanti : AntitoneOn R (Ioo (0 : ℝ) L) :=
    antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
      g p u hu v hv hperp hcard q L hq hdom hinj hRic
  intro t ht
  have hupper : ∀ᶠ s in 𝓝[>] (0 : ℝ), R t ≤ R s := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht.1).filter_mono inf_le_left]
      with s hs hst
    exact hanti ⟨hs, hst.trans ht.2⟩ ht hst.le
  have hle : R t ≤ D := ge_of_tendsto hlim hupper
  exact (div_le_iff₀ (hyperbolicDensity_pos
    (mul_nonneg hq (Real.sqrt_nonneg _)) ht.1)).mp hle

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
theorem exists_radius_radialJacobiField_comparison
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : E) (v : ι → E) (q b : ℝ),
      ‖x‖ < r →
      x ≠ 0 →
      LinearIndependent ℝ v →
      (∀ i, g.inner p x (v i) = 0) →
      0 ≤ q → b ≤ 1 →
      Fintype.card ι = Module.finrank ℝ E - 1 →
      RicciBoundedBelow (I := I) g
        (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2)) →
      (∀ t ∈ Ioo (0 : ℝ) b,
          curveMean (I := I) g (radialCurve (I := I) g p x)
              (fun i => radialJacobiField (I := I) g p x (v i)) t ≤
            hyperbolicMeanCurv (q * Real.sqrt (g.inner p x x))
              (Module.finrank ℝ E - 1) t) ∧
        AntitoneOn
          (fun t =>
            curveDensity (I := I) g (radialCurve (I := I) g p x)
                (fun i => radialJacobiField (I := I) g p x (v i)) t /
              hyperbolicDensity (q * Real.sqrt (g.inner p x x))
                (Module.finrank ℝ E - 1) t)
          (Ioo (0 : ℝ) b) := by
  refine ⟨expMapC2Radius (I := I) g p, expMapC2Radius_pos (I := I) g p, ?_⟩
  intro x v q b hx hxne hv hperp hq hb hcard hRic
  have hsmall t (ht : t ∈ Ioo (0 : ℝ) b) :
      ‖t • x‖ < expMapC2Radius (I := I) g p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_right (ht.2.le.trans hb) (norm_nonneg x)).trans_lt
      (by simpa only [one_mul] using hx)
  have hdom t (ht : t ∈ Ioo (0 : ℝ) b) :=
    mem_expDomain_of_norm_lt_radius (I := I) g p (hsmall t ht)
  have hinj t (ht : t ∈ Ioo (0 : ℝ) b) :
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun y : E => expMap (I := I) g p (show TangentSpace I p from y)) (t • x)) := by
    have hsrc := mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p (hsmall t ht)
    rw [← expDiffeo_mfderiv (I := I) g p hsrc]
    have hlocal := PartialDiffeomorph.isLocalDiffeomorphAt
      (I := 𝓘(ℝ, E)) (J := I) (n := 1) (expMapDiffeo (I := I) g p) hsrc
    exact (hlocal.mfderivToContinuousLinearEquiv (by norm_num)).injective
  have hRicγ t (_ht : t ∈ Ioo (0 : ℝ) b) :=
    hRic (radialCurve (I := I) g p x t)
      (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
  exact ⟨curveMean_radialJacobiField_le_hyperbolicMeanCurv (I := I)
      g p x hxne v hv hperp hcard q b hq hdom hinj hRicγ,
    antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity (I := I)
      g p x hxne v hv hperp hcard q b hq hdom hinj hRicγ⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem normalRatio_anti
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) (u : E)
    (B : Module.Basis (Option ι) ℝ E)
    (hBu : B none = u)
    (hperp : ∀ i : ι, g.inner p u (B (some i)) = 0)
    (q : ℝ) {b : ℝ}
    (hsrc : MapsTo (fun r : ℝ => r • u) (Ioo (0 : ℝ) b)
      (expMapDiffeo (I := I) g p).source)
    (hrad : ∀ r ∈ Ioo (0 : ℝ) b,
      ‖r • u‖ < expMapC2Radius (I := I) g p)
    (hcurve : AntitoneOn
      (fun r =>
        curveDensity (I := I) g (radialCurve (I := I) g p u)
            (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r /
          hyperbolicDensity q (Fintype.card ι) r)
      (Ioo (0 : ℝ) b)) :
    AntitoneOn
      (fun r =>
        r ^ Fintype.card ι * normalChartDensity (I := I) g p (r • u) /
          hyperbolicDensity q (Fintype.card ι) r)
      (Ioo (0 : ℝ) b) := by
  obtain ⟨c, hc, _hcval, hdensity⟩ :=
    normalDensity_curve (I := I) g p u B hBu hperp hsrc hrad
  intro r hr s hs hrs
  calc
    s ^ Fintype.card ι * normalChartDensity (I := I) g p (s • u) /
          hyperbolicDensity q (Fintype.card ι) s =
        c * (curveDensity (I := I) g (radialCurve (I := I) g p u)
            (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) s /
          hyperbolicDensity q (Fintype.card ι) s) := by
      rw [hdensity s hs]
      ring
    _ ≤ c * (curveDensity (I := I) g (radialCurve (I := I) g p u)
            (fun i : ι => radialJacobiField (I := I) g p u (B (some i))) r /
          hyperbolicDensity q (Fintype.card ι) r) :=
      mul_le_mul_of_nonneg_left (hcurve hr hs hrs) hc.le
    _ = r ^ Fintype.card ι * normalChartDensity (I := I) g p (r • u) /
          hyperbolicDensity q (Fintype.card ι) r := by
      rw [hdensity r hr]
      ring

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Bishop/Radial.lean ======
