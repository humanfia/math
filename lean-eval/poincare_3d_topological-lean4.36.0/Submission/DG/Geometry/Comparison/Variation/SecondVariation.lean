-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Variation/CurveEnergy.lean, DifferentialGeometry/Geometry/Comparison/Variation/SecondVariation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.Derivative.ParametricIntervalIntegral
import Submission.DG.Geometry.Comparison.Variation.FirstVariation.Basic
import Submission.DG.Geometry.Comparison.Variation.Curve.SpeedDerivative
import Submission.DG.Geometry.Comparison.Variation.Covariant.CurvatureCommutation
import Submission.DG.Geometry.Metric.Comparison.CurveEnergy
import Submission.DG.Geometry.Comparison.Variation.SecondVariation.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/CurveEnergy.lean ======
section


noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory intervalIntegral
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def firstEnergyDensity
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (s t : ℝ) : ℝ :=
  fderiv ℝ (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) (s, t) (1, 0)

def secondEnergyDensity
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (s t : ℝ) : ℝ :=
  fderiv ℝ (fun p : ℝ × ℝ => firstEnergyDensity (I := I) g f p.1 p.2)
    (s, t) (1, 0)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma curveEnergy_slice_eq_integral_speedSq
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (s a b : ℝ) :
    curveEnergy (I := I) g (fun t : ℝ => f s t) a b =
      ∫ t in a..b, speedSq (I := I) g f s t := by
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma firstEnergyDensity_contDiff
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) :
    ContDiff ℝ (6 : ℕ)
      (fun p : ℝ × ℝ => firstEnergyDensity (I := I) g f p.1 p.2) := by
  have hspeed : ContDiff ℝ (7 : ℕ)
      (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2) :=
    speedSq_contDiff (I := I) (M := M) g f hf
  have hfd : ContDiff ℝ (6 : ℕ)
      (fun p : ℝ × ℝ =>
        fderiv ℝ (fun q : ℝ × ℝ => speedSq (I := I) g f q.1 q.2) p) :=
    hspeed.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp hfd

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma secondEnergyDensity_contDiff
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) :
    ContDiff ℝ (5 : ℕ)
      (fun p : ℝ × ℝ => secondEnergyDensity (I := I) g f p.1 p.2) := by
  have hfirst : ContDiff ℝ (6 : ℕ)
      (fun p : ℝ × ℝ => firstEnergyDensity (I := I) g f p.1 p.2) :=
    firstEnergyDensity_contDiff (I := I) (M := M) g f hf
  have hfd : ContDiff ℝ (5 : ℕ)
      (fun p : ℝ × ℝ =>
        fderiv ℝ (fun q : ℝ × ℝ => firstEnergyDensity (I := I) g f q.1 q.2) p) :=
    hfirst.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp hfd

lemma hasDerivAt_intervalIntegral_fst_of_contDiff
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ 1 F) (a b s : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ t in a..b, F (u, t))
      (∫ t in a..b, fderiv ℝ F (s, t) (1, 0)) s := by
  have hparam :=
    DifferentialGeometry.Analysis.Calculus.hasFDerivAt_paramInt
      (fun u t : ℝ => F (u, t)) Set.univ isOpen_univ a b Set.univ isOpen_univ
      (by simp) s (by simp) hF.contDiffOn
  have hslice : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => F (u, t)) (fderiv ℝ F (s, t) (1, 0)) s := by
    intro t
    exact TwoParameterDerivative.hasDerivAt_slice_fst (fun u t : ℝ => F (u, t)) s t
      ((hF.differentiable (by norm_num)).differentiableAt)
  have hpartial_eq : ∀ t : ℝ,
      fderiv ℝ (fun u : ℝ => F (u, t)) s =
        ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ F (s, t) (1, 0)) := by
    intro t
    exact (hslice t).hasFDerivAt.fderiv
  have hD : Continuous (fun t : ℝ => fderiv ℝ F (s, t) (1, 0)) := by
    have hfd : ContDiff ℝ 0 (fun p : ℝ × ℝ => fderiv ℝ F p) :=
      hF.fderiv_right (by norm_num)
    have happ : ContDiff ℝ 0 (fun p : ℝ × ℝ => fderiv ℝ F p (1, 0)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp hfd
    exact happ.continuous.comp (continuous_const.prodMk continuous_id)
  have hpartial : Continuous
      (fun t : ℝ => fderiv ℝ (fun u : ℝ => F (u, t)) s) := by
    rw [show (fun t : ℝ => fderiv ℝ (fun u : ℝ => F (u, t)) s) =
        (fun t : ℝ => ContinuousLinearMap.toSpanSingleton ℝ
          (fderiv ℝ F (s, t) (1, 0))) by
      funext t
      exact hpartial_eq t]
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hD
  have hcomm :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
      (hpartial.intervalIntegrable (μ := volume) a b)
  have heval :
      (∫ t in a..b, fderiv ℝ (fun u : ℝ => F (u, t)) s) (1 : ℝ) =
        ∫ t in a..b, fderiv ℝ F (s, t) (1, 0) := by
    calc
      (∫ t in a..b, fderiv ℝ (fun u : ℝ => F (u, t)) s) (1 : ℝ) =
          ∫ t in a..b, (fderiv ℝ (fun u : ℝ => F (u, t)) s) (1 : ℝ) := hcomm.symm
      _ = ∫ t in a..b, fderiv ℝ F (s, t) (1, 0) := by
        apply intervalIntegral.integral_congr
        intro t _ht
        change (fderiv ℝ (fun u : ℝ => F (u, t)) s) (1 : ℝ) =
          fderiv ℝ F (s, t) (1, 0)
        rw [fderiv_apply_one_eq_deriv, (hslice t).deriv]
  have hresult := hparam.hasDerivAt
  rw [heval] at hresult
  exact hresult

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma firstEnergyDensity_hasDerivAt
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (s t : ℝ) :
    HasDerivAt (fun u : ℝ => speedSq (I := I) g f u t)
      (firstEnergyDensity (I := I) g f s t) s := by
  exact TwoParameterDerivative.hasDerivAt_slice_fst
    (fun u t : ℝ => speedSq (I := I) g f u t) s t
    (((speedSq_contDiff (I := I) (M := M) g f hf).differentiable (by norm_num)).differentiableAt)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma secondEnergyDensity_hasDerivAt
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (s t : ℝ) :
    HasDerivAt (fun u : ℝ => firstEnergyDensity (I := I) g f u t)
      (secondEnergyDensity (I := I) g f s t) s := by
  exact TwoParameterDerivative.hasDerivAt_slice_fst
    (fun u t : ℝ => firstEnergyDensity (I := I) g f u t) s t
    (((firstEnergyDensity_contDiff (I := I) (M := M) g f hf).differentiable
      (by norm_num)).differentiableAt)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem curveEnergy_hasDerivAt
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (a b s : ℝ) :
    HasDerivAt
      (fun u : ℝ => curveEnergy (I := I) g (fun t : ℝ => f u t) a b)
      (∫ t in a..b, firstEnergyDensity (I := I) g f s t) s := by
  rw [show (fun u : ℝ => curveEnergy (I := I) g (fun t : ℝ => f u t) a b) =
      (fun u : ℝ => ∫ t in a..b, speedSq (I := I) g f u t) by
    funext u
    rfl]
  exact hasDerivAt_intervalIntegral_fst_of_contDiff
    (fun p : ℝ × ℝ => speedSq (I := I) g f p.1 p.2)
    ((speedSq_contDiff (I := I) (M := M) g f hf).of_le (by norm_num)) a b s

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem firstEnergyIntegral_hasDerivAt
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (a b s : ℝ) :
    HasDerivAt
      (fun u : ℝ => ∫ t in a..b, firstEnergyDensity (I := I) g f u t)
      (∫ t in a..b, secondEnergyDensity (I := I) g f s t) s := by
  exact hasDerivAt_intervalIntegral_fst_of_contDiff
    (fun p : ℝ × ℝ => firstEnergyDensity (I := I) g f p.1 p.2)
    ((firstEnergyDensity_contDiff (I := I) (M := M) g f hf).of_le (by norm_num)) a b s

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem curveEnergy_deriv_hasDerivAt
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (a b s : ℝ) :
    HasDerivAt
      (fun u : ℝ => deriv
        (fun r : ℝ => curveEnergy (I := I) g (fun t : ℝ => f r t) a b) u)
      (∫ t in a..b, secondEnergyDensity (I := I) g f s t) s := by
  rw [show (fun u : ℝ => deriv
      (fun r : ℝ => curveEnergy (I := I) g (fun t : ℝ => f r t) a b) u) =
      (fun u : ℝ => ∫ t in a..b, firstEnergyDensity (I := I) g f u t) by
    funext u
    exact (curveEnergy_hasDerivAt (I := I) (M := M) g f hf a b u).deriv]
  exact firstEnergyIntegral_hasDerivAt (I := I) (M := M) g f hf a b s

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma firstEnergyDensity_eq
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (s t : ℝ) :
    firstEnergyDensity (I := I) g f s t =
      2 * g.inner (f s t)
        (DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong
          (I := I) g (fun r : ℝ => f r t)
          (fun r : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f r u) t (1 : ℝ)) s)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) := by
  classical
  open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
  set fsh : ℝ → ℝ → M := fun a b : ℝ => f (s + a) b with hfsh
  have hfshSmooth : IsSmoothVariation (I := I) fsh := by
    have hshift : ContMDiff
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun q : ℝ × ℝ => (s + q.1, q.2)) :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    exact (hf : ContMDiff _ _ _ _).comp hshift
  have hgeom := speedSq_hasDerivAt (I := I) g fsh t hfshSmooth
  have hshiftDeriv : HasDerivAt (fun a : ℝ => s + a) (1 : ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add s
  have hbase : HasDerivAt (fun u : ℝ => speedSq (I := I) g f u t)
      (firstEnergyDensity (I := I) g f s t) (s + 0) := by
    simpa using firstEnergyDensity_hasDerivAt (I := I) (M := M) g f hf s t
  have hraw := hbase.comp 0 hshiftDeriv
  have hraw' : HasDerivAt (fun a : ℝ => speedSq (I := I) g fsh a t)
      (firstEnergyDensity (I := I) g f s t) 0 := by
    have heq : (fun a : ℝ => speedSq (I := I) g fsh a t) =
        (fun a : ℝ => speedSq (I := I) g f (s + a) t) := by
      funext a
      rfl
    rw [heq]
    rw [show ((fun u : ℝ => speedSq (I := I) g f u t) ∘ HAdd.hAdd s) =
      (fun a : ℝ => speedSq (I := I) g f (s + a) t) by rfl, mul_one] at hraw
    exact hraw
  have hvalue := hraw'.unique hgeom
  have hcovShift :
      covDerivAlong (I := I) g (fun a : ℝ => fsh a t)
          (fun a : ℝ =>
            mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => fsh a u) t (1 : ℝ)) 0 =
        covDerivAlong (I := I) g (fun r : ℝ => f r t)
          (fun r : ℝ =>
            mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f r u) t (1 : ℝ)) s := by
    rw [hfsh]
    exact covDerivAlong_const_add_shift (I := I) g (fun r : ℝ => f r t)
      (fun r : ℝ =>
        mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f r u) t (1 : ℝ)) s
  have hfoot : fsh 0 t = f s t := by
    rw [hfsh]
    simp
  have hcentral : (fun u : ℝ => fsh 0 u) = (fun u : ℝ => f s u) := by
    funext u
    rw [hfsh]
    simp
  rw [hvalue, hcovShift, hfoot, hcentral]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma firstEnergyDensity_zero_eq
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t : ℝ) :
    firstEnergyDensity (I := I) g f 0 t =
      2 * g.inner (f 0 t)
        (DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong
          (I := I) g (fun s : ℝ => f s t)
          (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)) := by
  exact (firstEnergyDensity_hasDerivAt (I := I) (M := M) g f hf 0 t).unique
    (speedSq_hasDerivAt (I := I) g f t hf)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem firstVariation_curveEnergy
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (a b : ℝ) :
    HasDerivAt
      (fun s : ℝ => curveEnergy (I := I) g (fun t : ℝ => f s t) a b)
      (∫ t in a..b,
        2 * g.inner (f 0 t)
          (DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong
            (I := I) g (fun s : ℝ => f s t)
            (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))) 0 := by
  convert curveEnergy_hasDerivAt (I := I) (M := M) g f hf a b 0 using 1
  apply intervalIntegral.integral_congr
  intro t _ht
  exact (firstEnergyDensity_zero_eq (I := I) (M := M) g f hf t).symm

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem firstVariation_curveEnergy_freeEndpoints_of_unitSpeed
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (f 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)) = 1) :
    HasDerivAt
      (fun s : ℝ => curveEnergy (I := I) g (fun t : ℝ => f s t) 0 L)
      (2 *
        ((g.inner (f 0 L)
            (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u L) 0 (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) L (1 : ℝ))
          - g.inner (f 0 0)
            (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u 0) 0 (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) 0 (1 : ℝ)))
        - ∫ t in (0 : ℝ)..L,
          g.inner (f 0 t)
            (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
            (DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong
              (I := I) g (fun v : ℝ => f 0 v)
              (fun v : ℝ =>
                mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t))) 0 := by
  classical
  open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
  set A : ℝ → ℝ := fun t : ℝ =>
    g.inner (f 0 t)
      (covDerivAlong (I := I) g (fun s : ℝ => f s t)
        (fun s : ℝ => mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0)
      (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)) with hA
  set D : ℝ :=
    (g.inner (f 0 L)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u L) 0 (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) L (1 : ℝ))
      - g.inner (f 0 0)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u 0) 0 (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) 0 (1 : ℝ)))
      - ∫ t in (0 : ℝ)..L,
        g.inner (f 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
          (covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
            (fun v : ℝ =>
              mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t) with hD
  have henergy := firstVariation_curveEnergy (I := I) (M := M) g f hf 0 L
  have henergy' : HasDerivAt
      (fun s : ℝ => curveEnergy (I := I) g (fun t : ℝ => f s t) 0 L)
      (2 * ∫ t in (0 : ℝ)..L, A t) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    simpa only [hA] using henergy
  have hUnit' : ∀ t ∈ Set.Icc (0 : ℝ) L,
      speedSq (I := I) g f 0 t = 1 := hUnit
  have hspeed := speedIntegral_hasDerivAt (I := I) g f L hf hL hUnit'
  have hspeedA : HasDerivAt
      (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L)
      (∫ t in (0 : ℝ)..L, A t) 0 := by
    rw [show (fun s : ℝ => arcLength (I := I) g (fun t : ℝ => f s t) 0 L) =
        (fun s : ℝ => ∫ t in (0 : ℝ)..L,
          Real.sqrt (speedSq (I := I) g f s t)) by
      funext s
      rfl]
    convert hspeed using 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hL)] at ht
    change A t = 2 * A t / (2 * Real.sqrt (speedSq (I := I) g f 0 t))
    rw [hUnit' t ht, Real.sqrt_one]
    ring
  have harc := first_variation_of_arcLength_free_endpoints (I := I) g f L hf hL hUnit
  have hAD : (∫ t in (0 : ℝ)..L, A t) = D := by
    exact hspeedA.unique (by simpa only [hD] using harc)
  rw [hAD] at henergy'
  simpa only [hD] using henergy'

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem firstVariation_curveEnergy_geodesic_fixedInitial
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Icc 0 L))
    (hfc : ∀ t : ℝ, f 0 t = γ t)
    (hfix0 : ∀ s : ℝ, f s 0 = γ 0)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L,
      g.inner (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1) :
    HasDerivAt
      (fun s : ℝ => curveEnergy (I := I) g (fun t : ℝ => f s t) 0 L)
      (2 * g.inner (γ L)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u L) 0 (1 : ℝ))
        (mfderiv (𝓘(ℝ, ℝ)) I γ L (1 : ℝ))) 0 := by
  classical
  open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong in
  have hfγ : (fun t : ℝ => f 0 t) = γ := by
    funext t
    exact hfc t
  have hfree := firstVariation_curveEnergy_freeEndpoints_of_unitSpeed
    (I := I) g f L hf hL (by
      intro t ht
      rw [hfc t, hfγ]
      exact hUnit t ht)
  have hγsmooth : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) γ := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun t : ℝ => ((0 : ℝ), t)) :=
      contMDiff_const.prodMk contMDiff_id
    exact hfγ ▸ (hf : ContMDiff _ _ _ _).comp hincl
  have haccel : ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
        (fun v : ℝ =>
          mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t = 0 := by
    intro t ht
    have hzero : covDerivAlong (I := I) g γ
        (fun v : ℝ => mfderiv (𝓘(ℝ, ℝ)) I γ v (1 : ℝ)) t = 0 :=
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
        (I := I) g γ t
        (hγsmooth.contMDiffAt.of_le
          (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 8)))
        (hγ t ht)
    rw [hfγ]
    exact hzero
  have hV0 : mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u 0) 0 (1 : ℝ) = 0 := by
    have hconst : (fun u : ℝ => f u 0) = (fun _ : ℝ => γ 0) := by
      funext u
      exact hfix0 u
    rw [hconst, mfderiv_const]
    rfl
  have hint0 : (∫ t in (0 : ℝ)..L,
      g.inner (f 0 t)
        (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
        (covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
          (fun v : ℝ =>
            mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t)) = 0 := by
    calc
      (∫ t in (0 : ℝ)..L,
        g.inner (f 0 t)
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
          (covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
            (fun v : ℝ =>
              mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t)) =
          ∫ _t in (0 : ℝ)..L, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [Set.uIcc_of_le (le_of_lt hL)] at ht
            change g.inner (f 0 t)
              (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
              (covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
                (fun v : ℝ =>
                  mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f 0 w) v (1 : ℝ)) t) = 0
            rw [haccel t ht, ContinuousLinearMap.map_zero]
      _ = 0 := intervalIntegral.integral_zero
  apply hfree.congr_deriv
  rw [hint0, hV0, ContinuousLinearMap.map_zero, zero_apply, hfc L, hfγ]
  ring

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/CurveEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/SecondVariation.lean ======
section


noncomputable section

open Set Function Filter Manifold Bundle MeasureTheory intervalIntegral
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Variation

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def centralVariationField (f : ℝ → ℝ → M) (t : ℝ) :
    TangentSpace I (f 0 t) :=
  mfderiv (𝓘(ℝ, ℝ)) I (fun s : ℝ => f s t) 0 (1 : ℝ)

def centralVelocity (f : ℝ → ℝ → M) (t : ℝ) :
    TangentSpace I (f 0 t) :=
  mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ)

def centralVariationAcceleration
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (t : ℝ) :
    TangentSpace I (f 0 t) :=
  covDerivAlong (I := I) g (fun s : ℝ => f s t)
    (fun s : ℝ =>
      mfderiv (𝓘(ℝ, ℝ)) I (fun r : ℝ => f r t) s (1 : ℝ)) 0

def secondVariationVelocity
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (t : ℝ) :
    TangentSpace I (f 0 t) :=
  covDerivAlong (I := I) g (fun s : ℝ => f s t)
    (fun s : ℝ =>
      covDerivAlong (I := I) g (fun r : ℝ => f r t)
        (fun r : ℝ =>
          mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f r u) t (1 : ℝ)) s) 0

def secondVariationBoundary
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (t : ℝ) : ℝ :=
  g.inner (f 0 t)
    (centralVariationAcceleration (I := I) g f t)
    (centralVelocity (I := I) f t)

def secondVariationBoundaryDensity
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (t : ℝ) : ℝ :=
  g.inner (f 0 t)
    (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
      (fun u : ℝ => centralVariationAcceleration (I := I) g f u) t)
    (centralVelocity (I := I) f t)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma secondEnergyDensity_zero_div_two_eq
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t : ℝ) :
    secondEnergyDensity (I := I) g f 0 t / 2 =
      g.inner (f 0 t)
          (secondVariationVelocity (I := I) g f t)
          (centralVelocity (I := I) f t)
        + g.inner (f 0 t)
          (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
            (fun u : ℝ => centralVariationField (I := I) f u) t)
          (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
            (fun u : ℝ => centralVariationField (I := I) f u) t) := by
  classical
  set c : ℝ → M := fun s : ℝ => f s t with hc
  set velT : ∀ s : ℝ, TangentSpace I (c s) := fun s : ℝ =>
    mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ) with hvelT
  set mixed : ∀ s : ℝ, TangentSpace I (c s) := fun s : ℝ =>
    covDerivAlong (I := I) g (fun r : ℝ => f r t)
      (fun r : ℝ => velT r) s with hmixed
  have hcSmooth : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) c := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ) (fun s : ℝ => (s, t)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hvelDiff : DifferentiableAt ℝ (chartRepAt (I := I) c velT 0) 0 := by
    exact slice_longitudinalField_transverse_chartRep_differentiableAt
      (I := I) f hf t
  have hmixedDiff : DifferentiableAt ℝ (chartRepAt (I := I) c mixed 0) 0 := by
    exact slice_secondCovDeriv_chartRep_differentiableAt (I := I) g f hf t
  have hmetric := metric_compat_hasDerivAt_inner (I := I)
    (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8))
    g c mixed velT 0 hcSmooth hmixedDiff hvelDiff
  have hcovMixed : covDerivAlong (I := I) g c mixed 0 =
      secondVariationVelocity (I := I) g f t := by
    rw [secondVariationVelocity, hc, hmixed, hvelT]
  have hcomm := commute_ds_dt_intrinsic (I := I) g f hf t
  have hmixed0 : mixed 0 =
      covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationField (I := I) f u) t := by
    rw [hmixed, hvelT]
    change covDerivAlong (I := I) g (fun s : ℝ => f s t)
        (fun s : ℝ =>
          mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0 =
      covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ =>
          mfderiv (𝓘(ℝ, ℝ)) I (fun s : ℝ => f s u) 0 (1 : ℝ)) t
    exact hcomm
  have hcovVel : covDerivAlong (I := I) g c velT 0 =
      covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationField (I := I) f u) t := by
    rw [hc, hvelT]
    change covDerivAlong (I := I) g (fun s : ℝ => f s t)
        (fun s : ℝ =>
          mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f s u) t (1 : ℝ)) 0 =
      covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ =>
          mfderiv (𝓘(ℝ, ℝ)) I (fun s : ℝ => f s u) 0 (1 : ℝ)) t
    exact hcomm
  have hvel0 : velT 0 = centralVelocity (I := I) f t := by
    rfl
  have hmetric' : HasDerivAt
      (fun s : ℝ => g.inner (c s) (mixed s) (velT s))
      (g.inner (f 0 t)
          (secondVariationVelocity (I := I) g f t)
          (centralVelocity (I := I) f t)
        + g.inner (f 0 t)
          (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
            (fun u : ℝ => centralVariationField (I := I) f u) t)
          (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
            (fun u : ℝ => centralVariationField (I := I) f u) t)) 0 := by
    simpa only [hcovMixed, hcovVel, hmixed0, hvel0, hc] using hmetric
  have hfirstEq : (fun s : ℝ => firstEnergyDensity (I := I) g f s t) =
      (fun s : ℝ => 2 * g.inner (c s) (mixed s) (velT s)) := by
    funext s
    rw [firstEnergyDensity_eq (I := I) (M := M) g f hf s t]
  have hsecondRaw := secondEnergyDensity_hasDerivAt
    (I := I) (M := M) g f hf 0 t
  have hsecondGeom : HasDerivAt
      (fun s : ℝ => firstEnergyDensity (I := I) g f s t)
      (2 *
        (g.inner (f 0 t)
            (secondVariationVelocity (I := I) g f t)
            (centralVelocity (I := I) f t)
          + g.inner (f 0 t)
            (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
              (fun u : ℝ => centralVariationField (I := I) f u) t)
            (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
              (fun u : ℝ => centralVariationField (I := I) f u) t))) 0 := by
    rw [hfirstEq]
    exact hmetric'.const_mul 2
  have heq := hsecondRaw.unique hsecondGeom
  rw [heq]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma secondVariationVelocity_eq
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t : ℝ) :
    secondVariationVelocity (I := I) g f t =
      covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
          (fun u : ℝ => centralVariationAcceleration (I := I) g f u) t
        + (riemannOp (LeviCivita (I := I) g) (f 0 t))
          (centralVariationField (I := I) f t)
          (centralVelocity (I := I) f t)
          (centralVariationField (I := I) f t) := by
  classical
  set velS : ℝ → ℝ → E := fun s v : ℝ =>
    mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f w v) s (1 : ℝ) with hvelS
  set velT : ℝ → ℝ → E := fun s v : ℝ =>
    mfderiv (𝓘(ℝ, ℝ)) I (fun w : ℝ => f s w) v (1 : ℝ) with hvelT
  set A : ∀ u : ℝ, TangentSpace I (f 0 u) := fun u : ℝ =>
    covDerivAlong (I := I) g (fun s : ℝ => f s u)
      (fun s : ℝ => velS s u) 0 with hA
  set B : ∀ u : ℝ, TangentSpace I (f 0 u) := fun u : ℝ =>
    covDerivAlong (I := I) g (fun v : ℝ => f 0 v) A u with hB
  set R : TangentSpace I (f 0 t) :=
    (riemannOp (LeviCivita (I := I) g) (f 0 t))
      (centralVariationField (I := I) f t)
      (centralVelocity (I := I) f t)
      (centralVariationField (I := I) f t) with hR
  have houterL : DifferentiableAt ℝ
      (chartRepAt (I := I) (fun s : ℝ => f s t)
        (fun s : ℝ => covDerivAlong (I := I) g (fun v : ℝ => f s v)
          (fun v : ℝ => velS s v) t) 0) 0 := by
    have hsecEq :
        (fun s : ℝ => covDerivAlong (I := I) g (fun v : ℝ => f s v)
          (fun v : ℝ => velS s v) t) =
        (fun s : ℝ => covDerivAlong (I := I) g (fun r : ℝ => f r t)
          (fun r : ℝ => velT r t) s) :=
      (commute_ds_dt_intrinsic_shifted (I := I) g f hf t).symm
    rw [hsecEq]
    exact slice_secondCovDeriv_chartRep_differentiableAt (I := I) g f hf t
  have houterR : DifferentiableAt ℝ
      (chartRepAt (I := I) (fun v : ℝ => f 0 v)
        (fun v : ℝ => covDerivAlong (I := I) g (fun s : ℝ => f s v)
          (fun s : ℝ => velS s v) 0) t) t :=
    slice_secondCovDeriv_central_chartRep_differentiableAt (I := I) g f hf t
  have hcomm := commute_ds_dt_curvature_innerS (I := I) g f hf t houterL houterR
  have hfirst :
      covDerivAlong (I := I) g (fun s : ℝ => f s t)
        (fun s : ℝ => covDerivAlong (I := I) g (fun v : ℝ => f s v)
          (fun v : ℝ => velS s v) t) 0 =
        secondVariationVelocity (I := I) g f t := by
    have hsecEq :
        (fun s : ℝ => covDerivAlong (I := I) g (fun v : ℝ => f s v)
          (fun v : ℝ => velS s v) t) =
        (fun s : ℝ => covDerivAlong (I := I) g (fun r : ℝ => f r t)
          (fun r : ℝ => velT r t) s) :=
      (commute_ds_dt_intrinsic_shifted (I := I) g f hf t).symm
    rw [hsecEq, secondVariationVelocity, hvelT]
  have hsecond :
      covDerivAlong (I := I) g (fun v : ℝ => f 0 v)
        (fun v : ℝ => covDerivAlong (I := I) g (fun s : ℝ => f s v)
          (fun s : ℝ => velS s v) 0) t = B t := by
    rw [hB, hA]
  have hcurvature :
      (riemannOp (LeviCivita (I := I) g) (f 0 t))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f 0 u) t (1 : ℝ))
          (mfderiv (𝓘(ℝ, ℝ)) I (fun u : ℝ => f u t) 0 (1 : ℝ)) = R := by
    rw [hR, centralVariationField, centralVelocity]
  rw [hfirst, hsecond, hcurvature] at hcomm
  have hB' : B t = covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
      (fun u : ℝ => centralVariationAcceleration (I := I) g f u) t := by
    rw [hB, hA]
    rfl
  rw [← hB']
  rw [← hcomm]
  abel

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma secondEnergyDensity_zero_div_two_eq_indexFormIntegrand_add
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t : ℝ) :
    secondEnergyDensity (I := I) g f 0 t / 2 =
      indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
          (fun u : ℝ => centralVariationField (I := I) f u)
          (fun u : ℝ => centralVariationField (I := I) f u) t
        + g.inner (f 0 t)
          (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
            (fun u : ℝ => centralVariationAcceleration (I := I) g f u) t)
          (centralVelocity (I := I) f t) := by
  rw [secondEnergyDensity_zero_div_two_eq (I := I) (M := M) g f hf t]
  rw [secondVariationVelocity_eq (I := I) (M := M) g f hf t]
  rw [map_add, add_apply]
  have hskew := riemannOp_metric_skew (I := I) g (f 0 t)
    (centralVariationField (I := I) f t)
    (centralVelocity (I := I) f t)
    (centralVariationField (I := I) f t)
    (centralVelocity (I := I) f t)
  have hsymm :
      g.inner (f 0 t) (centralVariationField (I := I) f t)
          ((riemannOp (LeviCivita (I := I) g) (f 0 t))
            (centralVariationField (I := I) f t)
            (centralVelocity (I := I) f t)
            (centralVelocity (I := I) f t)) =
        g.inner (f 0 t)
          ((riemannOp (LeviCivita (I := I) g) (f 0 t))
            (centralVariationField (I := I) f t)
            (centralVelocity (I := I) f t)
            (centralVelocity (I := I) f t))
          (centralVariationField (I := I) f t) :=
    g.symm (f 0 t) _ _
  rw [hsymm] at hskew
  change
    g.inner (f 0 t)
        (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
          (fun u : ℝ => centralVariationAcceleration (I := I) g f u) t)
        (centralVelocity (I := I) f t)
      + g.inner (f 0 t)
        ((riemannOp (LeviCivita (I := I) g) (f 0 t))
          (centralVariationField (I := I) f t)
          (centralVelocity (I := I) f t)
          (centralVariationField (I := I) f t))
        (centralVelocity (I := I) f t)
      + g.inner (f 0 t)
        (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
          (fun u : ℝ => centralVariationField (I := I) f u) t)
        (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
          (fun u : ℝ => centralVariationField (I := I) f u) t) =
    (g.inner (f 0 t)
        (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
          (fun u : ℝ => centralVariationField (I := I) f u) t)
        (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
          (fun u : ℝ => centralVariationField (I := I) f u) t)
      - g.inner (f 0 t)
        ((riemannOp (LeviCivita (I := I) g) (f 0 t))
          (centralVariationField (I := I) f t)
          (centralVelocity (I := I) f t)
          (centralVelocity (I := I) f t))
        (centralVariationField (I := I) f t))
      + g.inner (f 0 t)
        (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
          (fun u : ℝ => centralVariationAcceleration (I := I) g f u) t)
        (centralVelocity (I := I) f t)
  linarith [hskew]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma secondVariationBoundary_hasDerivAt
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (L t : ℝ)
    (hγ : IsGeodesicOn (I := I) g (fun u : ℝ => f 0 u) (Set.Icc 0 L))
    (ht : t ∈ Set.Icc (0 : ℝ) L) :
    HasDerivAt (fun u : ℝ => secondVariationBoundary (I := I) g f u)
      (g.inner (f 0 t)
        (covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
          (fun u : ℝ => centralVariationAcceleration (I := I) g f u) t)
        (centralVelocity (I := I) f t)) t := by
  have hcentralSmooth : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ)
      (fun u : ℝ => f 0 u) := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun u : ℝ => ((0 : ℝ), u)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hADiff : DifferentiableAt ℝ
      (chartRepAt (I := I) (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationAcceleration (I := I) g f u) t) t := by
    simpa only [centralVariationAcceleration] using
      (slice_secondCovDeriv_central_chartRep_differentiableAt
        (I := I) g f hf t)
  have hTDiff : DifferentiableAt ℝ
      (chartRepAt (I := I) (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVelocity (I := I) f u) t) t := by
    simpa only [centralVelocity] using
      (velocityField_chartRep_differentiableAt (I := I) f hf t)
  have hmetric := metric_compat_hasDerivAt_inner (I := I)
    (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8)) g
    (fun u : ℝ => f 0 u)
    (fun u : ℝ => centralVariationAcceleration (I := I) g f u)
    (fun u : ℝ => centralVelocity (I := I) f u) t
    hcentralSmooth hADiff hTDiff
  have haccel : covDerivAlong (I := I) g (fun u : ℝ => f 0 u)
      (fun u : ℝ => centralVelocity (I := I) f u) t = 0 := by
    apply covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
      (I := I) g (fun u : ℝ => f 0 u) t
      (hcentralSmooth.contMDiffAt.of_le
        (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 8)))
      (hγ t ht)
  apply hmetric.congr_deriv
  rw [haccel, ContinuousLinearMap.map_zero, add_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma centralVariation_indexFormIntegrand_continuousOn
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (L : ℝ) :
    ContinuousOn
      (fun t : ℝ => indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationField (I := I) f u)
        (fun u : ℝ => centralVariationField (I := I) f u) t)
      (Set.Icc 0 L) := by
  let γ : ℝ → M := fun u : ℝ => f 0 u
  let V : ∀ u : ℝ, TangentSpace I (γ u) := fun u : ℝ =>
    centralVariationField (I := I) f u
  let T : ∀ u : ℝ, TangentSpace I (γ u) := fun u : ℝ =>
    centralVelocity (I := I) f u
  have hγSmooth : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) γ := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun u : ℝ => ((0 : ℝ), u)) :=
      contMDiff_const.prodMk contMDiff_id
    exact (hf : ContMDiff _ _ _ _).comp hincl
  have hγC1On : ContMDiffOn (𝓘(ℝ, ℝ)) I 1 γ (Set.Icc 0 L) :=
    (hγSmooth.of_le (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 8))).contMDiffOn
  have hVDiff : ∀ t : ℝ,
      DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t := by
    intro t
    simpa only [γ, V, centralVariationField] using
      (variationField_chartRep_differentiableAt (I := I) f hf t)
  have hTDiff : ∀ t : ℝ,
      DifferentiableAt ℝ (chartRepAt (I := I) γ T t) t := by
    intro t
    simpa only [γ, T, centralVelocity] using
      (velocityField_chartRep_differentiableAt (I := I) f hf t)
  have hVTotal : ContinuousOn
      (fun t : ℝ => (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (V t) : TangentBundle I M))
      (Set.Icc 0 L) :=
    sectionAlongCurve_continuousOn_totalSpace_of_contMDiffOn
      (I := I) γ V hγC1On (fun t _ht => hVDiff t)
  have hTTotal : ContinuousOn
      (fun t : ℝ => (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t) (T t) : TangentBundle I M))
      (Set.Icc 0 L) :=
    sectionAlongCurve_continuousOn_totalSpace_of_contMDiffOn
      (I := I) γ T hγC1On (fun t _ht => hTDiff t)
  have hnablaVDiff : ∀ t : ℝ, DifferentiableAt ℝ
      (chartRepAt (I := I) γ (covDerivAlong (I := I) g γ V) t) t := by
    intro t
    simpa only [γ, V, centralVariationField] using
      (variationField_covDeriv_chartRep_differentiableAt (I := I) g f hf t)
  have hnablaVTotal : ContinuousOn
      (fun t : ℝ => (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t)
        (covDerivAlong (I := I) g γ V t) : TangentBundle I M))
      (Set.Icc 0 L) :=
    sectionAlongCurve_continuousOn_totalSpace_of_contMDiffOn
      (I := I) γ (covDerivAlong (I := I) g γ V) hγC1On
      (fun t _ht => hnablaVDiff t)
  have hnablaVSq : ContinuousOn
      (fun t : ℝ => g.inner (γ t)
        (covDerivAlong (I := I) g γ V t)
        (covDerivAlong (I := I) g γ V t)) (Set.Icc 0 L) :=
    continuousOn_g_inner_along_curve (I := I) (M := M) g
      hnablaVTotal hnablaVTotal
  have hRTotal : ContinuousOn
      (fun t : ℝ => (TotalSpace.mk' E
        (E := (TangentSpace I : M → Type _)) (γ t)
        ((riemannOp (LeviCivita (I := I) g) (γ t))
          (V t) (T t) (T t)) : TangentBundle I M))
      (Set.Icc 0 L) :=
    riemannOp_along_curve_continuousOn (I := I) g
      hγC1On.continuousOn hVTotal hTTotal hTTotal
  have hCurvature : ContinuousOn
      (fun t : ℝ => g.inner (γ t)
        ((riemannOp (LeviCivita (I := I) g) (γ t))
          (V t) (T t) (T t)) (V t)) (Set.Icc 0 L) :=
    continuousOn_g_inner_along_curve (I := I) (M := M) g hRTotal hVTotal
  change ContinuousOn
    (fun t : ℝ => g.inner (γ t)
        (covDerivAlong (I := I) g γ V t)
        (covDerivAlong (I := I) g γ V t)
      - g.inner (γ t)
        ((riemannOp (LeviCivita (I := I) g) (γ t))
          (V t) (T t) (T t)) (V t)) (Set.Icc 0 L)
  exact hnablaVSq.sub hCurvature

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma secondVariationBoundaryDensity_continuousOn
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (L : ℝ) :
    ContinuousOn (fun t : ℝ => secondVariationBoundaryDensity (I := I) g f t)
      (Set.Icc 0 L) := by
  have hsecond : ContinuousOn
      (fun t : ℝ => secondEnergyDensity (I := I) g f 0 t / 2)
      (Set.Icc 0 L) := by
    have hslice : Continuous
        (fun t : ℝ => secondEnergyDensity (I := I) g f 0 t) :=
      (secondEnergyDensity_contDiff (I := I) (M := M) g f hf).continuous.comp
        (f := fun t : ℝ => ((0 : ℝ), t)) (continuous_const.prodMk continuous_id)
    exact hslice.continuousOn.div_const 2
  have hindex := centralVariation_indexFormIntegrand_continuousOn
    (I := I) (M := M) g f hf L
  apply (hsecond.sub hindex).congr
  intro t _ht
  have hpoint := secondEnergyDensity_zero_div_two_eq_indexFormIntegrand_add
    (I := I) (M := M) g f hf t
  change secondVariationBoundaryDensity (I := I) g f t =
    secondEnergyDensity (I := I) g f 0 t / 2 -
      indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationField (I := I) f u)
        (fun u : ℝ => centralVariationField (I := I) f u) t
  rw [hpoint]
  unfold secondVariationBoundaryDensity
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem secondVariation_curveEnergy_eq_indexForm_add_boundary
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hγ : IsGeodesicOn (I := I) g (fun u : ℝ => f 0 u) (Set.Icc 0 L)) :
    HasDerivAt
      (fun s : ℝ => deriv
        (fun r : ℝ => curveEnergy (I := I) g (fun t : ℝ => f r t) 0 L) s)
      (2 *
        (indexForm (I := I) g (fun u : ℝ => f 0 u) 0 L
            (fun u : ℝ => centralVariationField (I := I) f u)
            (fun u : ℝ => centralVariationField (I := I) f u)
          + secondVariationBoundary (I := I) g f L
          - secondVariationBoundary (I := I) g f 0)) 0 := by
  have hraw := curveEnergy_deriv_hasDerivAt
    (I := I) (M := M) g f hf 0 L 0
  have hindexInt : IntervalIntegrable
      (fun t : ℝ => indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
        (fun u : ℝ => centralVariationField (I := I) f u)
        (fun u : ℝ => centralVariationField (I := I) f u) t)
      MeasureTheory.volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (le_of_lt hL)]
    exact centralVariation_indexFormIntegrand_continuousOn
      (I := I) (M := M) g f hf L
  have hboundaryInt : IntervalIntegrable
      (fun t : ℝ => secondVariationBoundaryDensity (I := I) g f t)
      MeasureTheory.volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (le_of_lt hL)]
    exact secondVariationBoundaryDensity_continuousOn
      (I := I) (M := M) g f hf L
  have hFTC :
      (∫ t in (0 : ℝ)..L, secondVariationBoundaryDensity (I := I) g f t) =
        secondVariationBoundary (I := I) g f L -
          secondVariationBoundary (I := I) g f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le (le_of_lt hL)] at ht
      simpa only [secondVariationBoundaryDensity] using
        secondVariationBoundary_hasDerivAt (I := I) (M := M)
          g f hf L t hγ ht
    · exact hboundaryInt
  have hcoeff :
      (∫ t in (0 : ℝ)..L, secondEnergyDensity (I := I) g f 0 t) =
        2 *
          (indexForm (I := I) g (fun u : ℝ => f 0 u) 0 L
              (fun u : ℝ => centralVariationField (I := I) f u)
              (fun u : ℝ => centralVariationField (I := I) f u)
            + secondVariationBoundary (I := I) g f L
            - secondVariationBoundary (I := I) g f 0) := by
    calc
      (∫ t in (0 : ℝ)..L, secondEnergyDensity (I := I) g f 0 t) =
          ∫ t in (0 : ℝ)..L,
            2 *
              (indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
                  (fun u : ℝ => centralVariationField (I := I) f u)
                  (fun u : ℝ => centralVariationField (I := I) f u) t
                + secondVariationBoundaryDensity (I := I) g f t) := by
            apply intervalIntegral.integral_congr
            intro t _ht
            have hpoint := secondEnergyDensity_zero_div_two_eq_indexFormIntegrand_add
              (I := I) (M := M) g f hf t
            change secondEnergyDensity (I := I) g f 0 t = 2 *
              (indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
                  (fun u : ℝ => centralVariationField (I := I) f u)
                  (fun u : ℝ => centralVariationField (I := I) f u) t
                + secondVariationBoundaryDensity (I := I) g f t)
            change secondEnergyDensity (I := I) g f 0 t / 2 =
              indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
                  (fun u : ℝ => centralVariationField (I := I) f u)
                  (fun u : ℝ => centralVariationField (I := I) f u) t
                + secondVariationBoundaryDensity (I := I) g f t at hpoint
            linarith [hpoint]
      _ = 2 *
          ((∫ t in (0 : ℝ)..L,
              indexFormIntegrand (I := I) g (fun u : ℝ => f 0 u)
                (fun u : ℝ => centralVariationField (I := I) f u)
                (fun u : ℝ => centralVariationField (I := I) f u) t)
            + ∫ t in (0 : ℝ)..L,
              secondVariationBoundaryDensity (I := I) g f t) := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add hindexInt hboundaryInt]
      _ = 2 *
          (indexForm (I := I) g (fun u : ℝ => f 0 u) 0 L
              (fun u : ℝ => centralVariationField (I := I) f u)
              (fun u : ℝ => centralVariationField (I := I) f u)
            + secondVariationBoundary (I := I) g f L
            - secondVariationBoundary (I := I) g f 0) := by
            rw [indexForm_eq_intervalIntegral, hFTC]
            ring
  rw [hcoeff] at hraw
  exact hraw

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma centralVariationAcceleration_eq_zero_of_fixed
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (t : ℝ)
    (hfix : ∀ s : ℝ, f s t = f 0 t) :
    centralVariationAcceleration (I := I) g f t = 0 := by
  change covDerivAlong (I := I) g (fun s : ℝ => f s t)
    (fun s : ℝ =>
      mfderiv (𝓘(ℝ, ℝ)) I (fun r : ℝ => f r t) s (1 : ℝ)) 0 = 0
  have hvel : (fun s : ℝ =>
      mfderiv (𝓘(ℝ, ℝ)) I (fun r : ℝ => f r t) s (1 : ℝ)) =
      (fun _ : ℝ => (0 : E)) := by
    funext s
    have hconst : (fun r : ℝ => f r t) = (fun _ : ℝ => f 0 t) := by
      funext r
      exact hfix r
    rw [hconst, mfderiv_const]
    rfl
  rw [hvel]
  exact covDerivAlong_zero (I := I) g (fun s : ℝ => f s t) 0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma centralVariationAcceleration_eq_zero_of_geodesicEndpoint
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f) (t : ℝ)
    (hgeo : HasGeodesicEquationAt (I := I) g (fun s : ℝ => f s t) 0) :
    centralVariationAcceleration (I := I) g f t = 0 := by
  have hcurve : ContMDiff (𝓘(ℝ, ℝ)) I (8 : ℕ) (fun s : ℝ => f s t) := by
    have hincl : ContMDiff (𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (8 : ℕ)
        (fun s : ℝ => (s, t)) :=
      contMDiff_id.prodMk contMDiff_const
    exact (hf : ContMDiff _ _ _ _).comp hincl
  exact covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2
    (I := I) g (fun s : ℝ => f s t) 0
    (hcurve.contMDiffAt.of_le
      (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 8))) hgeo

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem secondVariation_curveEnergy_geodesic_fixedInitial_geodesicTerminal
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hcentral : IsGeodesicOn (I := I) g (fun u : ℝ => f 0 u) (Set.Icc 0 L))
    (hfix0 : ∀ s : ℝ, f s 0 = f 0 0)
    (hterminal : HasGeodesicEquationAt (I := I) g (fun s : ℝ => f s L) 0) :
    HasDerivAt
      (fun s : ℝ => deriv
        (fun r : ℝ => curveEnergy (I := I) g (fun t : ℝ => f r t) 0 L) s)
      (2 * indexForm (I := I) g (fun u : ℝ => f 0 u) 0 L
        (fun u : ℝ => centralVariationField (I := I) f u)
        (fun u : ℝ => centralVariationField (I := I) f u)) 0 := by
  have hgeneral := secondVariation_curveEnergy_eq_indexForm_add_boundary
    (I := I) (M := M) g f L hf hL hcentral
  have hA0 : centralVariationAcceleration (I := I) g f 0 = 0 :=
    centralVariationAcceleration_eq_zero_of_fixed (I := I) g f 0 hfix0
  have hAL : centralVariationAcceleration (I := I) g f L = 0 :=
    centralVariationAcceleration_eq_zero_of_geodesicEndpoint
      (I := I) (M := M) g f hf L hterminal
  have hboundary0 : secondVariationBoundary (I := I) g f 0 = 0 := by
    rw [secondVariationBoundary, hA0, ContinuousLinearMap.map_zero, zero_apply]
  have hboundaryL : secondVariationBoundary (I := I) g f L = 0 := by
    rw [secondVariationBoundary, hAL, ContinuousLinearMap.map_zero, zero_apply]
  apply hgeneral.congr_deriv
  rw [hboundary0, hboundaryL]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem secondVariation_half_curveEnergy_geodesic_fixedInitial_geodesicTerminal
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (L : ℝ)
    (hf : IsSmoothVariation (I := I) f) (hL : 0 < L)
    (hcentral : IsGeodesicOn (I := I) g (fun u : ℝ => f 0 u) (Set.Icc 0 L))
    (hfix0 : ∀ s : ℝ, f s 0 = f 0 0)
    (hterminal : HasGeodesicEquationAt (I := I) g (fun s : ℝ => f s L) 0) :
    HasDerivAt
      (fun s : ℝ => deriv
        (fun r : ℝ => (1 / 2 : ℝ) *
          curveEnergy (I := I) g (fun t : ℝ => f r t) 0 L) s)
      (indexForm (I := I) g (fun u : ℝ => f 0 u) 0 L
        (fun u : ℝ => centralVariationField (I := I) f u)
        (fun u : ℝ => centralVariationField (I := I) f u)) 0 := by
  let energy : ℝ → ℝ := fun r : ℝ =>
    curveEnergy (I := I) g (fun t : ℝ => f r t) 0 L
  let J : ℝ := indexForm (I := I) g (fun u : ℝ => f 0 u) 0 L
    (fun u : ℝ => centralVariationField (I := I) f u)
    (fun u : ℝ => centralVariationField (I := I) f u)
  have hsecond : HasDerivAt (fun s : ℝ => deriv energy s) (2 * J) 0 := by
    simpa only [energy, J] using
      secondVariation_curveEnergy_geodesic_fixedInitial_geodesicTerminal
        (I := I) (M := M) g f L hf hL hcentral hfix0 hterminal
  have hscaled : HasDerivAt
      (fun s : ℝ => (1 / 2 : ℝ) * deriv energy s)
      ((1 / 2 : ℝ) * (2 * J)) 0 := hsecond.const_mul (1 / 2 : ℝ)
  have hderivEq : (fun s : ℝ => deriv
      (fun r : ℝ => (1 / 2 : ℝ) * energy r) s) =
      (fun s : ℝ => (1 / 2 : ℝ) * deriv energy s) := by
    funext s
    have henergy := curveEnergy_hasDerivAt
      (I := I) (M := M) g f hf 0 L s
    have hmul := henergy.const_mul (1 / 2 : ℝ)
    rw [hmul.deriv, henergy.deriv]
  rw [show (fun s : ℝ => deriv
      (fun r : ℝ => (1 / 2 : ℝ) *
        curveEnergy (I := I) g (fun t : ℝ => f r t) 0 L) s) =
      (fun s : ℝ => deriv (fun r : ℝ => (1 / 2 : ℝ) * energy r) s) by
    rfl]
  rw [hderivEq]
  apply hscaled.congr_deriv
  ring

end Variation
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/SecondVariation.lean ======
