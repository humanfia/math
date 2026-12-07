-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceProductBall.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceProductVolume.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Submission.DG.Geometry.Metric.Comparison.DistanceScaling
import Submission.DG.Geometry.Metric.Construction.CompactPerturbationCompleteness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RiemannianProduct

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceProductBall.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped _root_.Topology ContDiff Manifold ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

section Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem surfaceProductBall_edist_le_of_differential_contracting
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hmetric : ∀ x v, h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
      g.inner x v v) (x y : M) :
    riemannianEDistOf (I := J) h (f x) (f y) ≤ riemannianEDistOf (I := I) g x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  have hmap : ContMDiff (𝓡∂ 1) J 1 (γ.map hf.continuous) := by
    change ContMDiff (𝓡∂ 1) J 1 (f ∘ γ)
    exact (hf.of_le (by simp)).comp hγ
  refine iInf_le_of_le (γ.map hf.continuous) (iInf_le_of_le hmap ?_)
  apply lintegral_mono
  intro t
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hd : mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1 =
      mfderiv I J f (γ t) (mfderiv (𝓡∂ 1) I γ t 1) := by
    change mfderiv (𝓡∂ 1) J (f ∘ γ) t 1 = _
    exact mfderiv_comp_apply t (hf.mdifferentiable (by simp) (γ t))
      (hγ.mdifferentiable one_ne_zero t) 1
  change h.inner (f (γ t)) (mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1)
    (mfderiv (𝓡∂ 1) J (γ.map hf.continuous) t 1) ≤ _
  rw [hd]
  exact hmetric (γ t) _

end Distance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem surfaceProductBall_flat_edist (x y : ℝ) :
    riemannianEDistOf (I := 𝓘(ℝ, ℝ)) (flatModelMetric ℝ) x y = edist x y := by
  change Manifold.riemannianEDist 𝓘(ℝ, ℝ) x y = edist x y
  exact (IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)) x y).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem surfaceProduct_fst_edist_le
    (h : SmoothRiemannianMetric I M)
    (gP : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (hprod : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p),
      gP.inner p v w = h.inner p.1 v.1 w.1 + v.2 * w.2)
    (p q : M × ℝ) :
    riemannianEDistOf (I := I) h p.1 q.1 ≤
      riemannianEDistOf (I := I.prod 𝓘(ℝ, ℝ)) gP p q := by
  apply surfaceProductBall_edist_le_of_differential_contracting
    gP h Prod.fst contMDiff_fst _ p q
  intro z v
  rw [mfderiv_fst]
  change h.inner z.1 v.1 v.1 ≤ gP.inner z v v
  rw [hprod]
  exact le_add_of_nonneg_right (mul_self_nonneg v.2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem surfaceProduct_snd_edist_le
    (h : SmoothRiemannianMetric I M)
    (gP : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (hprod : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p),
      gP.inner p v w = h.inner p.1 v.1 w.1 + v.2 * w.2)
    (p q : M × ℝ) :
    edist p.2 q.2 ≤ riemannianEDistOf (I := I.prod 𝓘(ℝ, ℝ)) gP p q := by
  rw [← surfaceProductBall_flat_edist]
  apply surfaceProductBall_edist_le_of_differential_contracting
    gP (flatModelMetric ℝ) Prod.snd contMDiff_snd _ p q
  intro z v
  rw [mfderiv_snd]
  change v.2 * v.2 ≤ gP.inner z v v
  rw [hprod]
  have hnonneg : 0 ≤ h.inner z.1 v.1 v.1 := by
    by_cases hv : v.1 = 0
    · rw [hv]
      change 0 ≤ ((h.inner z.1 : E →L[ℝ] E →L[ℝ] ℝ) 0) 0
      simp
    · exact (h.pos z.1 v.1 hv).le
  exact le_add_of_nonneg_left hnonneg

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem surfaceProduct_ball_subset
    (h : SmoothRiemannianMetric I M)
    (gP : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (hprod : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p),
      gP.inner p v w = h.inner p.1 v.1 w.1 + v.2 * w.2)
    (y : M) (r : ℝ) (hr : 0 < r) :
    {p : M × ℝ | riemannianEDistOf (I := I.prod 𝓘(ℝ, ℝ)) gP (y, 0) p <
        ENNReal.ofReal r} ⊆
      {z : M | riemannianEDistOf (I := I) h y z < ENNReal.ofReal r} ×ˢ
        Set.Ioo (-r) r := by
  intro p hp
  refine ⟨lt_of_le_of_lt (surfaceProduct_fst_edist_le h gP hprod (y, 0) p) hp, ?_⟩
  have hline : edist (0 : ℝ) p.2 < ENNReal.ofReal r :=
    lt_of_le_of_lt (surfaceProduct_snd_edist_le h gP hprod (y, 0) p) hp
  rw [edist_dist, dist_zero_left, Real.norm_eq_abs] at hline
  exact abs_lt.mp ((ENNReal.ofReal_lt_ofReal_iff hr).mp hline)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceProductBall.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceProductVolume.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open MeasureTheory Set
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

private theorem surfaceProductVolume_cast_apply {X : Type*}
    {m₁ m₂ : MeasurableSpace X} (hm : m₁ = m₂)
    (μ : @Measure X m₁) (A : Set X) :
    (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) A = μ A := by
  cases hm
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance surfaceProductVolumeMeasurable : MeasurableSpace M := borel M
private local instance surfaceProductVolumeBorel : BorelSpace M := ⟨rfl⟩

theorem surfaceProduct_ball_volume_le
    (h : SmoothRiemannianMetric I M)
    (gP : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (hprod : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p),
      gP.inner p v w = h.inner p.1 v.1 w.1 + v.2 * w.2)
    (y : M) (r : ℝ) (hr : 0 < r) :
    riemannianVolumeMeasure (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) gP
        {p : M × ℝ | riemannianEDistOf (I := I.prod 𝓘(ℝ, ℝ)) gP (y, 0) p <
          ENNReal.ofReal r} ≤
      ENNReal.ofReal (2 * r) * riemannianVolumeMeasure (I := I) (M := M) h
        {z : M | riemannianEDistOf (I := I) h y z < ENNReal.ofReal r} := by
  have hproduct (z : M) (s : ℝ) (v w : TangentSpace I z) (a c : ℝ) :
      gP.inner (z, s) (v, a) (w, c) = h.inner z v w + a * c :=
    hprod (z, s) (v, a) (w, c)
  calc
    riemannianVolumeMeasure (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) gP
        {p : M × ℝ | riemannianEDistOf (I := I.prod 𝓘(ℝ, ℝ)) gP (y, 0) p <
          ENNReal.ofReal r} ≤
        riemannianVolumeMeasure (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) gP
          ({z : M | riemannianEDistOf (I := I) h y z < ENNReal.ofReal r} ×ˢ
            Set.Ioo (-r) r) :=
      measure_mono (surfaceProduct_ball_subset h gP hprod y r hr)
    _ = riemannianVolumeMeasure (I := I) (M := M) h
          {z : M | riemannianEDistOf (I := I) h y z < ENNReal.ofReal r} *
        (volume : Measure ℝ) (Set.Ioo (-r) r) := by
      rw [riemannianVolumeMeasure_product_real_of_inner_eq h gP hproduct,
        surfaceProductVolume_cast_apply (BorelSpace.measurable_eq (α := M × ℝ)),
        Measure.prod_prod]
    _ = ENNReal.ofReal (2 * r) * riemannianVolumeMeasure (I := I) (M := M) h
          {z : M | riemannianEDistOf (I := I) h y z < ENNReal.ofReal r} := by
      rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, mul_comm]

theorem surfaceProduct_half_noncollapse_of_volume_lower
    (h : SmoothRiemannianMetric I M)
    (gP : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (hprod : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p),
      gP.inner p v w = h.inner p.1 v.1 w.1 + v.2 * w.2)
    (y : M) (r kappa : ℝ) (hr : 0 < r) (hkappa : 0 ≤ kappa)
    (hlower : ENNReal.ofReal kappa * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) gP
        {p : M × ℝ | riemannianEDistOf (I := I.prod 𝓘(ℝ, ℝ)) gP (y, 0) p <
          ENNReal.ofReal r}) :
    ENNReal.ofReal (kappa / 2) * ENNReal.ofReal r ^ 2 ≤
      riemannianVolumeMeasure (I := I) (M := M) h
        {z : M | riemannianEDistOf (I := I) h y z < ENNReal.ofReal r} := by
  have htwo : 0 < 2 * r := mul_pos (by norm_num) hr
  have htwo_ne : ENNReal.ofReal (2 * r) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr htwo)
  apply (ENNReal.mul_le_mul_iff_right htwo_ne ENNReal.ofReal_ne_top).mp
  calc
    ENNReal.ofReal (2 * r) *
        (ENNReal.ofReal (kappa / 2) * ENNReal.ofReal r ^ 2) =
        ENNReal.ofReal ((2 * r) * ((kappa / 2) * r ^ 2)) := by
      rw [ENNReal.ofReal_mul htwo.le,
        ENNReal.ofReal_mul (div_nonneg hkappa (by norm_num)),
        ENNReal.ofReal_pow hr.le]
    _ = ENNReal.ofReal (kappa * r ^ 3) := by
      congr 1
      ring
    _ = ENNReal.ofReal kappa * ENNReal.ofReal r ^ 3 := by
      rw [ENNReal.ofReal_mul hkappa, ENNReal.ofReal_pow hr.le]
    _ ≤ ENNReal.ofReal (2 * r) * riemannianVolumeMeasure (I := I) (M := M) h
          {z : M | riemannianEDistOf (I := I) h y z < ENNReal.ofReal r} :=
      hlower.trans (surfaceProduct_ball_volume_le h gP hprod y r hr)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SurfaceProductVolume.lean ======
