-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/CompactSourceCurves.lean, DifferentialGeometry/Geometry/Metric/CurveSpeedCalculus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Basic
import Submission.DG.Geometry.Metric.CompactSourceDerivative
import Submission.DG.Geometry.Metric.CurveSpeed

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/CompactSourceCurves.lean ======
section




noncomputable section

open Set Function Manifold DifferentialGeometry
open scoped Topology ContDiff Manifold ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

set_option backward.isDefEq.respectTransparency false in



theorem exists_compact_source_curve_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r : V → M} {U S : Set V}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) 1 r U)
    (hS : IsCompact S) (hSU : S ⊆ U) :
    ∃ C : ℝ≥0, ∀ (L : ℝ≥0) (v : ℝ → V), ContDiff ℝ 1 v → LipschitzWith L v →
      (∀ t, v t ∈ S) → ∀ x y,
        riemannianEDistOf g (r (v x)) (r (v y)) ≤ ((C * L : ℝ≥0) : ℝ≥0∞) * edist x y := by
  obtain ⟨C, hC⟩ := exists_compact_source_mfderiv_bound g hU hr hS hSU
  refine ⟨C, fun L v hv hLip hvS => ?_⟩
  have hrv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (r ∘ v) := by
    intro t
    exact ((hr _ (hSU (hvS t))).contMDiffAt (hU.mem_nhds (hSU (hvS t)))).comp t
      hv.contMDiff.contMDiffAt
  apply riemannian_curve_edist_le_of_speed_bound g hrv
  intro t
  have hD := mfderiv_comp t
    (((hr _ (hSU (hvS t))).contMDiffAt (hU.mem_nhds (hSU (hvS t)))).mdifferentiableAt one_ne_zero)
    (hv.contMDiff.mdifferentiableAt one_ne_zero)
  have hDv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) v t (1 : ℝ) = deriv v t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := v) (x := t)
  rw [hD]
  change Real.sqrt (g.inner (r (v t))
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) r (v t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) v t (1 : ℝ)))
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) r (v t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) v t (1 : ℝ)))) ≤ _
  rw [hDv]
  exact (hC (v t) (hvS t) (deriv v t)).trans
    (mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hLip) C.coe_nonneg)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CompactSourceCurves.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveSpeedCalculus.lean ======
section




noncomputable section

open Set Function Manifold Bundle DifferentialGeometry MeasureTheory
open scoped Topology ContDiff Manifold Bundle ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]


def riemannianCurveSpeed (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)))

theorem riemannianCurveSpeed_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) (t : ℝ) : 0 ≤ riemannianCurveSpeed g γ t := Real.sqrt_nonneg _

set_option backward.isDefEq.respectTransparency false in


theorem riemannianCurveSpeed_comp (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {r : V → M} {v : ℝ → V} {t : ℝ}
    (hr : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) r (v t)) (hv : DifferentiableAt ℝ v t) :
    riemannianCurveSpeed g (r ∘ v) t = Real.sqrt (g.inner (r (v t))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) r (v t) (deriv v t))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) r (v t) (deriv v t))) := by
  have hD := mfderiv_comp t hr hv.mdifferentiableAt
  have hDv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) v t (1 : ℝ) = deriv v t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := v) (x := t)
  unfold riemannianCurveSpeed
  rw [hD]
  change Real.sqrt (g.inner (r (v t))
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) r (v t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) v t (1 : ℝ)))
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) r (v t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) v t (1 : ℝ)))) = _
  rw [hDv]



def riemannianCurveELength (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ENNReal.ofReal (riemannianCurveSpeed g γ t)


theorem riemannianCurveELength_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {C : ℝ≥0} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, riemannianCurveSpeed g γ t ≤ C) :
    riemannianCurveELength g γ a b ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  unfold riemannianCurveELength
  calc
    (∫⁻ t in Icc a b, ENNReal.ofReal (riemannianCurveSpeed g γ t)) ≤
        ∫⁻ _t in Icc a b, (C : ℝ≥0∞) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (h t ht)
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem riemannianCurveELength_eq_pathELength (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) (a b : ℝ) :
    riemannianCurveELength g γ a b =
      (letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩;
        Manifold.pathELength 𝓘(ℝ, E) γ a b) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr_ae
  filter_upwards [] with t
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveSpeedCalculus.lean ======
