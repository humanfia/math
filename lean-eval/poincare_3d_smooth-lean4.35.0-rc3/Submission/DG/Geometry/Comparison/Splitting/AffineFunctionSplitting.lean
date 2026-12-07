-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/Splitting/AffineFunctionProduct.lean, DifferentialGeometry/Geometry/Comparison/Splitting/AffineZeroLevelMetric.lean, DifferentialGeometry/Geometry/Comparison/Splitting/AffineZeroLevelCompleteness.lean, DifferentialGeometry/Geometry/Comparison/Splitting/AffineFunctionSplitting.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Splitting.AffineZeroLevelCharts
import Submission.DG.Geometry.Comparison.Splitting.AffineFlowIsometry
import Submission.DG.Geometry.Metric.Pullback.Local
import Submission.DG.Geometry.Metric.Construction.Existence
import Submission.DG.Geometry.Metric.Completeness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/Splitting/AffineFunctionProduct.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
  {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
  (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
  (hH : ∀ p, hessFun (I := I) g b p = 0)


def affineZeroLevelRetraction (x : M) : {p : M // b p = 0} :=
  ⟨affineGradientFlow (I := I) g hEnorm b x (-b x), by
    rw [affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH, add_neg_cancel]⟩


theorem affineZeroLevelRetraction_coe (x : M) :
    (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x : M) =
      affineGradientFlow (I := I) g hEnorm b x (-b x) := rfl


theorem affineZeroLevelRetraction_inclusion (p : {q : M // b q = 0}) :
    affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH p.1 = p := by
  apply Subtype.ext
  change affineGradientFlow (I := I) g hEnorm b p.1 (-b p.1) = p.1
  rw [p.property, neg_zero, affineGradientFlow_zero]

theorem affineZeroLevelRetraction_contMDiff (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ContMDiff I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) ∞
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ContMDiff I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) ∞
    (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH)
  exact affineZeroLevel_corestrict_contMDiff (I := I) g hEnorm hb hunit hH p₀
    (fun x => affineGradientFlow (I := I) g hEnorm b x (-b x))
    ((affineGradientFlow_contMDiff (I := I) g hEnorm hb hunit hH).comp
      (hb.neg.prodMk contMDiff_id))
    (fun x => by
      rw [affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH, add_neg_cancel])

def affineFunctionZeroLevelDiffeomorph (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ({p : M // b p = 0} × ℝ) ≃ₘ⟮
      𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ), I⟯ M := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ({p : M // b p = 0} × ℝ) ≃ₘ⟮
    𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ), I⟯ M
  refine
    { toEquiv := affineFunctionZeroLevelEquiv (I := I) g hEnorm hb hunit hH
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · exact (affineGradientFlow_contMDiff (I := I) g hEnorm hb hunit hH).comp
      (contMDiff_snd.prodMk
        ((affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀).comp
          contMDiff_fst))
  · exact (affineZeroLevelRetraction_contMDiff (I := I) g hEnorm hb hunit hH p₀).prodMk hb


theorem affineFunctionZeroLevelDiffeomorph_apply
    (p₀ p : {q : M // b q = 0}) (t : ℝ) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀ (p, t) =
      affineGradientFlow (I := I) g hEnorm b p.1 t := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  rfl


theorem affineFunctionZeroLevelDiffeomorph_symm_apply
    (p₀ : {q : M // b q = 0}) (x : M) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀).symm x =
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x, b x) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  rfl

theorem affineZeroLevel_inclusion_mfderiv_leftInverse (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ p : {q : M // b q = 0}, Function.LeftInverse
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) p.1)
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I
        (Subtype.val : {q : M // b q = 0} → M) p) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ p : {q : M // b q = 0}, Function.LeftInverse
    (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) p.1)
    (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p)
  intro p v
  have h := mfderiv_comp_apply p
    ((affineZeroLevelRetraction_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
      (by simp) p.1)
    ((affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
      (by simp) p) v
  have hid : affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH ∘
      (Subtype.val : {q : M // b q = 0} → M) = id :=
    funext (affineZeroLevelRetraction_inclusion (I := I) g hEnorm hb hunit hH)
  rw [hid, mfderiv_id] at h
  exact h.symm


theorem affineZeroLevel_inclusion_mfderiv_injective (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ p : {q : M // b q = 0}, Function.Injective
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I
        (Subtype.val : {q : M // b q = 0} → M) p) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  exact fun p =>
    (affineZeroLevel_inclusion_mfderiv_leftInverse (I := I) g hEnorm hb hunit hH p₀ p).injective

theorem affineZeroLevel_inclusion_mvfderiv_eq_zero (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
      mvfderiv (I := I) b p.1
        (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) = 0 := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
    mvfderiv (I := I) b p.1
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) = 0
  intro p v
  have h := mfderiv_comp_apply p (hb.mdifferentiable (by simp) p.1)
    ((affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
      (by simp) p) v
  have hzero : b ∘ (Subtype.val : {q : M // b q = 0} → M) = fun _ => 0 :=
    funext Subtype.property
  rw [hzero, mfderiv_const, zero_apply] at h
  exact h.symm

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Splitting/AffineFunctionProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Splitting/AffineZeroLevelMetric.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [T2Space M] in
private theorem immersionPullInner_pos
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x))
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < localPullInner (I := I) (J := J) g f x v v := by
  rw [localPullInner_apply]
  apply g.pos (f x)
  intro hz
  exact hv (hinj x (hz.trans (map_zero _).symm))

private def immersionPullbackMetric
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : ContMDiff I J ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I J f x)) :
    SmoothRiemannianMetric I M where
  inner x := localPullInner (I := I) (J := J) g f x
  symm x v w := by
    rw [localPullInner_apply, localPullInner_apply]
    exact g.symm (f x) _ _
  pos := immersionPullInner_pos (I := I) (J := J) g f hinj
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ
      {v : E | localPullInner (I := I) (J := J) g f x v v < 1}
    exact posDef_isVonNBounded (E := E) (localPullInner (I := I) (J := J) g f x)
      (immersionPullInner_pos (I := I) (J := J) g f hinj x)
  contMDiff := by
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
      (φ := fun x => localPullInner (I := I) (J := J) g f x)
    intro Y
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun _ : M => ℝ)
      (φ := fun x => localPullInner (I := I) (J := J) g f x (Y x))
    intro W
    have hY : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
        (fun x : M => TotalSpace.mk' F (E := TangentSpace J) (f x)
          (mfderiv I J f x (Y x))) :=
      (hf.contMDiff_tangentMap (le_refl _)).comp Y.contMDiff
    have hW : ContMDiff I (J.prod 𝓘(ℝ, F)) ∞
        (fun x : M => TotalSpace.mk' F (E := TangentSpace J) (f x)
          (mfderiv I J f x (W x))) :=
      (hf.contMDiff_tangentMap (le_refl _)).comp W.contMDiff
    have hg : ContMDiff I (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
        (fun x : M => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
          (E := fun y : N => TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ)
          (f x) (g.inner (f x))) := g.contMDiff.comp hf
    have ht : ContMDiff I (J.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : M => TotalSpace.mk' ℝ (E := Bundle.Trivial N ℝ) (f x)
          (g.inner (f x) (mfderiv I J f x (Y x)) (mfderiv I J f x (W x)))) :=
      ContMDiff.clm_bundle_apply₂
        (E₁ := fun y : N => TangentSpace J y)
        (E₂ := fun y : N => TangentSpace J y) (E₃ := fun _ : N => ℝ)
        (b := f) (ψ := fun x => g.inner (f x))
        (v := fun x => mfderiv I J f x (Y x))
        (w := fun x => mfderiv I J f x (W x)) hg hY hW
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x : M => g.inner (f x) (mfderiv I J f x (Y x))
          (mfderiv I J f x (W x))) := by
      intro x
      have hx := ht x
      rw [contMDiffAt_totalSpace] at hx
      exact hx.2
    have hp : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x : M => localPullInner (I := I) (J := J) g f x (Y x) (W x)) := by
      simpa only [localPullInner_apply] using hs
    intro x
    rw [contMDiffAt_section]
    refine hp.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards with y
    rfl

end Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
  {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
  (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
  (hH : ∀ p, hessFun (I := I) g b p = 0)

def affineZeroLevelMetric (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    SmoothRiemannianMetric 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
      {q : M // b q = 0} := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  exact immersionPullbackMetric g (Subtype.val : {q : M // b q = 0} → M)
    (affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀)
    (affineZeroLevel_inclusion_mfderiv_injective (I := I) g hEnorm hb hunit hH p₀)

theorem affineZeroLevelMetric_inner (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v w : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w =
        g.inner p.1
          (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v)
          (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p w) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  exact fun p v w => localPullInner_apply g Subtype.val p v w

theorem affineZeroLevel_inclusion_orthogonal_gradient (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
      g.inner p.1 (gradientFun (I := I) g b p.1)
        (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) = 0 := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p),
    g.inner p.1 (gradientFun (I := I) g b p.1)
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) = 0
  intro p v
  rw [inner_gradientFun]
  exact affineZeroLevel_inclusion_mvfderiv_eq_zero (I := I) g hEnorm hb hunit hH p₀ p v

include hb hunit hH in
theorem affineGradientFlow_preserves_differential
    (p : M) (v : TangentSpace I p) (t : ℝ) :
    mvfderiv (I := I) b (affineGradientFlow (I := I) g hEnorm b p t)
      (mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p v) =
        mvfderiv (I := I) b p v := by
  have h := mvfderiv_comp_apply p
    (hb.mdifferentiable (by simp) (affineGradientFlow (I := I) g hEnorm b p t))
    ((affineGradientFlow_slice_contMDiff (I := I) g hEnorm hb hunit hH t).mdifferentiable
      (by simp) p) v
  have heq : b ∘ (fun x => affineGradientFlow (I := I) g hEnorm b x t) =
      fun x => b x + t :=
    funext (fun x => affineFunction_flow_eq_add (I := I) g hEnorm hb hunit hH x t)
  rw [heq, mvfderiv_fun_add (hb.mdifferentiable (by simp) p) mdifferentiableAt_const,
    mvfderiv_const, add_zero] at h
  exact h.symm

theorem affineZeroLevel_flow_orthogonal_gradient (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t : ℝ),
      g.inner (affineGradientFlow (I := I) g hEnorm b p.1 t)
        (gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t))
        (mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
          (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v)) = 0 := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t : ℝ),
    g.inner (affineGradientFlow (I := I) g hEnorm b p.1 t)
      (gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t))
      (mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
        (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v)) = 0
  intro p v t
  rw [inner_gradientFun,
    affineGradientFlow_preserves_differential (I := I) g hEnorm hb hunit hH]
  exact affineZeroLevel_inclusion_mvfderiv_eq_zero (I := I) g hEnorm hb hunit hH p₀ p v

theorem affineFunctionZeroLevelDiffeomorph_mfderiv (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a : ℝ),
      mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
        (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (v, a) =
      mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
        (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) +
        a • gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a : ℝ),
    mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
      (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (v, a) =
    mfderiv I I (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
      (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v) +
      a • gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t)
  intro p v t a
  let Φ := affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀
  have h := mfderiv_prod_eq_add_apply
    (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)) (I' := 𝓘(ℝ, ℝ)) (I'' := I)
    (Φ.contMDiff.mdifferentiable (by simp) (p, t))
    (v := (v, a))
  have hs := mfderiv_comp_apply p
    ((affineGradientFlow_slice_contMDiff (I := I) g hEnorm hb hunit hH t).mdifferentiable
      (by simp) p.1)
    ((affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
      (by simp) p) v
  have ht : mfderiv 𝓘(ℝ, ℝ) I (affineGradientFlow (I := I) g hEnorm b p.1) t a =
      a • gradientFun (I := I) g b (affineGradientFlow (I := I) g hEnorm b p.1 t) := by
    rw [(affineGradientFlow_isMIntegralCurve (I := I) g hEnorm hb hunit hH p.1 t).mfderiv]
    rfl
  exact h.trans (congrArg₂ (fun u w => u + w) hs ht)

theorem affineFunctionZeroLevelDiffeomorph_preserves_product_metric
    (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ (p : {q : M // b q = 0})
      (v w : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a c : ℝ),
      g.inner (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀ (p, t))
        (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
          (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (v, a))
        (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
          (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (w, c)) =
        (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w + a * c := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  change ∀ (p : {q : M // b q = 0})
    (v w : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a c : ℝ),
    g.inner (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀ (p, t))
      (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
        (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (v, a))
      (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
        (affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀) (p, t) (w, c)) =
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w + a * c
  intro p v w t a c
  erw [affineFunctionZeroLevelDiffeomorph_mfderiv (I := I) g hEnorm hb hunit hH p₀ p v t a,
    affineFunctionZeroLevelDiffeomorph_mfderiv (I := I) g hEnorm hb hunit hH p₀ p w t c]
  let q := affineGradientFlow (I := I) g hEnorm b p.1 t
  let V : TangentSpace I q := mfderiv I I
    (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
    (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p v)
  let W : TangentSpace I q := mfderiv I I
    (fun x => affineGradientFlow (I := I) g hEnorm b x t) p.1
    (mfderiv 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) I Subtype.val p w)
  let n : TangentSpace I q := gradientFun (I := I) g b q
  have hnV : g.inner q n V = 0 :=
    affineZeroLevel_flow_orthogonal_gradient (I := I) g hEnorm hb hunit hH p₀ p v t
  have hnW : g.inner q n W = 0 :=
    affineZeroLevel_flow_orthogonal_gradient (I := I) g hEnorm hb hunit hH p₀ p w t
  have hVn : g.inner q V n = 0 := (g.symm q V n).trans hnV
  have hnn : g.inner q n n = 1 := hunit q
  have hVW : g.inner q V W =
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w :=
    (affineGradientFlow_preserves_metric (I := I) g hEnorm hb hunit hH p.1 _ _ t).trans
      (affineZeroLevelMetric_inner (I := I) g hEnorm hb hunit hH p₀ p v w).symm
  change g.inner q (V + a • n) (W + c • n) = _
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
    hVn, hnW, hnn, hVW, mul_zero, mul_one, zero_add, add_zero]
  ring

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Splitting/AffineZeroLevelMetric.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Splitting/AffineZeroLevelCompleteness.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Distance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

private theorem edistOf_le_of_differential_contracting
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
  {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
  (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
  (hH : ∀ p, hessFun (I := I) g b p = 0)

theorem affineZeroLevelRetraction_metric_decomposition (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ (x : M) (v : TangentSpace I x),
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x)
        (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v)
        (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v) +
        (mvfderiv (I := I) b x v) ^ 2 = g.inner x v v := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  change ∀ (x : M) (v : TangentSpace I x),
    (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x)
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v)
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v) +
      (mvfderiv (I := I) b x v) ^ 2 = g.inner x v v
  intro x v
  let K := affineFunctionKernel (I := I) b p₀.1
  let Φ := affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀
  let r := affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH
  let z := Φ.symm x
  let Z := mfderiv I (𝓘(ℝ, K).prod 𝓘(ℝ, ℝ)) Φ.symm x v
  have hZ : Z = (mfderiv I 𝓘(ℝ, K) r x v, mvfderiv (I := I) b x v) := by
    change (mfderiv I (𝓘(ℝ, K).prod 𝓘(ℝ, ℝ)) (fun y => (r y, b y)) x) v = _
    rw [mfderiv_prodMk
      ((affineZeroLevelRetraction_contMDiff (I := I) g hEnorm hb hunit hH p₀).mdifferentiable
        (by simp) x) (hb.mdifferentiable (by simp) x)]
    rfl
  have hback := mfderiv_comp_apply x
    (Φ.contMDiff.mdifferentiable (by simp) z) (Φ.symm.contMDiff.mdifferentiable (by simp) x) v
  have hid : (Φ : {q : M // b q = 0} × ℝ → M) ∘ Φ.symm = id :=
    funext Φ.apply_symm_apply
  rw [hid, mfderiv_id] at hback
  have hm := affineFunctionZeroLevelDiffeomorph_preserves_product_metric
    (I := I) g hEnorm hb hunit hH p₀ z.1 Z.1 Z.1 z.2 Z.2 Z.2
  have hpair : (Z.1, Z.2) = Z := rfl
  rw [hpair] at hm
  have heval : g.inner (Φ z)
      (mfderiv (𝓘(ℝ, K).prod 𝓘(ℝ, ℝ)) I Φ z Z)
      (mfderiv (𝓘(ℝ, K).prod 𝓘(ℝ, ℝ)) I Φ z Z) = g.inner x v v := by
    rw [← hback]
    exact congrArg (fun q => g.inner q v v) (Φ.apply_symm_apply x)
  have hout := hm.symm.trans heval
  rw [hZ] at hout
  simpa only [z, Φ, r, K, sq] using! hout

theorem affineZeroLevelRetraction_metric_le (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ (x : M) (v : TangentSpace I x),
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x)
        (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v)
        (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v) ≤ g.inner x v v := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  change ∀ (x : M) (v : TangentSpace I x),
    (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x)
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v)
      (mfderiv I 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1)
        (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH) x v) ≤ g.inner x v v
  intro x v
  have h := affineZeroLevelRetraction_metric_decomposition (I := I) g hEnorm hb hunit hH p₀ x v
  nlinarith [sq_nonneg (mvfderiv (I := I) b x v)]

theorem affineZeroLevelMetric_edist_eq (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    ∀ p q : {q : M // b q = 0},
      riemannianEDistOf (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
        (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀) p q = edist p.1 q.1 := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  change ∀ p q : {q : M // b q = 0},
    riemannianEDistOf (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀) p q = edist p.1 q.1
  intro p q
  let h := affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀
  have hambient : riemannianEDistOf (I := I) g p.1 q.1 = edist p.1 q.1 :=
    (riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm p.1 q.1).trans
      (IsRiemannianManifold.out (I := I) p.1 q.1).symm
  rw [← hambient]
  apply le_antisymm
  · have hc := edistOf_le_of_differential_contracting g h
      (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH)
      (affineZeroLevelRetraction_contMDiff (I := I) g hEnorm hb hunit hH p₀)
      (affineZeroLevelRetraction_metric_le (I := I) g hEnorm hb hunit hH p₀) p.1 q.1
    simpa only [affineZeroLevelRetraction_inclusion] using hc
  · exact edistOf_le_of_differential_contracting h g Subtype.val
      (affineZeroLevel_inclusion_contMDiff (I := I) g hEnorm hb hunit hH p₀)
      (fun x v => (affineZeroLevelMetric_inner (I := I) g hEnorm hb hunit hH p₀ x v v).symm.le)
      p q

theorem affineZeroLevelMetric_isRiemannianManifold (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    let _ : RiemannianBundle
        (TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) : {q : M // b q = 0} → Type _) :=
      ⟨(affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).toRiemannianMetric⟩
    IsRiemannianManifold 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) {q : M // b q = 0} := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  let _ : RiemannianBundle
      (TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) : {q : M // b q = 0} → Type _) :=
    ⟨(affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).toRiemannianMetric⟩
  change IsRiemannianManifold 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) {q : M // b q = 0}
  refine ⟨fun p q => ?_⟩
  exact (affineZeroLevelMetric_edist_eq (I := I) g hEnorm hb hunit hH p₀ p q).symm

theorem affineZeroLevelMetric_complete (p₀ : {q : M // b q = 0}) :
    let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
    let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
    let _ : SigmaCompactSpace {q : M // b q = 0} :=
      (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
    RiemannianMetricComplete (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
      (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀) := by
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  let _ : SigmaCompactSpace {q : M // b q = 0} :=
    (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
  change RiemannianMetricComplete (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
    (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀)
  let N := {q : M // b q = 0}
  let K := affineFunctionKernel (I := I) b p₀.1
  let h := affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀
  let _ : IsManifold 𝓘(ℝ, K) 1 N := IsManifold.of_le (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace 𝓘(ℝ, K) N
  let _ : T3Space N := inferInstance
  refine ⟨?_⟩
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ, K) : N → Type _) := ⟨h.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle K (TangentSpace 𝓘(ℝ, K) : N → Type _) :=
    ⟨⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let hEM : EMetricSpace N := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, K) N
  let _ : EMetricSpace N := hEM
  let _ : PseudoEMetricSpace N := hEM.toPseudoEMetricSpace
  let _ : UniformSpace N := hEM.toUniformSpace
  have hι : @Isometry N M hEM.toPseudoEMetricSpace inferInstance Subtype.val := by
    intro p q
    exact (affineZeroLevelMetric_edist_eq (I := I) g hEnorm hb hunit hH p₀ p q).symm
  have hclosed : IsClosed (Set.range (Subtype.val : N → M)) := by
    simpa only [N, Subtype.range_coe_subtype] using isClosed_eq hb.continuous continuous_const
  exact (completeSpace_iff_isComplete_range hι.isUniformInducing).2 hclosed.isComplete

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Splitting/AffineZeroLevelCompleteness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Splitting/AffineFunctionSplitting.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem affineFunction_splitting
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hunit : ∀ p, g.inner p (gradientFun (I := I) g b p) (gradientFun (I := I) g b p) = 1)
    (hH : ∀ p, hessFun (I := I) g b p = 0) :
    ∃ p₀ : {q : M // b q = 0},
      let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
      let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
      let _ : SigmaCompactSpace {q : M // b q = 0} :=
        (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
      ConnectedSpace {q : M // b q = 0} ∧
      DifferentialGeometry.Geometry.IsEmbeddedSlice I (Module.finrank ℝ E - 1)
        {q : M | b q = 0} ∧
      Module.finrank ℝ (affineFunctionKernel (I := I) b p₀.1) + 1 = Module.finrank ℝ E ∧
      RiemannianMetricComplete (I := 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1))
        (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀) ∧
      ∃ Φ : ({q : M // b q = 0} × ℝ) ≃ₘ⟮
          𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ), I⟯ M,
        (∀ (p : {q : M // b q = 0}) (t : ℝ),
          Φ (p, t) = affineGradientFlow (I := I) g hEnorm b p.1 t) ∧
        (∀ x : M, Φ.symm x =
          (affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x, b x)) ∧
        (∀ (p : {q : M // b q = 0})
          (v w : TangentSpace 𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1) p) (t a c : ℝ),
          g.inner (Φ (p, t))
            (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
              Φ (p, t) (v, a))
            (mfderiv (𝓘(ℝ, affineFunctionKernel (I := I) b p₀.1).prod 𝓘(ℝ, ℝ)) I
              Φ (p, t) (w, c)) =
            (affineZeroLevelMetric (I := I) g hEnorm hb hunit hH p₀).inner p v w + a * c) := by
  let x₀ : M := Classical.choice (inferInstance : Nonempty M)
  let p₀ := affineZeroLevelRetraction (I := I) g hEnorm hb hunit hH x₀
  refine ⟨p₀, ?_⟩
  let _ := affineZeroLevelChartedSpace (I := I) g hEnorm hb hunit hH p₀
  let _ := affineZeroLevel_isManifold (I := I) g hEnorm hb hunit hH p₀
  let _ : SigmaCompactSpace {q : M // b q = 0} :=
    (isClosed_eq hb.continuous continuous_const).sigmaCompactSpace
  refine ⟨affineFunctionZeroLevel_connectedSpace (I := I) g hEnorm hb hunit hH,
    affineZeroLevel_isEmbeddedSlice (I := I) g hEnorm hb hunit hH,
    affineFunction_kernel_finrank (I := I) g b hunit p₀.1,
    affineZeroLevelMetric_complete (I := I) g hEnorm hb hunit hH p₀,
    affineFunctionZeroLevelDiffeomorph (I := I) g hEnorm hb hunit hH p₀, ?_, ?_, ?_⟩
  · exact affineFunctionZeroLevelDiffeomorph_apply (I := I) g hEnorm hb hunit hH p₀
  · exact affineFunctionZeroLevelDiffeomorph_symm_apply (I := I) g hEnorm hb hunit hH p₀
  · exact affineFunctionZeroLevelDiffeomorph_preserves_product_metric
      (I := I) g hEnorm hb hunit hH p₀

end DifferentialGeometry.Geometry.Topology

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Splitting/AffineFunctionSplitting.lean ======
