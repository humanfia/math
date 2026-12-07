-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Periodic/ImmersionLift.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/TracePhaseAnnulus.lean, DifferentialGeometry/Geometry/Measure/Area/SmoothDensity.lean, DifferentialGeometry/Geometry/Metric/LoopLipschitz.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/TracePhaseAnnulus/Lipschitz.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/TraceLiftLipschitz.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/WeakJordanDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Submission.DG.Analysis.Calculus.Inverse.SmoothLocalInverse
import Submission.DG.Analysis.Calculus.Periodic.Affine
import Submission.DG.Geometry.Measure.Area.ManifoldDensity
import Submission.DG.Topology.LoopSpace.Lipschitz
import Submission.DG.Geometry.MinimalSurface.Plateau.ConformalDisk
import Submission.DG.Geometry.Measure.Area.AttachmentArea
import Submission.DG.Geometry.Measure.Area.SpanningCompetitors
import Submission.DG.Geometry.Measure.Area.ManifoldRademacherSource
import Submission.DG.Geometry.Measure.Area.Convergence
import Submission.DG.Analysis.Calculus.DiskTraceApproximation
import Submission.DG.Topology.Manifold.Embedding.CompactRetraction
import Submission.DG.Geometry.Metric.SmoothLipschitz
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension
import Submission.DG.Geometry.Metric.CompactSourceDerivative
import Submission.DG.Geometry.Metric.ConvexSourceLipschitz
import Mathlib.Analysis.Calculus.Rademacher
import Submission.DG.Topology.Manifold.Embedding.CompactNeighborhood
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothTraceLift
import Submission.DG.Geometry.Measure.Area.Reparametrization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Periodic/ImmersionLift.lean ======
section


section

noncomputable section

open Set Filter Function
open scoped ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

private theorem locallyLipschitz_lift_of_immersion
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Γ : ℝ → F} (hΓ : ContDiff ℝ ∞ Γ)
    (himm : ∀ t, Function.Injective (fderiv ℝ Γ t))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {K : ℝ≥0} (hcomp : LipschitzWith K (Γ ∘ ψ)) :
    LocallyLipschitz ψ := by
  intro x
  obtain ⟨r, U, V, hU, hxU, hV, hxV, _, hr, hleft, _⟩ :=
    exists_smooth_local_leftInverse isOpen_univ hΓ.contDiffOn (mem_univ (ψ x)) (himm (ψ x))
  have hrx : ContDiffAt ℝ 1 r (Γ (ψ x)) :=
    (hr.of_le (by norm_cast)).contDiffAt (hU.mem_nhds hxU)
  obtain ⟨C, s, hs, hCs⟩ := hrx.exists_lipschitzOnWith
  let T := ψ ⁻¹' V ∩ (Γ ∘ ψ) ⁻¹' s
  have hT : T ∈ 𝓝 x :=
    inter_mem (hψ.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV))
      (hcomp.continuous.continuousAt.preimage_mem_nhds hs)
  refine ⟨C * K, T, hT, ?_⟩
  intro y hy z hz
  rw [← hleft (ψ y) hy.1, ← hleft (ψ z) hz.1]
  exact (hCs hy.2 hz.2).trans (by
    simpa only [ENNReal.coe_mul, mul_assoc] using
      mul_le_mul' (le_refl (C : ℝ≥0∞)) (hcomp y z))

private theorem exists_lipschitzWith_of_locallyLipschitz_affinePeriodic
    {ψ : ℝ → ℝ} (hψ : LocallyLipschitz ψ)
    (hperiod : ∀ t, ψ (t + 1) = ψ t + 1) : ∃ C : ℝ≥0, LipschitzWith C ψ := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 2)) hψ.locallyLipschitzOn
  let d : ℝ → ℝ := fun t => ψ t - t
  have hd : Function.Periodic d 1 := affinePeriodic_sub_id hperiod
  obtain ⟨B, hB, hbound⟩ := exists_bound_of_continuous_unit_periodic
    (hψ.continuous.sub continuous_id) hd
  have hshift (t : ℝ) (n : ℤ) : ψ (t - (n : ℝ)) = ψ t - n := by
    have hh := hd.sub_int_mul_eq (x := t) n
    change ψ (t - (n : ℝ) * 1) - (t - (n : ℝ) * 1) = ψ t - t at hh
    simp only [mul_one] at hh
    linarith
  let C : ℝ≥0 := ⟨max (K : ℝ) (1 + 2 * B), le_trans K.coe_nonneg (le_max_left _ _)⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (ψ x) (ψ y) ≤ max (K : ℝ) (1 + 2 * B) * dist x y
  by_cases hnear : dist x y ≤ 1
  · let n := Int.floor y
    have hny : (n : ℝ) ≤ y := Int.floor_le y
    have hyn : y < (n : ℝ) + 1 := Int.lt_floor_add_one y
    have hxy : -1 ≤ x - y ∧ x - y ≤ 1 := by
      rw [Real.dist_eq] at hnear
      exact abs_le.mp hnear
    have hxI : x - (n : ℝ) ∈ Icc (-1 : ℝ) 2 := by
      constructor <;> linarith [hxy.1, hxy.2]
    have hyI : y - (n : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> linarith
    have h := hK.dist_le_mul _ hxI _ hyI
    rw [hshift x n, hshift y n] at h
    simp only [Real.dist_eq, sub_sub_sub_cancel_right] at h
    have hdist : dist (ψ x) (ψ y) ≤ (K : ℝ) * dist x y := by
      simpa only [Real.dist_eq] using h
    exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have hfar : 1 ≤ dist x y := (lt_of_not_ge hnear).le
    have hx : |ψ x - x| ≤ B := by simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs] using hbound x
    have hy : |ψ y - y| ≤ B := by simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs] using hbound y
    have htri : dist (ψ x) (ψ y) ≤ dist x y + 2 * B := by
      have h := abs_add_le (ψ x - x) ((x - y) - (ψ y - y))
      have h' := abs_sub_le (x - y) 0 (ψ y - y)
      simp only [sub_zero, zero_sub, abs_neg] at h'
      have heq : (ψ x - x) + ((x - y) - (ψ y - y)) = ψ x - ψ y := by ring
      rw [heq] at h
      rw [Real.dist_eq, Real.dist_eq]
      linarith
    calc
      dist (ψ x) (ψ y) ≤ dist x y + 2 * B := htri
      _ ≤ (1 + 2 * B) * dist x y := by nlinarith
      _ ≤ max (K : ℝ) (1 + 2 * B) * dist x y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

theorem exists_lipschitzWith_affinePeriodic_lift_of_immersion
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Γ : ℝ → F} (hΓ : ContDiff ℝ ∞ Γ)
    (himm : ∀ t, Function.Injective (fderiv ℝ Γ t))
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hperiod : ∀ t, ψ (t + 1) = ψ t + 1)
    {K : ℝ≥0} (hcomp : LipschitzWith K (Γ ∘ ψ)) :
    ∃ C : ℝ≥0, LipschitzWith C ψ :=
  exists_lipschitzWith_of_locallyLipschitz_affinePeriodic
    (locallyLipschitz_lift_of_immersion hΓ himm hψ hcomp) hperiod

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Periodic/ImmersionLift.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/TracePhaseAnnulus.lean ======
section


noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap Filter Function MeasureTheory
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem periodic_lift_continuous {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hc : Continuous f) : Continuous hf.lift := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun x : ℝ => hf.lift (x : loopCircle))
  simpa only [Function.Periodic.lift_coe] using hc

private theorem periodic_smooth_lift_lipschitz {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    ∃ L : ℝ≥0, LipschitzWith L hp.lift := by
  have hderiv := hf.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 2)).exists_bound_of_continuousOn
    hderiv.continuousOn
  refine ⟨NNReal.mk (max 0 C) (le_max_left _ _), ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨a, d, ha0, ha1, hd0, hd1, hay, hadx, hdist⟩ :=
    DifferentialGeometry.Topology.exists_short_circle_lifts x y
  have ha : a ∈ Icc (-1 : ℝ) 2 := by constructor <;> linarith
  have had : a + d ∈ Icc (-1 : ℝ) 2 := by constructor <;> linarith
  have hconv : Convex ℝ (Icc (-1 : ℝ) 2) := convex_Icc _ _
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf.differentiable (by simp) x)
    (fun x hx => (hC x hx).trans (le_max_right 0 C)) hconv ha had
  have hx : hp.lift x = f (a + d) := by rw [← hadx]; rfl
  have hy : hp.lift y = f a := by rw [← hay]; rfl
  rw [hx, hy, hdist, dist_eq_norm]
  simpa only [NNReal.coe_mk, add_sub_cancel_left, Real.norm_eq_abs] using hb

omit [FiniteDimensional ℝ E] in
theorem tangentTwoJacobian_smul_smul (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {x : M}
    (v : TangentSpace 𝓘(ℝ, E) x) (a b : ℝ) :
    tangentTwoJacobian g (a • v) (b • v) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [tangentTwoJacobian]
  · have h : b • v = (b / a) • (a • v) := by rw [smul_smul, div_mul_cancel₀ b ha]
    rw [h, tangentTwoJacobian_smul_self]

omit [FiniteDimensional ℝ E] in
theorem riemannianAreaDensity_comp_curve_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : ℝ → M} {φ : ℂ → ℝ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f (φ z))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z) :
    riemannianAreaDensity g (f ∘ φ) z = 0 := by
  let A : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E) (f (φ z)) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f (φ z)
  let B : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ z
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ φ) z = A.comp B := by
    rw [mfderiv_comp z hf hφ]
    rfl
  have hval (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ φ) z v = (B v) • A 1 := by
    rw [hchain]
    change A (B v) = (B v) • A 1
    simpa using ContinuousLinearMap.map_smul A (B v) (1 : ℝ)
  rw [riemannianAreaDensity, hval 1, hval Complex.I, tangentTwoJacobian_smul_smul]

theorem IsSmoothPositiveCircleMap.exists_lipschitz_displacement {σ : C(loopCircle, loopCircle)}
    (h : IsSmoothPositiveCircleMap σ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ Monotone ψ ∧ (∀ t : ℝ, ψ (t + 1) = ψ t + 1) ∧
      (∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) ∧
      ∃ δ : loopCircle → ℝ,
        (∀ t : ℝ, δ (t : loopCircle) = ψ t - t) ∧ ∃ L : ℝ≥0, LipschitzWith L δ := by
  obtain ⟨ψ, hψ, hm, hp, hl⟩ := h
  refine ⟨ψ, hψ, hm, hp, hl, ?_⟩
  have hper : Function.Periodic (fun t : ℝ => ψ t - t) 1 := by
    intro t
    change ψ (t + 1) - (t + 1) = ψ t - t
    rw [hp t]
    ring
  refine ⟨hper.lift, ?_, ?_⟩
  · intro t
    exact hper.lift_coe t
  · exact periodic_smooth_lift_lipschitz (hψ.sub contDiff_id) hper

omit [FiniteDimensional ℝ E] in
theorem riemannianAreaDensity_phaseLift_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : loopCircle → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : ℂ) :
    riemannianAreaDensity g
      (fun w : ℂ => γ ((((1 - w.re) * ψ w.im + w.re * w.im : ℝ)) : loopCircle)) z = 0 := by
  let φ : ℂ → ℝ := fun w => (1 - w.re) * ψ w.im + w.re * w.im
  have hphase : ContDiff ℝ ∞ φ :=
    ((contDiff_const.sub Complex.reCLM.contDiff).mul
      (hψ.comp Complex.imCLM.contDiff)).add
      (Complex.reCLM.contDiff.mul Complex.imCLM.contDiff)
  have hfun : (fun w : ℂ => γ ((((1 - w.re) * ψ w.im + w.re * w.im : ℝ)) : loopCircle)) =
      (fun t : ℝ => γ (t : loopCircle)) ∘ φ := rfl
  rw [hfun]
  exact riemannianAreaDensity_comp_curve_eq_zero g
    (hγ.mdifferentiable (by simp) (φ z)) (hphase.contMDiff.mdifferentiable (by simp) z)

def tracePhaseAnnulus (γ : loopCircle → M) (δ : loopCircle → ℝ) : ℝ × loopCircle → M :=
  fun p => γ (p.2 + (((1 - p.1) * δ p.2 : ℝ) : loopCircle))

omit [FiniteDimensional ℝ E] [TopologicalSpace M] in
theorem cylinderLift_tracePhaseAnnulus {γ : loopCircle → M} {δ : loopCircle → ℝ}
    {ψ : ℝ → ℝ} (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t) (z : ℂ) :
    cylinderLift (tracePhaseAnnulus γ δ) z =
      γ ((((1 - z.re) * ψ z.im + z.re * z.im : ℝ)) : loopCircle) := by
  simp only [cylinderLift, tracePhaseAnnulus]
  refine congrArg γ ?_
  rw [← AddCircle.coe_add, hδ]
  exact congrArg (fun r : ℝ => (r : loopCircle)) (by ring)

omit [FiniteDimensional ℝ E] in
theorem cylinderArea_tracePhaseAnnulus_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : loopCircle → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {δ : loopCircle → ℝ}
    (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t) :
    cylinderArea g (tracePhaseAnnulus γ δ) = 0 := by
  have hfun : cylinderLift (tracePhaseAnnulus γ δ) =
      fun z : ℂ => γ ((((1 - z.re) * ψ z.im + z.re * z.im : ℝ)) : loopCircle) :=
    funext fun z => cylinderLift_tracePhaseAnnulus hδ z
  rw [cylinderArea, hfun, riemannianArea]
  calc
    ∫ z in unitSquare, riemannianAreaDensity g
        (fun z : ℂ => γ ((((1 - z.re) * ψ z.im + z.re * z.im : ℝ)) : loopCircle)) z
        = ∫ _z in unitSquare, (0 : ℝ) :=
      setIntegral_congr_fun isCompact_unitSquare.measurableSet
        (fun z _ => riemannianAreaDensity_phaseLift_eq_zero g hγ hψ z)
    _ = 0 := integral_zero _ _

omit [FiniteDimensional ℝ E] [TopologicalSpace M] in
theorem tracePhaseAnnulus_zero {γ : loopCircle → M} {δ : loopCircle → ℝ} {ψ : ℝ → ℝ}
    (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t) {σ : C(loopCircle, loopCircle)}
    (hl : ∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) (θ : loopCircle) :
    tracePhaseAnnulus γ δ (0, θ) = γ (σ θ) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  simp only [tracePhaseAnnulus]
  refine congrArg γ ?_
  rw [hδ t, ← AddCircle.coe_add]
  exact (congrArg (fun r : ℝ => (r : loopCircle)) (by ring)).trans (hl t)

omit [FiniteDimensional ℝ E] [TopologicalSpace M] in
theorem tracePhaseAnnulus_one {γ : loopCircle → M} {δ : loopCircle → ℝ} (θ : loopCircle) :
    tracePhaseAnnulus γ δ (1, θ) = γ θ := by
  simp [tracePhaseAnnulus]


def tracePhaseAnnulusStrip (γ : loopCircle → M) (δ : loopCircle → ℝ) (p : ℝ × loopCircle) : M :=
  tracePhaseAnnulus γ δ (projIcc 0 1 zero_le_one p.1, p.2)

omit [FiniteDimensional ℝ E] [TopologicalSpace M] in
theorem tracePhaseAnnulusStrip_eq_of_mem {γ : loopCircle → M} {δ : loopCircle → ℝ}
    {p : ℝ × loopCircle} (hp : p.1 ∈ Icc 0 1) :
    tracePhaseAnnulusStrip γ δ p = tracePhaseAnnulus γ δ p := by
  simp only [tracePhaseAnnulusStrip, projIcc_of_mem zero_le_one hp]

omit [FiniteDimensional ℝ E] [TopologicalSpace M] in
theorem tracePhaseAnnulusStrip_zero {γ : loopCircle → M} {δ : loopCircle → ℝ} {ψ : ℝ → ℝ}
    (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t) {σ : C(loopCircle, loopCircle)}
    (hl : ∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) (θ : loopCircle) :
    tracePhaseAnnulusStrip γ δ (0, θ) = γ (σ θ) :=
  (tracePhaseAnnulusStrip_eq_of_mem (left_mem_Icc.mpr zero_le_one)).trans
    (tracePhaseAnnulus_zero hδ hl θ)

omit [FiniteDimensional ℝ E] [TopologicalSpace M] in
theorem tracePhaseAnnulusStrip_one {γ : loopCircle → M} {δ : loopCircle → ℝ} (θ : loopCircle) :
    tracePhaseAnnulusStrip γ δ (1, θ) = γ θ :=
  (tracePhaseAnnulusStrip_eq_of_mem (right_mem_Icc.mpr zero_le_one)).trans
    (tracePhaseAnnulus_one θ)

omit [FiniteDimensional ℝ E] in
theorem tracePhaseAnnulus_lipschitzOn_strip (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : loopCircle → M} {δ : loopCircle → ℝ} {Lγ Lδ : ℝ≥0}
    (hγ : ∀ s t : loopCircle, riemannianEDistOf g (γ s) (γ t) ≤ (Lγ : ℝ≥0∞) * edist s t)
    (hδ : LipschitzWith Lδ δ) :
    ∃ K : ℝ≥0, ∀ p q : ℝ × loopCircle, p.1 ∈ Icc 0 1 → q.1 ∈ Icc 0 1 →
      riemannianEDistOf g (tracePhaseAnnulus γ δ p) (tracePhaseAnnulus γ δ q) ≤
        (K : ℝ≥0∞) * edist p q := by
  have hM0 : 0 ≤ (Lδ : ℝ) * (1 / 2) + |δ 0| := by positivity
  set Mδ : ℝ≥0 := ⟨(Lδ : ℝ) * (1 / 2) + |δ 0|, hM0⟩ with hMδdef
  have hMδcoe : (Mδ : ℝ) = (Lδ : ℝ) * (1 / 2) + |δ 0| := rfl
  have hbdd (θ : loopCircle) : |δ θ| ≤ (Mδ : ℝ) := by
    have h1 : ‖δ θ - δ 0‖ ≤ (Lδ : ℝ) * dist θ 0 := by
      simpa only [dist_eq_norm] using hδ.dist_le_mul θ 0
    have h2 : dist θ (0 : loopCircle) ≤ 1 / 2 := by
      rw [dist_eq_norm, sub_zero]
      simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := θ) one_ne_zero
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 Lδ.coe_nonneg)
    calc
      |δ θ| = ‖δ θ - δ 0 + δ 0‖ := by rw [sub_add_cancel]; exact (Real.norm_eq_abs _).symm
      _ ≤ ‖δ θ - δ 0‖ + ‖δ 0‖ := norm_add_le _ _
      _ ≤ (Mδ : ℝ) := by
        have h0 : ‖δ 0‖ = |δ 0| := Real.norm_eq_abs _
        rw [hMδcoe, h0]
        linarith
  have hΦ : ∀ p : ℝ × loopCircle,
      tracePhaseAnnulus γ δ p = γ (p.2 + (((1 - p.1) * δ p.2 : ℝ) : loopCircle)) := fun p => rfl
  have hreal : ∀ p q : ℝ × loopCircle, p.1 ∈ Icc 0 1 → q.1 ∈ Icc 0 1 →
      dist (p.2 + (((1 - p.1) * δ p.2 : ℝ) : loopCircle))
        (q.2 + (((1 - q.1) * δ q.2 : ℝ) : loopCircle)) ≤
        ((1 + Lδ + Mδ : ℝ≥0) : ℝ) * dist p q := by
    intro p q hp hq
    obtain ⟨a, d, ha0, ha1, hd0, hd1, haq, had, hdist⟩ :=
      DifferentialGeometry.Topology.exists_short_circle_lifts p.2 q.2
    have hpp : p.2 + (((1 - p.1) * δ p.2 : ℝ) : loopCircle) =
        (((a + d) + (1 - p.1) * δ p.2 : ℝ) : loopCircle) := by
      rw [← had, ← AddCircle.coe_add]
    have hqq : q.2 + (((1 - q.1) * δ q.2 : ℝ) : loopCircle) =
        (((a) + (1 - q.1) * δ q.2 : ℝ) : loopCircle) := by
      rw [← haq, ← AddCircle.coe_add]
    rw [hpp, hqq, dist_eq_norm]
    have hsub : (((a + d) + (1 - p.1) * δ p.2 : ℝ) : loopCircle) -
        (((a) + (1 - q.1) * δ q.2 : ℝ) : loopCircle) =
        ((d + (1 - p.1) * δ p.2 - (1 - q.1) * δ q.2 : ℝ) : loopCircle) := by
      rw [← AddCircle.coe_sub]
      congr 1
      ring
    rw [hsub]
    refine (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))).trans ?_
    rw [Real.norm_eq_abs]
    have hd_le : |d| ≤ dist p q := by
      rw [Prod.dist_eq, ← hdist]
      exact le_max_right _ _
    have hr_le : |p.1 - q.1| ≤ dist p q := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have hr1 : |1 - p.1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hp.1, hp.2]
    have hδd : |δ p.2 - δ q.2| ≤ (Lδ : ℝ) * |d| := by
      have h := hδ.dist_le_mul p.2 q.2
      rw [Real.dist_eq] at h
      rw [hdist] at h
      exact h
    have hδb : |δ q.2| ≤ (Mδ : ℝ) := hbdd q.2
    have hdiff : (1 - p.1) * δ p.2 - (1 - q.1) * δ q.2 =
        (1 - p.1) * (δ p.2 - δ q.2) + (q.1 - p.1) * δ q.2 := by ring
    have hcd : |(1 - p.1) * δ p.2 - (1 - q.1) * δ q.2| ≤
        (Lδ : ℝ) * dist p q + (Mδ : ℝ) * dist p q := by
      rw [hdiff]
      have h4 : |(1 - p.1) * (δ p.2 - δ q.2)| ≤ (Lδ : ℝ) * dist p q := by
        rw [abs_mul]
        have h41 : |1 - p.1| * |δ p.2 - δ q.2| ≤ 1 * |δ p.2 - δ q.2| :=
          mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
        have h42 : (1 : ℝ) * |δ p.2 - δ q.2| ≤ (Lδ : ℝ) * |d| := by
          rw [one_mul]
          exact hδd
        have h44 : (Lδ : ℝ) * |d| ≤ (Lδ : ℝ) * dist p q :=
          mul_le_mul_of_nonneg_left hd_le Lδ.coe_nonneg
        linarith [h41, h42, h44]
      have h5 : |(q.1 - p.1) * δ q.2| ≤ (Mδ : ℝ) * dist p q := by
        rw [abs_mul, abs_sub_comm]
        have h51 : |p.1 - q.1| * |δ q.2| ≤ dist p q * |δ q.2| :=
          mul_le_mul_of_nonneg_right hr_le (abs_nonneg _)
        have h52 : dist p q * |δ q.2| ≤ dist p q * (Mδ : ℝ) :=
          mul_le_mul_of_nonneg_left hδb (dist_nonneg)
        linarith [h51, h52]
      exact (abs_add_le _ _).trans (add_le_add h4 h5)
    have htot : |d + ((1 - p.1) * δ p.2 - (1 - q.1) * δ q.2)| ≤
        ((1 + Lδ + Mδ : ℝ≥0) : ℝ) * dist p q := by
      have h1 : |d + ((1 - p.1) * δ p.2 - (1 - q.1) * δ q.2)| ≤
          |d| + |(1 - p.1) * δ p.2 - (1 - q.1) * δ q.2| := abs_add_le _ _
      have h2 : |d| + ((Lδ : ℝ) * dist p q + (Mδ : ℝ) * dist p q) ≤
          ((1 + Lδ + Mδ : ℝ≥0) : ℝ) * dist p q := by
        push_cast
        nlinarith [dist_nonneg (x := p) (y := q)]
      have h3 : |d + ((1 - p.1) * δ p.2 - (1 - q.1) * δ q.2)| ≤
          |d| + ((Lδ : ℝ) * dist p q + (Mδ : ℝ) * dist p q) :=
        h1.trans (add_le_add le_rfl hcd)
      exact h3.trans h2
    have hre : d + (1 - p.1) * δ p.2 - (1 - q.1) * δ q.2 =
        d + ((1 - p.1) * δ p.2 - (1 - q.1) * δ q.2) := by ring
    rw [hre]
    exact htot
  refine ⟨Lγ * (1 + Lδ + Mδ), fun p q hp hq => ?_⟩
  have hstep : edist (p.2 + (((1 - p.1) * δ p.2 : ℝ) : loopCircle))
      (q.2 + (((1 - q.1) * δ q.2 : ℝ) : loopCircle)) ≤
      ((1 + Lδ + Mδ : ℝ≥0) : ℝ≥0∞) * edist p q := by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal (p := (1 + Lδ + Mδ : ℝ≥0)),
      ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ ((1 + Lδ + Mδ : ℝ≥0) : ℝ))]
    exact ENNReal.ofReal_le_ofReal (hreal p q hp hq)
  rw [hΦ p, hΦ q]
  calc riemannianEDistOf g (γ (p.2 + (((1 - p.1) * δ p.2 : ℝ) : loopCircle)))
        (γ (q.2 + (((1 - q.1) * δ q.2 : ℝ) : loopCircle)))
      ≤ (Lγ : ℝ≥0∞) * edist (p.2 + (((1 - p.1) * δ p.2 : ℝ) : loopCircle))
          (q.2 + (((1 - q.1) * δ q.2 : ℝ) : loopCircle)) := hγ _ _
    _ ≤ (Lγ : ℝ≥0∞) * (((1 + Lδ + Mδ : ℝ≥0) : ℝ≥0∞) * edist p q) :=
        mul_le_mul' le_rfl hstep
    _ = ((Lγ * (1 + Lδ + Mδ) : ℝ≥0) : ℝ≥0∞) * edist p q := by
        rw [ENNReal.coe_mul, mul_assoc]

omit [FiniteDimensional ℝ E] in
theorem tracePhaseAnnulusStrip_lipschitz_of_strip (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : loopCircle → M} {δ : loopCircle → ℝ} {K : ℝ≥0}
    (hK : ∀ p q : ℝ × loopCircle, p.1 ∈ Icc 0 1 → q.1 ∈ Icc 0 1 →
      riemannianEDistOf g (tracePhaseAnnulus γ δ p) (tracePhaseAnnulus γ δ q) ≤
        (K : ℝ≥0∞) * edist p q) :
    ∃ C : ℝ≥0, ∀ p q : ℝ × loopCircle,
      riemannianEDistOf g (tracePhaseAnnulusStrip γ δ p) (tracePhaseAnnulusStrip γ δ q) ≤
        (C : ℝ≥0∞) * edist p q := by
  have h1 : ∀ p q : ℝ × loopCircle,
      edist ((projIcc 0 1 zero_le_one p.1 : ℝ), p.2)
        ((projIcc 0 1 zero_le_one q.1 : ℝ), q.2) ≤ edist p q := by
    intro p q
    have hp : edist (projIcc 0 1 zero_le_one p.1) (projIcc 0 1 zero_le_one q.1) ≤
        edist p.1 q.1 := by
      simpa only [ENNReal.coe_one, one_mul] using
        (LipschitzWith.projIcc (zero_le_one : (0 : ℝ) ≤ 1)).edist_le_mul p.1 q.1
    rw [Prod.edist_eq (x := ((projIcc 0 1 zero_le_one p.1 : ℝ), p.2))
        (y := ((projIcc 0 1 zero_le_one q.1 : ℝ), q.2)), Prod.edist_eq (x := p) (y := q)]
    exact max_le (hp.trans (le_max_left _ _)) (le_max_right _ _)
  refine ⟨K, fun p q => ?_⟩
  exact (hK _ _ (projIcc 0 1 zero_le_one p.1).property
    (projIcc 0 1 zero_le_one q.1).property).trans (mul_le_mul' le_rfl (h1 p q))

omit [FiniteDimensional ℝ E] in
theorem cylinderArea_tracePhaseAnnulusStrip_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : loopCircle → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {δ : loopCircle → ℝ}
    (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t) :
    cylinderArea g (tracePhaseAnnulusStrip γ δ) = 0 := by
  have hdens : ∀ᵐ z ∂(volume.restrict unitSquare),
      riemannianAreaDensity g (cylinderLift (tracePhaseAnnulusStrip γ δ)) z =
        riemannianAreaDensity g (cylinderLift (tracePhaseAnnulus γ δ)) z := by
    have hmem : ∀ᵐ z ∂(volume.restrict unitSquare), z.re ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [ae_restrict_mem isCompact_unitSquare.measurableSet,
        ae_restrict_of_ae (ae_complex_re_ne 0), ae_restrict_of_ae (ae_complex_re_ne 1)]
        with z hz h0 h1
      exact ⟨lt_of_le_of_ne hz.1.1 h0.symm, lt_of_le_of_ne hz.1.2 h1⟩
    filter_upwards [hmem] with z hz
    exact riemannianAreaDensity_congr g (by
      filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz] with w hw
      simp only [cylinderLift, tracePhaseAnnulusStrip,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hw)])
  calc cylinderArea g (tracePhaseAnnulusStrip γ δ)
      = ∫ z in unitSquare, riemannianAreaDensity g (cylinderLift (tracePhaseAnnulus γ δ)) z := by
        rw [cylinderArea, riemannianArea]
        exact integral_congr_ae hdens
    _ = cylinderArea g (tracePhaseAnnulus γ δ) := by rw [cylinderArea, riemannianArea]
    _ = 0 := cylinderArea_tracePhaseAnnulus_eq_zero g hγ hψ hδ

theorem exists_spanningDiskCompetitor_of_tracePhase_lipschitz [T3Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    {σ : C(loopCircle, loopCircle)} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hl : ∀ t : ℝ, (ψ t : loopCircle) = σ (t : loopCircle)) {δ : loopCircle → ℝ}
    (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {u : C(closedDisk, M)} (htrace : diskTrace u = γ.comp σ)
    (hLip : ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    (hHlip : ∃ K : ℝ≥0, ∀ p q : ℝ × loopCircle, p.1 ∈ Icc 0 1 → q.1 ∈ Icc 0 1 →
      riemannianEDistOf g (tracePhaseAnnulus γ δ p) (tracePhaseAnnulus γ δ q) ≤
        (K : ℝ≥0∞) * edist p q) :
    ∃ v ∈ spanningDiskCompetitors g γ, riemannianDiskArea g v = riemannianDiskArea g u := by
  obtain ⟨L, hL⟩ := hLip
  obtain ⟨K, hK⟩ := hHlip
  obtain ⟨C, hC⟩ := tracePhaseAnnulusStrip_lipschitz_of_strip g hK
  let U : ℂ → M := diskExtension u
  let H : ℝ × loopCircle → M := tracePhaseAnnulusStrip γ δ
  have hUlip : ∀ z w : ℂ, riemannianEDistOf g (U z) (U w) ≤ (L : ℝ≥0∞) * edist z w :=
    diskExtension_riemannian_lipschitz g hL
  have hHlipC : ∀ p q : ℝ × loopCircle,
      riemannianEDistOf g (H p) (H q) ≤ (C : ℝ≥0∞) * edist p q := hC
  have hglue (θ : loopCircle) : U (AddCircle.toCircle θ : ℂ) = H (0, θ) := by
    have ht : u (diskBoundary θ) = γ (σ θ) :=
      congrArg (fun f : freeLoop M => f θ) htrace
    change diskExtension u (diskBoundary θ) = tracePhaseAnnulusStrip γ δ (0, θ)
    rw [diskExtension_coe]
    exact ht.trans (tracePhaseAnnulusStrip_zero hδ hl θ).symm
  obtain ⟨Ka, hKa⟩ := attachDiskAnnulus_riemannian_lipschitz g hUlip hHlipC hglue
  let v : C(closedDisk, M) := ⟨fun z => attachDiskAnnulus U H z,
    (continuous_of_riemannian_lipschitz g hKa).comp continuous_subtype_val⟩
  have hvtrace : diskTrace v = γ := by
    ext θ
    change attachDiskAnnulus U H (AddCircle.toCircle θ : ℂ) = γ θ
    rw [attachDiskAnnulus_boundary]
    exact tracePhaseAnnulusStrip_one θ
  refine ⟨v, ⟨hvtrace, Ka, fun z w => hKa z w⟩, ?_⟩
  rw [riemannianDiskArea_eq_of_extension g v (attachDiskAnnulus U H) (fun _ => rfl),
    attachDiskAnnulus_area g hUlip hHlipC hglue,
    cylinderArea_tracePhaseAnnulusStrip_eq_zero g hγ hψ hδ]
  simp [riemannianDiskArea, U]


end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/TracePhaseAnnulus.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/SmoothDensity.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Manifold Bundle Metric
open scoped ContDiff Topology NNReal ENNReal Manifold Bundle

private theorem exists_compact_target_for_uniform_tail
    {X F : Type*} [PseudoMetricSpace F] [LocallyCompactSpace F]
    {S : Set F} (hS : IsCompact S) {U : Set F} (hU : IsOpen U) (hSU : S ⊆ U)
    {D : Set X} {v : X → F} {u : ℕ → X → F} (hv : MapsTo v D S)
    (hu : TendstoUniformlyOn u v atTop D) :
    ∃ (K : Set F) (N : ℕ), IsCompact K ∧ K ⊆ U ∧ S ⊆ K ∧
      ∀ j ≥ N, MapsTo (u j) D K := by
  obtain ⟨η, hη, hηU⟩ := hS.exists_cthickening_subset_open hU hSU
  obtain ⟨ρ, hρ, hρK⟩ := hS.exists_isCompact_cthickening
  let K := cthickening (min η ρ) S
  have hK : IsCompact K := hρK.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right η ρ) S)
  have hnear : ∀ᶠ j in atTop, ∀ x ∈ D, dist (v x) (u j x) < min η ρ :=
    Metric.tendstoUniformlyOn_iff.mp hu _ (lt_min hη hρ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  refine ⟨K, N, hK, (cthickening_mono (min_le_left η ρ) S).trans hηU,
    self_subset_cthickening S, ?_⟩
  intro j hj x hx
  exact mem_cthickening_of_dist_le (u j x) (v x) (min η ρ) S (hv hx)
    (by simpa only [dist_comm] using (hN j hj x hx).le)


namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

private theorem exists_embedded_disk_approximation
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {v : C(closedDisk, M)} (hv : v ∈ spanningDiskCompetitors g γ) :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n))
      (r : EuclideanSpace ℝ (Fin n) → M) (U K : Set (EuclideanSpace ℝ (Fin n)))
      (w : ℕ → ℂ → EuclideanSpace ℝ (Fin n)) (B : ℝ) (L : ℝ≥0),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧ e '' Set.range v ⊆ K ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ r U ∧
      (∀ p ∈ Set.range v, r (e p) = p) ∧ LipschitzWith L (e ∘ diskExtension v) ∧ 0 ≤ B ∧
      (∀ j, ContDiff ℝ ∞ (w j)) ∧
      (∀ j, MapsTo (w j) (Metric.closedBall (0 : ℂ) 1) K) ∧
      (∀ j θ, w j (diskBoundary θ : ℂ) = e (γ θ)) ∧
      (∀ j z, ‖z‖ ≤ 1 → ‖fderiv ℝ (w j) z‖ ≤ B) ∧
      TendstoUniformlyOn w (e ∘ diskExtension v) atTop (Metric.closedBall (0 : ℂ) 1) ∧
      ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) 1),
        Tendsto (fun j => fderiv ℝ (w j) z) atTop (𝓝 (fderiv ℝ (e ∘ diskExtension v) z)) := by
  let _ : Nonempty M := ⟨v ⟨0, by simp⟩⟩
  obtain ⟨N, n, e, r, U, hNv, he, hesupp, _, _, hU, heNU, hr, hleftN⟩ :=
    exists_contMDiff_embedding_retraction_near_isCompact (I := 𝓘(ℝ, E))
      (isCompact_range v.continuous) (Set.range_nonempty v)
  have hleft (p : M) (hp : p ∈ Set.range v) : r (e p) = p := hleftN p (hNv hp)
  have heU : e '' Set.range v ⊆ U := image_mono hNv |>.trans heNU
  obtain ⟨C, _, hC⟩ := exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport g
    (he.of_le (by simp)) hesupp
  obtain ⟨htrace, Lv, hLv⟩ := hv
  have hLip : LipschitzWith (C * Lv) (e ∘ diskExtension v) := by
    apply diskExtension_lipschitz (u := fun z : closedDisk => e (v z))
    intro z w
    calc
      edist (e (v z)) (e (v w)) ≤ (C : ℝ≥0∞) * riemannianEDistOf g (v z) (v w) := hC _ _
      _ ≤ (C : ℝ≥0∞) * ((Lv : ℝ≥0∞) * edist z w) :=
        mul_le_mul_of_nonneg_left (hLv z w) (by positivity)
      _ = _ := by rw [ENNReal.coe_mul, mul_assoc]
  let γe : freeLoop (EuclideanSpace ℝ (Fin n)) := ⟨e ∘ γ, he.continuous.comp γ.continuous⟩
  have hγe : ContDiff ℝ ∞ (fun t : ℝ => γe (t : loopCircle)) := (he.comp hγ).contDiff
  have htre : ∀ θ, (e ∘ diskExtension v) (diskBoundary θ : ℂ) = γe θ := by
    intro θ
    change e (diskExtension v (diskBoundary θ : ℂ)) = e (γ θ)
    rw [diskExtension_coe]
    exact congrArg e (congrArg (fun f : freeLoop M => f θ) htrace)
  obtain ⟨w, B, hB, hws, hwtr, hwD, hwu, hwd⟩ :=
    exists_contDiff_diskTrace_tendstoUniformlyOn_fderiv hLip γe hγe htre
  obtain ⟨K, N, hK, hKU, heK, hwK⟩ := exists_compact_target_for_uniform_tail
    ((isCompact_range v.continuous).image he.continuous) hU heU
      (fun z _ => ⟨diskExtension v z, mem_range_self (diskRetraction z), rfl⟩) hwu
  refine ⟨n, e, r, U, K, fun j => w (j + N), B, C * Lv, he, hU, hK, hKU, heK,
    hr, hleft, hLip, hB, fun j => hws (j + N), fun j => hwK _ (Nat.le_add_left _ _),
    fun j θ => hwtr (j + N) θ, fun j z hz => hwD (j + N) z hz,
    (by
      intro W hW
      exact (tendsto_add_atTop_nat N).eventually (hwu W hW)), ?_⟩
  filter_upwards [hwd] with z hz
  exact hz.comp (tendsto_add_atTop_nat N)

theorem exists_smooth_disk_approximation_preserving_trace_area
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {v : C(closedDisk, M)} (hv : v ∈ spanningDiskCompetitors g γ) :
    ∃ (vj : ℕ → C(closedDisk, M)) (Uj : ℕ → ℂ → M),
      (∀ j, SmoothDiskExtension (E := E) (vj j) (Uj j) ∧ diskTrace (vj j) = γ) ∧
      Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (𝓝 (riemannianDiskArea g v)) := by
  obtain ⟨n, e, r, U, K, w, B, L, _, hU, hK, hKU, heK, hr, hleft, hLip,
      _, hws, hwK, hwtr, hwD, hwu, hwd⟩ := exists_embedded_disk_approximation g hγ hv
  have hwU (j : ℕ) : MapsTo (w j) (Metric.closedBall (0 : ℂ) 1) U :=
    fun _ hz => hKU (hwK j hz)
  have hcont (j : ℕ) : Continuous (fun z : closedDisk => r (w j z)) :=
    hr.continuousOn.comp_continuous
      ((hws j).continuous.comp continuous_subtype_val) (fun z => hwU j z.property)
  let vj : ℕ → C(closedDisk, M) := fun j => ⟨fun z => r (w j z), hcont j⟩
  have hsm (j : ℕ) : SmoothDiskExtension (E := E) (vj j) (r ∘ w j) := by
    refine ⟨fun _ => rfl, w j ⁻¹' U, hU.preimage (hws j).continuous, hwU j, ?_⟩
    exact hr.comp (hws j).contMDiff.contMDiffOn (fun _ hz => hz)
  have htrace (j : ℕ) : diskTrace (vj j) = γ := by
    ext θ
    change r (w j (diskBoundary θ : ℂ)) = γ θ
    rw [hwtr]
    apply hleft
    have htrace := congrArg (fun η : freeLoop M => η θ) hv.1
    exact htrace ▸ mem_range_self (diskBoundary θ)
  refine ⟨vj, fun j => r ∘ w j, fun j => ⟨hsm j, htrace j⟩, ?_⟩
  have hbase : r ∘ (e ∘ diskExtension v) = diskExtension v := by
    funext z
    exact hleft _ (mem_range_self (diskRetraction z))
  have hareat := tendsto_riemannianArea_comp_of_fderiv_tendsto g hU
    (hr.of_le (by simp)) hK hKU measurableSet_closedBall
    (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
    (fun j _ _ => ((hws j).of_le (by simp)).contDiffAt)
    (ae_restrict_of_ae hLip.ae_differentiableAt) hwK
    (fun j z hz => hwD j z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz))
    (ae_restrict_of_forall_mem measurableSet_closedBall (fun _ hz => hwu.tendsto_at hz)) hwd
  have harea (j : ℕ) : riemannianDiskArea g (vj j) =
      riemannianArea g (r ∘ w j) (Metric.closedBall (0 : ℂ) 1) :=
    riemannianDiskArea_eq_of_extension g (vj j) (r ∘ w j) (hsm j).1
  change Tendsto _ atTop (𝓝 (riemannianArea g (diskExtension v) (Metric.closedBall (0 : ℂ) 1)))
  simpa only [harea, hbase] using hareat

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/SmoothDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/LoopLipschitz.lean ======
section


section

noncomputable section

open Set Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_riemannian_lipschitz_freeLoop_of_contMDiff
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : loopCircle → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ => γ (t : loopCircle))) :
    ∃ C : ℝ≥0, ∀ θ η, riemannianEDistOf g (γ θ) (γ η) ≤ (C : ℝ≥0∞) * edist θ η := by
  obtain ⟨C, hC⟩ := exists_compact_source_mfderiv_bound g isOpen_univ hγ.contMDiffOn
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 2)) (subset_univ _)
  refine ⟨C, ?_⟩
  intro θ η
  obtain ⟨a, d, ha0, ha1, hd0, hd1, haη, hadθ, hdist⟩ := exists_short_circle_lifts θ η
  have ha : a ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have had : a + d ∈ Icc (-1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have h := riemannian_edist_le_on_convex_source g isOpen_univ hγ.contMDiffOn
    (subset_univ _) (convex_Icc (-1 : ℝ) 2) hC had ha
  have hdist' : edist (a + d) a = edist θ η := by
    rw [edist_dist, edist_dist, hdist, Real.dist_eq, add_sub_cancel_left]
  simpa only [haη, hadθ, hdist'] using h

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/LoopLipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/TracePhaseAnnulus/Lipschitz.lean ======
section


section

noncomputable section

open Set Filter Function MeasureTheory Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem cylinderArea_tracePhaseAnnulus_eq_zero_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : loopCircle → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) {δ : loopCircle → ℝ}
    (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t) :
    cylinderArea g (tracePhaseAnnulus γ δ) = 0 := by
  have hf := (hψ.comp Complex.imCLM.lipschitzWith).ae_differentiableAt (μ := volume)
  have ha : ∀ᵐ z ∂volume.restrict unitSquare,
      riemannianAreaDensity g (cylinderLift (tracePhaseAnnulus γ δ)) z = 0 := by
    filter_upwards [ae_restrict_of_ae hf] with z hz
    have hphase : DifferentiableAt ℝ
        (fun w : ℂ => (1 - w.re) * ψ w.im + w.re * w.im) z :=
      (((differentiableAt_const (c := (1 : ℝ))).sub Complex.reCLM.differentiableAt).mul hz).add
        (Complex.reCLM.differentiableAt.mul Complex.imCLM.differentiableAt)
    have heq : cylinderLift (tracePhaseAnnulus γ δ) =
        (fun t : ℝ => γ (t : loopCircle)) ∘
          (fun w : ℂ => (1 - w.re) * ψ w.im + w.re * w.im) :=
      funext (cylinderLift_tracePhaseAnnulus hδ)
    rw [heq]
    exact riemannianAreaDensity_comp_curve_eq_zero g
      (hγ.mdifferentiableAt (by simp)) hphase.mdifferentiableAt
  change (∫ z in unitSquare, riemannianAreaDensity g
    (cylinderLift (tracePhaseAnnulus γ δ)) z) = 0
  rw [integral_congr_ae ha, integral_zero]

omit [FiniteDimensional ℝ E] in
theorem cylinderArea_tracePhaseAnnulusStrip_eq_zero_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : loopCircle → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ) {δ : loopCircle → ℝ}
    (hδ : ∀ t : ℝ, δ (t : loopCircle) = ψ t - t) :
    cylinderArea g (tracePhaseAnnulusStrip γ δ) = 0 := by
  have heq : ∀ᵐ z ∂volume.restrict unitSquare,
      riemannianAreaDensity g (cylinderLift (tracePhaseAnnulusStrip γ δ)) z =
        riemannianAreaDensity g (cylinderLift (tracePhaseAnnulus γ δ)) z := by
    have hmem : ∀ᵐ z ∂volume.restrict unitSquare, z.re ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [ae_restrict_mem isCompact_unitSquare.measurableSet,
        ae_restrict_of_ae (ae_complex_re_ne 0), ae_restrict_of_ae (ae_complex_re_ne 1)]
        with z hz h0 h1
      exact ⟨lt_of_le_of_ne hz.1.1 h0.symm, lt_of_le_of_ne hz.1.2 h1⟩
    filter_upwards [hmem] with z hz
    exact riemannianAreaDensity_congr g (by
      filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz] with w hw
      simp only [cylinderLift, tracePhaseAnnulusStrip,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hw)])
  exact (integral_congr_ae heq).trans
    (cylinderArea_tracePhaseAnnulus_eq_zero_of_lipschitz g hγ hψ hδ)

variable [T3Space M]

theorem exists_spanning_disk_area_eq_of_lipschitz_lift
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {Lγ : ℝ≥0} (hγL : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤
      (Lγ : ℝ≥0∞) * edist s t)
    {ψ : ℝ → ℝ} {C : ℝ≥0} (hψ : LipschitzWith C ψ)
    (hp : ∀ t, ψ (t + 1) = ψ t + 1)
    {u : C(closedDisk, M)} {L : ℝ≥0}
    (htr : ∀ t : ℝ, u (diskBoundary (t : loopCircle)) = γ (ψ t : loopCircle))
    (hL : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ v ∈ spanningDiskCompetitors g γ, riemannianDiskArea g v = riemannianDiskArea g u := by
  have hper : Periodic (fun t => ψ t - t) 1 := by
    intro t
    change ψ (t + 1) - (t + 1) = ψ t - t
    rw [hp]
    ring
  let δ : loopCircle → ℝ := hper.lift
  have hδ (t : ℝ) : δ (t : loopCircle) = ψ t - t := hper.lift_coe t
  have hδL : LipschitzWith (C + 1) δ := by
    apply loop_lipschitz_of_lift
    exact hψ.sub (LipschitzWith.id)
  obtain ⟨B, hB⟩ := tracePhaseAnnulus_lipschitzOn_strip g hγL hδL
  obtain ⟨A, hA⟩ := tracePhaseAnnulusStrip_lipschitz_of_strip g hB
  let H := tracePhaseAnnulusStrip γ δ
  have hH : ∀ p q, riemannianEDistOf g (H p) (H q) ≤ (A : ℝ≥0∞) * edist p q := hA
  have hU := diskExtension_riemannian_lipschitz g hL
  have hglue (θ : loopCircle) : diskExtension u (AddCircle.toCircle θ : ℂ) = H (0, θ) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    change diskExtension u (diskBoundary (t : loopCircle)) =
      tracePhaseAnnulusStrip γ δ (0, (t : loopCircle))
    rw [diskExtension_coe, htr]
    exact (tracePhaseAnnulusStrip_zero hδ
      (σ := affineCircleMap ψ hψ.continuous hp) (fun _ => rfl) (t : loopCircle)).symm
  obtain ⟨Kv, hKv⟩ := attachDiskAnnulus_riemannian_lipschitz g hU hH hglue
  let v : C(closedDisk, M) := ⟨fun z => attachDiskAnnulus (diskExtension u) H z,
    (continuous_of_riemannian_lipschitz g hKv).comp continuous_subtype_val⟩
  refine ⟨v, ⟨?_, Kv, fun z w => hKv z w⟩, ?_⟩
  · ext θ
    change attachDiskAnnulus (diskExtension u) H (AddCircle.toCircle θ : ℂ) = γ θ
    rw [attachDiskAnnulus_boundary]
    exact tracePhaseAnnulusStrip_one θ
  · rw [riemannianDiskArea_eq_of_extension g v
      (attachDiskAnnulus (diskExtension u) H) (fun _ => rfl),
      attachDiskAnnulus_area g hU hH hglue,
      cylinderArea_tracePhaseAnnulusStrip_eq_zero_of_lipschitz g hγ hψ hδ, add_zero]
    rfl

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/TracePhaseAnnulus/Lipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/TraceLiftLipschitz.lean ======
section


section

noncomputable section

open Set Function Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem exists_lipschitzWith_affinePeriodic_parameterLift
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (him : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hp : ∀ t, ψ (t + 1) = ψ t + 1)
    {K : ℝ≥0} (hc : ∀ s t, riemannianEDistOf g (γ (ψ s : loopCircle))
      (γ (ψ t : loopCircle)) ≤ (K : ℝ≥0∞) * edist s t) :
    ∃ C : ℝ≥0, LipschitzWith C ψ := by
  obtain ⟨N, n, e, hN, he, hecompact, _, hei⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_embedding_on_nhds_of_isCompact
      (I := 𝓘(ℝ, E)) (isCompact_range γ.continuous)
  obtain ⟨Ce, _, hCe⟩ := exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport g
    (he.of_le (by simp)) hecompact
  let Γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => e (γ (t : loopCircle))
  have hΓ : ContDiff ℝ ∞ Γ := (he.comp hγ).contDiff
  have hΓi (t : ℝ) : Injective (fderiv ℝ Γ t) := by
    have hder : fderiv ℝ Γ t =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (γ (t : loopCircle))).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t) := by
      have h := mfderiv_comp t (he.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h
      apply ContinuousLinearMap.ext
      intro v
      have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (e (γ (t : loopCircle))) (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm v))) h
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using! hv
    rw [hder]
    exact (hei _ (hN (mem_range_self _))).comp
      (realContinuousLinearMap_injective_of_one_ne_zero _ (him t))
  have hΓψ : LipschitzWith (Ce * K) (Γ ∘ ψ) := by
    intro s t
    apply (hCe (γ (ψ s : loopCircle)) (γ (ψ t : loopCircle))).trans
    simpa only [ENNReal.coe_mul, mul_assoc] using mul_le_mul' (le_refl (Ce : ℝ≥0∞)) (hc s t)
  exact exists_lipschitzWith_affinePeriodic_lift_of_immersion hΓ hΓi hψ hp hΓψ

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/TraceLiftLipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/WeakJordanDensity.lean ======
section


section

noncomputable section

open Set Function Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

private theorem exists_spanning_disk_area_eq_of_continuous_lift
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (him : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hp : ∀ t, ψ (t + 1) = ψ t + 1)
    {u : C(closedDisk, M)} {L : ℝ≥0}
    (htr : ∀ t : ℝ, u (diskBoundary (t : loopCircle)) = γ (ψ t : loopCircle))
    (hL : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ v ∈ spanningDiskCompetitors g γ, riemannianDiskArea g v = riemannianDiskArea g u := by
  let B : ℝ≥0 := ⟨2 * Real.pi, by positivity⟩
  have hb : LipschitzWith B
      (diskBoundary : loopCircle → closedDisk) := fun s t => circle_boundary_lipschitz s t
  have hbr : LipschitzWith B
      (fun t : ℝ => diskBoundary (t : loopCircle)) := by
    intro s t
    apply (hb (s : loopCircle) (t : loopCircle)).trans
    apply mul_le_mul' le_rfl
    simpa only [ENNReal.coe_one, one_mul] using loopCircle_projection_lipschitz s t
  have hc : ∀ s t : ℝ, riemannianEDistOf g (γ (ψ s : loopCircle))
      (γ (ψ t : loopCircle)) ≤
        ((L * B : ℝ≥0) : ℝ≥0∞) * edist s t := by
    intro s t
    rw [← htr s, ← htr t]
    apply (hL _ _).trans
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (hbr s t)
  obtain ⟨C, hC⟩ := exists_lipschitzWith_affinePeriodic_parameterLift g hγ him hψ hp hc
  obtain ⟨Lγ, hγL⟩ := exists_riemannian_lipschitz_freeLoop_of_contMDiff g (hγ.of_le (by simp))
  exact exists_spanning_disk_area_eq_of_lipschitz_lift g hγ hγL hC hp htr hL

theorem exists_spanning_disk_area_eq_of_weakJordanTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (him : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0)
    {u : C(closedDisk, M)} (hu : DiskWeakJordanTrace γ u) {L : ℝ≥0}
    (hL : ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ v ∈ spanningDiskCompetitors g γ, riemannianDiskArea g v = riemannianDiskArea g u := by
  obtain ⟨σ, ⟨ψ, hc, hl, hsign⟩, htr⟩ := hu
  have hlift (t : ℝ) : u (diskBoundary (t : loopCircle)) = γ (ψ t : loopCircle) := by
    rw [hl]
    exact congrArg (fun η : freeLoop M => η (t : loopCircle)) htr
  rcases hsign with ⟨_, hp⟩ | ⟨_, hp⟩
  · exact exists_spanning_disk_area_eq_of_continuous_lift g hγ him hc hp hlift hL
  · let v : C(closedDisk, M) := u.comp ⟨diskReflection, diskReflection.continuous⟩
    have hvlip (z w : closedDisk) : riemannianEDistOf g (v z) (v w) ≤
        (L : ℝ≥0∞) * edist z w := by
      apply (hL (diskReflection z) (diskReflection w)).trans
      apply mul_le_mul' le_rfl
      simpa only [ENNReal.coe_one, one_mul] using diskReflection_lipschitz z w
    have hperiod (t : ℝ) : ψ (-(t + 1)) = ψ (-t) + 1 := by
      have hh := hp (-t - 1)
      rw [sub_add_cancel] at hh
      have heq : -(t + 1) = -t - 1 := by ring
      rw [heq]
      linarith
    have hvtr (t : ℝ) : v (diskBoundary (t : loopCircle)) =
        γ (ψ (-t) : loopCircle) := by
      change u (diskReflection (diskBoundary (t : loopCircle))) = _
      rw [diskReflection_diskBoundary, ← QuotientAddGroup.mk_neg]
      exact hlift (-t)
    obtain ⟨w, hw, hwa⟩ := exists_spanning_disk_area_eq_of_continuous_lift g hγ him
      (hc.comp continuous_neg) hperiod hvtr hvlip
    exact ⟨w, hw, hwa.trans (riemannianDiskArea_diskReflection g hL)⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Filter Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_smooth_spanning_disks_tendsto_area_of_weakJordanTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (him : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0)
    {u : C(closedDisk, M)} (hu : DiskWeakJordanTrace γ u) {L : ℝ≥0}
    (hL : ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ (vj : ℕ → C(closedDisk, M)) (Vj : ℕ → ℂ → M),
      (∀ j, SmoothDiskExtension (E := E) (vj j) (Vj j) ∧ diskTrace (vj j) = γ) ∧
      Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (𝓝 (riemannianDiskArea g u)) := by
  obtain ⟨v, hv, harea⟩ := exists_spanning_disk_area_eq_of_weakJordanTrace g hγ him hu hL
  obtain ⟨vj, Vj, hj, ht⟩ := exists_smooth_disk_approximation_preserving_trace_area g hγ hv
  exact ⟨vj, Vj, hj, harea ▸ ht⟩

theorem exists_smooth_spanning_disk_area_lt_of_weakJordanTrace_of_immersion
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (him : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0)
    {u : C(closedDisk, M)} (hu : DiskWeakJordanTrace γ u) {L : ℝ≥0}
    (hL : ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : C(closedDisk, M)) (V : ℂ → M), SmoothDiskExtension (E := E) v V ∧
      diskTrace v = γ ∧ riemannianDiskArea g v < riemannianDiskArea g u + ε := by
  obtain ⟨vj, Vj, hj, ht⟩ :=
    exists_smooth_spanning_disks_tendsto_area_of_weakJordanTrace g hγ him hu hL
  obtain ⟨j, hjnear⟩ :=
    (ht.eventually (gt_mem_nhds (lt_add_of_pos_right (riemannianDiskArea g u) hε))).exists
  exact ⟨vj j, Vj j, (hj j).1, (hj j).2, hjnear⟩

theorem riemannianDiskArea_le_of_minimizingSmoothDisk_of_weakJordanTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (him : ∀ t : ℝ,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t 1 ≠ 0)
    {u : C(closedDisk, M)}
    (hmin : ∀ v : C(closedDisk, M), DiskSmoothUpToBoundary (E := E) v →
      diskTrace v = γ → riemannianDiskArea g u ≤ riemannianDiskArea g v)
    {v : C(closedDisk, M)} (hv : DiskWeakJordanTrace γ v) {L : ℝ≥0}
    (hL : ∀ z w : closedDisk,
      riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) :
    riemannianDiskArea g u ≤ riemannianDiskArea g v := by
  obtain ⟨vj, Vj, hj, ht⟩ :=
    exists_smooth_spanning_disks_tendsto_area_of_weakJordanTrace g hγ him hv hL
  exact ge_of_tendsto' ht fun j => hmin (vj j) (hj j).1.smoothUpToBoundary (hj j).2

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/WeakJordanDensity.lean ======
