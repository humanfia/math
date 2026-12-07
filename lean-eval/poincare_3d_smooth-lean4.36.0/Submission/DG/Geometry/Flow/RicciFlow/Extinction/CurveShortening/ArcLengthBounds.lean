-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Bootstrap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureLength.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductEmbedding.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AxialLocalization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureBootstrap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductBernstein.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductAllOrderDerivativeBernstein.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveRegularityInput.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureDerivativeBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ArcLengthBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Push
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ContinuationFrontier
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductIntegralBounds
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.PhysicalCoordinates
import Submission.DG.Analysis.Calculus.TimeJet.PartialDerivatives
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.PhysicalProjection
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.PhysicalChartContainment
import Submission.DG.Geometry.Metric.Family.ChartCurvature.CompactBounds
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductBackground
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolution
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Bernstein
import Mathlib.Data.Set.Finite.Lattice
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductHigherDerivativeBernstein
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSecondDerivativeBernstein
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.CurvatureContractions
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Bootstrap.lean ======
section


open Set

namespace DifferentialGeometry.Analysis

variable {X : Type*} [TopologicalSpace X]

theorem lt_on_compact_slab_of_strict_improvement {S : Set X} (hS : IsCompact S)
    {f : ℝ → X → ℝ} {s u K : ℝ}
    (hf : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc s u ×ˢ S))
    (hinit : ∀ x ∈ S, f s x < K)
    (himp : ∀ t ∈ Ioc s u, (∀ τ ∈ Icc s t, ∀ x ∈ S, f τ x ≤ K) → ∀ x ∈ S, f t x < K) :
    ∀ t ∈ Icc s u, ∀ x ∈ S, f t x < K := by
  by_contra h
  push Not at h
  obtain ⟨t, ht, x, hx, hfx⟩ := h
  let bad := (Icc s u ×ˢ S) ∩ (fun p : ℝ × X => f p.1 p.2) ⁻¹' Ici K
  have hbad : IsCompact bad := hf.upperSemicontinuousOn.isCompact_inter_preimage_Ici (isCompact_Icc.prod hS) K
  have hbadne : bad.Nonempty := ⟨(t, x), ⟨⟨ht, hx⟩, hfx⟩⟩
  obtain ⟨⟨τ, y⟩, hτy, hmin⟩ := hbad.exists_isMinOn hbadne continuous_fst.continuousOn
  have hτ : τ ∈ Icc s u := hτy.1.1
  have hy : y ∈ S := hτy.1.2
  have hcontact : K ≤ f τ y := hτy.2
  have hsτ : s < τ := by
    apply lt_of_le_of_ne hτ.1
    intro heq
    exact (not_le_of_gt (hinit y hy)) (heq ▸ hcontact)
  have hprior : ∀ v ∈ Icc s τ, ∀ z ∈ S, f v z ≤ K := by
    intro v hv z hz
    by_contra hnot
    have hfv : K < f v z := lt_of_not_ge hnot
    have htime : ContinuousOn (fun w => f w z) (Icc s v) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun w hw => ⟨⟨hw.1, hw.2.trans (hv.2.trans hτ.2)⟩, hz⟩)
    obtain ⟨w, hw, hwf⟩ := intermediate_value_Icc hv.1 htime ⟨(hinit z hz).le, hfv.le⟩
    have hwv : w < v := by
      apply lt_of_le_of_ne hw.2
      intro heq
      exact (ne_of_lt hfv) (by simpa only [heq] using hwf.symm)
    have hwbad : (w, z) ∈ bad := ⟨⟨⟨hw.1, hw.2.trans (hv.2.trans hτ.2)⟩, hz⟩, hwf.ge⟩
    have hh : τ ≤ w := hmin hwbad
    exact (not_lt_of_ge hv.2) (hh.trans_lt hwv)
  exact (not_le_of_gt (himp τ ⟨hsτ, hτ.2⟩ hprior y hy)) hcontact

theorem periodic_le_div_time_of_strict_improvement
    {k : ℝ → ℝ → ℝ} {s u K period : ℝ} (hsu : s < u) (hK : 0 < K) (hperiod : 0 < period)
    (hk : ContinuousOn (fun p : ℝ × ℝ => k p.1 p.2) (univ ×ˢ Icc s u))
    (hper : ∀ τ ∈ Icc s u, Function.Periodic (fun x => k x τ) period)
    (himp : ∀ v ∈ Ioc s u, (∀ y τ, τ ∈ Ioc s v → k y τ ≤ K / (τ - s)) →
      ∀ x, k x v < K / (v - s)) : ∀ x, k x u ≤ K / (u - s) := by
  let f := fun τ x => (τ - s) * k x τ
  have hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc s u ×ˢ Icc 0 period) :=
    (continuousOn_fst.sub continuousOn_const).mul
      (hk.comp continuous_swap.continuousOn (fun p hp => ⟨mem_univ p.2, hp.1⟩))
  have hbound : ∀ τ ∈ Icc s u, ∀ x ∈ Icc (0 : ℝ) period, f τ x < K := by
    apply lt_on_compact_slab_of_strict_improvement isCompact_Icc hf
    · intro x hx
      simpa only [f, sub_self, zero_mul] using hK
    · intro v hv hprior x hx
      have hboot : ∀ y τ, τ ∈ Ioc s v → k y τ ≤ K / (τ - s) := by
        intro y τ hτ
        obtain ⟨z, hz, heq⟩ := (hper τ ⟨hτ.1.le, hτ.2.trans hv.2⟩).exists_mem_Ico₀ hperiod y
        rw [heq]
        apply (le_div_iff₀ (sub_pos.mpr hτ.1)).mpr
        have hh := hprior τ ⟨hτ.1.le, hτ.2⟩ z ⟨hz.1, hz.2.le⟩
        exact (mul_comm _ _).trans_le hh
      have hh := (lt_div_iff₀ (sub_pos.mpr hv.1)).mp (himp v hv hboot x)
      exact (mul_comm _ _).trans_lt hh
  intro x
  obtain ⟨z, hz, heq⟩ := (hper u ⟨hsu.le, le_rfl⟩).exists_mem_Ico₀ hperiod x
  rw [heq]
  apply (le_div_iff₀ (sub_pos.mpr hsu)).mpr
  exact ((mul_comm _ _).trans_lt (hbound u ⟨hsu.le, le_rfl⟩ z ⟨hz.1, hz.2.le⟩)).le

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/MaximumPrinciple/Scalar/Bootstrap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureLength.lean ======
section


noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem length_pos_of_immersed
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J) {t : ℝ} (ht : t ∈ J) :
    0 < c.length g t := by
  have hspd : Continuous fun x => c.speed g x t := (c.speed_contDiff g J hc hi t ht).continuous
  have h := intervalIntegral.intervalIntegral_pos_of_pos (hspd.intervalIntegrable 0 1)
    (fun x => c.speed_pos g hi x t ht) (by norm_num : (0 : ℝ) < 1)
  simpa only [CurveMap.length, CurveMap.integral, one_mul] using h

omit [CompleteSpace E] in
theorem totalCurvature_le_mul_length_of_curvature_le [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) {K : ℝ}
    (hK : ∀ x, c.curvature g x t ≤ K) :
    c.totalCurvature g t ≤ K * c.length g t := by
  have hspd : Continuous fun x => c.speed g x t := (c.speed_contDiff g J hc hi t ht).continuous
  have hcur : Continuous fun x => c.curvatureSq g x t :=
    (c.curvatureSq_contDiff g J hc hi t ht).continuous
  have hcurv : Continuous fun x => c.curvature g x t := Real.continuous_sqrt.comp hcur
  have hint₁ : IntervalIntegrable (fun x => c.curvature g x t * c.speed g x t) volume 0 1 :=
    (hcurv.mul hspd).intervalIntegrable 0 1
  have hint₂ : IntervalIntegrable (fun x => K * c.speed g x t) volume 0 1 :=
    (continuous_const.mul hspd).intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint₁ hint₂
    (fun x _ => mul_le_mul_of_nonneg_right (hK x) (c.speed_nonneg g x t))
  have hconst : (∫ x in (0 : ℝ)..1, K * c.speed g x t) = K * ∫ x in (0 : ℝ)..1, c.speed g x t :=
    intervalIntegral.integral_const_mul K _
  calc c.totalCurvature g t
      = ∫ x in (0 : ℝ)..1, c.curvature g x t * c.speed g x t := rfl
    _ ≤ ∫ x in (0 : ℝ)..1, K * c.speed g x t := hmono
    _ = K * c.length g t := by
        rw [hconst]
        simp only [CurveMap.length, CurveMap.integral, one_mul]

omit [CompleteSpace E] in
theorem two_pi_le_mul_length_of_curvature_le_of_totalCurvature_ge [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {t : ℝ} (ht : t ∈ J) {K : ℝ}
    (hK : ∀ x, c.curvature g x t ≤ K)
    (h2π : 2 * Real.pi ≤ c.totalCurvature g t) :
    2 * Real.pi ≤ K * c.length g t :=
  h2π.trans (c.totalCurvature_le_mul_length_of_curvature_le g hc hi ht hK)

end CurveMap

variable [SigmaCompactSpace M] [t2M : T2Space M] [compactM : CompactSpace M]
  [nonemptyM : Nonempty M] [hBoundary : I.Boundaryless]
include t2M compactM nonemptyM hBoundary
variable {D : RealTimeInterval} {a b : ℝ}

namespace CurveMap

omit compactM nonemptyM in
theorem length_lower_bound_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {s u : ℝ} (hsu : s < u)
    (hwindow : Icc s u ⊆ Icc a b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Icc s u))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Icc s u → c.curvature B.family.metric x t ≤ K)
    {t : ℝ} (ht : t ∈ Icc s u) :
    c.length B.family.metric s * Real.exp (-(K ^ 2 + B.B₀) * (t - s)) ≤
      c.length B.family.metric t := by
  have hs : s ∈ Icc s u := ⟨le_rfl, hsu.le⟩
  have hspd_s : Continuous fun x => c.speed B.family.metric x s :=
    (c.speed_contDiff B.family.metric (Icc s u) hc.smooth hc.immersed s hs).continuous
  have hspd_t : Continuous fun x => c.speed B.family.metric x t :=
    (c.speed_contDiff B.family.metric (Icc s u) hc.smooth hc.immersed t ht).continuous
  have hint₁ : IntervalIntegrable
      (fun x => c.speed B.family.metric x s * Real.exp (-(K ^ 2 + B.B₀) * (t - s)))
      volume 0 1 :=
    (hspd_s.mul continuous_const).intervalIntegrable 0 1
  have hint₂ : IntervalIntegrable (fun x => c.speed B.family.metric x t) volume 0 1 :=
    hspd_t.intervalIntegrable 0 1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint₁ hint₂
    (fun x _ => (speed_exponential_bounds B hsu hwindow c hc K hcurv x t ht).1)
  have hconst : (∫ x in (0 : ℝ)..1,
        c.speed B.family.metric x s * Real.exp (-(K ^ 2 + B.B₀) * (t - s))) =
      (∫ x in (0 : ℝ)..1, c.speed B.family.metric x s) *
        Real.exp (-(K ^ 2 + B.B₀) * (t - s)) :=
    intervalIntegral.integral_mul_const _ _
  calc c.length B.family.metric s * Real.exp (-(K ^ 2 + B.B₀) * (t - s))
      = (∫ x in (0 : ℝ)..1, c.speed B.family.metric x s) *
          Real.exp (-(K ^ 2 + B.B₀) * (t - s)) := by
        simp only [CurveMap.length, CurveMap.integral, one_mul]
    _ = ∫ x in (0 : ℝ)..1,
          c.speed B.family.metric x s * Real.exp (-(K ^ 2 + B.B₀) * (t - s)) := hconst.symm
    _ ≤ ∫ x in (0 : ℝ)..1, c.speed B.family.metric x t := hmono
    _ = c.length B.family.metric t := by
        simp only [CurveMap.length, CurveMap.integral, one_mul]

end CurveMap

namespace CurveMap

omit compactM nonemptyM in
theorem length_lower_bound_of_curvature_le_Ico
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K) :
    ∀ t ∈ Ico a T,
      c.length B.family.metric a * Real.exp (-(K ^ 2 + B.B₀) * (b - a)) ≤
        c.length B.family.metric t := by
  intro t ht
  have hpos : 0 ≤ c.length B.family.metric a :=
    intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      (fun x _ => mul_nonneg zero_le_one (c.speed_nonneg B.family.metric x a))
  have hsub : Icc a t ⊆ Ico a T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  rcases lt_or_eq_of_le ht.1 with hat | heq
  · have hc' : c.IsSolutionOn B.family.metric (Icc a t) :=
      hc.mono hsub (fun s hs => ((uniqueDiffOn_Icc hat) s hs).uniqueMDiffWithinAt)
    have hbase := length_lower_bound_of_curvature_le B hat
      (Set.Icc_subset_Icc le_rfl (ht.2.le.trans hTb)) c hc'
      (fun x s hs => hcurv x s (hsub hs)) ⟨ht.1, le_rfl⟩
    have hfac : Real.exp (-(K ^ 2 + B.B₀) * (b - a)) ≤
        Real.exp (-(K ^ 2 + B.B₀) * (t - a)) := by
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg K, B.B₀_nonneg, ht.2.le]
    exact (mul_le_mul_of_nonneg_left hfac hpos).trans hbase
  · rw [← heq]
    have hfac : Real.exp (-(K ^ 2 + B.B₀) * (b - a)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg K, B.B₀_nonneg, B.lt]
    calc c.length B.family.metric a * Real.exp (-(K ^ 2 + B.B₀) * (b - a))
        ≤ c.length B.family.metric a * 1 := mul_le_mul_of_nonneg_left hfac hpos
      _ = c.length B.family.metric a := mul_one _

omit compactM nonemptyM in
theorem exists_length_lower_bound_of_curvature_le_Ico
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ico a T, r ≤ c.length B.family.metric t := by
  refine ⟨c.length B.family.metric a * Real.exp (-(K ^ 2 + B.B₀) * (b - a)), ?_, ?_⟩
  · exact mul_pos (c.length_pos_of_immersed B.family.metric hc.smooth hc.immersed
      ⟨le_rfl, haT⟩) (Real.exp_pos _)
  · intro t ht
    exact c.length_lower_bound_of_curvature_le_Ico B haT hTb hc hcurv t ht

end CurveMap

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureLength.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductEmbedding.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {M : Type*}

def toProductCurve (c : CurveMap M) : ProductCurve M where
  map x t := (c x t, 0)
  y _ _ := 0
  degree := 0
  lift_eq _ _ := by simp
  increment _ _ := by simp

@[simp] theorem toProductCurve_projection (c : CurveMap M) : c.toProductCurve.projection = c := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def toProductField (c : CurveMap M) (V : c.Field (I := I)) : c.toProductCurve.Field (I := I) :=
  fun x t => (V x t, 0)

omit [IsManifold I ∞ M] in
@[simp] theorem toProductCurve_X (c : CurveMap M) :
    c.toProductCurve.X (I := I) = c.toProductField c.X := by
  funext x t
  change (c.X (I := I) x t, deriv (fun _ : ℝ => (0 : ℝ)) x) = (c.X (I := I) x t, 0)
  rw [deriv_const]

omit [IsManifold I ∞ M] in
@[simp] theorem toProductCurve_velocity (c : CurveMap M) (J : Set ℝ) :
    c.toProductCurve.velocity (I := I) J = c.toProductField (c.velocity J) := by
  funext x t
  change (c.velocity (I := I) J x t, derivWithin (Function.const ℝ (0 : ℝ)) J t) =
    (c.velocity (I := I) J x t, 0)
  rw [derivWithin_const]
  rfl

@[simp] theorem toProductCurve_speed (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda x t : ℝ) : c.toProductCurve.speed g lambda x t = c.speed g x t := by
  simp only [ProductCurve.speed, toProductCurve_X, ProductCurve.inner, toProductField,
    toProductCurve_projection, mul_zero, add_zero, speed]
  rfl

@[simp] theorem toProductCurve_unitTangent (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) : c.toProductCurve.unitTangent g lambda = c.toProductField (c.unitTangent g) := by
  funext x t
  simp only [ProductCurve.unitTangent, toProductCurve_speed, toProductCurve_X, toProductField,
    unitTangent]
  apply Prod.ext
  · rfl
  · exact smul_zero _

variable [FiniteDimensional ℝ E]

@[simp] theorem toProductCurve_Ds (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (V : c.Field (I := I)) :
    c.toProductCurve.Ds g lambda (c.toProductField V) = c.toProductField (c.Ds g V) := by
  funext x t
  simp only [ProductCurve.Ds, toProductCurve_speed, ProductCurve.Dx, toProductField,
    toProductCurve_projection, deriv_const, Ds, Dx]
  apply Prod.ext
  · rfl
  · exact smul_zero _

@[simp] theorem toProductCurve_curvatureVector (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) : c.toProductCurve.curvatureVector g lambda = c.toProductField (c.curvatureVector g) := by
  rw [ProductCurve.curvatureVector, toProductCurve_unitTangent, toProductCurve_Ds]
  rfl

@[simp] theorem toProductCurve_iteratedDs (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (m : ℕ) (V : c.Field (I := I)) :
    c.toProductCurve.iteratedDs g lambda m (c.toProductField V) = c.toProductField (c.iteratedDs g m V) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ProductCurve.iteratedDs, iteratedDs, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, toProductCurve_Ds]

omit [FiniteDimensional ℝ E] in
@[simp] theorem toProductCurve_normSq (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (V : c.Field (I := I)) (x t : ℝ) :
    c.toProductCurve.normSq g lambda (c.toProductField V) x t = c.normSq g V x t := by
  simp only [ProductCurve.normSq, ProductCurve.inner, toProductCurve_projection, toProductField,
    mul_zero, add_zero, normSq]
  rfl

@[simp] theorem toProductCurve_curvatureSq (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda x t : ℝ) : c.toProductCurve.curvatureSq g lambda x t = c.curvatureSq g x t := by
  rw [ProductCurve.curvatureSq, toProductCurve_curvatureVector, toProductCurve_normSq]
  rfl

@[simp] theorem toProductCurve_curvature (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda x t : ℝ) : c.toProductCurve.curvature g lambda x t = c.curvature g x t := by
  simp only [ProductCurve.curvature, toProductCurve_curvatureSq, curvature]

omit [FiniteDimensional ℝ E] in
@[simp] theorem toProductCurve_length (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda t : ℝ) : c.toProductCurve.length g lambda t = c.length g t := by
  simp only [ProductCurve.length, ProductCurve.integral, toProductCurve_speed, length, integral]

@[simp] theorem toProductCurve_totalCurvature (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda t : ℝ) : c.toProductCurve.totalCurvature g lambda t = c.totalCurvature g t := by
  simp only [ProductCurve.totalCurvature, ProductCurve.integral, toProductCurve_speed,
    toProductCurve_curvature, totalCurvature, integral]

omit [FiniteDimensional ℝ E] in
@[simp] theorem toProductCurve_arcLength (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda p q t : ℝ) : c.toProductCurve.arcLength g lambda p q t = c.arcLength g p q t := by
  simp only [ProductCurve.arcLength, toProductCurve_speed, arcLength]

@[simp] theorem toProductCurve_arcTotalCurvature (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda p q t : ℝ) : c.toProductCurve.arcTotalCurvature g lambda p q t = c.arcTotalCurvature g p q t := by
  simp only [ProductCurve.arcTotalCurvature, toProductCurve_speed, toProductCurve_curvature, arcTotalCurvature]

@[simp] theorem toProductCurve_isSolutionOn_iff (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (J : Set ℝ) : c.toProductCurve.IsSolutionOn g lambda J ↔ c.IsSolutionOn g J := by
  constructor
  · intro hc
    refine ⟨hc.smooth.1, ?_, ?_⟩
    · intro x t ht heq
      apply hc.immersed x t ht
      rw [toProductCurve_X]
      change (c.X (I := I) x t, (0 : ℝ)) = (0, 0)
      rw [heq]
    · intro x t ht
      have hh := congrArg Prod.fst (hc.equation x t ht)
      change (c.toProductCurve.velocity (I := I) J x t).1 =
        (c.toProductCurve.curvatureVector g lambda x t).1 at hh
      rw [toProductCurve_velocity, toProductCurve_curvatureVector] at hh
      exact hh
  · intro hc
    refine ⟨⟨hc.smooth, contDiffOn_const⟩, ?_, ?_⟩
    · intro x t ht heq
      apply hc.immersed x t ht
      have hh := congrArg Prod.fst heq
      rw [toProductCurve_X] at hh
      exact hh
    · intro x t ht
      simp only [toProductCurve_velocity, toProductCurve_curvatureVector, toProductField, hc.equation x t ht]

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductEmbedding.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AxialLocalization.lean ======
section


noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : RealTimeInterval} {a b s u : ℝ}

theorem axial_weighted_total_curvature_le (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hc : c.IsSolutionOn B.family.metric lambda J)
    (has : a ≤ s) (hsu : s < u) (hub : u ≤ b) (hinterval : Icc a u ⊆ J)
    {L₀ Θ₀ δ p q t C G₀ K r : ℝ}
    (hL₀ : c.length B.family.metric lambda a ≤ L₀)
    (hΘ₀ : c.totalCurvature B.family.metric lambda a ≤ Θ₀)
    (hpq : p ≤ q) (hqp : q ≤ p + 1) (ht : t ∈ Icc s u)
    (hsmall : c.arcTotalCurvature B.family.metric lambda p q s ≤ δ)
    (hC : 0 < C) (hG₀ : 0 ≤ G₀) (hK : 0 ≤ K) (hr : 0 < r) (hr1 : r ≤ 1)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (L : F →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (center : ℝ) :
    let γ := fun y τ => c.physicalLift lambda y τ
    let G := fun τ => coverProductMetric (B.family.metric τ) 1 zero_lt_one
    let W := fun y τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y τ))
    let d := r / (8 * C)
    let φ := fun y τ => ballCutoff center (d / 2) d (L (W y τ))
    let Q := Real.exp ((B.C + B.B₀) * (b - a)) * (Θ₀ + L₀)
    let α := 64 * CutoffProfile.derivBound * C ^ 2 * Real.sqrt K / r
    let H₀ := 1024 * CutoffProfile.derivBound * C ^ 4 + 32 * CutoffProfile.derivBound * G₀ * C ^ 3
    (∀ τ ∈ Icc s u, ∀ y ∈ Icc p q, γ y τ ∈ (chartAt (ModelProd H ℝ) β).source) →
    (∀ τ ∈ Ioo s t, ∀ y ∈ Icc p q, ∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ y τ),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ y τ) V)‖ ≤ C * Real.sqrt ((G τ).inner (γ y τ) V V)) →
    (∀ τ ∈ Ioo s t, ∀ y ∈ Icc p q, ∀ v w : E × ℝ,
      ‖A (chartChristoffelContraction (G τ) β v w (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y τ)))‖ ≤
        G₀ * ‖A v‖ * ‖A w‖) →
    (∀ τ ∈ Ioo s t, ∀ y ∈ Icc p q, c.curvatureSq B.family.metric lambda y τ ≤ K / (τ - s)) →
    (∀ τ ∈ Ioo s t, d ≤ dist (L (W p τ)) center ∧ d ≤ dist (L (W q τ)) center) →
    (∫ y in p..q, φ y t * c.curvature B.family.metric lambda y t * c.speed B.family.metric lambda y t) ≤
      δ + Q * (2 * α * Real.sqrt (t - s) + (H₀ / r ^ 2 + (B.C + B.B₀)) * (t - s)) +
        B.C * Q * (t - s) := by
  dsimp only
  intro hchart hupper hΓ hcurv hboundary
  let W := fun y τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (c.physicalLift lambda y τ))
  let d := r / (8 * C)
  let φ := fun y τ => ballCutoff center (d / 2) d (L (W y τ))
  let φt := fun y τ => derivWithin (φ y) J τ
  have hsub : Icc s u ⊆ J := (Icc_subset_Icc has le_rfl).trans hinterval
  have hdomain : Icc p q ×ˢ Icc s u ⊆ univ ×ˢ J := prod_mono (subset_univ _) hsub
  have hφsmooth (τ : ℝ) (hτ : τ ∈ Icc s u) (y : ℝ) (hy : y ∈ Icc p q) :
      ContDiffWithinAt ℝ ∞ (fun z : ℝ × ℝ => φ z.1 z.2) (univ ×ˢ J) (y, τ) :=
    (ballCutoff_contDiff center (d / 2) d).contDiffAt.comp_contDiffWithinAt (y, τ)
      (L.contDiff.contDiffAt.comp_contDiffWithinAt (y, τ)
        (c.contDiffWithinAt_physical_chart lambda hc.smooth A β y τ (hsub hτ) (hchart τ hτ y hy)))
  have hφc : ContinuousOn (fun z : ℝ × ℝ => φ z.1 z.2) (Icc p q ×ˢ Icc s u) :=
    fun z hz => ((hφsmooth z.2 hz.2 z.1 hz.1).continuousWithinAt).mono hdomain
  have hφtc : ContinuousOn (fun z : ℝ × ℝ => φt z.1 z.2) (Icc p q ×ˢ Icc s u) := by
    intro z hz
    exact ((contDiffWithinAt_derivWithin_snd hJ ⟨mem_univ z.1, hsub hz.2⟩
      (hφsmooth z.2 hz.2 z.1 hz.1) (m := ∞) (by simp)).continuousWithinAt).mono hdomain
  have hφt : ∀ y ∈ Icc p q, ∀ τ ∈ Icc s u,
      HasDerivWithinAt (φ y) (φt y τ) (Icc s u) τ := by
    intro y hy τ hτ
    have hh : ContDiffWithinAt ℝ ∞ (φ y) J τ :=
      (hφsmooth τ hτ y hy).comp (f := fun σ : ℝ => (y, σ)) τ
        (contDiffWithinAt_const.prodMk contDiffWithinAt_id) (fun σ hσ => ⟨mem_univ y, hσ⟩)
    exact (hh.differentiableWithinAt (by simp)).hasDerivWithinAt.mono hsub
  have hφxx : ∀ τ ∈ Ioo s t, ∀ y ∈ Icc p q, ContDiffAt ℝ 2 (fun z => φ z τ) y := by
    intro τ hτ y hy
    have hh : ContDiffAt ℝ ∞ (fun z => φ z τ) y := by
      apply contDiffWithinAt_univ.mp
      exact (hφsmooth τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩ y hy).comp (f := fun z : ℝ => (z, τ)) y
        (contDiffWithinAt_id.prodMk contDiffWithinAt_const)
        (fun z _ => ⟨mem_univ z, hsub ⟨hτ.1.le, hτ.2.le.trans ht.2⟩⟩)
    exact hh.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφrange (τ y : ℝ) : φ y τ ∈ Icc 0 1 := ballCutoff_mem_Icc _ _ _ _
  have hd : 0 < d := by dsimp only [d]; positivity
  have hφboundary : ∀ τ ∈ Ioo s t, φ p τ = 0 ∧ φ q τ = 0 ∧
      deriv (fun y => φ y τ) p = 0 ∧ deriv (fun y => φ y τ) q = 0 := by
    intro τ hτ
    have hzero (y : ℝ) (hy : d ≤ dist (L (W y τ)) center) : φ y τ = 0 :=
      ballCutoff_eq_zero_of_le_dist (by positivity) (by linarith) hy
    have hp := hzero p (hboundary τ hτ).1
    have hq := hzero q (hboundary τ hτ).2
    have hderiv (y : ℝ) (hy : φ y τ = 0) : deriv (fun z => φ z τ) y = 0 := by
      have hmin : IsLocalMin (fun z => φ z τ) y := by
        filter_upwards [] with z
        rw [hy]
        exact (hφrange τ z).1
      exact hmin.deriv_eq_zero
    exact ⟨hp, hq, hderiv p hp, hderiv q hq⟩
  have hcut : ∀ τ ∈ Ioo s t, ∀ y ∈ Icc p q,
      φt y τ + c.ds B.family.metric lambda (c.ds B.family.metric lambda φ) y τ ≤
        (64 * CutoffProfile.derivBound * C ^ 2 * Real.sqrt K / r) / Real.sqrt (τ - s) +
          (1024 * CutoffProfile.derivBound * C ^ 4 + 32 * CutoffProfile.derivBound * G₀ * C ^ 3) / r ^ 2 := by
    intro τ hτ y hy
    have hτu : τ ∈ Icc s u := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
    have hh := c.physical_axial_cutoff_derivative_bound_of_curvatureSq_le B.family.metric lambda hlambda
      hc A β y τ (hsub hτu) (hJ τ (hsub hτu)) hC hG₀ hK (sub_pos.mpr hτ.1) hr hr1
      (hcurv τ hτ y hy) L hL center (hchart τ hτu y hy) (hupper τ hτ y hy) (hΓ τ hτ y hy)
    refine (add_le_add (le_abs_self (φt y τ))
      (le_abs_self (c.ds B.family.metric lambda (c.ds B.family.metric lambda φ) y τ))).trans ?_
    exact hh
  have hJnn := CutoffProfile.derivBound_nonneg
  exact c.weighted_total_curvature_le_of_initial_and_sqrt_cutoff_bound (φ := φ) B lambda hlambda hJ hc has hsu hub
    hinterval hL₀ hΘ₀ hpq hqp ht hsmall hφc hφtc hφt hφxx (fun τ _ y _ => hφrange τ y) hφboundary
    (by positivity) (by positivity) hcut

theorem axial_arcTotalCurvature_le (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hc : c.IsSolutionOn B.family.metric lambda J)
    (has : a ≤ s) (hsu : s < u) (hub : u ≤ b) (hinterval : Icc a u ⊆ J)
    {L₀ Θ₀ δ p q p₀ q₀ t C G₀ K r : ℝ}
    (hL₀ : c.length B.family.metric lambda a ≤ L₀)
    (hΘ₀ : c.totalCurvature B.family.metric lambda a ≤ Θ₀)
    (hpq : p ≤ q) (hqp : q ≤ p + 1)
    (hpp₀ : p ≤ p₀) (hp₀q₀ : p₀ ≤ q₀) (hq₀q : q₀ ≤ q) (ht : t ∈ Icc s u)
    (hsmall : c.arcTotalCurvature B.family.metric lambda p q s ≤ δ)
    (hC : 0 < C) (hG₀ : 0 ≤ G₀) (hK : 0 ≤ K) (hr : 0 < r) (hr1 : r ≤ 1)
    (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ) (L : F →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (center : ℝ) :
    let γ := fun y τ => c.physicalLift lambda y τ
    let G := fun τ => coverProductMetric (B.family.metric τ) 1 zero_lt_one
    let W := fun y τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y τ))
    let d := r / (8 * C)
    let Q := Real.exp ((B.C + B.B₀) * (b - a)) * (Θ₀ + L₀)
    let α := 64 * CutoffProfile.derivBound * C ^ 2 * Real.sqrt K / r
    let H₀ := 1024 * CutoffProfile.derivBound * C ^ 4 + 32 * CutoffProfile.derivBound * G₀ * C ^ 3
    (∀ τ ∈ Icc s u, ∀ y ∈ Icc p q, γ y τ ∈ (chartAt (ModelProd H ℝ) β).source) →
    (∀ τ ∈ Ioo s t, ∀ y ∈ Icc p q, ∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ y τ),
      ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
        ℝ (γ y τ) V)‖ ≤ C * Real.sqrt ((G τ).inner (γ y τ) V V)) →
    (∀ τ ∈ Ioo s t, ∀ y ∈ Icc p q, ∀ v w : E × ℝ,
      ‖A (chartChristoffelContraction (G τ) β v w (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y τ)))‖ ≤
        G₀ * ‖A v‖ * ‖A w‖) →
    (∀ τ ∈ Ioo s t, ∀ y ∈ Icc p q, c.curvatureSq B.family.metric lambda y τ ≤ K / (τ - s)) →
    (∀ τ ∈ Ioo s t, d ≤ dist (L (W p τ)) center ∧ d ≤ dist (L (W q τ)) center) →
    (∀ y ∈ Icc p₀ q₀, dist (L (W y t)) center ≤ d / 2) →
    c.arcTotalCurvature B.family.metric lambda p₀ q₀ t ≤
      δ + Q * (2 * α * Real.sqrt (t - s) + (H₀ / r ^ 2 + (B.C + B.B₀)) * (t - s)) +
        B.C * Q * (t - s) := by
  dsimp only
  intro hchart hupper hΓ hcurv hboundary hcentral
  have hweighted := c.axial_weighted_total_curvature_le B lambda hlambda hJ hc has hsu hub hinterval
    hL₀ hΘ₀ hpq hqp ht hsmall hC hG₀ hK hr hr1 A β L hL center hchart hupper hΓ hcurv hboundary
  let W := fun y τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (c.physicalLift lambda y τ))
  let d := r / (8 * C)
  let φ := fun y => ballCutoff center (d / 2) d (L (W y t))
  have htt : t ∈ J := hinterval ⟨has.trans ht.1, ht.2⟩
  have hφc : ContinuousOn φ (Icc p q) := by
    intro y hy
    have hh := c.contDiffWithinAt_physical_chart lambda hc.smooth A β y t htt (hchart t ht y hy)
    have hW : ContDiffAt ℝ ∞ (fun z => W z t) y := by
      apply contDiffWithinAt_univ.mp
      exact hh.comp (f := fun z : ℝ => (z, t)) y
        (contDiffWithinAt_id.prodMk contDiffWithinAt_const) (fun z _ => ⟨mem_univ z, htt⟩)
    exact ((ballCutoff_contDiff center (d / 2) d).contDiffAt.comp y
      (L.contDiff.contDiffAt.comp y hW)).continuousAt.continuousWithinAt
  let Ahat : QuotientProductAtlas I M := quotientProductAtlas
  let _ := Ahat.charts
  let _ := Ahat.smoothManifold
  let ghat := fun τ => quotientProductMetric Ahat (B.family.metric τ) lambda hlambda
  have hs := c.smoothOn_map Ahat hc.smooth
  have hi := (c.map_immersedOn_iff Ahat hc.smooth).mpr hc.immersed
  have hsq : Continuous (fun y => c.curvatureSq B.family.metric lambda y t) := by
    simpa only [ghat, c.map_curvatureSq_eq Ahat B.family.metric lambda hlambda hc.smooth hc.immersed _ t htt]
      using (c.map.curvatureSq_contDiff ghat J hs hi t htt).continuous
  have hsp := (c.speed_contDiff_of_immersedOn B.family.metric lambda hlambda hc.smooth hc.immersed t htt).continuous
  have hiw : IntervalIntegrable
      (fun y => φ y * c.curvature B.family.metric lambda y t * c.speed B.family.metric lambda y t)
      volume p q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hpq]
    exact (hφc.mul hsq.sqrt.continuousOn).mul hsp.continuousOn
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc p q)]
      (fun y => φ y * c.curvature B.family.metric lambda y t * c.speed B.family.metric lambda y t) := by
    filter_upwards [] with y
    exact mul_nonneg (mul_nonneg (ballCutoff_mem_Icc _ _ _ _).1 (Real.sqrt_nonneg _))
      (c.speed_nonneg B.family.metric lambda y t)
  have hmono := intervalIntegral.integral_mono_interval hpp₀ hp₀q₀ hq₀q hn hiw
  have hd : 0 < d := by dsimp only [d]; positivity
  have heq : c.arcTotalCurvature B.family.metric lambda p₀ q₀ t =
      ∫ y in p₀..q₀, φ y * c.curvature B.family.metric lambda y t * c.speed B.family.metric lambda y t := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hp₀q₀] at hy
    have hφ : φ y = 1 := ballCutoff_eq_one_of_mem_closedBall (by positivity) (by linarith)
      (hcentral y hy)
    change _ = φ y * _ * _
    rw [hφ, one_mul]
  exact heq.trans_le (hmono.trans hweighted)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AxialLocalization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureBootstrap.lean ======
section


noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

private theorem axial_separation_of_displacement
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (W : ℝ → ℝ → F)
    {p q x s t C r D : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hD : D ≤ r / (64 * C))
    (hp : r / (4 * C) ≤ L (W x s - W p s))
    (hq : r / (4 * C) ≤ L (W q s - W x s))
    (hdp : ‖W p t - W p s‖ ≤ D) (hdq : ‖W q t - W q s‖ ≤ D)
    (hdx : ‖W x t - W x s‖ ≤ D) :
    r / (8 * C) ≤ dist (L (W p t)) (L (W x s)) ∧
    r / (8 * C) ≤ dist (L (W q t)) (L (W x s)) ∧
    r / (8 * C) ≤ ‖W q t - W x t‖ := by
  have hLip (v : F) : |L v| ≤ ‖v‖ :=
    (L.le_opNorm v).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg v))
  have hdp' := (hLip (W p t - W p s)).trans hdp
  have hdq' := (hLip (W q t - W q s)).trans hdq
  have hdx' := (hLip (W x t - W x s)).trans hdx
  simp only [map_sub] at hp hq hdp' hdq' hdx'
  have hscale : 0 < r / (64 * C) := by positivity
  have hfour : r / (4 * C) = 16 * (r / (64 * C)) := by field_simp; ring
  have height : r / (8 * C) = 8 * (r / (64 * C)) := by field_simp; ring
  rw [hfour] at hp hq
  rw [height]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.dist_eq]
    have h := (abs_le.mp hdp').2
    have hh := neg_le_abs (L (W p t) - L (W x s))
    linarith
  · rw [Real.dist_eq]
    have h := (abs_le.mp hdq').1
    have hh := le_abs_self (L (W q t) - L (W x s))
    linarith
  · have h := (hLip (W q t - W x t))
    rw [map_sub] at h
    have h1 := (abs_le.mp hdq').1
    have h2 := (abs_le.mp hdx').2
    have h3 := le_abs_self (L (W q t) - L (W x t))
    linarith

private theorem exists_bootstrap_parameters {C G₀ R μ G : ℝ} (hC : 0 < C) (hG₀ : 0 ≤ G₀) (hR : 0 < R)
    (hμ : 0 < μ) (hG : 0 ≤ G) :
    ∃ δ r₀ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ C * r₀ < R / 4 ∧
      C ^ 2 * δ + G₀ * C * r₀ ≤ 1 / 2 ∧ Real.sqrt (4 * δ) ≤ 1 / (128 * C ^ 2) ∧
      δ + G * (Real.sqrt (4 * δ) + δ) < μ := by
  let ε := min 1 (min (1 / (128 * C ^ 2)) (μ / (8 * (1 + G))))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεC : ε ≤ 1 / (128 * C ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hεμ : ε ≤ μ / (8 * (1 + G)) := (min_le_right _ _).trans (min_le_right _ _)
  let δ := ε ^ 2 / 16
  let r₀ := min 1 (min (1 / (8 * (G₀ + 1) * C)) (R / (8 * C)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by dsimp [δ]; nlinarith only [sq_le_sq₀ hε.le zero_le_one |>.mpr hε1]
  have hδε : δ ≤ ε := by dsimp [δ]; nlinarith only [mul_le_mul_of_nonneg_left hε1 hε.le, hε.le]
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀1 : r₀ ≤ 1 := min_le_left _ _
  have hr₀G : r₀ ≤ 1 / (8 * (G₀ + 1) * C) := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀R : r₀ ≤ R / (8 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hmargin : C * r₀ < R / 4 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * C)).mp hr₀R
    nlinarith only [hh, hR]
  have hturn : C ^ 2 * δ + G₀ * C * r₀ ≤ 1 / 2 := by
    have he := (le_div_iff₀ (by positivity : 0 < 128 * C ^ 2)).mp hεC
    have hd := mul_le_mul_of_nonneg_left hδε (sq_nonneg C)
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * (G₀ + 1) * C)).mp hr₀G
    nlinarith only [he, hd, hh, mul_nonneg hC.le hr₀.le]
  have hroot : Real.sqrt (4 * δ) = ε / 2 := by
    have hh : 4 * δ = (ε / 2) ^ 2 := by dsimp [δ]; ring
    rw [hh, Real.sqrt_sq (by positivity)]
  have hrootε : Real.sqrt (4 * δ) ≤ ε := by rw [hroot]; linarith only [hε]
  refine ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, hmargin, hturn, hrootε.trans hεC, ?_⟩
  have hh := (le_div_iff₀ (by positivity : 0 < 8 * (1 + G))).mp hεμ
  have hbound := mul_le_mul_of_nonneg_left (add_le_add hrootε hδε) hG
  nlinarith only [hh, hbound, hδε, hμ, hε.le]

private theorem bootstrap_integral_budget_le {δ r τ K A H c b Q : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hτδ : τ ≤ δ * r ^ 2) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hH : 0 ≤ H) (hc : 0 ≤ c) (hb : 0 ≤ b) (hQ : 0 ≤ Q) :
    δ + Q * (2 * (A * Real.sqrt K / r) * Real.sqrt τ +
      (H / r ^ 2 + (c + b)) * τ) + c * Q * τ ≤
      δ + (Q * (2 * A + H + 2 * c + b)) * (Real.sqrt (K * δ) + δ) := by
  have hrSq : r ^ 2 ≤ 1 := by nlinarith only [mul_le_mul hr1 hr1 hr.le zero_le_one]
  have hτsmall : τ ≤ δ := hτδ.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrSq hδ)
  have hroot : Real.sqrt τ / r ≤ Real.sqrt δ := by
    apply (div_le_iff₀ hr).mpr
    have hh := Real.sqrt_le_sqrt hτδ
    rwa [Real.sqrt_mul hδ, Real.sqrt_sq hr.le] at hh
  have hreaction : τ / r ^ 2 ≤ δ := (div_le_iff₀ (sq_pos_of_pos hr)).mpr hτδ
  have hfirst : 2 * (A * Real.sqrt K / r) * Real.sqrt τ ≤ 2 * A * Real.sqrt (K * δ) := by
    rw [Real.sqrt_mul hK]
    have hh : (2 * A * Real.sqrt K) * (Real.sqrt τ / r) ≤ (2 * A * Real.sqrt K) * Real.sqrt δ :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    convert hh using 1 <;> ring
  calc
    _ = δ + Q * (2 * (A * Real.sqrt K / r) * Real.sqrt τ + H * (τ / r ^ 2) + (c + b) * τ + c * τ) := by ring
    _ ≤ δ + Q * (2 * A * Real.sqrt (K * δ) + H * δ + (c + b) * δ + c * δ) := by
      gcongr
    _ ≤ _ := by
      have hi : 2 * A * Real.sqrt (K * δ) + H * δ + (c + b) * δ + c * δ ≤
          (2 * A + H + 2 * c + b) * (Real.sqrt (K * δ) + δ) := by
        nlinarith only [mul_nonneg hA hδ, mul_nonneg hH (Real.sqrt_nonneg (K * δ)),
          mul_nonneg hc (Real.sqrt_nonneg (K * δ)), mul_nonneg hb (Real.sqrt_nonneg (K * δ))]
      nlinarith only [mul_le_mul_of_nonneg_left hi hQ]

private theorem bootstrap_displacement_le {C δ r τ : ℝ} (hC : 0 < C) (hδ : 0 ≤ δ) (hr : 0 < r)
    (hτδ : τ ≤ δ * r ^ 2) (hε : Real.sqrt (4 * δ) ≤ 1 / (128 * C ^ 2)) :
    2 * C * Real.sqrt (4 * τ) ≤ r / (64 * C) := by
  have hroot : Real.sqrt (4 * τ) ≤ Real.sqrt (4 * δ) * r := by
    have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτδ (by norm_num : (0 : ℝ) ≤ 4))
    rwa [← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 4 * δ), Real.sqrt_sq hr.le] at hh
  have hscale := (le_div_iff₀ (by positivity : 0 < 128 * C ^ 2)).mp hε
  apply (mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 2 * C)).trans
  apply (le_div_iff₀ (by positivity : 0 < 64 * C)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hscale hr.le]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {D : RealTimeInterval} {a b : ℝ}

theorem exists_uniform_curvatureSq_improvement_of_physical_chart_bounds
    (B : RicciBackground (I := I) (M := M) D a b) :
    ∃ C₀ : ℝ, B.C ≤ C₀ ∧ ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M,
      ∀ J : Set ℝ, UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      ∀ s u K C G₀ δ r L₀ Θ₀ p q x : ℝ,
      a ≤ s → s < u → u ≤ b → Icc a u ⊆ J → 1 ≤ K → u - s ≤ 1 →
      0 < C → 0 ≤ G₀ → 0 < r → r ≤ 1 → x ∈ Icc p q → q ≤ p + 1 →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      c.arcLength B.family.metric lambda p x s = r / 2 →
      c.arcLength B.family.metric lambda x q s = r / 2 →
      c.arcLength B.family.metric lambda p q s = r →
      c.arcTotalCurvature B.family.metric lambda p q s ≤ δ → C ^ 2 * δ + G₀ * C * r ≤ 1 / 2 →
      (∀ y τ, τ ∈ Ioc s u → c.curvatureSq B.family.metric lambda y τ ≤ K / (τ - s)) →
      ∀ (A : (E × ℝ) →L[ℝ] F) (β : M × ℝ),
      let γ := fun y τ => c.physicalLift lambda y τ
      let G := fun τ => coverProductMetric (B.family.metric τ) 1 zero_lt_one
      let W := fun y τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y τ))
      let Q := Real.exp ((B.C + B.B₀) * (b - a)) * (Θ₀ + L₀)
      let α := 64 * CutoffProfile.derivBound * C ^ 2 * Real.sqrt K / r
      let H₀ := 1024 * CutoffProfile.derivBound * C ^ 4 + 32 * CutoffProfile.derivBound * G₀ * C ^ 3
      (∀ τ ∈ Icc s u, ∀ y ∈ Icc p q, γ y τ ∈ (chartAt (ModelProd H ℝ) β).source) →
      (∀ y ∈ Icc p q, ∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ y s),
        Real.sqrt ((G s).inner (γ y s) V V) ≤ C *
          ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
            ℝ (γ y s) V)‖) →
      (∀ τ ∈ Icc s u, ∀ y ∈ Icc p q, ∀ V : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (γ y τ),
        ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt
          ℝ (γ y τ) V)‖ ≤ C * Real.sqrt ((G τ).inner (γ y τ) V V)) →
      (∀ τ ∈ Icc s u, ∀ y ∈ Icc p q, ∀ v w : E × ℝ,
        ‖A (chartChristoffelContraction (G τ) β v w (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (γ y τ)))‖ ≤
          G₀ * ‖A v‖ * ‖A w‖) →
      (∀ τ ∈ Icc s u, ∀ y ∈ Icc p q, ‖W y τ - W y s‖ ≤ 2 * C * Real.sqrt (K * (u - s))) →
      2 * C * Real.sqrt (K * (u - s)) ≤ r / (64 * C) →
      δ + Q * (2 * α * Real.sqrt (u - s) + (H₀ / r ^ 2 + (B.C + B.B₀)) * (u - s)) +
        B.C * Q * (u - s) < 1 / (128 * (1 + 64 * (1 + C₀))) →
      c.curvatureSq B.family.metric lambda x u < K / (2 * (u - s)) := by
  obtain ⟨C₀, hC₀, hconcentration⟩ := exists_uniform_curvature_concentration B
  refine ⟨C₀, hC₀, ?_⟩
  intro lambda hlambda c J hJ hc s u K C G₀ δ r L₀ Θ₀ p q x has hsu hub hinterval hK htime
    hC hG₀ hr hr1 hx hqp hL₀ hΘ₀ hleft hright hwhole hsmall hvarsmall hcurv A β
  dsimp only
  intro hchart hlower hupper hΓ hdisp hmove hbudget
  let W := fun y τ => A (extChartAt (I.prod 𝓘(ℝ, ℝ)) β (c.physicalLift lambda y τ))
  let ell := 1 / (64 * (1 + 64 * (1 + C₀)) * Real.sqrt (K / (u - s)))
  have hpq : p ≤ q := hx.1.trans hx.2
  have hs : s ∈ Icc s u := ⟨le_rfl, hsu.le⟩
  have hu : u ∈ Icc s u := ⟨hsu.le, le_rfl⟩
  have hsJ : s ∈ J := hinterval ⟨has, hsu.le⟩
  have huJ : u ∈ J := hinterval ⟨has.trans hsu.le, le_rfl⟩
  have hp : p ∈ Icc p q := ⟨le_rfl, hpq⟩
  have hq : q ∈ Icc p q := ⟨hpq, le_rfl⟩
  have hvar : C ^ 2 * c.arcTotalCurvature B.family.metric lambda p q s +
      G₀ * C * c.arcLength B.family.metric lambda p q s ≤ 1 / 2 := by
    rw [hwhole]
    nlinarith only [mul_le_mul_of_nonneg_left hsmall (sq_nonneg C), hvarsmall]
  obtain ⟨L, hL, hprojection⟩ := c.exists_physical_chart_projection_of_small_arcTotalCurvature
    B.family.metric lambda hlambda hc.smooth hc.immersed s hsJ A β hx hC hG₀
      (hchart s hs) hlower (hupper s hs) (hΓ s hs) hvar
  have hleft' : r / (4 * C) ≤ L (W x s - W p s) := by
    have hh := hprojection p hp x hx hx.1
    rw [hleft] at hh
    convert hh using 1
    field_simp
    ring
  have hright' : r / (4 * C) ≤ L (W q s - W x s) := by
    have hh := hprojection x hx q hq hx.2
    rw [hright] at hh
    convert hh using 1
    field_simp
    ring
  have hsep (τ : ℝ) (hτ : τ ∈ Icc s u) := axial_separation_of_displacement L hL.le W hC hr
    hmove hleft' hright' (hdisp τ hτ p hp) (hdisp τ hτ q hq) (hdisp τ hτ x hx)
  have hnorm (y z : ℝ) (hy : y ∈ Icc p q) (hz : z ∈ Icc p q) (hyz : y ≤ z) :
      ‖W z u - W y u‖ ≤ C * c.arcLength B.family.metric lambda y z u :=
    c.norm_physical_chart_sub_le_arcLength B.family.metric lambda hlambda hc.smooth hc.immersed hyz huJ A β
      (fun w hw => hchart u hu w (Icc_subset_Icc hy.1 hz.2 hw))
      (fun w hw => hupper u hu w (Icc_subset_Icc hy.1 hz.2 (Ioo_subset_Icc_self hw)))
  have hC₀nn : 0 ≤ C₀ := by
    dsimp only [RicciBackground.C] at hC₀
    linarith only [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg, hC₀]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have htpos : 0 < u - s := sub_pos.mpr hsu
  have hellEq : ell = Real.sqrt (K * (u - s)) / (64 * (1 + 64 * (1 + C₀)) * K) := by
    dsimp only [ell]
    rw [Real.sqrt_div hKpos.le, Real.sqrt_mul hKpos.le]
    have hb : 0 < 1 + 64 * (1 + C₀) := by positivity
    have hkn : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
    have htn : Real.sqrt (u - s) ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
    field_simp
    exact (Real.sq_sqrt hKpos.le).symm
  have hellRoot : ell ≤ Real.sqrt (K * (u - s)) := by
    rw [hellEq]
    apply div_le_self (Real.sqrt_nonneg _)
    have hb : 1 ≤ 1 + 64 * (1 + C₀) := by linarith only [hC₀nn]
    nlinarith only [mul_le_mul hb hK zero_le_one (zero_le_one.trans hb)]
  have hell : C * ell ≤ r / (32 * C) := by
    calc
      C * ell ≤ C * Real.sqrt (K * (u - s)) := mul_le_mul_of_nonneg_left hellRoot hC.le
      _ ≤ 2 * C * Real.sqrt (K * (u - s)) := by
        nlinarith only [mul_nonneg hC.le (Real.sqrt_nonneg (K * (u - s)))]
      _ ≤ r / (64 * C) := hmove
      _ ≤ r / (32 * C) := by
        apply div_le_div_of_nonneg_left hr.le (by positivity)
        nlinarith only [hC]
  have havail : ell ≤ c.arcLength B.family.metric lambda x q u := by
    apply (mul_le_mul_iff_right₀ hC).mp
    have hh := (hsep u hu).2.2.trans (hnorm x q hx hq hx.2)
    have hscale : r / (32 * C) ≤ r / (8 * C) := by
      apply div_le_div_of_nonneg_left hr.le (by positivity)
      nlinarith only [hC]
    exact (hell.trans hscale).trans hh
  by_contra hpeak
  obtain ⟨v, hv, hlength, hlowerTC⟩ := hconcentration lambda hlambda c J hJ hc s u K hsu
    (Icc_subset_Icc has hub) ((Icc_subset_Icc has le_rfl).trans hinterval) hK htime hcurv
      x q hx.2 havail (le_of_not_gt hpeak)
  have hsp := (c.speed_contDiff_of_immersedOn B.family.metric lambda hlambda hc.smooth hc.immersed u huJ).continuous
  have hcentral (y : ℝ) (hy : y ∈ Icc x v) : dist (L (W y u)) (L (W x s)) ≤ (r / (8 * C)) / 2 := by
    have hypq : y ∈ Icc p q := ⟨hx.1.trans hy.1, hy.2.trans hv.2⟩
    have hlen : c.arcLength B.family.metric lambda x y u ≤ ell := by
      exact (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (ae_of_all _ (fun z => c.speed_nonneg B.family.metric lambda z u))
        (hsp.intervalIntegrable x v)).trans_eq hlength
    have hnorm' := (hnorm x y hx hypq hy.1).trans (mul_le_mul_of_nonneg_left hlen hC.le)
    have hLip : dist (L (W y u)) (L (W x s)) ≤ ‖W y u - W x s‖ := by
      rw [Real.dist_eq, ← map_sub]
      exact (L.le_opNorm _).trans (by rw [hL, one_mul])
    have htriangle : ‖W y u - W x s‖ ≤ C * ell + 2 * C * Real.sqrt (K * (u - s)) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hnorm' (hdisp u hu x hx))
    have hbound : C * ell + 2 * C * Real.sqrt (K * (u - s)) ≤ (r / (8 * C)) / 2 := by
      have hsum := add_le_add hell hmove
      have hh : r / (32 * C) + r / (64 * C) ≤ (r / (8 * C)) / 2 := by
        have h1 : r / (32 * C) + r / (64 * C) = 3 * (r / (64 * C)) := by field_simp; ring
        have h2 : (r / (8 * C)) / 2 = 4 * (r / (64 * C)) := by field_simp; ring
        rw [h1, h2]
        have hp : 0 < r / (64 * C) := by positivity
        linarith only [hp]
      exact hsum.trans hh
    exact (hLip.trans htriangle).trans hbound
  have hupperTC := c.axial_arcTotalCurvature_le B lambda hlambda hJ hc has hsu hub hinterval hL₀ hΘ₀
    hpq hqp hx.1 hv.1 hv.2 hu hsmall hC hG₀ (zero_le_one.trans hK) hr hr1 A β L hL.le (L (W x s))
    hchart (fun τ hτ => hupper τ (Ioo_subset_Icc_self hτ))
    (fun τ hτ => hΓ τ (Ioo_subset_Icc_self hτ))
    (fun τ hτ y _ => hcurv y τ ⟨hτ.1, hτ.2.le⟩)
    (fun τ hτ => ⟨(hsep τ (Ioo_subset_Icc_self hτ)).1, (hsep τ (Ioo_subset_Icc_self hτ)).2.1⟩)
    hcentral
  exact (not_lt_of_ge hlowerTC) (hupperTC.trans_lt hbudget)

theorem exists_uniform_curvatureSq_improvement_in_physical_chart
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ C G₀ R : ℝ)
    (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) (hC : 1 ≤ C) (hG₀ : 0 ≤ G₀) (hR : 0 < R) :
    ∃ δ r₀ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M, ∀ J : Set ℝ,
      UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s u r x : ℝ, a ≤ s → s < u → u ≤ b → Icc a u ⊆ J →
      0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s → u ≤ s + δ * r ^ 2 →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      (∀ y τ, τ ∈ Ioc s u → c.curvatureSq B.family.metric lambda y τ ≤ 4 / (τ - s)) →
      ∀ (A : (E × ℝ) ≃L[ℝ] F) (β : M × ℝ),
      let γ := fun y τ => c.physicalLift lambda y τ
      let e := (chartAt (ModelProd H ℝ) β).transHomeomorph
        (((I.prod 𝓘(ℝ, ℝ)).toHomeomorph).trans A.toHomeomorph)
      let V := e.symm '' Metric.closedBall (e (γ x s)) R
      let G := fun τ => coverProductMetric (B.family.metric τ) 1 zero_lt_one
      γ x s ∈ e.source → Metric.closedBall (e (γ x s)) R ⊆ e.target →
      (∀ τ ∈ Icc s u, ∀ z ∈ V, ∀ v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) z,
        Real.sqrt ((G τ).inner z v v) ≤ C *
          ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt ℝ z v)‖ ∧
        ‖A ((trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) β).continuousLinearMapAt ℝ z v)‖ ≤
          C * Real.sqrt ((G τ).inner z v v)) →
      (∀ τ ∈ Icc s u, ∀ z ∈ V, ∀ v w : E × ℝ,
        ‖A (chartChristoffelContraction (G τ) β v w (extChartAt (I.prod 𝓘(ℝ, ℝ)) β z))‖ ≤
          G₀ * ‖A v‖ * ‖A w‖) →
      c.curvatureSq B.family.metric lambda x u < 2 / (u - s) := by
  obtain ⟨C₀, hC₀, himprove⟩ := exists_uniform_curvatureSq_improvement_of_physical_chart_bounds (F := F) B
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hBC : 0 ≤ B.C := by
    dsimp only [RicciBackground.C]
    linarith only [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
  have hC₀nn : 0 ≤ C₀ := hBC.trans hC₀
  let μ := 1 / (128 * (1 + 64 * (1 + C₀)))
  let Q := Real.exp ((B.C + B.B₀) * (b - a)) * (Θ₀ + L₀)
  let A₀ := 64 * CutoffProfile.derivBound * C ^ 2
  let H₀ := 1024 * CutoffProfile.derivBound * C ^ 4 + 32 * CutoffProfile.derivBound * G₀ * C ^ 3
  let G₁ := Q * (2 * A₀ + H₀ + 2 * B.C + B.B₀)
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp only [A₀]; exact mul_nonneg (mul_nonneg (by norm_num) CutoffProfile.derivBound_nonneg) (sq_nonneg C)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; have := CutoffProfile.derivBound_nonneg; positivity
  have hG₁ : 0 ≤ G₁ := by dsimp only [G₁]; have := B.B₀_nonneg; positivity
  obtain ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, hmargin, hturn, hε, hbudget⟩ :=
    exists_bootstrap_parameters hCpos hG₀ hR hμ hG₁
  refine ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, ?_⟩
  intro lambda hlambda c J hJ hc hlen₀ htotal₀ s u r x has hsu hub hinterval hr hrr₀ hlen htime
    hsmall hcurv A β
  dsimp only
  intro hstart htarget hnorm hΓ
  let γ := fun y τ => c.physicalLift lambda y τ
  let e := (chartAt (ModelProd H ℝ) β).transHomeomorph
    (((I.prod 𝓘(ℝ, ℝ)).toHomeomorph).trans A.toHomeomorph)
  let V := e.symm '' Metric.closedBall (e (γ x s)) R
  have hsub : Icc s u ⊆ J := (Icc_subset_Icc has le_rfl).trans hinterval
  have hsJ : s ∈ J := hsub ⟨le_rfl, hsu.le⟩
  have hr1 : r ≤ 1 := hrr₀.trans hr₀1
  have htδ : u - s ≤ δ * r ^ 2 := by linarith only [htime]
  have ht1 : u - s ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul hr1 hr1 hr.le zero_le_one) hδ.le
    nlinarith only [htδ, hh, hδ1]
  obtain ⟨p, q, hpx, hxq, hqp, hleft, hright, hwhole⟩ :=
    c.exists_centered_arcLength_eq B.family.metric lambda hlambda hc.smooth hc.immersed x s hsJ hr hlen
  have hx : x ∈ Icc p q := ⟨hpx.le, hxq.le⟩
  have hpq : p ≤ q := hpx.le.trans hxq.le
  have hturn' : C ^ 2 * δ + G₀ * C * r ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_left hrr₀ (mul_nonneg hG₀ hCpos.le)
    nlinarith only [hh, hturn]
  have hmove : 2 * C * Real.sqrt (4 * (u - s)) ≤ r / (64 * C) :=
    bootstrap_displacement_le hCpos hδ.le hr htδ hε
  have hmoveR : 2 * C * Real.sqrt (4 * (u - s)) < R / 4 := by
    have hh : r / (64 * C) ≤ C * r := by
      apply (div_le_iff₀ (by positivity : 0 < 64 * C)).mpr
      have hCsq : 1 ≤ C ^ 2 := by nlinarith only [mul_le_mul hC hC zero_le_one hCpos.le]
      nlinarith only [mul_le_mul_of_nonneg_right hCsq hr.le, hr.le]
    exact (hmove.trans hh).trans_lt ((mul_le_mul_of_nonneg_left hrr₀ hCpos.le).trans_lt hmargin)
  obtain ⟨hstay, hdisp⟩ := c.physicalLift_arc_mem_chart_closedBall_and_time_displacement_le
    B.family.metric lambda hlambda hc hsu.le hsub hx hCpos.le (by norm_num : (0 : ℝ) ≤ 4) hR A β
    hstart htarget (fun τ hτ z hz v => (hnorm τ hτ z hz v).2)
    (fun τ hτ y _ => hcurv y τ hτ)
    (by rw [hwhole]; exact (mul_le_mul_of_nonneg_left hrr₀ hCpos.le).trans_lt hmargin) hmoveR
  have hsource : V ⊆ e.source := by
    rintro z ⟨w, hw, rfl⟩
    exact e.map_target (htarget hw)
  have hbudget' := bootstrap_integral_budget_le hδ.le hr hr1 htδ (by norm_num : (0 : ℝ) ≤ 4)
    hA₀ hH₀ hBC B.B₀_nonneg hQ
  have hh := himprove lambda hlambda c J hJ hc s u 4 C G₀ δ r L₀ Θ₀ p q x has hsu hub hinterval
    (by norm_num) ht1 hCpos hG₀ hr hr1 hx hqp hlen₀ htotal₀ hleft hright hwhole
    (hsmall p q hpq hqp hwhole) hturn' hcurv A.toContinuousLinearMap β
    (fun τ hτ y hy => hsource (hstay τ hτ y hy))
    (fun y hy v => (hnorm s ⟨le_rfl, hsu.le⟩ (γ y s) (hstay s ⟨le_rfl, hsu.le⟩ y hy) v).1)
    (fun τ hτ y hy v => (hnorm τ hτ (γ y τ) (hstay τ hτ y hy) v).2)
    (fun τ hτ y hy => hΓ τ hτ (γ y τ) (hstay τ hτ y hy))
    (fun τ hτ y hy => (hdisp τ hτ y hy).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 s) (by norm_num : (0 : ℝ) ≤ 4)))
      (by positivity : 0 ≤ 2 * C))) hmove (hbudget'.trans_lt hbudget)
  convert hh using 1
  field_simp
  ring

theorem exists_uniform_curvatureSq_improvement
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ) (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    ∃ δ r₀ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M, ∀ J : Set ℝ,
      UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s u r : ℝ, a ≤ s → s < u → u ≤ b → Icc a u ⊆ J →
      0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s → u ≤ s + δ * r ^ 2 →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      (∀ y τ, τ ∈ Ioc s u → c.curvatureSq B.family.metric lambda y τ ≤ 4 / (τ - s)) →
      ∀ x : ℝ, c.curvatureSq B.family.metric lambda x u < 2 / (u - s) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ (E × ℝ)))
  let A : (E × ℝ) ≃L[ℝ] F := (Module.finBasis ℝ (E × ℝ)).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ (E × ℝ))) ℝ).symm
  obtain ⟨R, C, G₀, hR, hC, hG₀, hcharts⟩ := B.smooth.exists_uniform_extChartAt_prod_euclidean_bounds
    A B.regular (uniqueDiffOn_Icc B.lt) isCompact_Icc
  obtain ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, himprove⟩ :=
    exists_uniform_curvatureSq_improvement_in_physical_chart (F := F) B L₀ Θ₀ C G₀ R hL₀ hΘ₀ hC hG₀ hR
  refine ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, ?_⟩
  intro lambda hlambda c J hJ hc hlen₀ htotal₀ s u r has hsu hub hinterval hr hrr₀ hlen htime hsmall hcurv x
  obtain ⟨β, hsource, htarget, hmetric, hΓ⟩ := hcharts (c.physicalLift lambda x s)
  have hunit (τ : ℝ) : coverProductMetric (B.family.metric τ) 1 zero_lt_one =
      (B.family.metric τ).prod (DifferentialGeometry.euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [coverProductMetric_inner, SmoothRiemannianMetric.prod_inner]
    erw [DifferentialGeometry.euclideanMetric_inner]
    erw [Real.inner_apply]
    ring
  refine himprove lambda hlambda c J hJ hc hlen₀ htotal₀ s u r x has hsu hub hinterval hr hrr₀ hlen htime
    hsmall hcurv A β hsource htarget ?_ ?_
  · intro τ hτ z hz v
    dsimp only
    rw [hunit τ]
    exact hmetric τ ⟨has.trans hτ.1, hτ.2.trans hub⟩ z hz v
  · intro τ hτ z hz v w
    dsimp only
    rw [hunit τ]
    exact hΓ τ ⟨has.trans hτ.1, hτ.2.trans hub⟩ z hz v w

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureBootstrap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureBound.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

omit [CompactSpace M] in
private theorem curvatureSq_continuousOn_and_periodic
    (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda) (c : ProductCurve M) (J : Set ℝ)
    (hJ : UniqueDiffOn ℝ J) (hc : c.IsSolutionOn B.family.metric lambda J)
    (s u : ℝ) (hsu : s < u) (hsub : Icc s u ⊆ J) (hwindow : Icc s u ⊆ Icc a b) :
    ContinuousOn (fun p : ℝ × ℝ => c.curvatureSq B.family.metric lambda p.1 p.2)
      (univ ×ˢ Icc s u) ∧
    ∀ τ ∈ Icc s u, Function.Periodic (fun x => c.curvatureSq B.family.metric lambda x τ) 1 := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hBG⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hfamily, _, _, _, _⟩ := hBG lambda hlambda
  have hm : Bhat.family.metric = fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg (fun G => G.metric) hfamily
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Icc s u) := by
    rw [hm]
    exact (c.isSolutionOn_map A B.family.metric lambda hlambda hJ hc).mono hsub
      (fun t ht => (uniqueDiffOn_Icc hsu t ht).uniqueMDiffWithinAt)
  have hsq (x τ : ℝ) (hτ : τ ∈ Icc s u) :
      c.map.curvatureSq Bhat.family.metric x τ = c.curvatureSq B.family.metric lambda x τ := by
    rw [hm]
    exact c.map_curvatureSq_eq A B.family.metric lambda hlambda hc.smooth hc.immersed x τ (hsub hτ)
  have hk : ContinuousOn (fun p : ℝ × ℝ => c.curvatureSq B.family.metric lambda p.1 p.2)
      (univ ×ˢ Icc s u) := by
    have hh := CurveMap.Field.smoothOn_curvatureSq Bhat.family.metric Bhat.smooth
      (fun τ hτ => Bhat.regular (hwindow hτ)) (uniqueDiffOn_Icc hsu) c.map hsol.smooth hsol.immersed
    apply hh.continuousOn.congr
    intro p hp
    exact (hsq p.1 p.2 hp.2).symm
  have hper (τ : ℝ) (hτ : τ ∈ Icc s u) :
      Function.Periodic (fun x => c.curvatureSq B.family.metric lambda x τ) 1 := by
    intro x
    have hh := c.map.curvatureSq_speed_periodic Bhat.family.metric (Icc s u) hsol.smooth hsol.immersed τ hτ x
    dsimp only at hh
    rw [hsq (x + 1) τ hτ, hsq x τ hτ, hm,
      c.map_speed_eq A B.family.metric lambda hlambda hc.smooth (x + 1) τ (hsub hτ),
      c.map_speed_eq A B.family.metric lambda hlambda hc.smooth x τ (hsub hτ),
      c.speed_add_period B.family.metric lambda hc.smooth τ (hsub hτ) x] at hh
    exact mul_right_cancel₀ (c.speed_pos_of_immersedOn B.family.metric lambda hlambda hc.immersed x τ (hsub hτ)).ne' hh
  exact ⟨hk, hper⟩

theorem exists_uniform_curvatureSq_bound_of_small_arcTotalCurvature
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ) (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    ∃ δ r₀ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M, ∀ J : Set ℝ,
      UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s u r : ℝ, a ≤ s → s < u → u ≤ b → Icc a u ⊆ J →
      0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s → u ≤ s + δ * r ^ 2 →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      ∀ x : ℝ, c.curvatureSq B.family.metric lambda x u ≤ 4 / (u - s) := by
  obtain ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, himprove⟩ := exists_uniform_curvatureSq_improvement B L₀ Θ₀ hL₀ hΘ₀
  refine ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, ?_⟩
  intro lambda hlambda c J hJ hc hlen₀ htotal₀ s u r has hsu hub hinterval hr hrr₀ hlen htime hsmall
  have hsub : Icc s u ⊆ J := (Icc_subset_Icc has le_rfl).trans hinterval
  have hwindow : Icc s u ⊆ Icc a b := Icc_subset_Icc has hub
  obtain ⟨hk, hper⟩ := curvatureSq_continuousOn_and_periodic B lambda hlambda c J hJ hc s u hsu hsub hwindow
  intro x
  apply periodic_le_div_time_of_strict_improvement hsu (by norm_num : (0 : ℝ) < 4) zero_lt_one hk hper
  intro v hv hprior y
  have hh := himprove lambda hlambda c J hJ hc hlen₀ htotal₀ s v r has hv.1 (hv.2.trans hub)
    ((Icc_subset_Icc le_rfl hv.2).trans hinterval) hr hrr₀ hlen (hv.2.trans htime) hsmall hprior y
  exact hh.trans (div_lt_div_of_pos_right (by norm_num : (2 : ℝ) < 4) (sub_pos.mpr hv.1))

theorem exists_uniform_curvatureSq_bound_on_solution_interval
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ) (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    ∃ δ r₀ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ lambda : ℝ, 0 < lambda →
      ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
      ∀ c : ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      ∀ x u, u ∈ J → s < u → u ≤ s + δ * r ^ 2 →
      c.curvatureSq B.family.metric lambda x u ≤ 4 / (u - s) := by
  obtain ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, hbound⟩ :=
    exists_uniform_curvatureSq_bound_of_small_arcTotalCurvature B L₀ Θ₀ hL₀ hΘ₀
  refine ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, ?_⟩
  intro lambda hlambda T haT hTb J hJ c hc hlen₀ htotal₀ s hs r hr hrr₀ hlen hsmall x u hu hsu htime
  have hdiff : UniqueDiffOn ℝ J := by
    rcases hJ with rfl | rfl
    · exact uniqueDiffOn_Ico a T
    · exact uniqueDiffOn_Icc haT
  have hub : u ≤ b := by
    rcases hJ with rfl | rfl
    · exact hu.2.le.trans hTb
    · exact hu.2.trans hTb
  have hinterval : Icc a u ⊆ J := by
    rcases hJ with rfl | rfl
    · intro v hv
      exact ⟨hv.1, hv.2.trans_lt hu.2⟩
    · exact Icc_subset_Icc le_rfl hu.2
  exact hbound lambda hlambda c J hdiff hc hlen₀ htotal₀ s u r hs.1 hsu hub hinterval
    hr hrr₀ hlen htime hsmall x


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

theorem rfs_csf_curvature_bound
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ) (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    ∃ δ r₀ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      (∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
      ∀ c : CurveMap M, c.IsSolutionOn B.family.metric J →
      c.length B.family.metric a ≤ L₀ → c.totalCurvature B.family.metric a ≤ Θ₀ →
      ∀ s ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ r₀ → r ≤ c.length B.family.metric s →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric p q s = r →
        c.arcTotalCurvature B.family.metric p q s ≤ δ) →
      ∀ x u, u ∈ J → s < u → u ≤ s + δ * r ^ 2 →
      c.curvatureSq B.family.metric x u ≤ 4 / (u - s)) ∧
      (∀ lambda : ℝ, 0 < lambda →
      ∀ (T : ℝ), a < T → T ≤ b → ∀ J : Set ℝ, (J = Ico a T ∨ J = Icc a T) →
      ∀ c : ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s ∈ Ico a T, ∀ r : ℝ, 0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      ∀ x u, u ∈ J → s < u → u ≤ s + δ * r ^ 2 →
      c.curvatureSq B.family.metric lambda x u ≤ 4 / (u - s)) := by
  obtain ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, hbound⟩ :=
    ProductCurve.exists_uniform_curvatureSq_bound_on_solution_interval B L₀ Θ₀ hL₀ hΘ₀
  refine ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, ?_, hbound⟩
  intro T haT hTb J hJ c hc hlen₀ htotal₀ s hs r hr hrr₀ hlen hsmall x u hu hsu htime
  have hsol : c.toProductCurve.IsSolutionOn B.family.metric 1 J :=
    (c.toProductCurve_isSolutionOn_iff B.family.metric 1 J).mpr hc
  have hlen₀' : c.toProductCurve.length B.family.metric 1 a ≤ L₀ := by
    rwa [c.toProductCurve_length]
  have htotal₀' : c.toProductCurve.totalCurvature B.family.metric 1 a ≤ Θ₀ := by
    rwa [c.toProductCurve_totalCurvature]
  have hlen' : r ≤ c.toProductCurve.length B.family.metric 1 s := by
    rwa [c.toProductCurve_length]
  have hsmall' : ∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
      c.toProductCurve.arcLength B.family.metric 1 p q s = r →
      c.toProductCurve.arcTotalCurvature B.family.metric 1 p q s ≤ δ := by
    simpa only [c.toProductCurve_arcLength, c.toProductCurve_arcTotalCurvature] using hsmall
  have hh := hbound 1 zero_lt_one T haT hTb J hJ c.toProductCurve hsol hlen₀' htotal₀'
    s hs r hr hrr₀ hlen' hsmall' x u hu hsu htime
  rwa [c.toProductCurve_curvatureSq] at hh

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductBernstein.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

theorem exists_uniform_curvatureDerivative_bound_of_curvatureSq_le_div
    (B : RicciBackground (I := I) (M := M) D a b) :
    ∃ C : ℝ, B.C ≤ C ∧ ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M,
      ∀ J : Set ℝ, UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      ∀ s u K : ℝ, s < u → Icc s u ⊆ Icc a b → Icc s u ⊆ J → 1 ≤ K → u - s ≤ 1 →
      (∀ x t, t ∈ Ioc s u → c.curvatureSq B.family.metric lambda x t ≤ K / (t - s)) →
      ∀ x, c.normSq B.family.metric lambda
        (c.iteratedDs B.family.metric lambda 1 (c.curvatureVector B.family.metric lambda)) x u ≤
        16 * (1 + 64 * (1 + C)) ^ 2 * (K / (u - s)) ^ 2 := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  obtain ⟨C, hC, _, _, hprod⟩ := B.exists_uniform_product_curvature_derivative_bounds A
  refine ⟨C, hC, ?_⟩
  intro lambda hlambda c J hJ hc s u K hsu hwindow hinterval hK hlen hk
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hBG⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hfamily, _, _, _, hBC⟩ := hBG lambda hlambda
  have hm : Bhat.family.metric = fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg (fun G => G.metric) hfamily
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Icc s u) := by
    rw [hm]
    exact (c.isSolutionOn_map A B.family.metric lambda hlambda hJ hc).mono hinterval
      (fun t ht => (uniqueDiffOn_Icc hsu t ht).uniqueMDiffWithinAt)
  have hsq (x t : ℝ) (ht : t ∈ Icc s u) :
      c.map.curvatureSq Bhat.family.metric x t = c.curvatureSq B.family.metric lambda x t := by
    rw [hm]
    exact c.map_curvatureSq_eq A B.family.metric lambda hlambda hc.smooth hc.immersed x t (hinterval ht)
  have hC' : Bhat.C ≤ C := hBC.trans_le hC
  have hDR (x t : ℝ) (ht : t ∈ Icc s u) :
      DifferentialGeometry.Tensor0SBundle.normSq0S (Bhat.family.metric t) (c.map.lift x t) 5
        (DifferentialGeometry.Tensor0SBundle.totalNabla0SFun 4 (Bhat.family.connection t) (Bhat.family.rm04 t) (c.map.lift x t)) ≤ C ^ 2 := by
    rw [hfamily]
    exact (hprod lambda hlambda t (hwindow ht) (c.map.lift x t)).1
  have hDDRic (x t : ℝ) (ht : t ∈ Icc s u) :
      DifferentialGeometry.Tensor0SBundle.normSq0S (Bhat.family.metric t) (c.map.lift x t) 4
        (DifferentialGeometry.Tensor0SBundle.totalNabla0SFun 3 (Bhat.family.connection t)
          (DifferentialGeometry.CheegerGromovCompactness.covStep (Bhat.family.metric t) 2 (Bhat.family.ricci t)) (c.map.lift x t)) ≤ C ^ 2 := by
    rw [hfamily]
    exact (hprod lambda hlambda t (hwindow ht) (c.map.lift x t)).2
  have hh := c.map.curvatureDerivative_bernstein_bound_of_curvatureSq_le_div Bhat hsu hwindow
    hsol C K hC' hK hlen (fun x t ht => by rw [hsq x t ⟨ht.1.le, ht.2⟩]; exact hk x t ht)
    hDR hDDRic
  intro x
  have htransport := c.map_iteratedDs_curvature_normSq A B.family.metric lambda hlambda
    hc.smooth hc.immersed x u (hinterval ⟨hsu.le, le_rfl⟩) 1
  have hresult := hh x
  rw [hm] at hresult
  change c.map.normSq _ (c.map.iteratedDs _ 1 (c.map.curvatureVector _)) x u ≤ _ at hresult
  rwa [htransport] at hresult

theorem exists_uniform_curvature_and_derivative_bounds
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ) (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    ∃ δ r₀ A₁ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < A₁ ∧
      ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M, ∀ J : Set ℝ,
      UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s u r : ℝ, a ≤ s → s < u → u ≤ b → Icc a u ⊆ J →
      0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s → u ≤ s + δ * r ^ 2 →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      ∀ x : ℝ, c.curvatureSq B.family.metric lambda x u ≤ 4 / (u - s) ∧
        c.normSq B.family.metric lambda
          (c.iteratedDs B.family.metric lambda 1 (c.curvatureVector B.family.metric lambda)) x u ≤
          A₁ / (u - s) ^ 2 := by
  obtain ⟨δ, r₀, hδ, hδ1, hr₀, hr₀1, hzero⟩ :=
    exists_uniform_curvatureSq_bound_of_small_arcTotalCurvature B L₀ Θ₀ hL₀ hΘ₀
  obtain ⟨C, hC, hderiv⟩ := exists_uniform_curvatureDerivative_bound_of_curvatureSq_le_div B
  have hC0 : 0 ≤ C := by
    have h0 := B.B₀_nonneg
    have h1 := B.B₁_nonneg
    have h2 := B.B₂_nonneg
    dsimp only [RicciBackground.C] at hC
    linarith only [hC, h0, h1, h2]
  refine ⟨δ, r₀, 256 * (1 + 64 * (1 + C)) ^ 2, hδ, hδ1, hr₀, hr₀1, by positivity, ?_⟩
  intro lambda hlambda c J hJ hc hlen₀ htotal₀ s u r has hsu hub hinterval hr hrr₀ hlen htime hsmall x
  have hk : ∀ y t, t ∈ Ioc s u → c.curvatureSq B.family.metric lambda y t ≤ 4 / (t - s) := by
    intro y t ht
    exact hzero lambda hlambda c J hJ hc hlen₀ htotal₀ s t r has ht.1 (ht.2.trans hub)
      ((Icc_subset_Icc le_rfl ht.2).trans hinterval) hr hrr₀ hlen (ht.2.trans htime) hsmall y
  have hsub : Icc s u ⊆ J := (Icc_subset_Icc has le_rfl).trans hinterval
  have htime1 : u - s ≤ 1 := by
    have hr1 := hrr₀.trans hr₀1
    have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    have hh := (mul_le_mul_of_nonneg_left hr2 hδ.le).trans (by simpa only [mul_one] using hδ1.le)
    linarith only [htime, hh]
  refine ⟨hk x u ⟨hsu, le_rfl⟩, ?_⟩
  have hh := hderiv lambda hlambda c J hJ hc s u 4 hsu (Icc_subset_Icc has hub) hsub
    (by norm_num) htime1 hk x
  exact hh.trans_eq (by rw [div_pow]; ring)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductBernstein.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductAllOrderDerivativeBernstein.lean ======
section


noncomputable section

open Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval)

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

private theorem exists_one_le_sq_bound {ι : Type*} [Finite ι] (A : ι → ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j, A j ≤ D ^ 2 := by
  obtain ⟨B, hB⟩ := (Set.finite_range A).bddAbove
  refine ⟨max 1 B, le_max_left _ _, fun j => ?_⟩
  exact (hB (Set.mem_range_self j)).trans ((le_max_right 1 B).trans
    (le_self_pow₀ (le_max_left 1 B) (by decide)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] {T : RealTimeInterval} {a b : ℝ}

theorem exists_uniform_iteratedDs_curvature_bounds
    (B : RicciBackground (I := I) (M := M) T a b) (L₀ Θ₀ : ℝ)
    (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    ∃ δ r₀ : ℝ, ∃ A : ℕ → ℝ,
      0 < δ ∧ δ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ (∀ m, 0 < A m) ∧
      ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M,
      ∀ J : Set ℝ, UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s u r : ℝ, a ≤ s → s < u → u ≤ b → Icc a u ⊆ J →
      0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s → u ≤ s + δ * r ^ 2 →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      ∀ (m : ℕ) (x : ℝ), c.normSq B.family.metric lambda
        (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x u ≤
        A m / (u - s) ^ (m + 1) := by
  obtain ⟨δ, r₀, A₁, hδ, hδ1, hr₀, hr₀1, hA₁, hbase⟩ :=
    exists_uniform_curvature_and_derivative_bounds B L₀ Θ₀ hL₀ hΘ₀
  let Good : ℕ → ℝ → Prop := fun m A =>
    ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M,
      ∀ J : Set ℝ, UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
      c.length B.family.metric lambda a ≤ L₀ → c.totalCurvature B.family.metric lambda a ≤ Θ₀ →
      ∀ s u r : ℝ, a ≤ s → s < u → u ≤ b → Icc a u ⊆ J →
      0 < r → r ≤ r₀ → r ≤ c.length B.family.metric lambda s → u ≤ s + δ * r ^ 2 →
      (∀ p q : ℝ, p ≤ q → q ≤ p + 1 → c.arcLength B.family.metric lambda p q s = r →
        c.arcTotalCurvature B.family.metric lambda p q s ≤ δ) →
      ∀ x : ℝ, c.normSq B.family.metric lambda
        (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x u ≤
        A / (u - s) ^ (m + 1)
  have horders : ∀ m : ℕ, ∃ A : ℝ, 0 < A ∧ Good m A := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm0 : m = 0
      · subst m
        refine ⟨4, by norm_num, ?_⟩
        intro lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x
        simpa [ProductCurve.iteratedDs, ProductCurve.curvatureSq] using (hbase lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x).1
      by_cases hm1 : m = 1
      · subst m
        refine ⟨A₁, hA₁, ?_⟩
        intro lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x
        exact (hbase lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x).2
      have hm2 : 2 ≤ m := by omega
      have hprev : ∀ j : Fin m, ∃ Aj : ℝ, 0 < Aj ∧ Good j Aj := by
        intro j
        exact ih j j.isLt
      choose Aj hAj hGood using hprev
      obtain ⟨D, hD, hAjD⟩ := exists_one_le_sq_bound Aj
      have hstep : ∃ Aout : ℝ, 0 < Aout ∧
          ∀ lambda : ℝ, 0 < lambda → ∀ c : ProductCurve M,
          ∀ J : Set ℝ, UniqueDiffOn ℝ J → c.IsSolutionOn B.family.metric lambda J →
          ∀ s u : ℝ, s < u → Icc s u ⊆ Icc a b → Icc s u ⊆ J → u - s ≤ 1 →
          (∀ x t, t ∈ Ioc s u → ∀ j ≤ m - 1,
            c.normSq B.family.metric lambda
              (c.iteratedDs B.family.metric lambda j (c.curvatureVector B.family.metric lambda)) x t ≤
              D ^ 2 / (t - s) ^ (j + 1)) →
          ∀ x, c.normSq B.family.metric lambda
            (c.iteratedDs B.family.metric lambda m (c.curvatureVector B.family.metric lambda)) x u ≤
            Aout / (u - s) ^ (m + 1) := by
        by_cases hm : m = 2
        · subst m
          exact exists_uniform_iteratedDs_two_curvature_bound_of_lower_derivative_bounds B hD
        · have hpred : 2 ≤ m - 1 := by omega
          have hsum : m - 1 + 1 = m := by omega
          have hsum' : m - 1 + 2 = m + 1 := by omega
          simpa only [hsum, hsum'] using
            exists_uniform_iteratedDs_curvature_bound_of_lower_derivative_bounds B hpred hD
      obtain ⟨Aout, hAout, hbound⟩ := hstep
      refine ⟨Aout, hAout, ?_⟩
      intro lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x
      have hjets : ∀ y t, t ∈ Ioc s u → ∀ j ≤ m - 1,
          c.normSq B.family.metric lambda
            (c.iteratedDs B.family.metric lambda j (c.curvatureVector B.family.metric lambda)) y t ≤
            D ^ 2 / (t - s) ^ (j + 1) := by
        intro y t ht j hj
        have hjm : j < m := by omega
        let jj : Fin m := ⟨j, hjm⟩
        have hgj := hGood jj lambda hlambda c J hJ hc hlen htot s t r has ht.1 (ht.2.trans hub)
          ((Icc_subset_Icc le_rfl ht.2).trans hI) hr hrr hlenr (ht.2.trans htime) hsmall y
        have hAjbound := hAjD jj
        exact hgj.trans (div_le_div_of_nonneg_right hAjbound (pow_nonneg (sub_nonneg.mpr ht.1.le) _))
      have htime1 : u - s ≤ 1 := by
        have hr1 := hrr.trans hr₀1
        have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
        have hh := (mul_le_mul_of_nonneg_left hr2 hδ.le).trans (by simpa only [mul_one] using hδ1.le)
        linarith only [htime, hh]
      exact hbound lambda hlambda c J hJ hc s u hsu (Icc_subset_Icc has hub)
        ((Icc_subset_Icc has le_rfl).trans hI) htime1 hjets x
  choose A hA hGood using horders
  refine ⟨δ, r₀, A, hδ, hδ1, hr₀, hr₀1, hA, ?_⟩
  intro lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall m x
  exact hGood m lambda hlambda c J hJ hc hlen htot s u r has hsu hub hI hr hrr hlenr htime hsmall x

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductAllOrderDerivativeBernstein.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveRegularityInput.lean ======
section


noncomputable section
open Manifold Set
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval)
open scoped Manifold ContDiff
private theorem inverse_time_power_eq (A t s : ℝ) (m : ℕ) :
    A / (t - s) ^ (m + 1) = A * (t - s) ^ (-((m : ℤ) + 1)) := by
  rw [zpow_neg, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast, div_eq_mul_inv]

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [CompactSpace M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

theorem nonempty_curveShorteningRegularityInput
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ)
    (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    Nonempty (CurveShorteningRegularityInput B L₀ Θ₀) := by
  obtain ⟨δ, r₀, A, hδ, hδ1, hr₀, hr₀1, hA, hprod⟩ :=
    ProductCurve.exists_uniform_iteratedDs_curvature_bounds B L₀ Θ₀ hL₀ hΘ₀
  refine ⟨⟨δ, r₀, A, hδ, hδ1, hr₀, hr₀1, hA, ?_, ?_⟩⟩
  · intro T hT hTb J hJ c hc hlen hcurv tstar htstar r hr hrr₀ hlenr harc m x t htJ hts htime
    have huniq : UniqueDiffOn ℝ J := by
      rcases hJ with rfl | rfl
      · exact uniqueDiffOn_Ico a T
      · exact uniqueDiffOn_Icc hT
    have hub : t ≤ b := by
      rcases hJ with rfl | rfl
      · exact htJ.2.le.trans hTb
      · exact htJ.2.trans hTb
    have hsub : Icc a t ⊆ J := by
      rcases hJ with rfl | rfl
      · intro v hv
        exact ⟨hv.1, hv.2.trans_lt htJ.2⟩
      · exact Icc_subset_Icc le_rfl htJ.2
    have hprod_est := hprod 1 zero_lt_one c.toProductCurve J huniq
      ((c.toProductCurve_isSolutionOn_iff B.family.metric 1 J).mpr hc)
      (by simpa using hlen) (by simpa using hcurv)
      tstar t r htstar.1 hts hub hsub hr hrr₀ (by simpa using hlenr)
      htime (by simpa only [c.toProductCurve_arcLength,
        c.toProductCurve_arcTotalCurvature] using harc) m x
    rw [c.toProductCurve_curvatureVector, c.toProductCurve_iteratedDs,
      c.toProductCurve_normSq] at hprod_est
    rw [← inverse_time_power_eq]
    exact hprod_est
  · intro lambda hlambda _ T hT hTb J hJ c hc hlen hcurv tstar htstar r hr hrr₀ hlenr harc m x t htJ hts htime
    have huniq : UniqueDiffOn ℝ J := by
      rcases hJ with rfl | rfl
      · exact uniqueDiffOn_Ico a T
      · exact uniqueDiffOn_Icc hT
    have hub : t ≤ b := by
      rcases hJ with rfl | rfl
      · exact htJ.2.le.trans hTb
      · exact htJ.2.trans hTb
    have hsub : Icc a t ⊆ J := by
      rcases hJ with rfl | rfl
      · intro v hv
        exact ⟨hv.1, hv.2.trans_lt htJ.2⟩
      · exact Icc_subset_Icc le_rfl htJ.2
    rw [← inverse_time_power_eq]
    exact hprod lambda hlambda c J huniq hc hlen hcurv tstar t r
      htstar.1 hts hub hsub hr hrr₀ hlenr htime harc m x

def curveShorteningRegularityInput
    (B : RicciBackground (I := I) (M := M) D a b) (L₀ Θ₀ : ℝ)
    (hL₀ : 0 ≤ L₀) (hΘ₀ : 0 ≤ Θ₀) :
    CurveShorteningRegularityInput B L₀ Θ₀ :=
  Classical.choice (nonempty_curveShorteningRegularityInput B L₀ Θ₀ hL₀ hΘ₀)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveRegularityInput.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureDerivativeBounds.lean ======
section


noncomputable section

open Manifold Set MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature (RealTimeInterval)

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem arcTotalCurvature_le_mul_arcLength_of_curvature_le [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    {p q t K : ℝ} (hpq : p ≤ q) (ht : t ∈ J)
    (hK : ∀ x ∈ Icc p q, c.curvature g x t ≤ K) :
    c.arcTotalCurvature g p q t ≤ K * c.arcLength g p q t := by
  have hspd : Continuous fun x => c.speed g x t :=
    (c.speed_contDiff g J hc hi t ht).continuous
  have hcurv : Continuous fun x => c.curvature g x t :=
    Real.continuous_sqrt.comp (c.curvatureSq_contDiff g J hc hi t ht).continuous
  have hmono := intervalIntegral.integral_mono_on hpq
    ((hcurv.mul hspd).intervalIntegrable (μ := volume) p q)
    ((continuous_const.mul hspd).intervalIntegrable (μ := volume) p q)
    (fun x hx => mul_le_mul_of_nonneg_right (hK x hx) (c.speed_nonneg g x t))
  change (∫ x in p..q, c.curvature g x t * c.speed g x t) ≤
    ∫ x in p..q, K * c.speed g x t at hmono
  simpa only [arcTotalCurvature, arcLength, intervalIntegral.integral_const_mul] using hmono

variable [T2Space M] [CompactSpace M] [I.Boundaryless]
variable {D : RealTimeInterval} {a b : ℝ}

theorem exists_iteratedDs_curvature_bounds_on_Ico_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∃ A : ℕ → ℝ, (∀ m, 0 < A m) ∧ ∀ m x t, t ∈ Ico s T →
      c.normSq B.family.metric
        (c.iteratedDs B.family.metric m (c.curvatureVector B.family.metric)) x t ≤ A m := by
  let L := c.length B.family.metric a
  have hL : 0 < L := c.length_pos_of_immersed B.family.metric hc.smooth hc.immersed ⟨le_rfl, haT⟩
  let K₁ := max K 0
  have hK₁ : 0 ≤ K₁ := le_max_right _ _
  have hcurv' : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K₁ :=
    fun x t ht => (hcurv x t ht).trans (le_max_left _ _)
  have htotal : c.totalCurvature B.family.metric a ≤ K₁ * L :=
    c.totalCurvature_le_mul_length_of_curvature_le B.family.metric hc.smooth hc.immersed
      ⟨le_rfl, haT⟩ (fun x => hcurv' x a ⟨le_rfl, haT⟩)
  let R := curveShorteningRegularityInput B L (K₁ * L) hL.le (mul_nonneg hK₁ hL.le)
  obtain ⟨ell, hell, hellbound⟩ := c.exists_length_lower_bound_of_curvature_le_Ico B haT hTb hc hcurv'
  let r := min R.radius (min ell (R.delta / (K₁ + 1)))
  have hr : 0 < r := lt_min R.radius_pos (lt_min hell (div_pos R.delta_pos (by linarith)))
  have hrr : r ≤ R.radius := min_le_left _ _
  have hrell : r ≤ ell := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r ≤ R.delta / (K₁ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hKr : K₁ * r ≤ R.delta := by
    have hh := (le_div_iff₀ (by linarith : 0 < K₁ + 1)).mp hrδ
    nlinarith
  let d := min (R.delta * r ^ 2) ((s - a) / 2)
  have hd : 0 < d := lt_min (mul_pos R.delta_pos (pow_pos hr 2)) (half_pos (sub_pos.mpr has))
  have hdreg : d ≤ R.delta * r ^ 2 := min_le_left _ _
  have hds : d ≤ (s - a) / 2 := min_le_right _ _
  refine ⟨fun m => R.coefficient m * d ^ (-((m : ℤ) + 1)),
    fun m => mul_pos (R.coefficient_pos m) (zpow_pos hd _), ?_⟩
  intro m x t ht
  have htJ : t ∈ Ico a T := ⟨has.le.trans ht.1, ht.2⟩
  have hstart : t - d ∈ Ico a T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have harc : ∀ p q : ℝ, p ≤ q → q ≤ p + 1 →
      c.arcLength B.family.metric p q (t - d) = r →
      c.arcTotalCurvature B.family.metric p q (t - d) ≤ R.delta := by
    intro p q hpq _ hlen
    have hb := c.arcTotalCurvature_le_mul_arcLength_of_curvature_le B.family.metric hc.smooth hc.immersed
      hpq hstart (fun x _ => hcurv' x (t - d) hstart)
    rw [hlen] at hb
    exact hb.trans hKr
  have hh := R.curve T haT hTb (Ico a T) (Or.inl rfl) c hc le_rfl htotal
    (t - d) hstart r hr hrr (hrell.trans (hellbound (t - d) hstart)) harc m x t htJ
    (by linarith) (by linarith)
  simpa only [sub_sub_cancel] using hh

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/CurvatureDerivativeBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ArcLengthBounds.lean ======
section


open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_iteratedDs_unitTangent_bounds_of_curvature_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hi : c.ImmersedOn (I := I) J)
    (hbound : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m (c.curvatureVector g)) x t) ≤ C) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m (c.unitTangent g)) x t) ≤ C := by
  intro m
  cases m with
  | zero =>
    refine ⟨1, fun x t ht => ?_⟩
    simp only [iteratedDs, Function.iterate_zero, id_eq, normSq,
      c.unitTangent_inner_self g hi x t ht, Real.sqrt_one, le_refl]
  | succ m =>
    obtain ⟨C, hC⟩ := hbound m
    refine ⟨C, fun x t ht => ?_⟩
    rw [c.iteratedDs_unitTangent_succ g m]
    exact hC x t ht

variable [T2Space M] [I.Boundaryless]

theorem exists_iterated_ds_inner_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (V W : c.Field (I := I))
    (hV : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c.lift x t, V x t⟩ : TangentBundle I M)))
    (hW : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c.lift x t, W x t⟩ : TangentBundle I M)))
    (hVB : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m V) x t) ≤ C)
    (hWB : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m W) x t) ≤ C) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      |(c.ds g)^[m] (fun y τ => (g τ).inner (c.lift y τ) (V y τ) (W y τ)) x t| ≤ C := by
  classical
  choose A hA using hVB
  choose B hB using hWB
  intro m
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * A i * B (m - i), ?_⟩
  intro x t ht
  rw [c.iterated_ds_inner g hc hi V W t ht (hV t ht) (hW t ht) m x]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi'
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hinner := abs_inner_le_sqrt_mul_sqrt (g t) (c.lift x t)
    (c.iteratedDs g i V x t) (c.iteratedDs g (m - i) W x t)
  have hprod : Real.sqrt (c.normSq g (c.iteratedDs g i V) x t) *
      Real.sqrt (c.normSq g (c.iteratedDs g (m - i) W) x t) ≤ A i * B (m - i) :=
    mul_le_mul (hA i x t ht) (hB (m - i) x t ht) (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans (hA i x t ht))
  exact (mul_le_mul_of_nonneg_left (hinner.trans hprod) (Nat.cast_nonneg _)).trans_eq
    (mul_assoc _ _ _).symm


theorem exists_iterated_ds_curvatureSq_bounds
    (g : ℝ → SmoothRiemannianMetric I M) (c : CurveMap M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (hbound : ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J →
      Real.sqrt (c.normSq g (c.iteratedDs g m (c.curvatureVector g)) x t) ≤ C) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ J → |(c.ds g)^[m] (c.curvatureSq g) x t| ≤ C := by
  exact c.exists_iterated_ds_inner_bounds g hc hi (c.curvatureVector g) (c.curvatureVector g)
    (fun t ht => c.curvatureVector_contMDiff g J hc hi t ht)
    (fun t ht => c.curvatureVector_contMDiff g J hc hi t ht) hbound hbound

variable [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}

theorem exists_iteratedDs_unitTangent_bounds_on_Ico_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ Ico s T →
      Real.sqrt (c.normSq B.family.metric
        (c.iteratedDs B.family.metric m (c.unitTangent B.family.metric)) x t) ≤ C := by
  obtain ⟨A, hA, hbound⟩ := c.exists_iteratedDs_curvature_bounds_on_Ico_of_curvature_le
    B haT hTb hc hcurv s has
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  exact c.exists_iteratedDs_unitTangent_bounds_of_curvature_bounds B.family.metric
    (fun x t ht => hc.immersed x t (hsub ht)) (fun m =>
      ⟨Real.sqrt (A m), fun x t ht => Real.sqrt_le_sqrt (hbound m x t ht)⟩)

theorem exists_iterated_ds_curvatureSq_bounds_on_Ico_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ Ico s T →
      |(c.ds B.family.metric)^[m] (c.curvatureSq B.family.metric) x t| ≤ C := by
  obtain ⟨A, hA, hbound⟩ := c.exists_iteratedDs_curvature_bounds_on_Ico_of_curvature_le
    B haT hTb hc hcurv s has
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  exact c.exists_iterated_ds_curvatureSq_bounds B.family.metric
    (hc.smooth.mono (prod_mono_right hsub))
    (fun x t ht => hc.immersed x t (hsub ht)) (fun m =>
      ⟨Real.sqrt (A m), fun x t ht => Real.sqrt_le_sqrt (hbound m x t ht)⟩)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ArcLengthBounds.lean ======
