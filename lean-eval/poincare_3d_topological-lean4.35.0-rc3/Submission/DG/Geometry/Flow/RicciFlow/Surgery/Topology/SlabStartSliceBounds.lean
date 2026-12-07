-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/DerivativeBoundExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabStartSliceBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SliverForwardComparison
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Flow.RicciFlow.Solution.ChartCurvatureRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.ScalarDerivativeBounds
import Submission.DG.Geometry.Flow.RicciFlow.Uniqueness.Forward.Data.UniformBounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/DerivativeBoundExtension.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

private theorem exists_forall_Ico_of_eventually {Q : ℝ → P.Carrier → Prop} {t₀ : ℝ}
    (hts : t₀ < s) (hQ : ∀ y, ∀ᶠ z in 𝓝[Ici t₀ ×ˢ univ] (t₀, y), Q z.1 z.2) :
    ∃ η : ℝ, 0 < η ∧ t₀ + η < s ∧ ∀ t ∈ Ico t₀ (t₀ + η), ∀ y, Q t y := by
  have hQ' : ∀ y ∈ (univ : Set P.Carrier),
      ∀ᶠ z : ℝ × P.Carrier in 𝓝 (t₀, y), t₀ ≤ z.1 → Q z.1 z.2 := by
    intro y _
    filter_upwards [eventually_nhdsWithin_iff.mp (hQ y)] with z hz hz₁
    exact hz ⟨hz₁, mem_univ _⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t x => t₀ ≤ t → Q t x) hQ')
  refine ⟨min (ε / 2) ((s - t₀) / 2), lt_min (half_pos hε) (by linarith),
    by linarith [min_le_right (ε / 2) ((s - t₀) / 2)], fun t ht y => ?_⟩
  have hdist : dist t t₀ < ε := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2, min_le_left (ε / 2) ((s - t₀) / 2)]
  exact hball hdist y (mem_univ y) ht.1

theorem derivWithin_Ici_scalar_eq_Iic {t : ℝ} (ht : t ∈ Ioo a s) (x : P.Carrier) :
    derivWithin (fun v => G.flow.scalar v x) (Ici t) t =
      derivWithin (fun v => G.flow.scalar v x) (Iic t) t := by
  have hd := (G.equation.scalarTime
    (show t ∈ (RealTimeInterval.closedOpen a s G.lt).carrier from ⟨ht.1.le, ht.2⟩)
    Subset.rfl x).differentiableAt
    ((RealTimeInterval.closedOpen a s G.lt).regular_mem_nhds ht)
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici t), hd.derivWithin (uniqueDiffWithinAt_Iic t)]

private theorem scalar_continuousWithinAt_Ici {t₀ : ℝ} (ht₀ : t₀ ∈ Ico a s) (y : P.Carrier) :
    ContinuousWithinAt (fun z : ℝ × P.Carrier => G.flow.scalar z.1 z.2) (Ici t₀ ×ˢ univ)
      (t₀, y) := by
  refine (G.equation.scalarCont (t₀, y) ⟨ht₀, mem_univ y⟩).mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.mpr ⟨Iio s ×ˢ univ, isOpen_Iio.prod isOpen_univ,
    ⟨ht₀.2, mem_univ y⟩, fun z hz => ⟨⟨ht₀.1.trans hz.2.1, hz.1.1⟩, mem_univ _⟩⟩

private theorem derivWithin_Ici_continuousAt {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a s) (y : P.Carrier) :
    ContinuousAt (fun z : ℝ × P.Carrier =>
      derivWithin (fun v => G.flow.scalar v z.2) (Ici z.1) z.1) (t₀, y) := by
  have hc := (G.flow.scalar_time_derivWithin_Iic_continuousOn G.equation).continuousAt
    (((RealTimeInterval.closedOpen a s G.lt).regular_isOpen.prod isOpen_univ).mem_nhds
      (show (t₀, y) ∈ (RealTimeInterval.closedOpen a s G.lt).regular ×ˢ univ from
        ⟨ht₀, mem_univ y⟩))
  refine hc.congr ?_
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show (t₀, y) ∈ Ioo a s ×ˢ (univ : Set P.Carrier) from ⟨ht₀, mem_univ y⟩)] with z hz
  exact (G.derivWithin_Ici_scalar_eq_Iic hz.1 z.2).symm

theorem exists_derivativeBoundBefore_extend_of_slice {C : ℝ≥0} {q t₀ : ℝ} (hC : 0 < C)
    (hq : 0 < q) (ht₀ : t₀ ∈ Ico a s)
    (hreg : t₀ = a → ∀ y : P.Carrier, ContinuousWithinAt (fun z : ℝ × P.Carrier =>
      derivWithin (fun v => G.flow.scalar v z.2) (Ici z.1) z.1) (Ici a ×ˢ univ) (a, y))
    (hstart : t₀ = a → ∀ y : P.Carrier, q < G.flow.scalar a y →
      |derivWithin (fun v => G.flow.scalar v y) (Ici a) a| ≤ C * G.flow.scalar a y ^ 2)
    (h : G.DerivativeBoundBefore C q t₀) :
    ∃ η : ℝ, 0 < η ∧ t₀ + η < s ∧ G.DerivativeBoundBefore (2 * C) (2 * q) (t₀ + η) := by
  have hC' : (0 : ℝ) < C := hC
  have hD : ∀ y : P.Carrier, ContinuousWithinAt (fun z : ℝ × P.Carrier =>
      derivWithin (fun v => G.flow.scalar v z.2) (Ici z.1) z.1) (Ici t₀ ×ˢ univ) (t₀, y) := by
    intro y
    rcases ht₀.1.eq_or_lt with hat₀ | hat₀
    · subst hat₀
      exact hreg rfl y
    · exact (G.derivWithin_Ici_continuousAt ⟨hat₀, ht₀.2⟩ y).continuousWithinAt
  have hslice : ∀ y : P.Carrier, q < G.flow.scalar t₀ y →
      |derivWithin (fun v => G.flow.scalar v y) (Ici t₀) t₀| ≤ C * G.flow.scalar t₀ y ^ 2 := by
    intro y hy
    rcases ht₀.1.eq_or_lt with hat₀ | hat₀
    · subst hat₀
      exact hstart rfl y hy
    · rw [G.derivWithin_Ici_scalar_eq_Iic ⟨hat₀, ht₀.2⟩ y]
      exact G.abs_derivWithin_scalar_le_of_forall_Ioo ⟨hat₀, ht₀.2⟩ y
        (fun t ht hqt => h y t ht hqt) hy
  obtain ⟨η, hη, hηs, hgood⟩ := exists_forall_Ico_of_eventually (P := P)
    (Q := fun t x => 2 * q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Ici t) t| ≤ 2 * C * G.flow.scalar t x ^ 2)
    ht₀.2 (fun y => by
      have hR := G.scalar_continuousWithinAt_Ici ht₀ y
      rcases lt_or_ge q (G.flow.scalar t₀ y) with hy | hy
      · have hF : ContinuousWithinAt (fun z : ℝ × P.Carrier =>
            |derivWithin (fun v => G.flow.scalar v z.2) (Ici z.1) z.1| -
              2 * C * G.flow.scalar z.1 z.2 ^ 2) (Ici t₀ ×ˢ univ) (t₀, y) :=
          (hD y).abs.sub (continuousWithinAt_const.mul (hR.pow 2))
        have hneg : |derivWithin (fun v => G.flow.scalar v y) (Ici t₀) t₀| -
            2 * C * G.flow.scalar t₀ y ^ 2 < 0 := by
          have hpos : 0 < G.flow.scalar t₀ y ^ 2 := pow_pos (hq.trans hy) 2
          nlinarith [hslice y hy]
        filter_upwards [hF.eventually (gt_mem_nhds hneg)] with z hz _
        linarith
      · filter_upwards [hR.eventually (gt_mem_nhds (show G.flow.scalar t₀ y < 2 * q by
          linarith))] with z hz hz'
        exact absurd hz' (not_lt.mpr hz.le))
  refine ⟨η, hη, hηs, fun y t ht hR => ?_⟩
  push_cast
  have hts : t < s := ht.2.trans hηs
  rcases lt_or_ge t t₀ with htt | htt
  · have hb := h y t ⟨ht.1, htt⟩ (by linarith)
    have hsq : 0 ≤ G.flow.scalar t y ^ 2 := sq_nonneg _
    nlinarith
  · rw [← G.derivWithin_Ici_scalar_eq_Iic ⟨ht.1, hts⟩ y]
    exact hgood t ⟨htt, ht.2⟩ y hR

theorem exists_derivativeBoundBefore_extend {C : ℝ≥0} {q t₀ : ℝ} (hC : 0 < C) (hq : 0 < q)
    (ht₀ : t₀ ∈ Ioo a s) (h : G.DerivativeBoundBefore C q t₀) :
    ∃ η : ℝ, 0 < η ∧ t₀ + η < s ∧ G.DerivativeBoundBefore (2 * C) (2 * q) (t₀ + η) :=
  G.exists_derivativeBoundBefore_extend_of_slice hC hq ⟨ht₀.1.le, ht₀.2⟩
    (fun h' => absurd h' ht₀.1.ne') (fun h' => absurd h' ht₀.1.ne') h

theorem scalarDifferential_eq_inner_gradientFun (t : ℝ) (x : P.Carrier)
    (v : TangentSpace ThreeModel x) :
    Perelman.CanonicalNeighborhood.scalarDifferential G.flow t x v =
      (G.flow.base.metric t).inner x
        (gradientFun (G.flow.base.metric t) (G.flow.scalar t) x) v := by
  rw [inner_gradientFun]
  rfl

theorem inner_gradientFun_scalar_le_sq_of_abs_scalarDifferential_le {t K : ℝ} (x : P.Carrier)
    (hK : 0 ≤ K)
    (h : ∀ v : TangentSpace ThreeModel x,
      |Perelman.CanonicalNeighborhood.scalarDifferential G.flow t x v| ≤
        K * Real.sqrt ((G.flow.base.metric t).inner x v v)) :
    (G.flow.base.metric t).inner x (gradientFun (G.flow.base.metric t) (G.flow.scalar t) x)
      (gradientFun (G.flow.base.metric t) (G.flow.scalar t) x) ≤ K ^ 2 := by
  set w := gradientFun (G.flow.base.metric t) (G.flow.scalar t) x
  have hw := h w
  rw [G.scalarDifferential_eq_inner_gradientFun] at hw
  have hn := metric_inner_self_nonneg (G.flow.base.metric t) x w
  rw [abs_of_nonneg hn] at hw
  have hs := Real.sq_sqrt hn
  have hr := Real.sqrt_nonneg ((G.flow.base.metric t).inner x w w)
  have hle : Real.sqrt ((G.flow.base.metric t).inner x w w) ≤ K := by
    by_contra hlt
    nlinarith
  nlinarith

theorem abs_scalarDifferential_le_of_inner_gradientFun_le_sq {t K : ℝ} (x : P.Carrier)
    (hK : 0 ≤ K)
    (h : (G.flow.base.metric t).inner x
      (gradientFun (G.flow.base.metric t) (G.flow.scalar t) x)
      (gradientFun (G.flow.base.metric t) (G.flow.scalar t) x) ≤ K ^ 2)
    (v : TangentSpace ThreeModel x) :
    |Perelman.CanonicalNeighborhood.scalarDifferential G.flow t x v| ≤
      K * Real.sqrt ((G.flow.base.metric t).inner x v v) := by
  rw [G.scalarDifferential_eq_inner_gradientFun]
  refine (DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    _ x _ v).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc Real.sqrt _ ≤ Real.sqrt (K ^ 2) := Real.sqrt_le_sqrt h
    _ = K := Real.sqrt_sq hK

private theorem gradient_normSq_continuousAt {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a s) (y : P.Carrier) :
    ContinuousAt (fun z : ℝ × P.Carrier => (G.flow.base.metric z.1).inner z.2
      (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)
      (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)) (t₀, y) :=
  (G.flow.scalar_gradient_norm_sq_contMDiffOn G.equation).continuousOn.continuousAt
    (((RealTimeInterval.closedOpen a s G.lt).regular_isOpen.prod isOpen_univ).mem_nhds
      (show (t₀, y) ∈ (RealTimeInterval.closedOpen a s G.lt).regular ×ˢ univ from
        ⟨ht₀, mem_univ y⟩))

theorem exists_gradientBoundBefore_extend_of_slice {C : ℝ≥0} {q t₀ : ℝ} (hC : 0 < C)
    (hq : 0 < q) (ht₀ : t₀ ∈ Ico a s)
    (hreg : t₀ = a → ∀ y : P.Carrier, ContinuousWithinAt (fun z : ℝ × P.Carrier =>
      (G.flow.base.metric z.1).inner z.2
        (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)
        (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)) (Ici a ×ˢ univ) (a, y))
    (hstart : t₀ = a → ∀ y : P.Carrier, q < G.flow.scalar a y →
      ∀ v : TangentSpace ThreeModel y,
        |Perelman.CanonicalNeighborhood.scalarDifferential G.flow a y v| ≤
          C * G.flow.scalar a y * Real.sqrt (G.flow.scalar a y) *
            Real.sqrt ((G.flow.base.metric a).inner y v v))
    (h : G.GradientBoundBefore C q t₀) :
    ∃ η : ℝ, 0 < η ∧ t₀ + η < s ∧ G.GradientBoundBefore (2 * C) (2 * q) (t₀ + η) := by
  have hC' : (0 : ℝ) < C := hC
  have hD : ∀ y : P.Carrier, ContinuousWithinAt (fun z : ℝ × P.Carrier =>
      (G.flow.base.metric z.1).inner z.2
        (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)
        (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2))
      (Ici t₀ ×ˢ univ) (t₀, y) := by
    intro y
    rcases ht₀.1.eq_or_lt with hat₀ | hat₀
    · subst hat₀
      exact hreg rfl y
    · exact (G.gradient_normSq_continuousAt ⟨hat₀, ht₀.2⟩ y).continuousWithinAt
  obtain ⟨η, hη, hηs, hgood⟩ := exists_forall_Ico_of_eventually (P := P)
    (Q := fun t x => 2 * q < G.flow.scalar t x →
      (G.flow.base.metric t).inner x (gradientFun (G.flow.base.metric t) (G.flow.scalar t) x)
        (gradientFun (G.flow.base.metric t) (G.flow.scalar t) x) ≤
        (2 * C * G.flow.scalar t x * Real.sqrt (G.flow.scalar t x)) ^ 2)
    ht₀.2 (fun y => by
      have hR := G.scalar_continuousWithinAt_Ici ht₀ y
      rcases lt_or_ge q (G.flow.scalar t₀ y) with hy | hy
      · have hF : ContinuousWithinAt (fun z : ℝ × P.Carrier =>
            (G.flow.base.metric z.1).inner z.2
              (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)
              (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2) -
            (2 * C * G.flow.scalar z.1 z.2 * Real.sqrt (G.flow.scalar z.1 z.2)) ^ 2)
            (Ici t₀ ×ˢ univ) (t₀, y) :=
          (hD y).sub (((continuousWithinAt_const.mul hR).mul hR.sqrt).pow 2)
        have hRpos : 0 < G.flow.scalar t₀ y := hq.trans hy
        have hK : 0 < (C : ℝ) * G.flow.scalar t₀ y * Real.sqrt (G.flow.scalar t₀ y) := by
          have := Real.sqrt_pos.mpr hRpos
          positivity
        have hsl := G.inner_gradientFun_scalar_le_sq_of_abs_scalarDifferential_le y hK.le
          (G.abs_scalarDifferential_le_at_slice ht₀
            (fun t ht x hx v => h x t ht hx v) hstart y hy)
        have hneg : (G.flow.base.metric t₀).inner y
            (gradientFun (G.flow.base.metric t₀) (G.flow.scalar t₀) y)
            (gradientFun (G.flow.base.metric t₀) (G.flow.scalar t₀) y) -
            (2 * C * G.flow.scalar t₀ y * Real.sqrt (G.flow.scalar t₀ y)) ^ 2 < 0 := by
          nlinarith
        filter_upwards [hF.eventually (gt_mem_nhds hneg)] with z hz _
        linarith
      · filter_upwards [hR.eventually (gt_mem_nhds (show G.flow.scalar t₀ y < 2 * q by
          linarith))] with z hz hz'
        exact absurd hz' (not_lt.mpr hz.le))
  refine ⟨η, hη, hηs, fun y t ht hR v => ?_⟩
  push_cast
  have hRpos : 0 < G.flow.scalar t y := by linarith
  have hsq := Real.sqrt_nonneg (G.flow.scalar t y)
  have hsv := Real.sqrt_nonneg ((G.flow.base.metric t).inner y v v)
  rcases lt_or_ge t t₀ with htt | htt
  · have hb := h y t ⟨ht.1, htt⟩ (by linarith) v
    have hm : 0 ≤ (C : ℝ) * G.flow.scalar t y * Real.sqrt (G.flow.scalar t y) *
        Real.sqrt ((G.flow.base.metric t).inner y v v) := by positivity
    linarith
  · exact G.abs_scalarDifferential_le_of_inner_gradientFun_le_sq y (by positivity)
      (hgood t ⟨htt, ht.2⟩ y hR) v

theorem exists_gradientBoundBefore_extend {C : ℝ≥0} {q t₀ : ℝ} (hC : 0 < C) (hq : 0 < q)
    (ht₀ : t₀ ∈ Ioo a s) (h : G.GradientBoundBefore C q t₀) :
    ∃ η : ℝ, 0 < η ∧ t₀ + η < s ∧ G.GradientBoundBefore (2 * C) (2 * q) (t₀ + η) :=
  G.exists_gradientBoundBefore_extend_of_slice hC hq ⟨ht₀.1.le, ht₀.2⟩
    (fun h' => absurd h' ht₀.1.ne') (fun h' => absurd h' ht₀.1.ne') h

theorem exists_derivative_gradientBoundBefore_extend {Ctime Cgrad : ℝ≥0} {q t₀ : ℝ}
    (hCt : 0 < Ctime) (hCg : 0 < Cgrad) (hq : 0 < q) (ht₀ : t₀ ∈ Ioo a s)
    (hder : G.DerivativeBoundBefore Ctime q t₀) (hgrad : G.GradientBoundBefore Cgrad q t₀) :
    ∃ η : ℝ, 0 < η ∧ t₀ + η < s ∧ ∀ t, t < t₀ + η →
      G.DerivativeBoundBefore (2 * Ctime) (2 * q) t ∧
        G.GradientBoundBefore (2 * Cgrad) (2 * q) t := by
  obtain ⟨η₁, hη₁, hs₁, h₁⟩ := G.exists_derivativeBoundBefore_extend hCt hq ht₀ hder
  obtain ⟨η₂, hη₂, -, h₂⟩ := G.exists_gradientBoundBefore_extend hCg hq ht₀ hgrad
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, by linarith [min_le_left η₁ η₂], fun t ht => ⟨?_, ?_⟩⟩
  · exact G.derivativeBoundBefore_mono (by linarith [min_le_left η₁ η₂]) h₁
  · exact G.gradientBoundBefore_mono (by linarith [min_le_right η₁ η₂]) h₂

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/DerivativeBoundExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabStartSliceBounds.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

private theorem derivWithin_Ici_eq_fderivWithin {F : ℝ × ThreeSpace → ℝ} {T : Set ℝ}
    {W : Set ThreeSpace} (hF : ContDiffOn ℝ ∞ F (T ×ˢ W)) {t : ℝ} {e : ThreeSpace}
    (ht : t ∈ T) (he : e ∈ W) (hT : T ∈ 𝓝[≥] t) :
    derivWithin (fun v => F (v, e)) (Ici t) t = fderivWithin ℝ F (T ×ˢ W) (t, e) (1, 0) := by
  have hd : HasFDerivWithinAt F (fderivWithin ℝ F (T ×ˢ W) (t, e)) (T ×ˢ W) (t, e) :=
    ((hF.differentiableOn (by simp)) _ ⟨ht, he⟩).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun v : ℝ => (v, e)) ((1 : ℝ), (0 : ThreeSpace)) T t :=
    (hasDerivWithinAt_id t T).prodMk (hasDerivWithinAt_const t T e)
  have hcomp := hd.comp_hasDerivWithinAt t hc
    (show MapsTo (fun v : ℝ => (v, e)) T (T ×ˢ W) from fun v hv => ⟨hv, he⟩)
  exact (hcomp.mono_of_mem_nhdsWithin hT).derivWithin (uniqueDiffWithinAt_Ici t)

theorem chartGramFamilySmoothWithinOn_Ico (p : P.Carrier) :
    chartGramFamilySmoothWithinOn (I := ThreeModel) G.flow.base.metric p (Ico a s) :=
  G.flow.chartGramFamilySmoothWithinOn_of_jointContMDiffOn G.smoothUpTo.jointContMDiffOn p

theorem continuousWithinAt_derivWithin_Ici_scalar_at_start (y : P.Carrier) :
    ContinuousWithinAt (fun z : ℝ × P.Carrier =>
      derivWithin (fun v => G.flow.scalar v z.2) (Ici z.1) z.1) (Ici a ×ˢ univ) (a, y) := by
  set φ := extChartAt ThreeModel y with hφ
  set W := interior φ.target with hWdef
  let F : ℝ × ThreeSpace → ℝ := fun z =>
    DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := ThreeModel) y
      (metricScalarAt (G.flow.base.metric z.1)) z.2
  have hF : ContDiffOn ℝ ∞ F (Ico a s ×ˢ W) :=
    scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn _ y
      (G.chartGramFamilySmoothWithinOn_Ico y)
  have hW : W = φ.target := (isOpen_extChartAt_target y).interior_eq
  have huniq : UniqueDiffOn ℝ (Ico a s ×ˢ W) :=
    (uniqueDiffOn_Ico a s).prod isOpen_interior.uniqueDiffOn
  have hcont : ContinuousOn (fun z => fderivWithin ℝ F (Ico a s ×ˢ W) z ((1 : ℝ), (0 : ThreeSpace)))
      (Ico a s ×ˢ W) :=
    (hF.continuousOn_fderivWithin huniq (by simp)).clm_apply continuousOn_const
  have hmap : ContinuousWithinAt (fun z : ℝ × P.Carrier => (z.1, φ z.2))
      (Ico a s ×ˢ φ.source) (a, y) :=
    (continuous_fst.continuousAt.prodMk
      ((continuousAt_extChartAt (I := ThreeModel) y).comp (x := (a, y))
        continuous_snd.continuousAt)).continuousWithinAt
  have hya : ((a, y).1, φ (a, y).2) ∈ Ico a s ×ˢ W :=
    ⟨⟨le_rfl, G.lt⟩, by rw [hW]; exact mem_extChartAt_target y⟩
  have hc := ContinuousWithinAt.comp (f := fun z : ℝ × P.Carrier => (z.1, φ z.2))
    (hcont _ hya) hmap (fun z (hz : z ∈ Ico a s ×ˢ φ.source) => ⟨hz.1, by
      rw [hW]; exact φ.map_source hz.2⟩)
  have hnhds : Ico a s ×ˢ φ.source ∈ 𝓝[Ici a ×ˢ univ] (a, y) :=
    mem_nhdsWithin.mpr ⟨Iio s ×ˢ φ.source, isOpen_Iio.prod (isOpen_extChartAt_source y),
      ⟨G.lt, mem_extChartAt_source y⟩, fun z hz => ⟨⟨hz.2.1, hz.1.1⟩, hz.1.2⟩⟩
  have heq : ∀ z ∈ Ico a s ×ˢ φ.source,
      derivWithin (fun v => G.flow.scalar v z.2) (Ici z.1) z.1 =
        fderivWithin ℝ F (Ico a s ×ˢ W) (z.1, φ z.2) ((1 : ℝ), (0 : ThreeSpace)) := by
    intro z hz
    have hfun : (fun v => G.flow.scalar v z.2) = fun v => F (v, φ z.2) := by
      funext v
      exact (DifferentialGeometry.Tensor.Coordinates.scalarOnE_extChartAt y _ hz.2).symm
    rw [hfun]
    exact derivWithin_Ici_eq_fderivWithin hF hz.1 (by rw [hW]; exact φ.map_source hz.2)
      (mem_of_superset (Ico_mem_nhdsGE hz.1.2) (Ico_subset_Ico_left hz.1.1))
  refine (hc.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hnhds] with z hz
    exact heq z hz
  · exact heq (a, y) ⟨⟨le_rfl, G.lt⟩, mem_extChartAt_source y⟩

theorem curvDerivNormSq_continuousOn (k : ℕ) :
    ContinuousOn (fun z : ℝ × P.Carrier => curvDerivNormSq k (G.flow.base.metric z.1) z.2)
      (Ico a s ×ˢ univ) := by
  have hgram := chartGramMatrix_joint_contMDiffOn G.flow.base.metric (Ico a s)
    G.smoothUpTo.jointContMDiffOn
  have h := normSq0S_jointContMDiffOn G.flow.base.metric
    (fun t x => nablaKRm04Field
      (solutionOfMetric (D := RealTimeInterval.univ 0) G.flow.base.metric) t k x)
    hgram (fun x₀ K _ ht => nablaKRmChartJoint G.flow.base.metric x₀ (hgram x₀) k K ht)
  refine h.continuousOn.congr fun z _ => ?_
  exact curvNormSq_eq (solutionOfMetric (D := RealTimeInterval.univ 0) G.flow.base.metric) k
    z.1 z.2

private theorem tendsto_nhdsGT_of_continuousWithinAt_start {f : ℝ × P.Carrier → ℝ}
    {T : Set ℝ} (hT : T ∈ 𝓝[>] a) (y : P.Carrier)
    (hf : ContinuousWithinAt f (T ×ˢ univ) (a, y)) :
    Tendsto (fun t => f (t, y)) (𝓝[>] a) (𝓝 (f (a, y))) := by
  have hpath : ContinuousWithinAt (fun t : ℝ => (t, y)) T a :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  exact (ContinuousWithinAt.comp (f := fun t : ℝ => (t, y)) hf hpath
    fun t ht => ⟨ht, mem_univ y⟩).mono_of_mem_nhdsWithin hT

theorem abs_derivWithin_Ici_scalar_le_curvature_jets_at_start (y : P.Carrier) :
    |derivWithin (fun v => G.flow.scalar v y) (Ici a) a| ≤
      (Module.finrank ℝ ThreeSpace : ℝ) ^ 6 *
          Real.sqrt (curvDerivNormSq 2 (G.flow.base.metric a) y) +
        2 * (Module.finrank ℝ ThreeSpace : ℝ) ^ 4 *
          curvDerivNormSq 0 (G.flow.base.metric a) y := by
  have hIoo : Ioo a s ∈ 𝓝[>] a := Ioo_mem_nhdsGT G.lt
  have hL := tendsto_nhdsGT_of_continuousWithinAt_start (self_mem_nhdsWithin (s := Ioi a)) y
    ((G.continuousWithinAt_derivWithin_Ici_scalar_at_start y).mono
      (prod_mono Ioi_subset_Ici_self subset_rfl))
  have hJ (k : ℕ) := tendsto_nhdsGT_of_continuousWithinAt_start
    (mem_of_superset hIoo Ioo_subset_Ico_self) y
    ((G.curvDerivNormSq_continuousOn k) (a, y) ⟨⟨le_rfl, G.lt⟩, mem_univ y⟩)
  refine le_of_tendsto_of_tendsto hL.abs
    ((((hJ 2).sqrt).const_mul _).add ((hJ 0).const_mul _)) ?_
  filter_upwards [hIoo] with t ht
  have hd := (G.equation.scalarTime
    (show t ∈ (RealTimeInterval.closedOpen a s G.lt).carrier from ⟨ht.1.le, ht.2⟩)
    Subset.rfl y).differentiableAt
    ((RealTimeInterval.closedOpen a s G.lt).regular_mem_nhds ht)
  change |derivWithin (fun v => G.flow.scalar v y) (Ici t) t| ≤ _
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici t)]
  exact abs_deriv_scalar_le_of_curvature_jets G.flow G.equation
    (show t ∈ (RealTimeInterval.closedOpen a s G.lt).regular from ht) y le_rfl le_rfl

theorem abs_derivWithin_Ici_scalar_le_at_start_of_curvature_jets {K : ℝ} (hK : 0 ≤ K)
    {y : P.Carrier}
    (h0 : curvDerivNormSq 0 (G.flow.base.metric a) y ≤ K * G.flow.scalar a y ^ 2)
    (h2 : curvDerivNormSq 2 (G.flow.base.metric a) y ≤ K * G.flow.scalar a y ^ 4) :
    |derivWithin (fun v => G.flow.scalar v y) (Ici a) a| ≤
      ((Module.finrank ℝ ThreeSpace : ℝ) ^ 6 * Real.sqrt K +
        2 * (Module.finrank ℝ ThreeSpace : ℝ) ^ 4 * K) * G.flow.scalar a y ^ 2 := by
  refine (G.abs_derivWithin_Ici_scalar_le_curvature_jets_at_start y).trans ?_
  have hsq : Real.sqrt (K * G.flow.scalar a y ^ 4) = Real.sqrt K * G.flow.scalar a y ^ 2 := by
    rw [Real.sqrt_mul hK, show G.flow.scalar a y ^ 4 = (G.flow.scalar a y ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hs : Real.sqrt (curvDerivNormSq 2 (G.flow.base.metric a) y) ≤
      Real.sqrt K * G.flow.scalar a y ^ 2 := hsq ▸ Real.sqrt_le_sqrt h2
  have hn : (0 : ℝ) ≤ (Module.finrank ℝ ThreeSpace : ℝ) := Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_left hs (pow_nonneg hn 6)
  have h4 := mul_le_mul_of_nonneg_left h0 (by positivity :
    (0 : ℝ) ≤ 2 * (Module.finrank ℝ ThreeSpace : ℝ) ^ 4)
  nlinarith

theorem abs_scalarDifferential_le_at_start_of_curvature_jet {K : ℝ} (hK : 0 ≤ K)
    {y : P.Carrier} (hR : 0 ≤ G.flow.scalar a y)
    (h1 : curvDerivNormSq 1 (G.flow.base.metric a) y ≤ K * G.flow.scalar a y ^ 3)
    (v : TangentSpace ThreeModel y) :
    |Perelman.CanonicalNeighborhood.scalarDifferential G.flow a y v| ≤
      (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt K * G.flow.scalar a y *
        Real.sqrt (G.flow.scalar a y) * Real.sqrt ((G.flow.base.metric a).inner y v v) := by
  have hsq : Real.sqrt (K * G.flow.scalar a y ^ 3) =
      Real.sqrt K * G.flow.scalar a y * Real.sqrt (G.flow.scalar a y) := by
    rw [Real.sqrt_mul hK, show G.flow.scalar a y ^ 3 = G.flow.scalar a y ^ 2 *
      G.flow.scalar a y by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR, mul_assoc]
  have h := abs_scalarDifferential_le_of_curvature_jet G.flow y h1 v
  rw [hsq] at h
  calc _ ≤ _ := h
    _ = _ := by ring

theorem continuousWithinAt_gradient_normSq_at_start (y : P.Carrier) :
    ContinuousWithinAt (fun z : ℝ × P.Carrier => (G.flow.base.metric z.1).inner z.2
      (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)
      (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)) (Ici a ×ˢ univ) (a, y) := by
  set φ := extChartAt ThreeModel y with hφ
  set W := interior φ.target with hWdef
  set U := (trivializationAt ThreeSpace (TangentSpace ThreeModel) y).baseSet with hU
  have hUsrc : ∀ x ∈ U, x ∈ φ.source := fun x hx => by
    rwa [hφ, extChartAt_source,
      ← DifferentialGeometry.Tensor.Coordinates.trivializationAt_baseSet_eq_chartAt_source
        (I := ThreeModel)]
  have hW : W = φ.target := (isOpen_extChartAt_target y).interior_eq
  have hG := G.chartGramFamilySmoothWithinOn_Ico y
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × ThreeSpace =>
      DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := ThreeModel) y
        (metricScalarAt (G.flow.base.metric z.1)) z.2) (Ico a s ×ˢ W) :=
    scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn _ y hG
  have hya : ((a, y).1, φ (a, y).2) ∈ Ico a s ×ˢ W :=
    ⟨⟨le_rfl, G.lt⟩, by rw [hW]; exact mem_extChartAt_target y⟩
  have hΦ : ContinuousWithinAt (fun z : ℝ × ThreeSpace =>
      ∑ k : Fin (Module.finrank ℝ ThreeSpace), ∑ i : Fin (Module.finrank ℝ ThreeSpace),
        chartInvGramOnE (I := ThreeModel) (G.flow.base.metric z.1) y k i z.2 *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ThreeSpace) i
            (fun e => DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := ThreeModel) y
              (metricScalarAt (G.flow.base.metric z.1)) e) z.2 *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ThreeSpace) k
            (fun e => DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := ThreeModel) y
              (metricScalarAt (G.flow.base.metric z.1)) e) z.2)
      (Ico a s ×ˢ W) ((a, y).1, φ (a, y).2) := by
    have hd (i : Fin (Module.finrank ℝ ThreeSpace)) := partialDeriv_joint_contDiffWithinAt
      (fun t e => DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := ThreeModel) y
        (metricScalarAt (G.flow.base.metric t)) e) i isOpen_interior hya.1 hya.2
      (hF _ hya)
    refine (ContDiffWithinAt.sum fun k _ => ContDiffWithinAt.sum fun i _ =>
      ((chartInvGramOnE_contDiffWithinAt _ y hG k i hya.1 hya.2).mul (hd i)).mul
        (hd k)).continuousWithinAt
  have hmap : ContinuousWithinAt (fun z : ℝ × P.Carrier => (z.1, φ z.2))
      (Ico a s ×ˢ U) (a, y) :=
    (continuous_fst.continuousAt.prodMk
      ((continuousAt_extChartAt (I := ThreeModel) y).comp (x := (a, y))
        continuous_snd.continuousAt)).continuousWithinAt
  have hc := ContinuousWithinAt.comp (f := fun z : ℝ × P.Carrier => (z.1, φ z.2))
    hΦ hmap (fun z (hz : z ∈ Ico a s ×ˢ U) => ⟨hz.1, by
      rw [hW]; exact φ.map_source (hUsrc _ hz.2)⟩)
  have hyU : y ∈ U := FiberBundle.mem_baseSet_trivializationAt' y
  have hnhds : Ico a s ×ˢ U ∈ 𝓝[Ici a ×ˢ univ] (a, y) :=
    mem_nhdsWithin.mpr ⟨Iio s ×ˢ U, isOpen_Iio.prod
      (trivializationAt ThreeSpace (TangentSpace ThreeModel) y).open_baseSet,
      ⟨G.lt, hyU⟩, fun z hz => ⟨⟨hz.2.1, hz.1.1⟩, hz.1.2⟩⟩
  have heq : ∀ z ∈ Ico a s ×ˢ U,
      (G.flow.base.metric z.1).inner z.2
        (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)
        (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2) =
      ∑ k : Fin (Module.finrank ℝ ThreeSpace), ∑ i : Fin (Module.finrank ℝ ThreeSpace),
        chartInvGramOnE (I := ThreeModel) (G.flow.base.metric z.1) y k i (φ z.2) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ThreeSpace) i
            (fun e => DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := ThreeModel) y
              (metricScalarAt (G.flow.base.metric z.1)) e) (φ z.2) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := ThreeSpace) k
            (fun e => DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := ThreeModel) y
              (metricScalarAt (G.flow.base.metric z.1)) e) (φ z.2) := by
    intro z hz
    have hxint : φ z.2 ∈ interior φ.target := by
      rw [← hWdef, hW]; exact φ.map_source (hUsrc _ hz.2)
    have h := normGradSqFun_eq_chartInvGram_sum (G.flow.base.metric z.1) y
      (f := G.flow.scalar z.1) hz.2 hxint
    simp only [chartInvGramOnE]
    rw [show (extChartAt ThreeModel y).symm (φ z.2) = z.2 from φ.left_inv (hUsrc _ hz.2)]
    exact h
  refine (hc.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hnhds] with z hz
    exact heq z hz
  · exact heq (a, y) ⟨⟨le_rfl, G.lt⟩, hyU⟩

theorem exists_slice_bounds_at_slab_start (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {P : OrientedThreeStage.{u}} {a s q : ℝ} (G : P.IncomingSlab a s),
      0 ≤ q → (∀ y : P.Carrier, q < G.flow.scalar a y → ∀ k ≤ 2,
        curvDerivNormSq k (G.flow.base.metric a) y ≤ K * G.flow.scalar a y ^ (k + 2)) →
      (∀ y : P.Carrier, ContinuousWithinAt (fun z : ℝ × P.Carrier =>
        derivWithin (fun v => G.flow.scalar v z.2) (Ici z.1) z.1) (Ici a ×ˢ univ) (a, y)) ∧
      (∀ y : P.Carrier, q < G.flow.scalar a y →
        |derivWithin (fun v => G.flow.scalar v y) (Ici a) a| ≤ C * G.flow.scalar a y ^ 2) ∧
      (∀ y : P.Carrier, ContinuousWithinAt (fun z : ℝ × P.Carrier =>
        (G.flow.base.metric z.1).inner z.2
          (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2)
          (gradientFun (G.flow.base.metric z.1) (G.flow.scalar z.1) z.2))
        (Ici a ×ˢ univ) (a, y)) ∧
      (∀ y : P.Carrier, q < G.flow.scalar a y → ∀ v : TangentSpace ThreeModel y,
        |Perelman.CanonicalNeighborhood.scalarDifferential G.flow a y v| ≤
          C * G.flow.scalar a y * Real.sqrt (G.flow.scalar a y) *
            Real.sqrt ((G.flow.base.metric a).inner y v v)) := by
  set n : ℝ := (Module.finrank ℝ ThreeSpace : ℝ)
  set D : ℝ := n ^ 6 * Real.sqrt K + 2 * n ^ 4 * K
  set E : ℝ := n ^ 2 * Real.sqrt K
  have hD : 0 ≤ D := by positivity
  have hE : 0 ≤ E := by positivity
  refine ⟨⟨D + E + 1, by positivity⟩, by
    change (0 : ℝ) < D + E + 1
    positivity, ?_⟩
  intro P a s q G hq hjets
  refine ⟨G.continuousWithinAt_derivWithin_Ici_scalar_at_start, fun y hy => ?_,
    G.continuousWithinAt_gradient_normSq_at_start, fun y hy v => ?_⟩
  · have h := G.abs_derivWithin_Ici_scalar_le_at_start_of_curvature_jets hK
      (hjets y hy 0 (by norm_num)) (hjets y hy 2 le_rfl)
    change _ ≤ (D + E + 1) * _
    have hsq := sq_nonneg (G.flow.scalar a y)
    nlinarith
  · have hR : 0 ≤ G.flow.scalar a y := hq.trans hy.le
    have h := G.abs_scalarDifferential_le_at_start_of_curvature_jet hK hR
      (hjets y hy 1 (by norm_num)) v
    change _ ≤ (D + E + 1) * _ * _ * _
    have hm : 0 ≤ G.flow.scalar a y * Real.sqrt (G.flow.scalar a y) *
        Real.sqrt ((G.flow.base.metric a).inner y v v) := by positivity
    calc _ ≤ E * (G.flow.scalar a y * Real.sqrt (G.flow.scalar a y) *
          Real.sqrt ((G.flow.base.metric a).inner y v v)) := by
          refine h.trans_eq ?_
          ring
      _ ≤ (D + E + 1) * (G.flow.scalar a y * Real.sqrt (G.flow.scalar a y) *
          Real.sqrt ((G.flow.base.metric a).inner y v v)) :=
          mul_le_mul_of_nonneg_right (by linarith) hm
      _ = _ := by ring

theorem exists_derivativeBoundBefore_extend_at_start (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {P : OrientedThreeStage.{u}} {a s q : ℝ} (G : P.IncomingSlab a s),
      0 < q → (∀ y : P.Carrier, q < G.flow.scalar a y → ∀ k ≤ 2,
        curvDerivNormSq k (G.flow.base.metric a) y ≤ K * G.flow.scalar a y ^ (k + 2)) →
      ∃ η : ℝ, 0 < η ∧ a + η < s ∧ G.DerivativeBoundBefore (2 * C) (2 * q) (a + η) ∧
        G.GradientBoundBefore (2 * C) (2 * q) (a + η) := by
  obtain ⟨C, hC, hslice⟩ := exists_slice_bounds_at_slab_start.{u} K hK
  refine ⟨C, hC, fun {P a s q} G hq hjets => ?_⟩
  obtain ⟨hreg, hstart, hgreg, hgstart⟩ := hslice G hq.le hjets
  have hmem : a ∈ Ico a s := ⟨le_rfl, G.lt⟩
  obtain ⟨η₁, hη₁, hs₁, h₁⟩ := G.exists_derivativeBoundBefore_extend_of_slice hC hq hmem
    (fun _ => hreg) (fun _ => hstart) (fun _ t ht => (lt_irrefl a (ht.1.trans ht.2)).elim)
  obtain ⟨η₂, hη₂, -, h₂⟩ := G.exists_gradientBoundBefore_extend_of_slice hC hq hmem
    (fun _ => hgreg) (fun _ => hgstart) (fun _ t ht => (lt_irrefl a (ht.1.trans ht.2)).elim)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, by linarith [min_le_left η₁ η₂], ?_, ?_⟩
  · exact G.derivativeBoundBefore_mono (by linarith [min_le_left η₁ η₂]) h₁
  · exact G.gradientBoundBefore_mono (by linarith [min_le_right η₁ η₂]) h₂

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/SlabStartSliceBounds.lean ======
