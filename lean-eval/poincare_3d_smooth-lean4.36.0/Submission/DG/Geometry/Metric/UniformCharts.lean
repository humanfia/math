-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/AffineCharts.lean, DifferentialGeometry/Geometry/Metric/SourceCoefficients.lean, DifferentialGeometry/Geometry/Metric/AffineChartCoefficients.lean, DifferentialGeometry/Geometry/Metric/FiniteChartBounds.lean, DifferentialGeometry/Topology/Manifold/UniformChartCover.lean, DifferentialGeometry/Geometry/Metric/UniformCharts.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Submission.DG.Geometry.Metric.SourceTangentSmooth
import Submission.DG.Geometry.Connection.SourceSectionPairing
import Submission.DG.Analysis.Calculus.IteratedDerivative.CompactBounds
import Submission.DG.Geometry.Metric.CompactSourceEllipticity
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Submission.DG.Topology.Manifold.FiniteChartBalls

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/AffineCharts.lean ======
section




noncomputable section

open Set Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M]



def affineChart (c : OpenPartialHomeomorph E M) (a : E) (L : V ≃L[ℝ] E) :
    OpenPartialHomeomorph V M :=
  (L.toHomeomorph.trans (Homeomorph.addLeft a)).toOpenPartialHomeomorph.trans c

@[simp] theorem affineChart_apply (c : OpenPartialHomeomorph E M) (a : E)
    (L : V ≃L[ℝ] E) (x : V) : affineChart c a L x = c (a + L x) := rfl

@[simp] theorem affineChart_source (c : OpenPartialHomeomorph E M) (a : E)
    (L : V ≃L[ℝ] E) : (affineChart c a L).source = (fun x => a + L x) ⁻¹' c.source := by
  simp [affineChart, Function.comp_def]

@[simp] theorem affineChart_target (c : OpenPartialHomeomorph E M) (a : E)
    (L : V ≃L[ℝ] E) : (affineChart c a L).target = c.target := by
  simp [affineChart]

@[simp] theorem affineChart_symm_apply (c : OpenPartialHomeomorph E M) (a : E)
    (L : V ≃L[ℝ] E) (x : M) : (affineChart c a L).symm x = L.symm (-a + c.symm x) := rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F M]


theorem contMDiffOn_affineChart {c : OpenPartialHomeomorph E M}
    (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ c c.source)
    (hi : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ c.symm c.target)
    (a : E) (L : V ≃L[ℝ] E) :
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ (affineChart c a L) (affineChart c a L).source ∧
    ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ (affineChart c a L).symm (affineChart c a L).target := by
  constructor
  · rw [affineChart_source]
    exact hc.comp (contDiff_const.add L.contDiff).contMDiff.contMDiffOn (fun _ hx => hx)
  · rw [affineChart_target]
    exact (L.symm.contDiff.comp (contDiff_const.add contDiff_id)).contMDiff.comp_contMDiffOn hi



theorem affineChart_mfderiv {c : OpenPartialHomeomorph E M} (a : E) (L : V ≃L[ℝ] E)
    {x : V} (hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) c (a + L x)) (v : V) :
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) (affineChart c a L) x v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) c (a + L x) (L v) := by
  have hA : HasFDerivAt (fun y : V => a + L y) (L : V →L[ℝ] E) x :=
    L.hasFDerivAt.const_add a
  have hd := mfderiv_comp x hc hA.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hA.fderiv] at hd
  exact congrArg (fun A => A v) hd

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/AffineCharts.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/SourceCoefficients.lean ======
section









open Set Bundle Manifold DifferentialGeometry
open scoped ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



theorem contDiffOn_sourceMetricPairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : V → M} {U : Set V}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f U) (v w : V) :
    ContDiffOn ℝ ∞ (fun x => g.inner (f x)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f x v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f x w)) U :=
  contDiffOn_sourceSectionPairing g hf
    (contMDiffOn_source_partial hU hf (by simp) v)
    (contMDiffOn_source_partial hU hf (by simp) w)



theorem exists_bound_iteratedFDeriv_sourceMetricPairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f : V → M} {U K : Set V}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (v w : V) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (fun y => g.inner (f y)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f y v) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) f y w)) x‖ ≤ C :=
  DifferentialGeometry.Analysis.exists_bound_iteratedFDeriv_on_compact hU
    (contDiffOn_sourceMetricPairing g hU hf v w) hK hKU k

end DifferentialGeometry.Geometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/SourceCoefficients.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/AffineChartCoefficients.lean ======
section




open Set Bundle Manifold DifferentialGeometry Filter
open scoped ContDiff Bundle Manifold Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Topology DifferentialGeometry.Analysis

variable {A E V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]





theorem iteratedFDeriv_affineChart_metricPairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {c : OpenPartialHomeomorph A M}
    (hc : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ c c.source)
    (a : A) (L : V ≃L[ℝ] A) {x : V} (hx : a + L x ∈ c.source) (v w : V) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y => g.inner (affineChart c a L y)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (affineChart c a L) y v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (affineChart c a L) y w)) x =
      (iteratedFDeriv ℝ k (fun y => g.inner (c y)
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) c y (L v))
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) c y (L w))) (a + L x)).compContinuousLinearMap
          (fun _ : Fin k => (L : V →L[ℝ] A)) := by
  let H : A → ℝ := fun y => g.inner (c y)
    (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) c y (L v)) (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) c y (L w))
  have hH : ContDiffOn ℝ k H c.source :=
    (contDiffOn_sourceMetricPairing g c.open_source hc (L v) (L w)).of_le
      (by exact_mod_cast le_top)
  have heq : (fun y => g.inner (affineChart c a L y)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (affineChart c a L) y v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (affineChart c a L) y w)) =ᶠ[𝓝 x]
      (fun y => g.inner (c (a + L y))
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) c (a + L y) (L v))
        (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) c (a + L y) (L w))) := by
    filter_upwards [(c.open_source.preimage
      (continuous_const.add L.continuous)).mem_nhds hx] with y hy
    have hcy := ((hc _ hy).contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    rw [affineChart_mfderiv a L hcy v, affineChart_mfderiv a L hcy w, affineChart_apply]
  have hd := iteratedFDeriv_comp_affine (f := H) (k := k) c.open_source hH a
    (L : V →L[ℝ] A) hx
  exact (heq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds.trans hd

end DifferentialGeometry.Geometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/AffineChartCoefficients.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/FiniteChartBounds.lean ======
section




open Set Bundle Manifold DifferentialGeometry
open scoped ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]





theorem exists_uniform_metric_chart_bounds
    {ι J : Type*} [Finite ι] [Nonempty ι] [Finite J]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (c : ι → OpenPartialHomeomorph V M)
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (c i) (c i).source)
    (hi : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (c i).symm (c i).target)
    (K : ι → Set V) (hK : ∀ i, IsCompact (K i)) (hKs : ∀ i, K i ⊆ (c i).source)
    (v : J → V) :
    (∃ m A : ℝ, 0 < m ∧ m ≤ A ∧ ∀ i x, x ∈ K i → ∀ ξ : V,
      m * ‖ξ‖ ^ 2 ≤ g.inner (c i x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (c i) x ξ) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (c i) x ξ) ∧
      g.inner (c i x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (c i) x ξ)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (c i) x ξ) ≤ A * ‖ξ‖ ^ 2) ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i j l x, x ∈ K i →
      ‖iteratedFDeriv ℝ k (fun y => g.inner (c i y)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (c i) y (v j))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (c i) y (v l))) x‖ ≤ C := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite J
  have hb (i : ι) := exists_compact_source_metric_ellipticity g (c i).open_source
    ((hc i).of_le (by simp)) (hK i) (hKs i) (fun x hx =>
      (show (c i).MDifferentiable 𝓘(ℝ, V) 𝓘(ℝ, E) from
        ⟨(hc i).mdifferentiableOn (by simp), (hi i).mdifferentiableOn (by simp)⟩).mfderiv_injective
          (hKs i hx))
  choose m A hm hmA hb using hb
  let m₀ := Finset.univ.inf' Finset.univ_nonempty m
  let A₀ := Finset.univ.sup' Finset.univ_nonempty A
  have hlow (i : ι) : m₀ ≤ m i := Finset.inf'_le _ (Finset.mem_univ i)
  have hupp (i : ι) : A i ≤ A₀ := Finset.le_sup' _ (Finset.mem_univ i)
  constructor
  · refine ⟨m₀, A₀, ?_, ?_, fun i x hx ξ => ?_⟩
    · exact (Finset.lt_inf'_iff _).mpr (fun i _ => hm i)
    · exact (hlow (Classical.arbitrary ι)).trans
        ((hmA _).trans (hupp _))
    · exact ⟨(mul_le_mul_of_nonneg_right (hlow i) (sq_nonneg ‖ξ‖)).trans (hb i x hx ξ).1,
        (hb i x hx ξ).2.trans (mul_le_mul_of_nonneg_right (hupp i) (sq_nonneg ‖ξ‖))⟩
  · intro k
    have hd (i : ι) (j l : J) := exists_bound_iteratedFDeriv_sourceMetricPairing g
      (c i).open_source (hc i) (hK i) (hKs i) (v j) (v l) k
    choose C hC hbound using hd
    refine ⟨∑ i, ∑ j, ∑ l, C i j l, Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => hC i j l))), ?_⟩
    intro i j l x hx
    apply (hbound i j l x hx).trans
    exact (Finset.single_le_sum (fun q _ => hC i j q) (Finset.mem_univ l)).trans
      ((Finset.single_le_sum (fun q _ => Finset.sum_nonneg (fun r _ => hC i q r))
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun q _ => Finset.sum_nonneg (fun r _ =>
          Finset.sum_nonneg (fun s _ => hC q r s))) (Finset.mem_univ i)))

end DifferentialGeometry.Geometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/FiniteChartBounds.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/UniformChartCover.lean ======
section









open Set Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology





theorem exists_finite_translated_chart_cover
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [Nonempty M]
    (e : V ≃L[ℝ] E) (R : ℝ) :
    ∃ t : Finset M, t.Nonempty ∧
      ∃ c : t → OpenPartialHomeomorph V M, ∃ K : t → Set V,
        (∀ i, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (c i) (c i).source ∧
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (c i).symm (c i).target ∧
          IsCompact (K i) ∧ K i ⊆ (c i).source) ∧
        ∃ j : M → t, ∃ b : M → V, ∀ p,
          c (j p) (b p) = p ∧
          MapsTo (fun y => b p + y) (Metric.closedBall (0 : V) R) (K (j p)) := by
  classical
  obtain ⟨r, hr, t, ht⟩ := exists_finite_chart_ball_cover (E := E) (M := M)
    (a := 3) (by norm_num)
  have htn : t.Nonempty := by
    obtain ⟨i, hi, _⟩ := ht (Classical.arbitrary M)
    exact ⟨i, hi⟩
  let d : ℝ := t.inf' htn r
  have hd : 0 < d := (Finset.lt_inf'_iff _).mpr (fun i _ => (hr i).1)
  have hdr (i : M) (hi : i ∈ t) : d ≤ r i := Finset.inf'_le _ hi
  obtain ⟨δ, hδ, hδsmall⟩ := exists_pos_mul_lt hd (‖(e : V →L[ℝ] E)‖ * R)
  let L : V ≃L[ℝ] E := e.trans
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E) (Units.mk0 δ hδ.ne'))
  have hL (y : V) : L y = δ • e y := rfl
  have hsmall (y : V) (hy : y ∈ Metric.closedBall (0 : V) R) : ‖L y‖ < d := by
    have hyn : ‖y‖ ≤ R := by simpa using hy
    rw [hL, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    calc
      δ * ‖e y‖ ≤ δ * (‖(e : V →L[ℝ] E)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (e.toContinuousLinearMap.le_opNorm y) hδ.le
      _ ≤ δ * (‖(e : V →L[ℝ] E)‖ * R) := by gcongr
      _ < d := by nlinarith
  let c : t → OpenPartialHomeomorph V M := fun i =>
    affineChart (chartAt E (i : M)).symm 0 L
  let K : t → Set V := fun i => L.symm ''
    Metric.closedBall (chartAt E (i : M) i) (2 * r i)
  have hK (i : t) : IsCompact (K i) :=
    (isCompact_closedBall _ _).image L.symm.continuous
  have hKs (i : t) : K i ⊆ (c i).source := by
    rintro x ⟨y, hy, rfl⟩
    have hyr : y ∈ (chartAt E (i : M)).target := (hr i).2
      (Metric.closedBall_subset_closedBall (by linarith [(hr i).1]) hy)
    simpa [c, affineChart_source] using hyr
  have hchoose (p : M) : ∃ i : t,
      p ∈ (chartAt E (i : M)).source ∧
        chartAt E (i : M) p ∈ Metric.ball (chartAt E (i : M) i) (r i) := by
    obtain ⟨i, hi, hp, hb⟩ := ht p
    exact ⟨⟨i, hi⟩, hp, hb⟩
  choose j hj hb using hchoose
  let b : M → V := fun p => L.symm (chartAt E (j p : M) p)
  refine ⟨t, htn, c, K, ?_, j, b, fun p => ?_⟩
  · intro i
    have hs := contMDiffOn_affineChart
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := (i : M)))
      (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := (i : M))) (0 : E) L
    exact ⟨hs.1, hs.2, hK i, hKs i⟩
  · constructor
    · simpa [c, b] using (chartAt E (j p : M)).left_inv (hj p)
    · intro y hy
      refine ⟨chartAt E (j p : M) p + L y, ?_, ?_⟩
      · rw [Metric.mem_closedBall]
        have hnear : dist (chartAt E (j p : M) p) (chartAt E (j p : M) (j p)) < r (j p) := hb p
        have hly := (hsmall y hy).trans_le (hdr _ (j p).property)
        calc
          _ ≤ dist (chartAt E (j p : M) p + L y) (chartAt E (j p : M) p) +
              dist (chartAt E (j p : M) p) (chartAt E (j p : M) (j p)) :=
            dist_triangle _ _ _
          _ = ‖L y‖ + dist (chartAt E (j p : M) p) (chartAt E (j p : M) (j p)) := by
            simp [dist_eq_norm]
          _ ≤ 2 * r (j p) := by linarith
      · simp [b, map_add]

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Manifold/UniformChartCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/UniformCharts.lean ======
section









open Set Bundle Manifold DifferentialGeometry
open scoped ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Topology

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [Nonempty M]





theorem exists_uniform_metric_charts {J : Type*} [Finite J]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : V ≃L[ℝ] E) (R : ℝ) (v : J → V) :
    ∃ m A : ℝ, 0 < m ∧ m ≤ A ∧ ∃ ψ : M → OpenPartialHomeomorph V M,
      (∀ p, Metric.closedBall (0 : V) R ⊆ (ψ p).source ∧ ψ p 0 = p ∧
        ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ (ψ p) (ψ p).source ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (ψ p).symm (ψ p).target ∧
        ∀ x ∈ Metric.closedBall (0 : V) R, ∀ ξ : V,
          m * ‖ξ‖ ^ 2 ≤ g.inner (ψ p x)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ p) x ξ) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ p) x ξ) ∧
          g.inner (ψ p x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ p) x ξ)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ p) x ξ) ≤ A * ‖ξ‖ ^ 2) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p i j x, x ∈ Metric.closedBall (0 : V) R →
        ‖iteratedFDeriv ℝ k (fun y => g.inner (ψ p y)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ p) y (v i))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ p) y (v j))) x‖ ≤ C := by
  classical
  obtain ⟨t, htn, c, K, hc, j, b, hb⟩ := exists_finite_translated_chart_cover (M := M) e R
  obtain ⟨q, hq⟩ := htn
  let : Nonempty t := ⟨⟨q, hq⟩⟩
  obtain ⟨⟨m, A, hm, hmA, hbounds⟩, hderiv⟩ := exists_uniform_metric_chart_bounds g c
    (fun i => (hc i).1) (fun i => (hc i).2.1) K
    (fun i => (hc i).2.2.1) (fun i => (hc i).2.2.2) v
  let ψ : M → OpenPartialHomeomorph V M := fun p =>
    affineChart (c (j p)) (b p) (ContinuousLinearEquiv.refl ℝ V)
  have hsource (p : M) (x : V) (hx : x ∈ Metric.closedBall (0 : V) R) :
      b p + x ∈ (c (j p)).source := (hc (j p)).2.2.2 ((hb p).2 hx)
  refine ⟨m, A, hm, hmA, ψ, ?_, ?_⟩
  · intro p
    have hs := contMDiffOn_affineChart (hc (j p)).1 (hc (j p)).2.1 (b p)
      (ContinuousLinearEquiv.refl ℝ V)
    refine ⟨?_, ?_, hs.1, hs.2, ?_⟩
    · intro x hx
      simpa [ψ] using hsource p x hx
    · simpa [ψ] using (hb p).1
    · intro x hx ξ
      have hd := (((hc (j p)).1 _ (hsource p x hx)).contMDiffAt
        ((c (j p)).open_source.mem_nhds (hsource p x hx))).mdifferentiableAt (by simp)
      have h := hbounds (j p) (b p + x) ((hb p).2 hx) ξ
      dsimp only [ψ]
      erw [affineChart_mfderiv (b p) (ContinuousLinearEquiv.refl ℝ V) hd ξ]
      exact h
  · intro k
    obtain ⟨C, hC, hbound⟩ := hderiv k
    refine ⟨C, hC, fun p i l x hx => ?_⟩
    have hd := iteratedFDeriv_affineChart_metricPairing g (hc (j p)).1 (b p)
      (ContinuousLinearEquiv.refl ℝ V) (hsource p x hx) (v i) (v l) k
    have hid (B : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) ℝ) :
        B.compContinuousLinearMap (fun _ =>
          (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V)) = B := by
      ext z
      rfl
    rw [hid] at hd
    exact (congrArg norm hd).le.trans (hbound (j p) i l (b p + x) ((hb p).2 hx))

end DifferentialGeometry.Geometry
end
-- ====== end DifferentialGeometry/Geometry/Metric/UniformCharts.lean ======
