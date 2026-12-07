import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartLength
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CompactMetricSegments

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Set Bundle Manifold MeasureTheory ChartMetric
open scoped Manifold ContDiff ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A chart curve with a supplied continuous velocity has the expected real
length bound. The derivative is taken within the closed parameter interval. -/
theorem riemannianDist_le_chart_length
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {z q : ℝ → E} {a b : ℝ} (hab : a < b)
    (hz : ContDiffOn ℝ 1 z (Icc a b))
    (hzt : ∀ s ∈ Icc a b, z s ∈ (extChartAt I p).target)
    (hq : ∀ s ∈ Icc a b, HasDerivWithinAt z (q s) (Icc a b) s) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    (riemannianEDist I ((extChartAt I p).symm (z a)) ((extChartAt I p).symm (z b))).toReal ≤
      ∫ s in a..b, Real.sqrt (chartMetric g p (z s) (q s) (q s)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  obtain ⟨hc, hlen⟩ := pathELength_chart_curve g hg p hab.le hz hzt
  have hbound := riemannianEDist_le_pathELength hc rfl rfl hab.le
  rw [hlen] at hbound
  have hlen' : (∫ s in a..b, Real.sqrt (chartMetric g p (z s)
      (derivWithin z (Icc a b) s) (derivWithin z (Icc a b) s))) =
      ∫ s in a..b, Real.sqrt (chartMetric g p (z s) (q s) (q s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using hs
    dsimp only
    rw [(hq s hs').derivWithin (uniqueDiffOn_Icc hab s hs')]
  rw [hlen'] at hbound
  have hnonneg : 0 ≤ ∫ s in a..b, Real.sqrt (chartMetric g p (z s) (q s) (q s)) :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => Real.sqrt_nonneg _)
  have h := ENNReal.toReal_mono (by simp) hbound
  simpa only [ENNReal.toReal_ofReal hnonneg, Function.comp_apply] using h

/-- The triangle inequality gives a total length bound for chart pieces whose
positions match at nodes. No velocity matching is required. -/
theorem piecewise_chart_length_bound
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {N : ℕ} {t : ℕ → ℝ} {p P : ℕ → M} {z q : ℕ → ℝ → E}
    (hmono : ∀ i < N, t i < t (i + 1))
    (hz : ∀ i < N, ContDiffOn ℝ 1 (z i) (Icc (t i) (t (i + 1))))
    (hzt : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)), z i s ∈ (extChartAt I (p i)).target)
    (hq : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)),
      HasDerivWithinAt (z i) (q i s) (Icc (t i) (t (i + 1))) s)
    (hleft : ∀ i < N, (extChartAt I (p i)).symm (z i (t i)) = P i)
    (hright : ∀ i < N, (extChartAt I (p i)).symm (z i (t (i + 1))) = P (i + 1)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    (riemannianEDist I (P 0) (P N)).toReal ≤
      ∑ i ∈ Finset.range N, ∫ s in t i..t (i + 1),
        Real.sqrt (chartMetric g (p i) (z i s) (q i s) (q i s)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := .ofRiemannianMetric I M
  letI : MetricSpace M := EMetricSpace.toMetricSpace edist_ne_top_of_preconnected
  letI : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  change dist (P 0) (P N) ≤ _
  apply dist_le_range_sum_of_dist_le N
  intro i hi
  have h := riemannianDist_le_chart_length g hg (p i) (hmono i hi) (hz i hi) (hzt i hi) (hq i hi)
  rw [hleft i hi, hright i hi] at h
  exact h

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
