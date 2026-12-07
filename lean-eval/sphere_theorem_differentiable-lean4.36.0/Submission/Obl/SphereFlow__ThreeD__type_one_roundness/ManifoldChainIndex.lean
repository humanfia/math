import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChainIndex
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.PiecewiseLength
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartMetricSmooth
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ParallelTransport

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set Filter MeasureTheory Bundle Manifold ChartMetric ParallelTransport
open scoped Topology ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The length bound for finitely indexed coordinate variations with matching
positions at nodes. The variation radii may differ between pieces. -/
theorem chart_variations_length_bound
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {N : ℕ} {t : ℕ → ℝ} {δ : Fin N → ℝ} {p : Fin N → M}
    (V : (i : Fin N) → EnergyVariation (extChartAt I (p i)).target
      (t i) (t (i + 1 : ℕ)) (δ i))
    (hmono : ∀ i < N, t i < t (i + 1)) {r : ℝ}
    (hr : ∀ i, r ∈ Icc (-(δ i)) (δ i)) (P : ℕ → M)
    (hleft : ∀ i, (extChartAt I (p i)).symm ((V i).p r (t i)) = P i)
    (hright : ∀ i, (extChartAt I (p i)).symm ((V i).p r (t (i + 1 : ℕ))) = P (i + 1 : ℕ)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    (riemannianEDist I (P 0) (P N)).toReal ≤
      ∑ i : Fin N, ∫ s in t i..t (i + 1 : ℕ),
        Real.sqrt (chartMetric g (p i) ((V i).p r s) ((V i).q r s) ((V i).q r s)) := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  letI : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  letI : EMetricSpace M := .ofRiemannianMetric I M
  letI : MetricSpace M := EMetricSpace.toMetricSpace edist_ne_top_of_preconnected
  letI : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  change dist (P 0) (P N) ≤ _
  rw [Finset.sum_fin_eq_sum_range]
  apply dist_le_range_sum_of_dist_le N
  intro i hi
  rw [dif_pos hi]
  let j : Fin N := ⟨i, hi⟩
  have h := riemannianDist_le_chart_length g hg (p j) (hmono i hi)
    ((V j).p_smooth r (hr j)) ((V j).mem r (hr j)) ((V j).p_time r (hr j))
  rw [hleft j, hright j] at h
  exact h

/-- Specialize the complete chain index argument to actual Riemannian chart
metrics and their Levi-Civita Christoffel symbols. -/
theorem scalar_index_nonneg_of_chart_variations
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {N : ℕ} {t : ℕ → ℝ} {δ : Fin N → ℝ} {p : Fin N → M}
    (V : (i : Fin N) → EnergyVariation (extChartAt I (p i)).target
      (t i) (t (i + 1 : ℕ)) (δ i))
    (hδ : ∀ i, 0 < δ i) (hmono : ∀ i < N, t i ≤ t (i + 1))
    (hgeo : ∀ (i : Fin N) s, s ∈ Icc (t i) (t (i + 1 : ℕ)) →
      HasDerivWithinAt ((V i).q 0)
        (-christoffel (chartMetric g (p i)) ((V i).p 0 s) ((V i).q 0 s) ((V i).q 0 s))
        (Icc (t i) (t (i + 1 : ℕ))) s)
    (hspeed : ∀ (i : Fin N) s, s ∈ Icc (t i) (t (i + 1 : ℕ)) →
      chartMetric g (p i) ((V i).p 0 s) ((V i).q 0 s) ((V i).q 0 s) = 1)
    {B : ℕ → ℝ} (hB0 : B 0 = 0) (hBN : B N = 0)
    (hleft : ∀ i, boundaryValue (chartMetric g (p i)) (christoffel (chartMetric g (p i)))
      ((V i).p 0) ((V i).q 0) ((V i).v 0) ((V i).A 0) (t i) = B i)
    (hright : ∀ i, boundaryValue (chartMetric g (p i)) (christoffel (chartMetric g (p i)))
      ((V i).p 0) ((V i).q 0) ((V i).v 0) ((V i).A 0) (t (i + 1 : ℕ)) = B (i + 1 : ℕ))
    (hlength : ∀ᶠ r in 𝓝 (0 : ℝ), t N - t 0 ≤
      ∑ i : Fin N, ∫ s in t i..t (i + 1 : ℕ),
        Real.sqrt (chartMetric g (p i) ((V i).p r s) ((V i).q r s) ((V i).q r s)))
    {f : ℝ → ℝ} (hf : Continuous f)
    (hcompare : ∀ (i : Fin N) s, s ∈ Icc (t i) (t (i + 1 : ℕ)) →
      indexDensity (chartMetric g (p i)) (christoffel (chartMetric g (p i)))
        ((V i).p 0) ((V i).q 0) ((V i).v 0) ((V i).w 0) s ≤ f s) :
    0 ≤ ∫ s in t 0..t N, f s := by
  have hG (i : Fin N) := chartMetric_contDiffOn g hg (p i)
  have hU (i : Fin N) := isOpen_extChartAt_target (I := I) (p i)
  have hdG (i : Fin N) {x : E} (hx : x ∈ (extChartAt I (p i)).target) :=
    ((hG i).contDiffAt ((hU i).mem_nhds hx)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  apply scalar_index_nonneg_of_variations V hδ hmono hU hG
    (fun i => christoffel_contDiffOn (hU i) (hG i)
      (fun x hx v hv => chartMetric_pos g (p i) hx hv))
    (fun i x _ v w => chartMetric_symm g (p i) x v w)
    (fun i x hx v w => christoffel_symm _ (hdG i hx) (chartMetric_symm g (p i)) v w)
    (fun i x hx u v w => (christoffel_compat (hdG i hx) (chartMetric_symm g (p i))
      (fun z hz => chartMetric_pos g (p i) hx hz) u v w).symm)
    (fun i x _ v => chartMetric_nonneg g (p i) x v)
    hgeo hspeed hB0 hBN hleft hright hlength hf hcompare

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
