import Mathlib
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartMetricSmooth
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartLength
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.LengthAnalysis
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.MetricSegmentCharts

set_option maxSynthPendingDepth 3
set_option autoImplicit false

/-!
# Local regularity data of unit-speed metric segments, in a chart

Let `c : ℝ → M` be a unit-speed metric segment on `[0, L]` for the Riemannian distance of a smooth
metric `g` on a compact manifold without boundary (`hseg`).

* `local_chart_energy_min` (G1): near every `s₀ ∈ [0, L]`, in the extended chart at `c s₀`, the
  chart curve `y = extChartAt I (c s₀) ∘ c` is Lipschitz, stays in an open subset `U` of the
  chart target, and minimizes the energy `∫ chartMetric g p (y s) (y' s) (y' s)` among Lipschitz
  curves in `U` with the same endpoints. `local_chart_energy_min_of_le` gives the same for every
  smaller radius.
* `chartMetric_deriv_eq_one` (G2): at every interior point where the chart curve has a
  derivative `v`, its speed `chartMetric g p (y s) v v` is `1`.
* `chart_smooth_speed` (G3): if the chart curve is smooth on an open set `J`, then `c` is smooth
  on `J`, and its manifold velocity and speed are given by the chart curve.
* `tendsto_nhdsGT_zero_of_unit_segment` (G4): `c` is continuous from the right at `0` (and
  `continuousOn_of_unit_segment`: `c` is continuous on `[0, L]`).
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace SegmentRegularity

open Set Bundle Manifold MeasureTheory Filter ChartMetric
open scoped Manifold ContDiff Topology ENNReal NNReal

section Abstract

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An upper bound of a distance `d` by the lengths of straight segments for a metric `G`
continuous at `u₀`, together with the lower bound `|t - s| ≤ d (y s) (y t)` along a curve through
`u₀`, bounds the `G`-speed of the curve at `s` from below by `1`. -/
theorem one_le_sqrt_of_seg (G : F → F →L[ℝ] F →L[ℝ] ℝ) {u₀ : F} (hG : ContinuousAt G u₀)
    (hsymm : ∀ v w, G u₀ v w = G u₀ w v) (hpsd : ∀ u v, 0 ≤ G u v v)
    (d : F → F → ℝ) {r : ℝ} (hr : 0 < r)
    (hseg : ∀ u ∈ Metric.ball u₀ r, ∀ w ∈ Metric.ball u₀ r,
      d u w ≤ ∫ τ in (0:ℝ)..1, √(G (u + τ • (w - u)) (w - u) (w - u)))
    {y : ℝ → F} {s : ℝ} {v : F} (hy : HasDerivAt y v s) (hys : y s = u₀)
    (hd : ∀ᶠ t in 𝓝 s, |t - s| ≤ d (y s) (y t)) :
    1 ≤ √(G u₀ v v) := by
  subst hys
  set B := G (y s) with hB
  have hBpsd : ∀ w, 0 ≤ B w w := fun w => hpsd (y s) w
  have key : ∀ η : ℝ, 0 < η → η ≤ 1 → 1 ≤ √(B v v) + η * (√‖B‖ + ‖v‖ + 1) := by
    intro η hη hη1
    obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.continuousAt_iff.mp hG (η ^ 2 / 2) (by positivity)
    set ρ := min r r₁ with hρdef
    have hρ : 0 < ρ := lt_min hr hr₁
    have hUC : ∀ p ∈ Metric.ball (y s) ρ, ∀ q ∈ Metric.ball (y s) ρ, dist p q < 2 * ρ →
        dist (G p) (G q) < η ^ 2 := by
      intro p hp q hq _
      have h1 := hr₁' (lt_of_lt_of_le (Metric.mem_ball.1 hp) (min_le_right _ _))
      have h2 := hr₁' (lt_of_lt_of_le (Metric.mem_ball.1 hq) (min_le_right _ _))
      calc dist (G p) (G q) ≤ dist (G p) (G (y s)) + dist (G q) (G (y s)) :=
            dist_triangle_right _ _ _
        _ < η ^ 2 / 2 + η ^ 2 / 2 := add_lt_add h1 h2
        _ = η ^ 2 := by ring
    have hseg' : ∀ u ∈ Metric.ball (y s) ρ, ∀ w ∈ Metric.ball (y s) ρ,
        d u w ≤ ∫ τ in (0:ℝ)..1, √(G (u + τ • (w - u)) (w - u) (w - u)) :=
      fun u hu w hw => hseg u (Metric.ball_subset_ball (min_le_left _ _) hu) w
        (Metric.ball_subset_ball (min_le_left _ _) hw)
    have hlo := (hasDerivAt_iff_isLittleO.1 hy).def hη
    have hball : ∀ᶠ t in 𝓝 s, y t ∈ Metric.ball (y s) ρ :=
      hy.continuousAt.eventually_mem (Metric.ball_mem_nhds _ hρ)
    have hev : ∀ᶠ t in 𝓝[≠] s, (‖y t - y s - (t - s) • v‖ ≤ η * ‖t - s‖ ∧
        y t ∈ Metric.ball (y s) ρ ∧ |t - s| ≤ d (y s) (y t)) ∧ t ∈ ({s}ᶜ : Set ℝ) :=
      ((hlo.and (hball.and hd)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨t, ⟨hlo_t, hball_t, hd_t⟩, hts⟩ := hev.exists
    have hts' : 0 < |t - s| := abs_pos.2 (sub_ne_zero.2 hts)
    have hys_ball : y s ∈ Metric.ball (y s) ρ := Metric.mem_ball_self hρ
    have hdist : ‖y t - y s‖ < 2 * ρ := by
      have := Metric.mem_ball.1 hball_t
      rw [dist_eq_norm] at this
      linarith
    have h1 := LengthAnalysis.dist_le_of_seg G (convex_ball (y s) ρ) (fun u _ w => hpsd u w) d
      hseg' hη.le hUC hys_ball hball_t hdist
    rw [Real.norm_eq_abs] at hlo_t
    -- the `B`-length of the displacement
    have hN : √(B (y t - y s) (y t - y s)) ≤ |t - s| * √(B v v) + √‖B‖ * (η * |t - s|) := by
      have h2 := LengthAnalysis.sqrt_apply_add_le B (fun v w => hsymm v w) hBpsd ((t - s) • v)
        (y t - y s - (t - s) • v)
      have heq : (t - s) • v + (y t - y s - (t - s) • v) = y t - y s := by abel
      rw [heq, LengthAnalysis.sqrt_apply_smul] at h2
      have h3 := LengthAnalysis.sqrt_apply_le B (y t - y s - (t - s) • v)
      have h4 : √‖B‖ * ‖y t - y s - (t - s) • v‖ ≤ √‖B‖ * (η * |t - s|) :=
        mul_le_mul_of_nonneg_left hlo_t (Real.sqrt_nonneg _)
      linarith
    have hΔ : ‖y t - y s‖ ≤ |t - s| * ‖v‖ + η * |t - s| := by
      have heq : y t - y s = (t - s) • v + (y t - y s - (t - s) • v) := by abel
      calc ‖y t - y s‖ = ‖(t - s) • v + (y t - y s - (t - s) • v)‖ := by rw [← heq]
        _ ≤ ‖(t - s) • v‖ + ‖y t - y s - (t - s) • v‖ := norm_add_le _ _
        _ ≤ |t - s| * ‖v‖ + η * |t - s| := by
            rw [norm_smul, Real.norm_eq_abs]; linarith
    have h5 : η * ‖y t - y s‖ ≤ η * (|t - s| * ‖v‖ + η * |t - s|) :=
      mul_le_mul_of_nonneg_left hΔ hη.le
    have h6 : η * (η * |t - s|) ≤ η * |t - s| := by
      have : η * |t - s| ≤ 1 * |t - s| := mul_le_mul_of_nonneg_right hη1 hts'.le
      nlinarith
    have h7 : |t - s| * 1 ≤ |t - s| * (√(B v v) + η * (√‖B‖ + ‖v‖ + 1)) := by
      nlinarith
    exact le_of_mul_le_mul_left h7 hts'
  have hC : 0 < √‖B‖ + ‖v‖ + 1 := by positivity
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  set η := min 1 (ε / (√‖B‖ + ‖v‖ + 1)) with hηdef
  have hη : 0 < η := lt_min one_pos (div_pos hε hC)
  have h1 := key η hη (min_le_left _ _)
  have h2 : η * (√‖B‖ + ‖v‖ + 1) ≤ ε := by
    calc η * (√‖B‖ + ‖v‖ + 1) ≤ ε / (√‖B‖ + ‖v‖ + 1) * (√‖B‖ + ‖v‖ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ = ε := div_mul_cancel₀ ε hC.ne'
  linarith

end Abstract

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M]

/-! ### The Riemannian distance in chart coordinates -/

/-- The Riemannian distance (as a real number) between the points with coordinates `u` and `w` in
the extended chart at `p`. -/
noncomputable def chartDist (g : RiemannianMetric (TangentSpace I : M → Type _)) (p : M)
    (u w : E) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  (riemannianEDist I ((extChartAt I p).symm u) ((extChartAt I p).symm w)).toReal

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The distance between two points of a chart joined by a segment in the chart target is
finite. -/
theorem riemannianEDist_ne_top_of_segment (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {u w : E} (hseg : segment ℝ u w ⊆ (extChartAt I p).target) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    riemannianEDist I ((extChartAt I p).symm u) ((extChartAt I p).symm w) ≠ ⊤ := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (riemannianEDist_le_segment g hg p hseg)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The chart distance is at most the length of the straight chart segment. -/
theorem chartDist_le_segment (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {u w : E} (hseg : segment ℝ u w ⊆ (extChartAt I p).target) :
    chartDist g p u w ≤
      ∫ τ in (0:ℝ)..1, √(chartMetric g p (u + τ • (w - u)) (w - u) (w - u)) :=
  ENNReal.toReal_le_of_le_ofReal
    (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _))
    (riemannianEDist_le_segment g hg p hseg)

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The triangle inequality for the chart distance on a convex subset of the chart target. -/
theorem chartDist_triangle (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {K : Set E} (hK : Convex ℝ K) (hKt : K ⊆ (extChartAt I p).target) {u v w : E}
    (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) :
    chartDist g p u w ≤ chartDist g p u v + chartDist g p v w := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  exact ENNReal.toReal_le_add riemannianEDist_triangle
    (riemannianEDist_ne_top_of_segment g hg p ((hK.segment_subset hu hv).trans hKt))
    (riemannianEDist_ne_top_of_segment g hg p ((hK.segment_subset hv hw).trans hKt))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] in
/-- The chart distance along a unit-speed metric segment. -/
theorem chartDist_curve (g : RiemannianMetric (TangentSpace I : M → Type _)) {c : ℝ → M} {L : ℝ}
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t|)
    (p : M) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) L) (ht : t ∈ Icc (0:ℝ) L)
    (hcs : c s ∈ (extChartAt I p).source) (hct : c t ∈ (extChartAt I p).source) :
    chartDist g p (extChartAt I p (c s)) (extChartAt I p (c t)) = |s - t| := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  show (riemannianEDist I _ _).toReal = _
  rw [(extChartAt I p).left_inv hcs, (extChartAt I p).left_inv hct, hseg s hs t ht,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- The sharp local lower bound of `ChartMetric.sharp_lower_bound'`, for the chart distance. -/
theorem chartDist_lower (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {u₀ : E} (hu₀ : u₀ ∈ (extChartAt I p).target) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ u ∈ Metric.ball u₀ r, ∀ w ∈ Metric.ball u₀ r,
      (1 - ε) * √(chartMetric g p u₀ (w - u) (w - u)) ≤ chartDist g p u w := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  obtain ⟨r₁, hr₁, h₁⟩ := sharp_lower_bound' g hg p hu₀ hε
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target p) u₀ hu₀
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun u hu w hw => ?_⟩
  have hu1 := Metric.ball_subset_ball (min_le_left _ _) hu
  have hw1 := Metric.ball_subset_ball (min_le_left _ _) hw
  have hu2 := Metric.ball_subset_ball (min_le_right _ _) hu
  have hw2 := Metric.ball_subset_ball (min_le_right _ _) hw
  have hseg' : segment ℝ u w ⊆ (extChartAt I p).target :=
    ((convex_ball u₀ r₂).segment_subset hu2 hw2).trans h₂
  exact (ENNReal.ofReal_le_iff_le_toReal (riemannianEDist_ne_top_of_segment g hg p hseg')).1
    (h₁ u hu1 w hw1)

/-- A chart curve which realizes the chart distance with unit speed near `s` has speed `1` at `s`
when it is differentiable there. -/
theorem chartMetric_eq_one_of_chartDist (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {y : ℝ → E} {s : ℝ} {v : E} (hy : HasDerivAt y v s)
    (hys : y s ∈ (extChartAt I p).target)
    (hd : ∀ᶠ t in 𝓝 s, chartDist g p (y s) (y t) = |t - s|) :
    chartMetric g p (y s) v v = 1 := by
  have hle : √(chartMetric g p (y s) v v) ≤ 1 :=
    LengthAnalysis.sqrt_le_of_dist (chartMetric g p (y s)) (chartMetric_symm g p (y s))
      (chartMetric_nonneg g p (y s)) (chartDist g p)
      (fun ε hε => chartDist_lower g hg p hys hε) hy rfl
      (hd.mono fun t ht => by rw [ht, one_mul])
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target p) (y s) hys
  have hGc : ContinuousAt (chartMetric g p) (y s) :=
    (continuousOn_chartMetric g hg p).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds hys)
  have hge : 1 ≤ √(chartMetric g p (y s) v v) :=
    one_le_sqrt_of_seg (chartMetric g p) hGc (chartMetric_symm g p (y s))
      (chartMetric_nonneg g p) (chartDist g p) hr
      (fun u hu w hw =>
        chartDist_le_segment g hg p (((convex_ball _ r).segment_subset hu hw).trans hrt))
      hy rfl (hd.mono fun t ht => ht.symm.le)
  exact Real.sqrt_eq_one.1 (le_antisymm hle hge)

/-! ### Continuity -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A unit-speed metric segment is continuous. -/
theorem continuousOn_of_unit_segment (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {c : ℝ → M} {a b : ℝ}
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t|) :
    ContinuousOn c (Icc a b) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have _ : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  intro s₀ hs₀
  refine Filter.tendsto_def.2 (fun S hS => ?_)
  obtain ⟨ρ, hρ, hρS⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hS
  have hmem : Icc a b ∩ Metric.ball s₀ ρ ∈ 𝓝[Icc a b] s₀ :=
    inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (by exact_mod_cast hρ))
  refine Filter.mem_of_superset hmem (fun t ht => hρS ?_)
  show riemannianEDist I (c s₀) (c t) < ρ
  rw [hseg s₀ hs₀ t ht.1, ← ENNReal.ofReal_coe_nnreal]
  refine (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hρ)).2 ?_
  have := Metric.mem_ball.1 ht.2
  rwa [Real.dist_eq, abs_sub_comm] at this

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- (G4) A unit-speed metric segment is continuous from the right at `0`. -/
theorem tendsto_nhdsGT_zero_of_unit_segment (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {c : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t|) :
    Tendsto c (𝓝[>] 0) (𝓝 (c 0)) :=
  ((continuousOn_of_unit_segment g hg.continuous hseg) 0 ⟨le_rfl, hL.le⟩).mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hL))

/-! ### Unit speed -/

/-- (G2) A unit-speed metric segment has unit speed, in a chart, at every interior point where
its chart expression is differentiable. -/
theorem chartMetric_deriv_eq_one (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {c : ℝ → M} {L : ℝ}
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t|)
    (p : M) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) L) (hcs : c s ∈ (extChartAt I p).source) {v : E}
    (hv : HasDerivAt (fun t => extChartAt I p (c t)) v s) :
    chartMetric g p (extChartAt I p (c s)) v v = 1 := by
  have hgc := hg.continuous
  have hI : Icc (0:ℝ) L ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hcont : ContinuousAt c s := (continuousOn_of_unit_segment g hgc hseg).continuousAt hI
  have hsrc : ∀ᶠ t in 𝓝 s, c t ∈ (extChartAt I p).source :=
    hcont.eventually_mem ((isOpen_extChartAt_source p).mem_nhds hcs)
  have hd : ∀ᶠ t in 𝓝 s,
      chartDist g p (extChartAt I p (c s)) (extChartAt I p (c t)) = |t - s| := by
    filter_upwards [hI, hsrc] with t ht hct
    rw [chartDist_curve g hseg p (Ioo_subset_Icc_self hs) ht hcs hct, abs_sub_comm]
  exact chartMetric_eq_one_of_chartDist (y := fun t => extChartAt I p (c t)) g hgc p hv
    ((extChartAt I p).map_source hcs) hd

/-- (G2) in the situation of (G1): on `Ioo (max 0 (s₀ - ε)) (min L (s₀ + ε))`, at a point in the
chart source where the chart curve has derivative `v`, the speed is `1`. -/
theorem chartMetric_deriv_eq_one_local (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {c : ℝ → M} {L : ℝ}
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t|)
    (p : M) {s₀ ε s : ℝ} (hs : s ∈ Ioo (max 0 (s₀ - ε)) (min L (s₀ + ε)))
    (hcs : c s ∈ (extChartAt I p).source) {v : E}
    (hv : HasDerivAt (fun t => extChartAt I p (c t)) v s) :
    chartMetric g p (extChartAt I p (c s)) v v = 1 :=
  chartMetric_deriv_eq_one g hg hseg p
    ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩ hcs hv

/-! ### Smoothness and velocity from the chart -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- (G3a) A curve whose chart expression is smooth on `J` is smooth on `J`. -/
theorem contMDiffOn_of_chart (p : M) {c : ℝ → M} {J : Set ℝ}
    (hsrc : ∀ s ∈ J, c s ∈ (extChartAt I p).source)
    (hy : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => extChartAt I p (c s)) J) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) c J := by
  have h := (contMDiffOn_extChartAt_symm (I := I) p).comp (contMDiffOn_iff_contDiffOn.2 hy)
    (fun s hs => (extChartAt I p).map_source (hsrc s hs))
  exact h.congr (fun s hs => ((extChartAt I p).left_inv (hsrc s hs)).symm)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- (G3b) The manifold velocity of a curve in terms of its chart expression. -/
theorem mfderiv_eq_chartDeriv (p : M) {c : ℝ → M} {J : Set ℝ} (hJ : IsOpen J)
    (hsrc : ∀ s ∈ J, c s ∈ (extChartAt I p).source) {s : ℝ} (hs : s ∈ J)
    (hy : DifferentiableAt ℝ (fun s => extChartAt I p (c s)) s) :
    (mfderiv 𝓘(ℝ, ℝ) I c s 1 : E) =
      chartDeriv (I := I) p (extChartAt I p (c s)) (deriv (fun s => extChartAt I p (c s)) s) := by
  set y : ℝ → E := fun s => extChartAt I p (c s) with hydef
  have hys : y s ∈ (extChartAt I p).target := (extChartAt I p).map_source (hsrc s hs)
  have heq : c =ᶠ[𝓝 s] (extChartAt I p).symm ∘ y := by
    filter_upwards [hJ.mem_nhds hs] with t ht
    exact ((extChartAt I p).left_inv (hsrc t ht)).symm
  have h1 : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (y s) := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := I) hys
    rwa [I.range_eq_univ, mdifferentiableWithinAt_univ] at this
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) y s := hy.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (y s) = chartDeriv (I := I) p (y s) := by
    rw [chartDeriv, I.range_eq_univ, mfderivWithin_univ]
  rw [heq.mfderiv_eq, mfderiv_comp s h1 h2, h3, mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- (G3c) The speed of a curve in terms of its chart expression. -/
theorem inner_mfderiv_eq_chartMetric (g : RiemannianMetric (TangentSpace I : M → Type _)) (p : M)
    {c : ℝ → M} {J : Set ℝ} (hJ : IsOpen J)
    (hsrc : ∀ s ∈ J, c s ∈ (extChartAt I p).source) {s : ℝ} (hs : s ∈ J)
    (hy : DifferentiableAt ℝ (fun s => extChartAt I p (c s)) s) :
    g.inner (c s) (mfderiv 𝓘(ℝ, ℝ) I c s 1) (mfderiv 𝓘(ℝ, ℝ) I c s 1) =
      chartMetric g p (extChartAt I p (c s)) (deriv (fun s => extChartAt I p (c s)) s)
        (deriv (fun s => extChartAt I p (c s)) s) := by
  have key : ∀ x y : M, x = y → ∀ v w : E, g.inner x v w = g.inner y v w := by
    rintro x _ rfl v w; rfl
  rw [chartMetric_apply, mfderiv_eq_chartDeriv p hJ hsrc hs hy,
    key _ _ ((extChartAt I p).left_inv (hsrc s hs))]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- (G3) If the chart expression of a curve is smooth on an open set `J` (inside the chart
source), the curve is smooth on `J`, and its manifold velocity and speed are computed in the
chart. -/
theorem chart_smooth_speed (g : RiemannianMetric (TangentSpace I : M → Type _)) (p : M)
    {c : ℝ → M} {J : Set ℝ} (hJ : IsOpen J) (hsrc : ∀ s ∈ J, c s ∈ (extChartAt I p).source)
    (hy : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s => extChartAt I p (c s)) J) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) c J ∧
    ∀ s ∈ J, (mfderiv 𝓘(ℝ, ℝ) I c s 1 : E) =
        chartDeriv (I := I) p (extChartAt I p (c s)) (deriv (fun s => extChartAt I p (c s)) s) ∧
      g.inner (c s) (mfderiv 𝓘(ℝ, ℝ) I c s 1) (mfderiv 𝓘(ℝ, ℝ) I c s 1) =
        chartMetric g p (extChartAt I p (c s)) (deriv (fun s => extChartAt I p (c s)) s)
          (deriv (fun s => extChartAt I p (c s)) s) := by
  refine ⟨contMDiffOn_of_chart p hsrc hy, fun s hs => ?_⟩
  have hd : DifferentiableAt ℝ (fun s => extChartAt I p (c s)) s :=
    (hy.contDiffAt (hJ.mem_nhds hs)).differentiableAt (by simp)
  exact ⟨mfderiv_eq_chartDeriv p hJ hsrc hs hd, inner_mfderiv_eq_chartMetric g p hJ hsrc hs hd⟩

/-! ### Energy minimality -/

/-- Energy minimality of a unit-speed metric segment in a chart, among Lipschitz competitors with
values in a compact convex subset of the chart target. -/
theorem energy_le_of_chart (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {c : ℝ → M} {L : ℝ}
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t|)
    (p : M) {a b : ℝ} (hab : a < b) (habL : Icc a b ⊆ Icc 0 L)
    (hsrc : ∀ s ∈ Icc a b, c s ∈ (extChartAt I p).source)
    {Ky : ℝ≥0} (hy : LipschitzOnWith Ky (fun s => extChartAt I p (c s)) (Icc a b))
    {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) (hKt : K ⊆ (extChartAt I p).target)
    (hyK : ∀ s ∈ Icc a b, extChartAt I p (c s) ∈ K)
    (z : ℝ → E) (Kz : ℝ≥0) (hz : LipschitzOnWith Kz z (Icc a b))
    (hza : z a = extChartAt I p (c a)) (hzb : z b = extChartAt I p (c b))
    (hzK : ∀ s ∈ Icc a b, z s ∈ K) :
    ∫ s in a..b, chartMetric g p (extChartAt I p (c s))
        (deriv (fun s => extChartAt I p (c s)) s) (deriv (fun s => extChartAt I p (c s)) s) ≤
      ∫ s in a..b, chartMetric g p (z s) (deriv z s) (deriv z s) := by
  have hgc := hg.continuous
  have ha0 : 0 ≤ a := (habL ⟨le_rfl, hab.le⟩).1
  have hbL : b ≤ L := (habL ⟨hab.le, le_rfl⟩).2
  refine LengthAnalysis.energy_le_of_unit_segment (chartMetric g p) hK hKc
    ((continuousOn_chartMetric g hgc p).mono hKt) (fun u _ => chartMetric_symm g p u)
    (fun u _ => chartMetric_nonneg g p u) (chartDist g p)
    (fun u hu v hv w hw => chartDist_triangle g hgc p hK hKt hu hv hw)
    (fun u hu w hw => chartDist_le_segment g hgc p ((hK.segment_subset hu hw).trans hKt))
    hab hy hyK ?_ ?_ z Kz hz hza hzb hzK
  · intro s hs t ht
    exact chartDist_curve g hseg p (habL hs) (habL ht) (hsrc s hs) (hsrc t ht)
  · intro s hs v hv
    exact (chartMetric_deriv_eq_one g hg hseg p ⟨lt_of_le_of_lt ha0 hs.1, lt_of_lt_of_le hs.2 hbL⟩
      (hsrc s (Ioo_subset_Icc_self hs)) hv).le

/-- (G1') Local chart description of a unit-speed metric segment near `s₀`, with energy
minimality, for every radius `ε ≤ ε₀` (with `U` and `Ky` independent of `ε`). -/
theorem local_chart_energy_min_of_le (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {c : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t|)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0:ℝ) L) :
    ∃ ε₀ > 0, ∃ U : Set E, IsOpen U ∧ U ⊆ (extChartAt I (c s₀)).target ∧ ∃ Ky : ℝ≥0,
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (∀ s ∈ Icc (max 0 (s₀ - ε)) (min L (s₀ + ε)), c s ∈ (extChartAt I (c s₀)).source) ∧
      (∀ s ∈ Icc (max 0 (s₀ - ε)) (min L (s₀ + ε)), extChartAt I (c s₀) (c s) ∈ U) ∧
      LipschitzOnWith Ky (fun s => extChartAt I (c s₀) (c s))
        (Icc (max 0 (s₀ - ε)) (min L (s₀ + ε))) ∧
      ∀ (z : ℝ → E) (Kz : ℝ≥0), LipschitzOnWith Kz z (Icc (max 0 (s₀ - ε)) (min L (s₀ + ε))) →
        z (max 0 (s₀ - ε)) = extChartAt I (c s₀) (c (max 0 (s₀ - ε))) →
        z (min L (s₀ + ε)) = extChartAt I (c s₀) (c (min L (s₀ + ε))) →
        (∀ s ∈ Icc (max 0 (s₀ - ε)) (min L (s₀ + ε)), z s ∈ U) →
        ∫ s in (max 0 (s₀ - ε))..(min L (s₀ + ε)), chartMetric g (c s₀) (extChartAt I (c s₀) (c s))
            (deriv (fun s => extChartAt I (c s₀) (c s)) s)
            (deriv (fun s => extChartAt I (c s₀) (c s)) s) ≤
          ∫ s in (max 0 (s₀ - ε))..(min L (s₀ + ε)),
            chartMetric g (c s₀) (z s) (deriv z s) (deriv z s) := by
  have hgc := hg.continuous
  obtain ⟨C, δ, hδ, hsrc', hlip⟩ := metric_segment_lipschitz_in_chart g hgc hs₀ hseg
  set φ := extChartAt I (c s₀) with hφ
  have hy0 : φ (c s₀) ∈ φ.target := mem_extChartAt_target _
  obtain ⟨R', hR', hR't⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target (c s₀)) _ hy0
  set R := R' / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRR' : R < R' := by rw [hRdef]; linarith
  have hC1 : 0 < (C : ℝ) + 1 := by positivity
  set ε₀ := min (δ / 2) (R / (2 * ((C : ℝ) + 1))) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hε₀δ : ε₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hCε₀ : (C : ℝ) * ε₀ < R := by
    have h1 : ε₀ ≤ R / (2 * ((C : ℝ) + 1)) := min_le_right _ _
    have h2 : (C : ℝ) * ε₀ ≤ C * (R / (2 * ((C : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left h1 C.2
    have h3 : (C : ℝ) * (R / (2 * ((C : ℝ) + 1))) < R := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [C.2]
    linarith
  have hUt : Metric.ball (φ (c s₀)) R ⊆ φ.target :=
    (Metric.ball_subset_ball hRR'.le).trans hR't
  have hKt : Metric.closedBall (φ (c s₀)) R ⊆ φ.target :=
    (Metric.closedBall_subset_ball hRR').trans hR't
  refine ⟨ε₀, hε₀, Metric.ball (φ (c s₀)) R, Metric.isOpen_ball, hUt, C, fun ε hε hεε₀ => ?_⟩
  have hεδ : ε < δ := lt_of_le_of_lt hεε₀ hε₀δ
  have hCε : (C : ℝ) * ε < R :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hεε₀ C.2) hCε₀
  set a := max 0 (s₀ - ε) with hadef
  set b := min L (s₀ + ε) with hbdef
  have hab : a < b := by
    rw [hadef, hbdef]
    exact max_lt (lt_min hL (by linarith [hs₀.1])) (lt_min (by linarith [hs₀.2]) (by linarith))
  have habL : Icc a b ⊆ Icc 0 L := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hnear : ∀ s ∈ Icc a b, |s - s₀| ≤ ε := by
    intro s hs
    have h1 : s₀ - ε ≤ s := le_trans (le_max_right _ _) hs.1
    have h2 : s ≤ s₀ + ε := le_trans hs.2 (min_le_right _ _)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsub : Icc a b ⊆ Icc 0 L ∩ Metric.ball s₀ δ := fun s hs =>
    ⟨habL hs, by rw [Metric.mem_ball, Real.dist_eq]; exact lt_of_le_of_lt (hnear s hs) hεδ⟩
  have hs₀ab : s₀ ∈ Icc a b :=
    ⟨max_le hs₀.1 (by linarith), le_min hs₀.2 (by linarith)⟩
  have hsrc : ∀ s ∈ Icc a b, c s ∈ φ.source := fun s hs => by
    rw [hφ, extChartAt_source]; exact hsrc' s (hsub hs)
  have hylip : LipschitzOnWith C (fun s => φ (c s)) (Icc a b) := hlip.mono hsub
  have hyU : ∀ s ∈ Icc a b, φ (c s) ∈ Metric.ball (φ (c s₀)) R := by
    intro s hs
    rw [Metric.mem_ball]
    calc dist (φ (c s)) (φ (c s₀)) ≤ C * dist s s₀ := hylip.dist_le_mul s hs s₀ hs₀ab
      _ ≤ C * ε := by
          rw [Real.dist_eq]; exact mul_le_mul_of_nonneg_left (hnear s hs) C.2
      _ < R := hCε
  refine ⟨hsrc, hyU, hylip, fun z Kz hz hza hzb hzU => ?_⟩
  exact energy_le_of_chart g hg hseg (c s₀) hab habL hsrc hylip (convex_closedBall _ _)
    (isCompact_closedBall _ _) hKt (fun s hs => Metric.ball_subset_closedBall (hyU s hs))
    z Kz hz hza hzb (fun s hs => Metric.ball_subset_closedBall (hzU s hs))

/-- (G1) Local chart description of a unit-speed metric segment near `s₀ ∈ [0, L]`: in the
extended chart at `p = c s₀`, with `y s = extChartAt I p (c s)`, `a = max 0 (s₀ - ε)` and
`b = min L (s₀ + ε)`, the curve stays in the chart source on `[a, b]`, `y` is Lipschitz on `[a, b]`
with values in an open subset `U` of the chart target, and `y` minimizes the energy among Lipschitz
curves in `U` with the same endpoints. -/
theorem local_chart_energy_min (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {c : ℝ → M} {L : ℝ} (hL : 0 < L)
    (hseg : letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc (0:ℝ) L, ∀ t ∈ Icc (0:ℝ) L,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t|)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0:ℝ) L) :
    ∃ ε > 0, ∃ U : Set E, IsOpen U ∧ U ⊆ (extChartAt I (c s₀)).target ∧ ∃ Ky : ℝ≥0,
      (∀ s ∈ Icc (max 0 (s₀ - ε)) (min L (s₀ + ε)), c s ∈ (extChartAt I (c s₀)).source) ∧
      (∀ s ∈ Icc (max 0 (s₀ - ε)) (min L (s₀ + ε)), extChartAt I (c s₀) (c s) ∈ U) ∧
      LipschitzOnWith Ky (fun s => extChartAt I (c s₀) (c s))
        (Icc (max 0 (s₀ - ε)) (min L (s₀ + ε))) ∧
      ∀ (z : ℝ → E) (Kz : ℝ≥0), LipschitzOnWith Kz z (Icc (max 0 (s₀ - ε)) (min L (s₀ + ε))) →
        z (max 0 (s₀ - ε)) = extChartAt I (c s₀) (c (max 0 (s₀ - ε))) →
        z (min L (s₀ + ε)) = extChartAt I (c s₀) (c (min L (s₀ + ε))) →
        (∀ s ∈ Icc (max 0 (s₀ - ε)) (min L (s₀ + ε)), z s ∈ U) →
        ∫ s in (max 0 (s₀ - ε))..(min L (s₀ + ε)), chartMetric g (c s₀) (extChartAt I (c s₀) (c s))
            (deriv (fun s => extChartAt I (c s₀) (c s)) s)
            (deriv (fun s => extChartAt I (c s₀) (c s)) s) ≤
          ∫ s in (max 0 (s₀ - ε))..(min L (s₀ + ε)),
            chartMetric g (c s₀) (z s) (deriv z s) (deriv z s) := by
  obtain ⟨ε₀, hε₀, U, hU, hUt, Ky, h⟩ := local_chart_energy_min_of_le g hg hL hseg hs₀
  exact ⟨ε₀, hε₀, U, hU, hUt, Ky, h ε₀ hε₀ le_rfl⟩

end Chart

end SegmentRegularity
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
