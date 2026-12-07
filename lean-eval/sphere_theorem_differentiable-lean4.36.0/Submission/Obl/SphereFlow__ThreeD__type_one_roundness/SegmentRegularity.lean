import Mathlib
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.SegmentRegularDef
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.SegmentLocal
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CoordRegularityE

/-!
# Regularity of unit-speed metric segments

A unit-speed metric segment of a smooth Riemannian metric is smooth in the interior, has unit
speed there, and near its initial point solves the geodesic equation in a chart
(`SegmentRegularity.segmentRegular`).
-/

set_option maxSynthPendingDepth 3

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace SegmentRegularity

open Set Bundle Manifold MeasureTheory Filter ChartMetric
open scoped Manifold ContDiff Topology ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M]

theorem max_lt_min_of_mem {L s₀ ε : ℝ} (hL : 0 < L) (hs₀ : s₀ ∈ Icc (0 : ℝ) L) (hε : 0 < ε) :
    max 0 (s₀ - ε) < min L (s₀ + ε) := by
  rcases hs₀ with ⟨h0, h1⟩
  refine max_lt (lt_min hL (by linarith)) (lt_min (by linarith) (by linarith))

theorem mem_Ioo_of_mem_Ioo {L s₀ ε : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) L) (hε : 0 < ε) :
    s₀ ∈ Ioo (max 0 (s₀ - ε)) (min L (s₀ + ε)) := by
  rcases hs₀ with ⟨h0, h1⟩
  exact ⟨max_lt h0 (by linarith), lt_min h1 (by linarith)⟩

/-- Local regularity: near each parameter, the chart expression of a unit-speed metric segment
is smooth in the interior and solves the Euler–Lagrange equation of the energy. -/
theorem local_regular (g : RiemannianMetric (TangentSpace I : M → Type _))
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
      ContDiffOn ℝ (⊤ : ℕ∞) (fun s => extChartAt I (c s₀) (c s))
        (Ioo (max 0 (s₀ - ε)) (min L (s₀ + ε))) ∧
      ∀ s ∈ Ioo (max 0 (s₀ - ε)) (min L (s₀ + ε)), ∀ w : E,
        HasDerivAt (fun r => chartMetric g (c s₀) (extChartAt I (c s₀) (c r))
            (deriv (fun s => extChartAt I (c s₀) (c s)) r) w)
          ((1 / 2 : ℝ) * fderiv ℝ (chartMetric g (c s₀)) (extChartAt I (c s₀) (c s)) w
            (deriv (fun s => extChartAt I (c s₀) (c s)) s)
            (deriv (fun s => extChartAt I (c s₀) (c s)) s)) s := by
  obtain ⟨ε, hε, U, hU, hUt, Ky, hsrc, hyU, hlip, hmin⟩ := local_chart_energy_min g hg hL hseg hs₀
  have hab := max_lt_min_of_mem hL hs₀ hε
  have hGs : ContDiffOn ℝ (⊤ : ℕ∞) (chartMetric g (c s₀)) U :=
    (chartMetric_contDiffOn g hg (c s₀)).mono hUt
  have hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < chartMetric g (c s₀) y v v :=
    fun y hy v hv => chartMetric_pos g (c s₀) (hUt hy) hv
  have hreg := CoordRegularityE.regularity_of_energy_min hab hU (chartMetric g (c s₀)) hGs
    (fun y _ v w => chartMetric_symm g (c s₀) y v w) hpos
    (fun s => extChartAt I (c s₀) (c s)) Ky hlip hyU
    (fun z Kz hz hza hzb hzU => hmin z Kz hz hza hzb hzU)
  exact ⟨ε, hε, U, hU, hUt, Ky, hsrc, hyU, hlip, hreg.1, hreg.2⟩

/-- Unit-speed metric segments of a smooth metric are regular. -/
theorem segmentRegular (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x))) :
    SegmentRegular g := by
  intro c L hL hseg
  refine ⟨?_, ?_, tendsto_nhdsGT_zero_of_unit_segment g hg hL hseg, ?_⟩
  · -- smoothness in the interior
    intro s₀ hs₀
    obtain ⟨ε, hε, U, hU, hUt, Ky, hsrc, hyU, hlip, hsmooth, hEL⟩ :=
      local_regular g hg hL hseg (Ioo_subset_Icc_self hs₀)
    have hs₀J := mem_Ioo_of_mem_Ioo hs₀ hε
    have h := (chart_smooth_speed g (c s₀) isOpen_Ioo
      (fun s hs => hsrc s (Ioo_subset_Icc_self hs)) hsmooth).1
    exact (h.contMDiffAt (isOpen_Ioo.mem_nhds hs₀J)).contMDiffWithinAt
  · -- unit speed in the interior
    intro s₀ hs₀
    obtain ⟨ε, hε, U, hU, hUt, Ky, hsrc, hyU, hlip, hsmooth, hEL⟩ :=
      local_regular g hg hL hseg (Ioo_subset_Icc_self hs₀)
    have hs₀J := mem_Ioo_of_mem_Ioo hs₀ hε
    have h := (chart_smooth_speed g (c s₀) isOpen_Ioo
      (fun s hs => hsrc s (Ioo_subset_Icc_self hs)) hsmooth).2 s₀ hs₀J
    rw [h.2]
    have hd : DifferentiableAt ℝ (fun s => extChartAt I (c s₀) (c s)) s₀ :=
      (hsmooth.contDiffAt (isOpen_Ioo.mem_nhds hs₀J)).differentiableAt (by simp)
    exact chartMetric_deriv_eq_one g hg hseg (c s₀) hs₀
      (hsrc s₀ (Ioo_subset_Icc_self hs₀J)) hd.hasDerivAt
  · -- chart data at the initial point
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) L := ⟨le_rfl, hL.le⟩
    obtain ⟨ε, hε, U, hU, hUt, Ky, hsrc, hyU, hlip, hsmooth, hEL⟩ := local_regular g hg hL hseg h0
    have ha : max 0 ((0 : ℝ) - ε) = 0 := max_eq_left (by linarith)
    have hb : min L ((0 : ℝ) + ε) = min L ε := by rw [zero_add]
    rw [ha, hb] at hsrc hyU hlip hsmooth hEL
    have hs₁ : 0 < min L ε := lt_min hL hε
    have hGs : ContDiffOn ℝ (⊤ : ℕ∞) (chartMetric g (c 0)) U :=
      (chartMetric_contDiffOn g hg (c 0)).mono hUt
    have hpos : ∀ y ∈ U, ∀ v, v ≠ 0 → 0 < chartMetric g (c 0) y v v :=
      fun y hy v hv => chartMetric_pos g (c 0) (hUt hy) hv
    have hgeod := CoordRegularityE.hasDerivAt_deriv_of_euler_lagrange hU (chartMetric g (c 0)) hGs
      (fun y _ v w => chartMetric_symm g (c 0) y v w) hpos isOpen_Ioo hsmooth
      (fun s hs => hyU s (Ioo_subset_Icc_self hs)) hEL
    refine ⟨min L ε, hs₁, min_le_left _ _, U, hU, hUt, hyU 0 ⟨le_rfl, hs₁.le⟩,
      CoordRegularityE.geodesicField (chartMetric g (c 0)),
      CoordRegularityE.contDiffOn_geodesicField hU _ hGs hpos,
      deriv (fun s => extChartAt I (c 0) (c s)), Ky,
      fun s hs => hsrc s (Ioo_subset_Icc_self hs), fun s hs => ⟨?_, hgeod s hs, ?_⟩, ?_⟩
    · exact ((hsmooth.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt
        (by simp)).hasDerivAt
    · exact hyU s (Ioo_subset_Icc_self hs)
    · intro s hs
      exact LengthAnalysis.norm_deriv_le_of_mem_Ioo hlip hs

end SegmentRegularity

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
