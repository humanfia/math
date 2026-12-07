-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/Chart/NullSets.lean, DifferentialGeometry/Analysis/Integration/Measure/Differentiation/Rademacher.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison
import Mathlib.Analysis.Calculus.Rademacher

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Chart/NullSets.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry
namespace Integral
namespace Measure

section Atlas

variable {H : Type*} [TopologicalSpace H]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem finite_chart_cover [CompactSpace M] :
    ∃ s : Finset M, (⋃ x ∈ s, (chartAt H x).source) = (Set.univ : Set M) := by
  classical
  obtain ⟨s, hs⟩ := IsCompact.elim_finite_subcover (isCompact_univ (X := M))
    (fun x : M => (chartAt H x).source) (fun x => (chartAt H x).open_source)
    (by rw [iUnion_source_chartAt])
  refine ⟨s, Set.eq_univ_of_univ_subset ?_⟩
  simpa only using hs

variable [MeasurableSpace M]

theorem null_of_chart_cover
    (μ : Measure M) (A : Set M) (s : Finset M)
    (hcover : A ⊆ ⋃ x ∈ s, (chartAt H x).source)
    (hnull : ∀ x ∈ s, μ (A ∩ (chartAt H x).source) = 0) :
    μ A = 0 := by
  classical
  have hsub : A ⊆ ⋃ x : ↑s, A ∩ (chartAt H (x : M)).source := by
    intro y hy
    rcases Set.mem_iUnion.mp (hcover hy) with ⟨x, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hxs, hyx⟩
    exact Set.mem_iUnion.mpr ⟨⟨x, hxs⟩, hy, hyx⟩
  exact measure_mono_null hsub (measure_iUnion_null fun x => hnull x x.property)

end Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev EuclN := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem chart_preimage_null
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    {N : Set EuclN} (hN0 : (volume : Measure EuclN)
      (N ∩ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) x₀) = 0) :
    riemannianVolumeMeasure (I := I) (M := M) g
      ((chartAt H x₀).source ∩
        {x : M | (toEuclidean (E := E)) ((extChartAt I x₀) x) ∈ N}) = 0 := by
  classical
  let T : Set EuclN :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) x₀
  let A : Set M := (chartAt H x₀).source ∩
    {x : M | (toEuclidean (E := E)) ((extChartAt I x₀) x) ∈ N}
  have hT : MeasurableSet T :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_measurableSet
      (I := I) (M := M) x₀
  have hNT0 : (volume : Measure EuclN) (N ∩ T) = 0 := hN0
  obtain ⟨K, hNT_sub, hK, hK0⟩ := exists_measurable_superset_of_null hNT0
  have hae : ∀ᵐ y ∂(volume : Measure EuclN), y ∉ K :=
    measure_eq_zero_iff_ae_notMem.mp hK0
  have hchart : ∀ᵐ x ∂chartLocalMeasure (I := I) g x₀,
      x ∈ (chartAt H x₀).source →
        (toEuclidean (E := E)) ((extChartAt I x₀) x) ∉ K :=
    DifferentialGeometry.Analysis.Sobolev.Chart.ae_chart_of_volume
      (I := I) (M := M) g x₀ hK.compl hae
  have hA_sub : A ⊆ (chartAt H x₀).source := inter_subset_left
  have hlocal : chartLocalMeasure (I := I) g x₀ A = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hchart] with x hx
    intro hxA
    have hx_source : x ∈ (chartAt H x₀).source := hxA.1
    have hx_ext : x ∈ (extChartAt I x₀).source := by
      rwa [extChartAt_source_eq_chartAt_source (I := I) (M := M)]
    have hxT : (toEuclidean (E := E)) ((extChartAt I x₀) x) ∈ T := by
      exact ⟨(extChartAt I x₀) x, (extChartAt I x₀).map_source hx_ext, rfl⟩
    exact hx hx_source (hNT_sub ⟨hxA.2, hxT⟩)
  calc
    riemannianVolumeMeasure (I := I) (M := M) g A =
        (riemannianVolumeMeasure (I := I) (M := M) g).restrict
          (chartAt H x₀).source A :=
      (Measure.restrict_eq_self _ hA_sub).symm
    _ = (chartLocalMeasure (I := I) g x₀).restrict
          (chartAt H x₀).source A := by
      rw [DifferentialGeometry.Analysis.Sobolev.Chart.volume_restrict_eq
        (I := I) (M := M) g x₀]
    _ = chartLocalMeasure (I := I) g x₀ A :=
      Measure.restrict_eq_self _ hA_sub
    _ = 0 := hlocal

theorem chart_model_null
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    {N : Set E} (hN0 : modelHaar (E := E) (N ∩ (extChartAt I x₀).target) = 0) :
    riemannianVolumeMeasure (I := I) (M := M) g
      ((chartAt H x₀).source ∩ {x : M | (extChartAt I x₀) x ∈ N}) = 0 := by
  classical
  let e := toEuclidean (E := E)
  have he : MeasurableEmbedding (e : E → EuclN) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have himage0 : (volume : Measure EuclN)
      (e '' (N ∩ (extChartAt I x₀).target)) = 0 := by
    rw [← map_toEuclidean_modelHaar_eq_volume (E := E)]
    rw [he.map_apply]
    rw [he.injective.preimage_image]
    exact hN0
  have htarget :
      DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
          (I := I) (M := M) x₀ = e '' (extChartAt I x₀).target := rfl
  have hEucl0 : (volume : Measure EuclN)
      ((e '' N) ∩ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) x₀) = 0 := by
    rw [htarget, ← Set.image_inter he.injective]
    exact himage0
  have hpull := chart_preimage_null (I := I) (M := M) g x₀ hEucl0
  have hset :
      (chartAt H x₀).source ∩
          {x : M | e ((extChartAt I x₀) x) ∈ e '' N} =
        (chartAt H x₀).source ∩ {x : M | (extChartAt I x₀) x ∈ N} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨y, hyN, hy⟩
      exact he.injective hy ▸ hyN
    · intro hxN
      exact ⟨(extChartAt I x₀) x, hxN, rfl⟩
  rw [hset] at hpull
  exact hpull

end Measure
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Chart/NullSets.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Differentiation/Rademacher.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry
namespace Integral
namespace Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem local_diff_ae
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {f : E → F} {s : Set E} (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂(modelHaar (E := E)),
      x ∈ s → DifferentiableWithinAt ℝ f s x := by
  let N : Set E := {x : E | x ∈ s ∧ ¬ DifferentiableWithinAt ℝ f s x}
  have hN : modelHaar (E := E) N = 0 := by
    apply measure_null_of_locally_null N
    intro x hx
    obtain ⟨K, t, ht, hft⟩ := hf hx.1
    obtain ⟨v, hv, hvt⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
    obtain ⟨u, huv, hu_open, hxu⟩ := mem_nhds_iff.mp hv
    let w : Set E := u ∩ s
    have hfw : LipschitzOnWith K f w := by
      apply hft.mono
      intro y hy
      exact hvt ⟨huv hy.1, hy.2⟩
    have hlocal : modelHaar (E := E) (N ∩ w) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hfw.ae_differentiableWithinAt_of_mem] with y hy
      intro hyNw
      have hys : y ∈ s := hyNw.2.2
      have hyu : y ∈ u := hyNw.2.1
      have hd : DifferentiableWithinAt ℝ f s y := (hy hyNw.2).congr_nhds <| by
        exact nhdsWithin_inter_of_mem
          (mem_nhdsWithin_of_mem_nhds (hu_open.mem_nhds hyu))
      exact hyNw.1.2 hd
    refine ⟨N ∩ w, ?_, hlocal⟩
    apply Filter.mem_of_superset (inter_mem_nhdsWithin N (hu_open.mem_nhds hxu))
    intro y hy
    exact ⟨hy.1, hy.2, hy.1.1⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN] with x hx
  intro hxs
  by_contra hxd
  exact hx ⟨hxs, hxd⟩

theorem chart_nondiff_null
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x₀ : M) (C : ℝ≥0)
    (hf : LipschitzOnWith C (f ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀).target) :
    riemannianVolumeMeasure (I := I) (M := M) g
      ((chartAt H x₀).source ∩
        {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x}) = 0 := by
  let N : Set E := {y : E | ¬ DifferentiableWithinAt ℝ
    (f ∘ (extChartAt I x₀).symm) (Set.range I) y}
  have hN : modelHaar (E := E) (N ∩ (extChartAt I x₀).target) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hf.ae_differentiableWithinAt_of_mem] with y hy
    intro hyN
    exact hyN.1 ((hy hyN.2).congr_nhds
      (nhdsWithin_extChartAt_target_eq_of_mem hyN.2))
  have hpull := chart_model_null (I := I) (M := M) g x₀ hN
  have hset :
      (chartAt H x₀).source ∩
          {x : M | (extChartAt I x₀) x ∈ N} =
        (chartAt H x₀).source ∩
          {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, N]
    refine and_congr_right_iff.mpr fun hx ↦ ?_
    rw [mdifferentiableAt_iff_source_of_mem_source hx,
      mdifferentiableWithinAt_iff_differentiableWithinAt]
  rwa [hset] at hpull

theorem chart_local_null
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x₀ : M)
    (hf : LocallyLipschitzOn (extChartAt I x₀).target
      (f ∘ (extChartAt I x₀).symm)) :
    riemannianVolumeMeasure (I := I) (M := M) g
      ((chartAt H x₀).source ∩
        {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x}) = 0 := by
  let N : Set E := {y : E | ¬ DifferentiableWithinAt ℝ
    (f ∘ (extChartAt I x₀).symm) (Set.range I) y}
  have hN : modelHaar (E := E) (N ∩ (extChartAt I x₀).target) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [local_diff_ae hf] with y hy
    intro hyN
    exact hyN.1 ((hy hyN.2).congr_nhds
      (nhdsWithin_extChartAt_target_eq_of_mem hyN.2))
  have hpull := chart_model_null (I := I) (M := M) g x₀ hN
  have hset :
      (chartAt H x₀).source ∩
          {x : M | (extChartAt I x₀) x ∈ N} =
        (chartAt H x₀).source ∩
          {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, N]
    refine and_congr_right_iff.mpr fun hx ↦ ?_
    rw [mdifferentiableAt_iff_source_of_mem_source hx,
      mdifferentiableWithinAt_iff_differentiableWithinAt]
  rwa [hset] at hpull

theorem nondiff_null
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ∀ x₀ : M, LocallyLipschitzOn (extChartAt I x₀).target
      (f ∘ (extChartAt I x₀).symm)) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} = 0 := by
  classical
  obtain ⟨s, hs⟩ := finite_chart_cover (H := H) (M := M)
  apply null_of_chart_cover (H := H)
    (riemannianVolumeMeasure (I := I) (M := M) g)
    {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} s
  · simpa only [hs] using (Set.subset_univ
      {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x})
  · intro x₀ hx₀
    rw [Set.inter_comm]
    exact chart_local_null (I := I) (M := M) g f x₀ (hf x₀)

end Measure
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Differentiation/Rademacher.lean ======
