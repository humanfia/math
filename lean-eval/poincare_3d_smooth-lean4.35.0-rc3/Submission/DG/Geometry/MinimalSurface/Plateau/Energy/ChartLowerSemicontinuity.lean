-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PartitionOfUnity/FiniteSum.lean, DifferentialGeometry/Analysis/Integration/Integral/WeightedLowerSemicontinuity.lean, DifferentialGeometry/Topology/Manifold/PartitionOfUnity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartLowerSemicontinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Submission.DG.Topology.Order.LiminfSum
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Coordinates
import Submission.DG.Analysis.Sobolev.Manifold.ChartEnergy.Density

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PartitionOfUnity/FiniteSum.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set
open scoped Topology

namespace PartitionOfUnity

variable {ι M : Type*} [TopologicalSpace M]

theorem sum_finset_le_one {s₀ : Set M} (ρ : PartitionOfUnity ι M s₀)
    (s : Finset ι) (x : M) : (∑ i ∈ s, ρ i x) ≤ 1 := by
  classical
  calc
    _ ≤ ∑ i ∈ s ∪ ρ.finsupport x, ρ i x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun i _ _ => ρ.nonneg i x)
    _ = ∑ᶠ i, ρ i x := by
      symm
      apply finsum_eq_sum_of_support_subset
      intro i hi
      exact Finset.mem_union.mpr (Or.inr ((ρ.mem_finsupport x).mpr hi))
    _ ≤ 1 := ρ.sum_le_one x

end PartitionOfUnity

end

end
end
-- ====== end DifferentialGeometry/Topology/PartitionOfUnity/FiniteSum.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/WeightedLowerSemicontinuity.lean ======
section


section

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MeasureTheory

theorem sum_le_liminf_integral_of_subordinate_weighted_liminf
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ℕ → α → ℝ) (w : ι → ℕ → α → ℝ)
    (hf : ∀ n, Integrable (f n) μ) (hf0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hw : ∀ i ∈ s, ∀ n, AEStronglyMeasurable (w i n) μ)
    (hw0 : ∀ i ∈ s, ∀ n, ∀ᵐ x ∂μ, 0 ≤ w i n x)
    (hwsum : ∀ n, ∀ᵐ x ∂μ, ∑ i ∈ s, w i n x ≤ 1)
    {C : ℝ} (hbound : ∀ n, (∫ x, f n x ∂μ) ≤ C)
    (a : ι → ℝ)
    (ha : ∀ i ∈ s, a i ≤ liminf (fun n => ∫ x, w i n x * f n x ∂μ) atTop) :
    (∑ i ∈ s, a i) ≤ liminf (fun n => ∫ x, f n x ∂μ) atTop := by
  classical
  have hw1 (i : ι) (hi : i ∈ s) (n : ℕ) : ∀ᵐ x ∂μ, w i n x ≤ 1 := by
    have hpos : ∀ᵐ x ∂μ, ∀ j ∈ s, 0 ≤ w j n x := by
      exact (s.eventually_all).mpr fun j hj => hw0 j hj n
    filter_upwards [hpos, hwsum n] with x hx hsx
    exact (Finset.single_le_sum (fun j hj => hx j hj) hi).trans hsx
  have hint (i : ι) (hi : i ∈ s) (n : ℕ) : Integrable (fun x => w i n x * f n x) μ := by
    apply (hf n).bdd_mul (c := (1 : ℝ)) (hw i hi n)
    filter_upwards [hw0 i hi n, hw1 i hi n] with x hx hx1
    rwa [Real.norm_eq_abs, abs_of_nonneg hx]
  let q : ι → ℕ → ℝ := fun i n => ∫ x, w i n x * f n x ∂μ
  have hq0 (i : ι) (hi : i ∈ s) (n : ℕ) : 0 ≤ q i n :=
    integral_nonneg_of_ae ((hw0 i hi n).and (hf0 n) |>.mono
      fun _ h => mul_nonneg h.1 h.2)
  have hqE (i : ι) (hi : i ∈ s) (n : ℕ) : q i n ≤ ∫ x, f n x ∂μ := by
    apply integral_mono_ae (hint i hi n) (hf n)
    filter_upwards [hw1 i hi n, hf0 n] with x hx hf0x
    exact mul_le_of_le_one_left hf0x hx
  have hlo (i : ι) (hi : i ∈ s) : IsBoundedUnder (· ≥ ·) atTop (q i) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ q i n
    exact Eventually.of_forall (hq0 i hi)
  have hhi (i : ι) (hi : i ∈ s) : IsBoundedUnder (· ≤ ·) atTop (q i) := by
    refine ⟨C, ?_⟩
    change ∀ᶠ n in atTop, q i n ≤ C
    exact Eventually.of_forall fun n => (hqE i hi n).trans (hbound n)
  have hsumE (n : ℕ) : (∑ i ∈ s, q i n) ≤ ∫ x, f n x ∂μ := by
    rw [show (∑ i ∈ s, q i n) = ∫ x, (∑ i ∈ s, w i n x) * f n x ∂μ by
      simp only [Finset.sum_mul]
      exact (integral_finsetSum s (fun i hi => hint i hi n)).symm]
    have hsumint : Integrable (fun x => (∑ i ∈ s, w i n x) * f n x) μ := by
      simpa only [Finset.sum_mul] using integrable_finsetSum s (fun i hi => hint i hi n)
    apply integral_mono_ae hsumint (hf n)
    filter_upwards [hwsum n, hf0 n] with x hx hfx
    exact mul_le_of_le_one_left hfx hx
  have hsum := sum_liminf_le s q hlo hhi
  have hsumlo : IsBoundedUnder (· ≥ ·) atTop (fun n => ∑ i ∈ s, q i n) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ ∑ i ∈ s, q i n
    exact Eventually.of_forall fun n => Finset.sum_nonneg (fun i hi => hq0 i hi n)
  have hEhi : IsCoboundedUnder (· ≥ ·) atTop (fun n => ∫ x, f n x ∂μ) :=
    isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall hbound)
  have hsumle := liminf_le_liminf (Eventually.of_forall hsumE) hsumlo hEhi
  have heq : (∑ i ∈ s, q i) = (fun n => ∑ i ∈ s, q i n) := by
    funext n
    exact Finset.sum_apply n s q
  rw [heq] at hsum
  exact (Finset.sum_le_sum ha).trans (hsum.trans hsumle)

end MeasureTheory

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace PartitionOfUnity

variable {ι M : Type*} [TopologicalSpace M]

theorem sum_le_liminf_integral_of_weighted_liminf
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [MeasurableSpace M] [BorelSpace M]
    {s₀ : Set M} (ρ : PartitionOfUnity ι M s₀) (s : Finset ι)
    (U : ℕ → α → M) (hU : ∀ n, AEMeasurable (U n) μ)
    (f : ℕ → α → ℝ) (hf : ∀ n, Integrable (f n) μ)
    (hf0 : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    {C : ℝ} (hbound : ∀ n, (∫ x, f n x ∂μ) ≤ C)
    (a : ι → ℝ)
    (ha : ∀ i ∈ s, a i ≤ liminf (fun n => ∫ x, ρ i (U n x) * f n x ∂μ) atTop) :
    (∑ i ∈ s, a i) ≤ liminf (fun n => ∫ x, f n x ∂μ) atTop := by
  apply MeasureTheory.sum_le_liminf_integral_of_subordinate_weighted_liminf
    s f (fun i n x => ρ i (U n x)) hf hf0
  · intro i _ n
    exact ((ρ i).continuous.measurable.comp_aemeasurable (hU n)).aestronglyMeasurable
  · exact fun i _ n => Eventually.of_forall fun x => ρ.nonneg i (U n x)
  · exact fun n => Eventually.of_forall fun x => ρ.sum_finset_le_one s (U n x)
  · exact hbound
  · exact ha

end PartitionOfUnity

end

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/WeightedLowerSemicontinuity.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PartitionOfUnity.lean ======
section


section

open Set Manifold
open scoped Manifold Topology ContDiff

namespace SmoothPartitionOfUnity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_isSubordinate_chartAt_source_inter_interior :
    ∃ rho : SmoothPartitionOfUnity M I M univ,
      rho.IsSubordinate (fun x => (chartAt H x).source) ∧
      ∀ x ∈ I.interior M, tsupport (rho x) ⊆ I.interior M := by
  classical
  let U : M → Set M := fun x => if x ∈ I.interior M then
    (chartAt H x).source ∩ I.interior M else (chartAt H x).source
  have hUopen (x : M) : IsOpen (U x) := by
    dsimp only [U]
    split_ifs
    · exact (chartAt H x).open_source.inter (I.isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    · exact (chartAt H x).open_source
  have hUcover : (univ : Set M) ⊆ ⋃ x, U x := by
    intro x _
    apply mem_iUnion_of_mem x
    dsimp only [U]
    split_ifs with hx
    · exact ⟨mem_chart_source H x, hx⟩
    · exact mem_chart_source H x
  obtain ⟨rho, hrho⟩ := exists_isSubordinate I isClosed_univ U hUopen hUcover
  refine ⟨rho, ?_, ?_⟩
  · intro x y hy
    have h := hrho x hy
    dsimp only [U] at h
    split_ifs at h
    · exact h.1
    · exact h
  · intro x hx y hy
    have h := hrho x hy
    dsimp only [U] at h
    rw [ite_eq_left hx] at h
    exact h.2

end SmoothPartitionOfUnity

end

section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem exists_countable_compactly_supported_chart_partition
    (χ : ∀ p : M, SmoothBumpFunction I p) :
    ∃ (ι : Type u), Countable ι ∧ ∃ (center : ι → M)
      (ρ : SmoothPartitionOfUnity ι I M univ),
      (∀ i, HasCompactSupport (ρ i : M → ℝ)) ∧
      (∀ i, tsupport (ρ i : M → ℝ) ⊆
        interior {p | χ (center i) p = 1} ∩ (extChartAt I (center i)).source) ∧
      (∀ (t : Finset ι) (p : M), (∑ i ∈ t, ρ i p) ≤ 1) ∧
      ∀ p : M, ∑ᶠ i, ρ i p = 1 := by
  let U : M → Set M := fun p => interior {q | χ p q = 1} ∩ (chartAt H p).source
  have hU (p : M) : U p ∈ 𝓝 p :=
    inter_mem (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.mpr (χ p).eventuallyEq_one))
      ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))
  obtain ⟨ι, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate I isClosed_univ
    (fun p _ => hU p)
  let : Encodable ι := fs.locallyFinite.encodable (fun i => (fs i).nonempty_support)
  let ρ := fs.toSmoothPartitionOfUnity
  have hsub := hfs.toSmoothPartitionOfUnity
  refine ⟨ι, inferInstance, fs.c, ρ, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (fs i).hasCompactSupport.mono (fs.support_toSmoothPartitionOfUnity_subset i)
  · intro i
    simpa only [U, extChartAt_source] using hsub i
  · intro t p
    exact ρ.toPartitionOfUnity.sum_finset_le_one t p
  · intro p
    exact ρ.sum_eq_one (mem_univ p)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartitionOfUnity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartLowerSemicontinuity.lean ======
section


section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_chart_partition_energy_le_liminf
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (u : ℕ → C(closedDisk, M)) (v : ℂ → M) {A : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (C : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A) :
    ∃ (ι : Type u), Countable ι ∧ ∃ (center : ι → M)
      (χ : ∀ i, SmoothBumpFunction 𝓘(ℝ, E) (center i))
      (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ),
      (∀ i, HasCompactSupport (ρ i : M → ℝ)) ∧
      (∀ i, tsupport (ρ i : M → ℝ) ⊆
        interior {p | χ i p = 1} ∩ (extChartAt 𝓘(ℝ, E) (center i)).source) ∧
      let Φ (i : ι) : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞ :=
        (extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ (center i)).symm
      let P (i : ι) (p : M) : EuclideanSpace ℝ (Fin m) := L (χ i p • (Φ i).symm p)
      let B (i : ι) (p : M) : EuclideanSpace ℝ (Fin m) →L[ℝ]
          EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
        (ρ i p • pullbackMetricCoefficients g (Φ i) ((Φ i).symm p)).bilinearComp
          L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
      let e := Complex.orthonormalBasisOneI.repr.symm
      ∃ hv : ∀ i, ∀ k : Fin m,
          DeGiorgi.MemW1pWitness 2 (fun x => P i (v (e x)) k) (ball 0 1),
        let a (i : ι) : ℝ := (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball 0 1,
          B i (v (e x)) (WithLp.toLp 2 (fun k => (hv i k).weakGrad x j))
            (WithLp.toLp 2 (fun k => (hv i k).weakGrad x j)))
        (∀ i, 0 ≤ a i) ∧
        (∀ s : Finset ι, (∑ i ∈ s, a i) ≤ liminf (fun n => ∫ z in closedBall (0 : ℂ) 1,
          diskMapEnergyDensity g (diskExtension (u n)) z) atTop) ∧
        Summable a ∧ (∑' i, a i) ≤ liminf (fun n => ∫ z in closedBall (0 : ℂ) 1,
          diskMapEnergyDensity g (diskExtension (u n)) z) atTop := by
  classical
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let χ₀ (p : M) : SmoothBumpFunction 𝓘(ℝ, E) p := Classical.choice inferInstance
  obtain ⟨ι, hι, center, ρ, hρc, hρsupport, _, _⟩ :=
    exists_countable_compactly_supported_chart_partition χ₀
  let χ (i : ι) : SmoothBumpFunction 𝓘(ℝ, E) (center i) := χ₀ (center i)
  let Φ (i : ι) : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞ :=
    (extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ (center i)).symm
  let P (i : ι) (p : M) : EuclideanSpace ℝ (Fin m) := L (χ i p • (Φ i).symm p)
  let B (i : ι) (p : M) : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (ρ i p • pullbackMetricCoefficients g (Φ i) ((Φ i).symm p)).bilinearComp
      L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  let e := Complex.orthonormalBasisOneI.repr.symm
  have hχsupport (i : ι) : tsupport (χ i : M → ℝ) ⊆ (Φ i).target := by
    change tsupport (χ i : M → ℝ) ⊆ (extChartAt 𝓘(ℝ, E) (center i)).source
    rw [extChartAt_source]
    exact (χ i).tsupport_subset_chartAt_source
  have hρtarget (i : ι) : tsupport (ρ i : M → ℝ) ⊆
      interior {p | χ i p = 1} ∩ (Φ i).target := hρsupport i
  have hlocal (i : ι) : ∃ hv : ∀ k : Fin m,
      DeGiorgi.MemW1pWitness 2 (fun x => P i (v (e x)) k) (ball 0 1),
      (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball 0 1,
        B i (v (e x)) (WithLp.toLp 2 (fun k => (hv k).weakGrad x j))
          (WithLp.toLp 2 (fun k => (hv k).weakGrad x j))) ≤
        liminf (fun n => ∫ z in closedBall (0 : ℂ) 1,
          ρ i (diskExtension (u n) z) * diskMapEnergyDensity g (diskExtension (u n)) z)
          atTop := by
    exact exists_weighted_chart_energy_le_liminf_of_cutoffs g L (Φ i) (χ i) (ρ i)
      (χ i).contMDiff (χ i).hasCompactSupport (hχsupport i)
      (ρ i).contMDiff (hρc i) (ρ.nonneg i) (hρtarget i) u v hLip hae henergy
  choose hv hlocalbound using hlocal
  let a (i : ι) : ℝ := (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball 0 1,
    B i (v (e x)) (WithLp.toLp 2 (fun k => (hv i k).weakGrad x j))
      (WithLp.toLp 2 (fun k => (hv i k).weakGrad x j)))
  have ha0 (i : ι) : 0 ≤ a i := by
    apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    apply Finset.sum_nonneg
    intro j _
    apply integral_nonneg
    intro x
    change 0 ≤ ρ i (v (e x)) * pullbackMetricCoefficients g (Φ i) ((Φ i).symm (v (e x)))
      (L.symm (WithLp.toLp 2 (fun k => (hv i k).weakGrad x j)))
      (L.symm (WithLp.toLp 2 (fun k => (hv i k).weakGrad x j)))
    exact mul_nonneg (ρ.nonneg i _) ((pullbackMetricCoefficients_isPosSemidef
      g (Φ i) ((Φ i).symm (v (e x)))).isNonneg.nonneg _)
  have hfinite (s : Finset ι) : (∑ i ∈ s, a i) ≤
      liminf (fun n => ∫ z in closedBall (0 : ℂ) 1,
        diskMapEnergyDensity g (diskExtension (u n)) z) atTop := by
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    have hU (n : ℕ) : AEMeasurable (diskExtension (u n))
        (volume.restrict (closedBall (0 : ℂ) 1)) :=
      ((u n).continuous.comp diskRetraction_lipschitz.continuous).measurable.aemeasurable
    have hInt (n : ℕ) : IntegrableOn (diskMapEnergyDensity g (diskExtension (u n)))
        (closedBall (0 : ℂ) 1) := by
      obtain ⟨C, hC⟩ := hLip n
      exact integrable_diskMapEnergyDensity g hC
    have hnonneg (n : ℕ) : ∀ᵐ z ∂volume.restrict (closedBall (0 : ℂ) 1),
        0 ≤ diskMapEnergyDensity g (diskExtension (u n)) z :=
      Eventually.of_forall fun z => div_nonneg
        (add_nonneg (metric_inner_self_nonneg g _ _) (metric_inner_self_nonneg g _ _))
        (by norm_num)
    exact ρ.toPartitionOfUnity.sum_le_liminf_integral_of_weighted_liminf s
      (fun n => diskExtension (u n)) hU
      (fun n => diskMapEnergyDensity g (diskExtension (u n))) hInt hnonneg henergy a
      (fun i _ => hlocalbound i)
  exact ⟨ι, hι, center, χ, ρ, hρc, hρsupport, hv, ha0, hfinite,
    summable_of_sum_le ha0 hfinite, Real.tsum_le_of_sum_le ha0 hfinite⟩

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_chart_partition_energy_density_le_liminf
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (u : ℕ → C(closedDisk, M)) (v : ℂ → M) {A : ℝ}
    (hLip : ∀ n, ∃ C : ℝ≥0, ∀ z w,
      riemannianEDistOf g (u n z) (u n w) ≤ (C : ℝ≥0∞) * edist z w)
    (hae : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension (u n)) z) ≤ A) :
    ∃ (ι : Type u), Countable ι ∧ ∃ (center : ι → M)
      (χ : ∀ i, SmoothBumpFunction 𝓘(ℝ, E) (center i))
      (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ),
      (∀ i, HasCompactSupport (ρ i : M → ℝ)) ∧
      (∀ i, tsupport (ρ i : M → ℝ) ⊆
        interior {p | χ i p = 1} ∩ (extChartAt 𝓘(ℝ, E) (center i)).source) ∧
      let Φ (i : ι) : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞ :=
        (extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ (center i)).symm
      let P (i : ι) (p : M) : EuclideanSpace ℝ (Fin m) := L (χ i p • (Φ i).symm p)
      let e := Complex.orthonormalBasisOneI.repr.symm
      ∃ hw : ∀ i, ∀ k : Fin m,
          DeGiorgi.MemW1pWitness 2 (fun x => P i (v (e x)) k) (ball 0 1),
        let D := chartPartitionEnergyDensity g L Φ (fun i => χ i)
          ρ.toPartitionOfUnity (fun x => v (e x)) hw
        (∀ x, 0 ≤ D x) ∧ Integrable D (volume.restrict (ball 0 1)) ∧
          (∫ x in ball 0 1, D x) ≤ liminf (fun n => ∫ z in closedBall (0 : ℂ) 1,
            diskMapEnergyDensity g (diskExtension (u n)) z) atTop := by
  classical
  let : NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  obtain ⟨ι, hι, center, χ, ρ, hρc, hρsupport, hw, _, _, hsummable, hbound⟩ :=
    exists_chart_partition_energy_le_liminf g L u v hLip hae henergy
  let : Countable ι := hι
  let Φ (i : ι) : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞ :=
    (extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ (center i)).symm
  let B (i : ι) (p : M) : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (ρ i p • pullbackMetricCoefficients g (Φ i) ((Φ i).symm p)).bilinearComp
      L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let w : EuclideanSpace ℝ (Fin 2) → M := fun x => v (e x)
  let a (i : ι) : ℝ := (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball 0 1,
    B i (w x) (WithLp.toLp 2 (fun k => (hw i k).weakGrad x j))
      (WithLp.toLp 2 (fun k => (hw i k).weakGrad x j)))
  change Summable a at hsummable
  change (∑' i, a i) ≤ _ at hbound
  have hball : e ⁻¹' ball (0 : ℂ) 1 = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_preimage, mem_ball_zero_iff, e.norm_map]
  have he := e.measurePreserving.restrict_preimage (s := ball (0 : ℂ) 1) measurableSet_ball
  rw [hball] at he
  have hwm : AEMeasurable w (volume.restrict (ball 0 1)) :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n =>
      (((u n).continuous.comp diskRetraction_lipschitz.continuous).comp
        e.continuous).measurable.aemeasurable)
      (he.quasiMeasurePreserving.ae hae)
  have hρtarget (i : ι) : tsupport (ρ i : M → ℝ) ⊆ (Φ i).target :=
    fun p hp => (hρsupport i hp).2
  have hterm (i : ι) : (∫ x in ball 0 1,
      ρ i (w x) * weakChartEnergyDensity g L (Φ i) (χ i) w (hw i) x) = a i := by
    have hi := (weighted_chart_energy_density_nonneg_integrable g (Φ i) L (χ i) (ρ i)
      (ρ i).contMDiff.continuous (hρc i) (hρtarget i) (ρ.nonneg i) hwm (hw i)).2.2.2
    calc
      (∫ x in ball 0 1, ρ i (w x) * weakChartEnergyDensity g L (Φ i) (χ i) w (hw i) x) =
          ∫ x in ball 0 1, (1 / 2 : ℝ) * ∑ j : Fin 2,
            B i (w x) (WithLp.toLp 2 (fun k => (hw i k).weakGrad x j))
              (WithLp.toLp 2 (fun k => (hw i k).weakGrad x j)) := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [weakChartEnergyDensity, B, ContinuousLinearMap.bilinearComp_apply,
          ContinuousLinearEquiv.coe_coe, smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum]
        ring
      _ = a i := hi
  have hs : Summable (fun i => ∫ x in ball 0 1,
      ρ i (w x) * weakChartEnergyDensity g L (Φ i) (χ i) w (hw i) x) := by
    simpa only [hterm] using hsummable
  obtain ⟨hint, hintEq⟩ := integrable_chartPartitionEnergyDensity g L Φ (fun i => χ i)
    ρ.toPartitionOfUnity hρc hρtarget hwm hw hs
  have hnonneg (x : EuclideanSpace ℝ (Fin 2)) :
      0 ≤ chartPartitionEnergyDensity g L Φ (fun i => χ i) ρ.toPartitionOfUnity w hw x :=
    tsum_nonneg fun i => mul_nonneg (ρ.nonneg i _)
      (weakChartEnergyDensity_nonneg g L (Φ i) (χ i) w (hw i) x)
  refine ⟨ι, hι, center, χ, ρ, hρc, hρsupport, hw, hnonneg, hint, ?_⟩
  rw [hintEq]
  change (∑' i, ∫ x in ball 0 1,
    ρ i (w x) * weakChartEnergyDensity g L (Φ i) (χ i) w (hw i) x) ≤ _
  simpa only [hterm] using hbound

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ChartLowerSemicontinuity.lean ======
