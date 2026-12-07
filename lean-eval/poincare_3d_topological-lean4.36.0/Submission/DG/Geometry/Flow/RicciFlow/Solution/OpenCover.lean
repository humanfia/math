-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/OpenCover/ProductContinuity.lean, DifferentialGeometry/Geometry/Metric/Family/TimeGluing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/OpenCover.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Sets.Opens
import Submission.DG.Geometry.Metric.ChartGluing
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Congruence
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Geometry.Metric.Family.OpenCover

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/OpenCover/ProductContinuity.lean ======
section

set_option autoImplicit false
open Set TopologicalSpace Filter

theorem continuousOn_of_open_cover_prod
    {P M N ι : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]
    (U : ι → Opens M) (hcover : ∀ x : M, ∃ i, x ∈ U i)
    {A : Set P} {B : Set M} {f : P × M → N}
    (hf : ∀ i, ContinuousOn
      (fun p : P × U i => f (p.1, (p.2 : M))) (A ×ˢ (Subtype.val ⁻¹' B))) :
    ContinuousOn f (A ×ˢ B) := by
  rintro ⟨t, x⟩ hp
  obtain ⟨i, hxi⟩ := hcover x
  let y : U i := ⟨x, hxi⟩
  let phi : P × U i → P × M := fun q => (q.1, (q.2 : M))
  have hemb : Topology.IsOpenEmbedding phi :=
    Topology.IsOpenEmbedding.id.prodMap (U i).isOpen.isOpenEmbedding_subtypeVal
  have h := hf i (t, y) ⟨hp.1, hp.2⟩
  change Tendsto (f ∘ phi) (nhdsWithin (t, y) (phi ⁻¹' (A ×ˢ B))) (nhds (f (t, x))) at h
  change Tendsto f (nhdsWithin (t, x) (A ×ˢ B)) (nhds (f (t, x)))
  rw [← hemb.map_nhdsWithin_preimage_eq (A ×ˢ B) (t, y)]
  exact h
end
-- ====== end DifferentialGeometry/Topology/OpenCover/ProductContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/TimeGluing.lean ======
section


set_option autoImplicit false
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} {T : Type*}

theorem exists_metric_family_of_compatible_open_covers
    (U : ι → Opens M) (J : ι → Set T) (A : Set T) (hA : A.Nonempty)
    (g : ∀ i, T → SmoothRiemannianMetric I (U i))
    (hcover : ∀ t ∈ A, ∀ x : M, ∃ i, t ∈ J i ∧ x ∈ U i)
    (hcompat : ∀ i j t, t ∈ A → t ∈ J i → t ∈ J j →
      (g i t).restrictOpenOfSubset (inf_le_left : U i ⊓ U j ≤ U i) =
        (g j t).restrictOpenOfSubset (inf_le_right : U i ⊓ U j ≤ U j)) :
    ∃ G : T → SmoothRiemannianMetric I M,
      ∀ i t, t ∈ A → t ∈ J i → (G t).restrictOpen (U i) = g i t := by
  classical
  have hexists (t : A) : ∃ G : SmoothRiemannianMetric I M,
      ∀ i, (t : T) ∈ J i → G.restrictOpen (U i) = g i t := by
    let V (i : {i : ι // (t : T) ∈ J i}) := U i.val
    obtain ⟨G, hG, _⟩ := exists_unique_metric_of_open_cover
      V (fun i => g i.val t) (by
        intro x
        obtain ⟨i, hi, hx⟩ := hcover t t.property x
        exact ⟨⟨i, hi⟩, hx⟩) (by
        intro i j x hi hj v w
        have h := congrArg
          (fun k : SmoothRiemannianMetric I ↥(U i.val ⊓ U j.val) =>
            k.inner ⟨x, hi, hj⟩ v w)
          (hcompat i.val j.val t t.property i.property j.property)
        exact h)
    exact ⟨G, fun i hi => hG ⟨i, hi⟩⟩
  let G : A → SmoothRiemannianMetric I M := fun t => (hexists t).choose
  let base : A := ⟨hA.choose, hA.choose_spec⟩
  refine ⟨fun t => if ht : t ∈ A then G ⟨t, ht⟩ else G base, ?_⟩
  intro i t ht hJ
  dsimp only
  rw [dite_eq_left ht]
  exact (hexists ⟨t, ht⟩).choose_spec i hJ

end DifferentialGeometry.Geometry.Metric
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/TimeGluing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/OpenCover.lean ======
section


set_option autoImplicit false

noncomputable section
open Set Bundle TopologicalSpace
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem isSolutionOn_of_open_cover
    {D : RealTimeInterval} (g : ℝ → SmoothRiemannianMetric I M)
    {ι : Type*} (U : ι → Opens M) (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (hg : ∀ i, IsSolutionOn ({ base.metric := fun t => (g t).restrictOpen (U i) } :
      SolutionOn (I := I) (M := U i) D)) :
    IsSolutionOn ({ base.metric := g } : SolutionOn (I := I) (M := M) D) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply isSolutionOn_of_reg g (MetricFamilySmoothOn.of_open_cover U hcover
    (fun i => (hg i).smoothMetric))
  · intro t ht x v w
    obtain ⟨i, hxi⟩ := hcover x
    have h := ((hg i).equation ⟨t, ht⟩ ⟨x, hxi⟩ v w).hasDerivAt (D.regular_mem_nhds ht)
    change HasDerivAt (fun s => (g s).inner x v w)
      (-2 * metricRicciAt (I := I) ((g t).restrictOpen (U i)) ⟨x, hxi⟩
        (vec2 v w)) t at h
    rw [metricRicciAt_apply_eq_ricciTensor (I := I) ((g t).restrictOpen (U i))
      (⟨x, hxi⟩ : U i) v w] at h
    have hr := DifferentialGeometry.CheegerGromovCompactness.ricciTensor_restrictOpen (I := I) (g t) (U i) (⟨x, hxi⟩ : U i) v w
    rw [mfderiv_subtype_val (I := I) (U i) (⟨x, hxi⟩ : U i)] at hr
    exact h.congr_deriv (congrArg (fun r : ℝ => -2 * r) hr)
  · apply continuousOn_of_open_cover_prod U hcover
    intro i
    have heq (q : ℝ × U i) :
        metricScalarAt (I := I) ((g q.1).restrictOpen (U i)) q.2 =
          metricScalarAt (I := I) (g q.1) (q.2 : M) :=
      metricScalarAt_restrictOpen (g q.1) (U i) q.2
    have hc : ContinuousOn
        (fun q : ℝ × U i => metricScalarAt (I := I) ((g q.1).restrictOpen (U i)) q.2)
        (D.carrier ×ˢ univ) := (hg i).scalarCont
    simp only [preimage_univ]
    exact hc.congr (fun q _ => (heq q).symm)
  · intro t ht x
    obtain ⟨i, hxi⟩ := hcover x
    have heq : (fun s => metricScalarAt (I := I) ((g s).restrictOpen (U i)) ⟨x, hxi⟩) =
        (fun s => metricScalarAt (I := I) (g s) x) := by
      funext s
      exact metricScalarAt_restrictOpen (g s) (U i) ⟨x, hxi⟩
    have h := (hg i).scalarTime ht Subset.rfl ⟨x, hxi⟩
    change DifferentiableWithinAt ℝ
      (fun s => metricScalarAt (I := I) ((g s).restrictOpen (U i)) ⟨x, hxi⟩) D.carrier t at h
    rwa [heq] at h
  · apply tensor0SFamilyContinuousOnSet.of_open_cover U _ hcover
    intro i
    apply (hg i).ricciCont.congr
    intro t _ x
    ext slots
    exact (metricRicci_restrictOpen_eval (g t) (U i) x slots).trans (by
      simp only [mfderiv_subtype_val_apply]
      rfl)
  · apply tensor0SFamilyContinuousOnSet.of_open_cover U _ hcover
    intro i
    apply (hg i).rm04Cont.congr
    intro t _ x
    ext slots
    exact (metricRm04_restrictOpen_eval (g t) (U i) x slots).trans (by
      simp only [mfderiv_subtype_val_apply]
      rfl)

theorem exists_solution_of_compatible_open_cover
    {D : RealTimeInterval} {ι : Type*} (U : ι → Opens M)
    (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (U i))
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } : SolutionOn (I := I) (M := U i) D))
    (hcompat : ∀ i j t, t ∈ D.carrier →
      (g i t).restrictOpenOfSubset (inf_le_left : U i ⊓ U j ≤ U i) =
        (g j t).restrictOpenOfSubset (inf_le_right : U i ⊓ U j ≤ U j)) :
    ∃ G : ℝ → SmoothRiemannianMetric I M,
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := M) D) ∧
      ∀ i t, t ∈ D.carrier → (G t).restrictOpen (U i) = g i t := by
  obtain ⟨G, hG⟩ := DifferentialGeometry.Geometry.Metric.exists_metric_family_of_compatible_open_covers U
    (fun _ => D.carrier) D.carrier ⟨D.initial, D.initial_mem⟩ g
    (fun t ht x => by
      obtain ⟨i, hi⟩ := hcover x
      exact ⟨i, ht, hi⟩)
    (fun i j t ht _ _ => hcompat i j t ht)
  refine ⟨G, isSolutionOn_of_open_cover G U hcover (fun i => ?_),
    fun i t ht => hG i t ht ht⟩
  exact (hg i).congr_metric (fun t ht => (hG i t ht ht).symm)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Solution/OpenCover.lean ======
