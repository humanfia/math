import Mathlib
import Submission.Obl.SphereFlow__metric_regularity
import Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds.Extension
import Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds.Coordinates
import Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds.Limit

/-!
# Local smooth extension of the coordinates of the metric up to time `T`

In the chart at `x₀`, the matrix entries of the metric in the trivialization at `x₀` agree near
`x₀` with the pairings `g(X_i, X_j)` of global smooth vector fields (`exists_smooth_symm`), whose
jets are bounded by hypothesis. The Euclidean extension theorem then extends each entry, and
hence the coordinate bilinear form, smoothly to the closed slab.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds

set_option synthInstance.maxHeartbeats 400000

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]

theorem exists_local_extension {T : ℝ} (hT : 0 < T)
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hjet : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, ∀ s : Set E, IsCompact s → s ⊆ (extChartAt I x).target → ∀ k : ℕ, ∃ B : ℝ,
        ∀ t ∈ Ico (T / 2) T, ∀ y ∈ s,
          ‖iteratedFDeriv ℝ k (fun p : ℝ × E => (g p.1).inner ((extChartAt I x).symm p.2)
            (X ((extChartAt I x).symm p.2)) (Y ((extChartAt I x).symm p.2))) (t, y)‖ ≤ B)
    (x₀ : M) :
    ∃ r > 0, ∃ F : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ,
      Metric.ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧
      ContDiffOn ℝ ∞ F (closure (Ioo (T / 2) T ×ˢ Metric.ball (extChartAt I x₀ x₀) r)) ∧
      EqOn F (coordFun (fun t => (g t).inner) x₀)
        (Ioo (T / 2) T ×ˢ Metric.ball (extChartAt I x₀ x₀) r) := by
  set φ := extChartAt I x₀ with hφ
  set e := trivializationAt E (TangentSpace I : M → Type _) x₀ with he
  set b := Module.finBasis ℝ E with hb
  choose X hX hXe using fun i =>
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) x₀ (b i)
  have hall : ∀ᶠ y in 𝓝 x₀, ∀ i, X i y = e.symm y (b i) := Filter.eventually_all.mpr hXe
  have hU : φ.target ∩ φ.symm ⁻¹' {y | ∀ i, X i y = e.symm y (b i)} ∈ 𝓝 (φ x₀) := by
    refine inter_mem ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀)) ?_
    apply (continuousAt_extChartAt_symm x₀).preimage_mem_nhds
    rw [extChartAt_to_inv]
    exact hall
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.mp hU
  have hr : 0 < r' / 2 := by positivity
  have hsub : Metric.ball (φ x₀) (r' / 2) ⊆ Metric.ball (φ x₀) r' :=
    Metric.ball_subset_ball (by linarith)
  set S := Ioo (T / 2) T ×ˢ Metric.ball (φ x₀) (r' / 2) with hS
  have hSopen : IsOpen S := isOpen_Ioo.prod Metric.isOpen_ball
  have hSconv : Convex ℝ S := (convex_Ioo _ _).prod (convex_ball _ _)
  -- smoothness of the coordinates on `S`
  have hsmooth : ContDiffOn ℝ ∞ (coordFun (fun t => (g t).inner) x₀) S := by
    intro q hq
    have hzt : q.2 ∈ φ.target := (hball (hsub hq.2)).1
    have hq0 : 0 < q.1 := by linarith [hq.1.1]
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_coordFun (I := I) hzt
    have hmem : Ico 0 T ×ˢ (univ : Set M) ∈ 𝓝 (q.1, φ.symm q.2) :=
      prod_mem_nhds (Ico_mem_nhds hq0 hq.1.2) univ_mem
    exact (hg _ ⟨⟨hq0.le, hq.1.2⟩, mem_univ _⟩).contMDiffAt hmem
  -- extension of each matrix entry
  have hext : ∀ i j, ∃ F' : ℝ × E → ℝ, ContDiffOn ℝ ∞ F' (closure S) ∧
      EqOn F' (fun q => coordFun (fun t => (g t).inner) x₀ q (b i) (b j)) S := by
    intro i j
    apply exists_contDiffOn_closure hSopen hSconv
    · exact (hsmooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    · intro k
      have hcs : Metric.closedBall (φ x₀) (r' / 2) ⊆ φ.target := fun z hz =>
        (hball (Metric.closedBall_subset_ball (by linarith) hz)).1
      obtain ⟨B, hB⟩ := hjet (X i) (X j) (hX i) (hX j) x₀ (Metric.closedBall (φ x₀) (r' / 2))
        (isCompact_closedBall _ _) hcs k
      refine ⟨B, fun q hq => ?_⟩
      have hmem : (univ : Set ℝ) ×ˢ Metric.ball (φ x₀) r' ∈ 𝓝 q :=
        prod_mem_nhds univ_mem (Metric.isOpen_ball.mem_nhds (hsub hq.2))
      have heq : (fun p : ℝ × E => (g p.1).inner (φ.symm p.2) (X i (φ.symm p.2))
          (X j (φ.symm p.2))) =ᶠ[𝓝 q]
          (fun q => coordFun (fun t => (g t).inner) x₀ q (b i) (b j)) := by
        refine Filter.eventually_of_mem hmem ?_
        rintro ⟨t, z⟩ ⟨-, hz⟩
        have hz2 := hball hz
        have hXz : ∀ i, X i (φ.symm z) = e.symm (φ.symm z) (b i) := hz2.2
        dsimp only
        rw [coordFun_apply _ x₀ hz2.1, hXz i, hXz j]
      rw [← (heq.iteratedFDeriv ℝ k).eq_of_nhds]
      exact hB q.1 ⟨hq.1.1.le, hq.1.2⟩ q.2 (Metric.ball_subset_closedBall hq.2)
  choose F' hF'smooth hF'eq using hext
  refine ⟨r' / 2, hr, fun q => ∑ i, ∑ j, F' i j q • elemBilin b i j, ?_, ?_, ?_⟩
  · intro z hz
    exact (hball (hsub hz)).1
  · apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    haveI : IsBoundedSMul ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
      NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
    exact (hF'smooth i j).smul_const (elemBilin b i j)
  · intro q hq
    dsimp only
    rw [bilin_eq_sum b (coordFun (fun t => (g t).inner) x₀ q)]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hF'eq i j hq]

end Local

end Submission.Obl.SphereFlow__Ricci__metric_endpoint_of_jet_bounds
