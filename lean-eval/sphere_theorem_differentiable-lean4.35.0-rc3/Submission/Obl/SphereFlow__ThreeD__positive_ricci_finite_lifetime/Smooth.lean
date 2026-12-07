import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Defs

/-!
# Smoothness of the metric in coordinates

The flow hypothesis gives joint smoothness of `(t, x) ↦ g t` as a section of the bundle of
bilinear forms over `D × M`. In the chart and tangent trivialization at `x₀`, this is joint
smoothness of `(t, y) ↦ coordMetric g x₀ (t, y) u v` on `D × target`; each time slice is a
smooth Riemannian metric.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I]

theorem slice_contMDiff (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (D : Set ℝ)
    (hg : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod D Set.univ))
    {t : ℝ} (ht : t ∈ D) :
    ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)))
      (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((g t).inner x)) := by
  intro x
  have h1 := hg (t, x) ⟨ht, trivial⟩
  have h2 : ContMDiffAt I ((modelWithCornersSelf ℝ ℝ).prod I) (⊤ : ℕ∞) (fun x : M => (t, x)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact contMDiffWithinAt_univ.mp (h1.comp x h2.contMDiffWithinAt (fun x _ => ⟨ht, trivial⟩))

theorem coordMetric_contDiffOn (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (D : Set ℝ)
    (hg : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod D Set.univ))
    (x₀ : M) (u v : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E => coordMetric g x₀ p u v)
      (D ×ˢ (extChartAt I x₀).target) := by
  let ψ : ℝ × E → ℝ × M := fun p => (p.1, (extChartAt I x₀).symm p.2)
  have hψ : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ E))
      ((modelWithCornersSelf ℝ ℝ).prod I) (⊤ : ℕ∞) ψ (D ×ˢ (extChartAt I x₀).target) := by
    apply contMDiffOn_fst.prodMk
    exact (contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd (fun p hp => hp.2)
  have hmaps : MapsTo ψ (D ×ˢ (extChartAt I x₀).target) (Set.prod D Set.univ) :=
    fun p hp => ⟨hp.1, trivial⟩
  have hσψ := hg.comp hψ hmaps
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
  have hsrc : MapsTo ((fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) ∘ ψ) (D ×ˢ (extChartAt I x₀).target) e.source := by
    intro p hp
    have hq : (extChartAt I x₀).symm p.2 ∈ (chartAt H x₀).source := by
      have := (extChartAt I x₀).map_target hp.2
      simpa using this
    have hq' := mem_baseSet_of_mem_chart (I := I) hq
    rw [Trivialization.mem_source]
    exact Set.mem_inter hq' (Set.mem_inter hq' (Set.mem_univ _))
  have : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  have h4 := ((e.contMDiffOn_iff hsrc).mp hσψ).2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h4
  have h6 := ((contMDiffOn_iff_contDiffOn.mp h4).clm_apply (contDiffOn_const (c := u))).clm_apply
    (contDiffOn_const (c := v))
  refine h6.congr fun p hp => ?_
  have hq : (extChartAt I x₀).symm p.2 ∈ (chartAt H x₀).source := by
    have := (extChartAt I x₀).map_target hp.2
    simpa using this
  simp only [Function.comp_apply, e, ψ, hom_trivializationAt_apply]
  have hq' := mem_baseSet_of_mem_chart (I := I) hq
  rw [inCoordinates_apply_eq₂ hq' hq' (by simp)]
  simp only [coordMetric, coordMetric1, frameMap]
  rw [Trivialization.symmL_apply _ hq', Trivialization.symmL_apply _ hq']
  simp

end Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
