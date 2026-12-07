import Submission.Obl.SphereFlow__Ricci__glue_classical_restart.SlabEvolution

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__glue_classical_restart

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Joint smoothness can be recovered from the scalar coordinate pairings. -/
lemma smooth_of_coordMetric
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (J : Set ℝ)
    (hg : ∀ x u v, ContDiffOn ℝ ∞ (fun p => coordMetric g x p u v)
      (J ×ˢ (extChartAt I x).target)) : Smooth g J := by
  intro p hp
  let x := p.2
  let e := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun q : M => TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) x
  let σ := fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun q => TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)
  let C := fun p : ℝ × E => (e (σ (p.1, (extChartAt I x).symm p.2))).2
  have hC : ContDiffOn ℝ ∞ C (J ×ˢ (extChartAt I x).target) := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    apply (hg x u v).congr
    intro q hq
    have hq' := mem_baseSet_of_mem_chart (I := I) (mem_source_of_mem_target hq.2)
    simp only [C, σ, e, hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hq' hq' (by simp)]
    simp only [coordMetric, coordMetric1, frameMap]
    rw [Trivialization.symmL_apply _ hq', Trivialization.symmL_apply _ hq']
    simp
  have hCM : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ E))
      (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)) ∞ C (J ×ˢ (extChartAt I x).target) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiffOn_iff_contDiffOn.mpr hC
  let ψ := fun q : ℝ × M => (q.1, extChartAt I x q.2)
  have hψ : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ E)) ∞ ψ
      (J ×ˢ (chartAt H x).source) := by
    apply contMDiffOn_fst.prodMk
    exact contMDiffOn_extChartAt.comp contMDiffOn_snd (fun q hq => hq.2)
  have hmaps : MapsTo ψ (J ×ˢ (chartAt H x).source) (J ×ˢ (extChartAt I x).target) := by
    intro q hq
    exact ⟨hq.1, (extChartAt I x).map_source (by simpa using hq.2)⟩
  have hsnd : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun q => (e (σ q)).2)
      (J ×ˢ (chartAt H x).source) := by
    apply (hCM.comp hψ hmaps).congr
    intro q hq
    simp only [Function.comp_apply, C, ψ]
    rw [(extChartAt I x).left_inv (by simpa using hq.2)]
  have hsrc : MapsTo σ (J ×ˢ (chartAt H x).source) e.source := by
    intro q hq
    have hq' := mem_baseSet_of_mem_chart (I := I) hq.2
    rw [Trivialization.mem_source]
    exact ⟨hq', hq', trivial⟩
  have : ∀ q : M, ContinuousAdd (TangentSpace I q →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  have hσ : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞ σ
      (J ×ˢ (chartAt H x).source) :=
    (e.contMDiffOn_iff hsrc).mpr ⟨contMDiffOn_snd, hsnd⟩
  apply (hσ p ⟨hp.1, mem_chart_source H p.2⟩).mono_of_mem_nhdsWithin
  apply mem_nhdsWithin.2
  refine ⟨univ ×ˢ (chartAt H x).source, isOpen_univ.prod (chartAt H x).open_source,
    ⟨trivial, mem_chart_source H p.2⟩, ?_⟩
  intro q hq
  exact ⟨hq.2.1, hq.1.2⟩

lemma coordMetric_expand {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) (p : ℝ × E) (u v : E) :
    coordMetric g x p u v = ∑ i, ∑ j, (b.repr u i * b.repr v j) * gco b g x i j p := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [coordMetric, coordMetric1, gco, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma smooth_of_coeff {N : ℕ} (b : Module.Basis (Fin N) ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (J : Set ℝ)
    (hg : ∀ x i j, ContDiffOn ℝ ∞ (gco b g x i j) (J ×ˢ (extChartAt I x).target)) :
    Smooth g J := by
  apply smooth_of_coordMetric g J
  intro x u v
  have h := ContDiffOn.sum (fun i (_ : i ∈ Finset.univ) =>
    ContDiffOn.sum (fun j (_ : j ∈ Finset.univ) =>
      (contDiffOn_const (c := b.repr u i * b.repr v j)).mul (hg x i j)))
  exact h.congr (fun p _ => coordMetric_expand b g x p u v)

end Submission.Obl.SphereFlow__Ricci__glue_classical_restart
