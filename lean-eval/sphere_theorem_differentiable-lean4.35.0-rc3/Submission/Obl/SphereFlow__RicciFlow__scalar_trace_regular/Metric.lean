import Submission.Obl.SphereFlow__metric_regularity

/-!
# Space-time smoothness of a metric family

If every pairing `(t, x) ↦ g t (X x, Y x)` of globally smooth vector fields is smooth on
`J × M`, then `(t, x) ↦ g t x` is smooth on `J × M` as a map into the bundle of bilinear forms.
In the tangent trivialization at `x₀` the metric coefficients agree near `x₀` with pairings of
global fields that are constant in that trivialization.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Smoothness within a set of a family of linear maps with finite dimensional domain can be
checked after applying it to each fixed vector. -/
theorem contMDiffWithinAt_clm_iff {N : Type*} [TopologicalSpace N]
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [ChartedSpace HN N]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F]
    {n : WithTop ℕ∞} {f : N → F →L[ℝ] G} {s : Set N} {x : N} :
    ContMDiffWithinAt IN 𝓘(ℝ, F →L[ℝ] G) n f s x ↔
      ∀ v, ContMDiffWithinAt IN 𝓘(ℝ, G) n (fun y => f y v) s x := by
  simp only [contMDiffWithinAt_iff, continuousWithinAt_clm_apply, contDiffWithinAt_clm_apply,
    forall_and, extChartAt_model_space_eq_id, Function.comp_def, PartialEquiv.refl_coe, id]

/-- Space-time smoothness of a metric family from the smoothness of its test-field pairings. -/
theorem metric_bundle_smooth (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (J : Set ℝ)
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (Y x)) →
      ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞)
        (fun p : ℝ × M => (g p.1).inner p.2 (X p.2) (Y p.2)) (J ×ˢ univ)) :
    ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (J ×ˢ univ) := by
  intro p₀ hp₀
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  simp only [hom_trivializationAt_apply]
  apply contMDiffWithinAt_clm_iff.mpr
  intro v
  apply contMDiffWithinAt_clm_iff.mpr
  intro w
  obtain ⟨X, hX, hXe⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) p₀.2 v
  obtain ⟨Y, hY, hYe⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) p₀.2 w
  have hev : ∀ᶠ y in 𝓝 p₀.2, X y = (trivializationAt E (TangentSpace I) p₀.2).symm y v ∧
      Y y = (trivializationAt E (TangentSpace I) p₀.2).symm y w ∧
      y ∈ (trivializationAt E (TangentSpace I) p₀.2).baseSet := by
    filter_upwards [hXe, hYe, (trivializationAt E (TangentSpace I) p₀.2).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) p₀.2)] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hev' : ∀ᶠ p in 𝓝[J ×ˢ univ] p₀, X p.2 =
      (trivializationAt E (TangentSpace I) p₀.2).symm p.2 v ∧
      Y p.2 = (trivializationAt E (TangentSpace I) p₀.2).symm p.2 w ∧
      p.2 ∈ (trivializationAt E (TangentSpace I) p₀.2).baseSet :=
    nhdsWithin_le_nhds (continuous_snd.continuousAt.tendsto.eventually hev)
  apply (hg X Y hX hY p₀ hp₀).congr_of_eventuallyEq_of_mem _ hp₀
  filter_upwards [hev'] with p ⟨hXp, hYp, hp⟩
  rw [inCoordinates_apply_eq₂ hp hp (by simp)]
  simp [hXp, hYp]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A time slice of a space-time smooth metric family is smooth. -/
theorem metric_slice_smooth (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (J : Set ℝ)
    (hg : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) :
    ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((g t).inner x)) := by
  intro x
  have h1 := hg (t, x) ⟨ht, trivial⟩
  have h2 : ContMDiffAt I ((modelWithCornersSelf ℝ ℝ).prod I) (⊤ : ℕ∞) (fun x : M => (t, x)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact contMDiffWithinAt_univ.mp (h1.comp x h2.contMDiffWithinAt (fun x _ => ⟨ht, trivial⟩))

end Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular
