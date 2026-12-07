import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Disks

open Set Filter Manifold Bundle
open scoped Manifold ContDiff Topology NNReal ENNReal

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- A compact manifold has a uniform length threshold below which a smooth
curve lies in one member of any prescribed neighborhood cover. -/
theorem exists_short_curve_in_neighborhood
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b) →
      pathELength I γ a b < ENNReal.ofReal ε →
      ∃ x : M, γ '' Icc a b ⊆ U x := by
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  obtain ⟨ε, hε, hcover⟩ := uniformity_basis_edist_nnreal.lebesgue_number_lemma_nhds
    (K := (Set.univ : Set M)) isCompact_univ (fun x _ => hU x)
  refine ⟨ε, by exact_mod_cast hε, ?_⟩
  intro γ a b hab hγ hlength
  obtain ⟨x, hx⟩ := hcover (γ a) (mem_univ _)
  refine ⟨x, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  apply hx
  rw [SetRel.mem_ball]
  change edist (γ t) (γ a) < (ε : ℝ≥0∞)
  rw [edist_comm]
  change riemannianEDist I (γ a) (γ t) < (ε : ℝ≥0∞)
  have hd := riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc le_rfl ht.2)) rfl rfl ht.1
  exact (hd.trans (pathELength_mono le_rfl ht.2)).trans_lt (by simpa using hlength)

/-- In particular, every sufficiently short smooth curve lies in a coordinate chart. -/
theorem exists_short_curve_in_chart :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (γ : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b) →
      pathELength I γ a b < ENNReal.ofReal ε →
      ∃ x : M, γ '' Icc a b ⊆ (chartAt H x).source := by
  exact exists_short_curve_in_neighborhood (fun x => (chartAt H x).source)
    (fun x => (chartAt H x).open_source.mem_nhds (mem_chart_source H x))

lemma contMDiff_diskBoundary {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) :
    ContMDiff (modelWithCornersSelf ℝ ℝ) I ∞
      (fun θ => F (Real.cos θ, Real.sin θ)) := by
  apply hF.1.comp_contMDiff
  · rw [contMDiff_iff_contDiff]
    fun_prop
  · intro θ
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 < 2
    nlinarith [Real.sin_sq_add_cos_sq θ]

set_option backward.isDefEq.respectTransparency false in
lemma mfderiv_diskBoundary {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) (θ : ℝ) :
    mfderiv (modelWithCornersSelf ℝ ℝ) I (fun t => F (Real.cos t, Real.sin t)) θ 1 =
      mfderiv (modelWithCornersSelf ℝ (ℝ × ℝ)) I F (Real.cos θ, Real.sin θ)
        (-Real.sin θ, Real.cos θ) := by
  have hmem : (Real.cos θ, Real.sin θ) ∈ parameterNeighborhood := by
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 < 2
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hF' := (hF.1.contMDiffAt (isOpen_parameterNeighborhood.mem_nhds hmem)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t, Real.sin t))
      (-Real.sin θ, Real.cos θ) θ :=
    (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
  have hc' : MDifferentiableAt (modelWithCornersSelf ℝ ℝ)
      (modelWithCornersSelf ℝ (ℝ × ℝ)) (fun t => (Real.cos t, Real.sin t)) θ :=
    hc.differentiableAt.mdifferentiableAt
  erw [mfderiv_comp θ hF' hc', ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
    hc.hasFDerivAt.fderiv]
  simp [NormedSpace.fromTangentSpace, tangentSpaceCastModel]
  rfl

lemma pathELength_diskBoundary
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g (E := (TangentSpace I : M → Type _))).inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk (I := I) F) :
    pathELength I (fun θ => F (Real.cos θ, Real.sin θ)) 0 (2 * Real.pi) =
      ENNReal.ofReal (diskLength (RiemannianBundle.g (E := (TangentSpace I : M → Type _))) F) := by
  let g := RiemannianBundle.g (E := (TangentSpace I : M → Type _))
  have hnorm (θ : ℝ) :
      ‖mfderiv (modelWithCornersSelf ℝ ℝ) I (fun t => F (Real.cos t, Real.sin t)) θ 1‖ =
        Real.sqrt (diskGram g F (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ)
          (-Real.sin θ, Real.cos θ)) := by
    erw [mfderiv_diskBoundary hF θ]
    exact norm_eq_sqrt_real_inner _
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  simp_rw [← ofReal_norm, hnorm]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le (by positivity)).symm
  · exact (continuous_diskLengthDensity g hg hF).continuousOn.integrableOn_compact isCompact_Icc
  · exact Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _)

/-- The uniform chart containment statement for the exact boundary integral. -/
theorem exists_short_disk_boundary_in_chart
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g (E := (TangentSpace I : M → Type _))).inner x))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : ℝ × ℝ → M, IsEmbeddedDisk (I := I) F →
      diskLength (RiemannianBundle.g (E := (TangentSpace I : M → Type _))) F < ε →
      ∃ x : M, (fun θ => F (Real.cos θ, Real.sin θ)) '' Icc 0 (2 * Real.pi) ⊆
        (chartAt H x).source := by
  obtain ⟨ε, hε, hεcurve⟩ := exists_short_curve_in_chart (I := I) (M := M)
  refine ⟨ε, hε, fun F hF hlength => ?_⟩
  apply hεcurve (fun θ => F (Real.cos θ, Real.sin θ)) 0 (2 * Real.pi) (by positivity)
  · exact ((contMDiff_diskBoundary hF).of_le (by simp)).contMDiffOn
  · rw [pathELength_diskBoundary hg hF]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hlength

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
