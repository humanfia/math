import ChallengeDeps

open LeanEval.Geometry
open scoped Manifold ContDiff

namespace Submission

open Set

theorem complex_differentiable_on_is_analytic {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ (⊤ : WithTop ℕ∞) f U :=
  hf.contDiffOn hU

theorem complex_differentiable_on_is_real_smooth {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℝ (⊤ : WithTop ℕ∞) f U :=
  ((hf.contDiffOn hU).analyticOn.restrictScalars :
    AnalyticOn ℝ f U).contDiffOn hU.uniqueDiffOn

theorem complex_c1_groupoid_le_analytic :
    contDiffGroupoid 1 (modelWithCornersSelf ℂ ℂ) ≤
      contDiffGroupoid (⊤ : WithTop ℕ∞) (modelWithCornersSelf ℂ ℂ) := by
  intro f hf
  simp only [contDiffGroupoid, Pregroupoid.groupoid, contDiffPregroupoid,
    Set.mem_ofPred_eq, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.range_id, Set.preimage_id, Set.inter_univ]
    at hf ⊢
  exact ⟨hf.1.differentiableOn_one.contDiffOn f.open_source,
    hf.2.differentiableOn_one.contDiffOn f.open_target⟩

theorem complex_c1_groupoid_le_real_c1 :
    contDiffGroupoid 1 (modelWithCornersSelf ℂ ℂ) ≤
      contDiffGroupoid 1 (modelWithCornersSelf ℝ ℂ) := by
  intro f hf
  simp only [contDiffGroupoid, Pregroupoid.groupoid, contDiffPregroupoid,
    Set.mem_ofPred_eq, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.range_id, Set.preimage_id, Set.inter_univ]
    at hf ⊢
  exact ⟨
    (complex_differentiable_on_is_real_smooth f.open_source
      hf.1.differentiableOn_one).of_le le_top,
    (complex_differentiable_on_is_real_smooth f.open_target
      hf.2.differentiableOn_one).of_le le_top⟩

/-- Complex `C¹` transition maps are real smooth.  In one complex dimension this lets us use
smooth real partitions of unity and the tangent-bundle ODE API without strengthening the frozen
Riemann-surface hypothesis. -/
theorem complex_c1_groupoid_le_real_smooth :
    contDiffGroupoid 1 (modelWithCornersSelf ℂ ℂ) ≤
      contDiffGroupoid (⊤ : WithTop ℕ∞) (modelWithCornersSelf ℝ ℂ) := by
  intro f hf
  simp only [contDiffGroupoid, Pregroupoid.groupoid, contDiffPregroupoid,
    Set.mem_ofPred_eq, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.range_id, Set.preimage_id, Set.inter_univ]
    at hf ⊢
  exact ⟨
    complex_differentiable_on_is_real_smooth f.open_source
      hf.1.differentiableOn_one,
    complex_differentiable_on_is_real_smooth f.open_target
      hf.2.differentiableOn_one⟩

theorem complex_c1_manifold_is_analytic {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [h : IsManifold mℂ 1 X] :
    IsManifold mℂ (⊤ : WithTop ℕ∞) X where
  compatible he he' :=
    complex_c1_groupoid_le_analytic (h.compatible he he')

theorem complex_c1_manifold_is_real_c1 {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [h : IsManifold mℂ 1 X] :
    IsManifold (modelWithCornersSelf ℝ ℂ) 1 X where
  compatible he he' :=
    complex_c1_groupoid_le_real_c1 (h.compatible he he')

/-- A complex `C¹` Riemann-surface atlas is a smooth real two-manifold atlas on the same
complex model space. -/
theorem complex_c1_manifold_is_real_smooth {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [h : IsManifold mℂ 1 X] :
    IsManifold (modelWithCornersSelf ℝ ℂ) (⊤ : WithTop ℕ∞) X where
  compatible he he' :=
    complex_c1_groupoid_le_real_smooth (h.compatible he he')

theorem complex_charted_pathConnectedSpace {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X] : PathConnectedSpace X := by
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  exact PathConnectedSpace.of_locallyPathConnectedSpace

noncomputable def complex_charted_compactExhaustion (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] : CompactExhaustion X := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace ℂ X
  let : SigmaCompactSpace X := inferInstance
  exact CompactExhaustion.choice X

end Submission
