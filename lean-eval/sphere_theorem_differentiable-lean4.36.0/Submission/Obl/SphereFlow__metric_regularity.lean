import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.metric_regularity`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__metric_regularity`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__metric_regularity/`
belong to this obligation.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__metric_regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smoothness of a family of linear maps with finite dimensional domain can be
checked after applying it to each fixed vector. -/
theorem contMDiffAt_clm_iff
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F]
    {n : WithTop ℕ∞} {f : M → F →L[ℝ] G} {x : M} :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) n f x ↔
      ∀ v, ContMDiffAt I 𝓘(ℝ, G) n (fun y => f y v) x := by
  simp only [contMDiffAt_iff, continuousAt_clm_apply, contDiffWithinAt_clm_apply,
    forall_and, extChartAt_model_space_eq_id, Function.comp_def, PartialEquiv.refl_coe, id]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- A constant vector in a tangent bundle trivialization agrees near the center
with a globally smooth vector field. -/
theorem exists_smooth_symm (x : M) (v : E) :
    ∃ X : (y : M) → TangentSpace I y,
      ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (X y)) ∧
      ∀ᶠ y in 𝓝 x, X y = (trivializationAt E (TangentSpace I) x).symm y v := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hu := e.open_baseSet.mem_nhds hx
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) hu).mem_iff.mp hu
  have hs : ContMDiffOn I I.tangent ∞
      (fun y => TotalSpace.mk' E y (e.symm y v)) e.baseSet := by
    have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun _ : M => v) e.baseSet := contMDiffOn_const
    have hc' : ContMDiffOn I 𝓘(ℝ, E) ∞
        (fun y => (e ⟨y, e.symm y v⟩).2) e.baseSet :=
      hc.congr (fun y hy => by simp [hy])
    intro y hy
    exact (e.contMDiffWithinAt_section e.baseSet hy).mpr (hc' y hy)
  refine ⟨fun y => ρ y • e.symm y v,
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ hs, ?_⟩
  filter_upwards [ρ.eventuallyEq_one] with y hy
  simp only [Pi.one_apply] at hy
  simp [hy, e]

end Submission.Obl.SphereFlow__metric_regularity

theorem Submission.SphereFlow.metric_regularity : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), (∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => g.inner x (X x) (Y x))) → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ g hg x
  rw [contMDiffAt_section]
  simp only [hom_trivializationAt_apply]
  apply Submission.Obl.SphereFlow__metric_regularity.contMDiffAt_clm_iff.mpr
  intro v
  apply Submission.Obl.SphereFlow__metric_regularity.contMDiffAt_clm_iff.mpr
  intro w
  obtain ⟨X, hX, hXe⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) x v
  obtain ⟨Y, hY, hYe⟩ :=
    Submission.Obl.SphereFlow__metric_regularity.exists_smooth_symm (I := I) x w
  apply (hg X Y hX hY x).congr_of_eventuallyEq
  filter_upwards [hXe, hYe,
    (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hXy hYy hy
  rw [inCoordinates_apply_eq₂ hy hy (by simp)]
  simp [hXy, hYy]
