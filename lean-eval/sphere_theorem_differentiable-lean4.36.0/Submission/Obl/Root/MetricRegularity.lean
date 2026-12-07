import Mathlib
import ChallengeDeps

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.Root

section Evaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ∞ω} {f : M → F →L[ℝ] G} {x : M}

/-- Smoothness of a finite dimensional family of linear maps can be tested on vectors. -/
theorem contMDiffAt_clm_iff :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) n f x ↔
      ∀ v, ContMDiffAt I 𝓘(ℝ, G) n (fun y ↦ f y v) x := by
  simp only [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
    contDiffWithinAt_clm_apply, Function.comp_def]

end Evaluation

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- A section smooth on an open neighborhood has a global smooth extension of its germ. -/
theorem exists_contMDiff_section_eventuallyEq {s : Set M} (hs : IsOpen s)
    {x : M} (hx : x ∈ s) (σ : ∀ y : M, V y)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) s) :
    ∃ τ : ∀ y : M, V y,
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% τ) ∧ ∀ᶠ y in 𝓝 x, τ y = σ y := by
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hs.mem_nhds hx)).mem_iff.mp
      (hs.mem_nhds hx)
  refine ⟨(ρ : M → ℝ) • σ,
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hs hρ hσ, ?_⟩
  filter_upwards [ρ.eventuallyEq_one] with y hy
  simp [hy]

end Extension

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- A bilinear tensor is smooth if it is smooth when evaluated on global smooth sections. -/
theorem contMDiff_bilinear_of_evaluation
    (g : ∀ x : M, V x →L[ℝ] V x →L[ℝ] ℝ)
    (hg : ∀ (σ τ : ∀ x : M, V x),
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) →
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% τ) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g x (σ x) (τ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (g x)) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_iff.mpr
  intro v
  apply contMDiffAt_clm_iff.mpr
  intro w
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have he (v : F) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (e.symm y v)) e.baseSet := by
    apply e.contMDiffOn_section_baseSet_iff.mpr
    apply (contMDiffOn_const (c := v)).congr
    intro y hy
    exact congrArg Prod.snd (e.apply_mk_symm hy v)
  obtain ⟨σ, hσ, hσeq⟩ :=
    exists_contMDiff_section_eventuallyEq e.open_baseSet hx _ (he v)
  obtain ⟨τ, hτ, hτeq⟩ :=
    exists_contMDiff_section_eventuallyEq e.open_baseSet hx _ (he w)
  apply (hg σ τ hσ hτ x).congr_of_eventuallyEq
  filter_upwards [hσeq, hτeq, e.open_baseSet.mem_nhds hx] with y hσy hτy hy
  simp only [hσy, hτy]
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ y)]
  simp [e]

end Bilinear

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The weak metric regularity used in the two sphere-theorem subproblems provides
Mathlib's smooth Riemannian bundle structure. -/
theorem isContMDiffRiemannianBundle_of_weak
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ∀ (X Y : ∀ x : M, TangentSpace I x),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      CMDiff ∞ (fun x ↦ g.inner x (X x) (Y x))) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  refine ⟨g.inner, ?_, fun x v w ↦ rfl⟩
  exact contMDiff_bilinear_of_evaluation g.inner hg

end Metric

end Submission.Obl.Root
