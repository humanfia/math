import Mathlib
import Submission.Seed.SphereBridge

open Bundle Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : WithTop ℕ∞} {f : M → F →L[ℝ] G} {x : M}

/-- Smoothness of a finite-dimensional family of linear maps can be tested on vectors. -/
theorem contMDiffAt_clm_of_apply
    (h : ∀ v, ContMDiffAt I 𝓘(ℝ, G) n (fun y ↦ f y v) x) :
    ContMDiffAt I 𝓘(ℝ, F →L[ℝ] G) n f x := by
  let d := Module.finrank ℝ F
  let e₁ : F ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  have he : ContMDiffAt I 𝓘(ℝ, Fin d → G) n (fun y ↦ e₂ (f y)) x := by
    apply contMDiffAt_pi_space.mpr
    intro i
    exact h _
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using e₂.symm.contDiff.contMDiff.contMDiffAt.comp x he

end FiniteDimensional

section SectionExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- A section smooth on an open neighborhood agrees there, after shrinking, with a global
smooth section. -/
theorem exists_contMDiff_section_eventuallyEq {s : ∀ y, V y} {u : Set M} {x : M}
    (hu : IsOpen u) (hx : x ∈ u) (hs : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% s) u) :
    ∃ S : ∀ y, V y, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% S) ∧ ∀ᶠ y in 𝓝 x, S y = s y := by
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hu.mem_nhds hx)).mem_iff.mp
      (hu.mem_nhds hx)
  refine ⟨(ρ : M → ℝ) • s,
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hu hρ hs, ?_⟩
  filter_upwards [ρ.eventuallyEq_one] with y hy
  change ρ y • s y = s y
  simp only [hy, Pi.one_apply, one_smul]

variable [FiniteDimensional ℝ F]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousConstSMul ℝ (V y)]
  [RiemannianBundle V]

/-- A metric is smooth if the inner products of all global smooth sections are smooth. -/
theorem isContMDiffRiemannianBundle_of_inner
    (h : ∀ X Y : ∀ y, V y,
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% X) →
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (X y) (Y y))) :
    IsContMDiffRiemannianBundle I ∞ F V := by
  refine ⟨fun y ↦ innerSL ℝ, ?_, fun y v w ↦ rfl⟩
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_apply
  intro v
  apply contMDiffAt_clm_of_apply
  intro w
  let t := trivializationAt F V x
  have hx : x ∈ t.baseSet := mem_baseSet_trivializationAt F V x
  have hs (a : F) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (t.symm y a)) t.baseSet := by
    apply t.contMDiffOn_section_baseSet_iff.mpr
    apply (contMDiffOn_const (c := a)).congr
    intro y hy
    simp [hy]
  obtain ⟨X, hX, hXe⟩ :=
    exists_contMDiff_section_eventuallyEq t.open_baseSet hx (hs v)
  obtain ⟨Y, hY, hYe⟩ :=
    exists_contMDiff_section_eventuallyEq t.open_baseSet hx (hs w)
  apply (h X Y hX hY x).congr_of_eventuallyEq
  filter_upwards [hXe, hYe, t.open_baseSet.mem_nhds hx] with y hyX hyY hy
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, hyX, hyY]
  rfl

/-- The global section test is equivalent to the usual smooth metric class. -/
theorem isContMDiffRiemannianBundle_iff_inner :
    IsContMDiffRiemannianBundle I ∞ F V ↔
      ∀ X Y : ∀ y, V y,
        ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% X) →
        ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% Y) →
        ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (X y) (Y y)) := by
  constructor
  · intro h X Y hX hY
    let := h
    exact hX.inner_bundle hY
  · exact isContMDiffRiemannianBundle_of_inner

end SectionExtension

section TangentMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The weak metric hypothesis in the frozen obligation supplies Mathlib's smooth metric class. -/
theorem smooth_tangentMetric_of_weak
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (h : ∀ X Y : ∀ y : M, TangentSpace I y,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g.inner y (X y) (Y y))) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  exact isContMDiffRiemannianBundle_of_inner h

end TangentMetric

end Submission.Obl.constant_curvature_sphere
