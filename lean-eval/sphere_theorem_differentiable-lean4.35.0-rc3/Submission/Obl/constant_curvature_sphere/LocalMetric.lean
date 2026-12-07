import Submission.Obl.constant_curvature_sphere.LocalConnection

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Vector-valued manifold derivatives depend only on the germ of the function. -/
theorem mvfderiv_congr_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} {x : M} (he : f =ᶠ[𝓝 x] g) : mvfderiv I f x = mvfderiv I g x := by
  unfold mvfderiv
  rw [he.mfderiv_eq]
  rfl

variable [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- The inner product of fields smooth on an open set is smooth there. -/
theorem contMDiffOn_inner_fields {X Y : ∀ x : M, TangentSpace I x} {U : Set M}
    (hU : IsOpen U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (X y) (Y y)) U := by
  intro x hx
  obtain ⟨X', hX', heX⟩ := exists_contMDiff_section_eventuallyEq hU hx hX
  obtain ⟨Y', hY', heY⟩ := exists_contMDiff_section_eventuallyEq hU hx hY
  have hs := (isContMDiffRiemannianBundle_iff_inner (I := I) (F := E) (V := TangentSpace I)).mp
    inferInstance X' Y' hX' hY'
  apply ContMDiffAt.contMDiffWithinAt
  apply (hs x).congr_of_eventuallyEq
  filter_upwards [heX, heY] with y hyX hyY
  rw [hyX, hyY]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The weak global metric-compatibility hypothesis also holds for local smooth fields. -/
theorem metricCompatible_on (hmet : IsMetricCompatible cov)
    {X Y : ∀ x : M, TangentSpace I x} {U : Set M}
    (hU : IsOpen U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U) {x : M} (hx : x ∈ U)
    (w : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x w =
      inner ℝ (cov X x w) (Y x) + inner ℝ (X x) (cov Y x w) := by
  obtain ⟨X', hX', heX⟩ := exists_contMDiff_section_eventuallyEq hU hx hX
  obtain ⟨Y', hY', heY⟩ := exists_contMDiff_section_eventuallyEq hU hx hY
  have he : (fun y ↦ inner ℝ (X' y) (Y' y)) =ᶠ[𝓝 x]
      (fun y ↦ inner ℝ (X y) (Y y)) := by
    filter_upwards [heX, heY] with y hyX hyY
    rw [hyX, hyY]
  rw [← mvfderiv_congr_germ he, hmet X' Y' hX' hY']
  have hcX := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hX' x).mdifferentiableAt (by simp))
    ((hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) univ_mem heX
  have hcY := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hY' x).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) univ_mem heY
  rw [hcX, hcY, heX.self_of_nhds, heY.self_of_nhds]

variable [ContMDiffCovariantDerivative cov ∞]

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- A global curvature formula on smooth fields applies to fields smooth on any open set. -/
theorem curv_eq_round_on
    (hR : ∀ X Y Z : ∀ x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) →
      ContMDiff I I.tangent ∞ (T% Z) → ∀ x,
        curv cov X Y Z x = inner ℝ (Y x) (Z x) • X x - inner ℝ (X x) (Z x) • Y x)
    {X Y Z : ∀ x : M, TangentSpace I x} {U : Set M}
    (hU : IsOpen U) (hX : ContMDiffOn I I.tangent ∞ (T% X) U)
    (hY : ContMDiffOn I I.tangent ∞ (T% Y) U)
    (hZ : ContMDiffOn I I.tangent ∞ (T% Z) U) {x : M} (hx : x ∈ U) :
    curv cov X Y Z x = inner ℝ (Y x) (Z x) • X x - inner ℝ (X x) (Z x) • Y x := by
  obtain ⟨X', hX', heX⟩ := exists_contMDiff_section_eventuallyEq hU hx hX
  obtain ⟨Y', hY', heY⟩ := exists_contMDiff_section_eventuallyEq hU hx hY
  obtain ⟨Z', hZ', heZ⟩ := exists_contMDiff_section_eventuallyEq hU hx hZ
  rw [← curv_congr_germ_on cov hU hx hX'.contMDiffOn hX hY'.contMDiffOn hY
    hZ'.contMDiffOn hZ heX heY heZ, hR X' Y' Z' hX' hY' hZ',
    heX.self_of_nhds, heY.self_of_nhds,
    heZ.self_of_nhds]

end Submission.Obl.constant_curvature_sphere
