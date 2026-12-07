import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.GramSchmidt

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

set_option backward.isDefEq.respectTransparency false

lemma partialChart_mfderiv_injective {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p) :=
  ((φ.isLocalDiffeomorphAt _ _ _ hp).isInvertible_mfderiv (by simp)).bijective.1

lemma partialChartField_first_pos {x : M} (hx : x ∈ φ.target) :
    0 < inner ℝ (partialChartField φ (1, 0) x) (partialChartField φ (1, 0) x) := by
  obtain ⟨p, hp, rfl⟩ := φ.toPartialEquiv.surjOn hx
  rw [partialChartField_apply φ hp]
  exact diskGram_self_pos (RiemannianBundle.g (E := TangentSpace I))
    (partialChart_mfderiv_injective φ hp) (a := (1, 0)) (by simp)

lemma partialChartField_det_pos {x : M} (hx : x ∈ φ.target) :
    0 < inner ℝ (partialChartField φ (1, 0) x) (partialChartField φ (1, 0) x) *
      inner ℝ (partialChartField φ (0, 1) x) (partialChartField φ (0, 1) x) -
      inner ℝ (partialChartField φ (1, 0) x) (partialChartField φ (0, 1) x) ^ 2 := by
  obtain ⟨p, hp, rfl⟩ := φ.toPartialEquiv.surjOn hx
  rw [partialChartField_apply φ hp, partialChartField_apply φ hp]
  exact diskGram_det_pos (RiemannianBundle.g (E := TangentSpace I))
    (partialChart_mfderiv_injective φ hp)

/-- The positively oriented orthonormal frame induced by a surface chart. -/
noncomputable def partialChartFrame : SurfaceFrame (I := I) φ.target :=
  gramSchmidtFrame φ.open_target (contMDiffOn_partialChartField φ (1, 0))
    (contMDiffOn_partialChartField φ (0, 1))
    (fun _ hx => partialChartField_first_pos φ hx)
    (fun _ hx => partialChartField_det_pos φ hx)

theorem partialChartFrame_det {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    frameDet (partialChartFrame φ) (φ p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (1, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (0, 1)) =
    Real.sqrt (diskGram (RiemannianBundle.g (E := TangentSpace I)) φ p (1, 0) (1, 0) *
      diskGram (RiemannianBundle.g (E := TangentSpace I)) φ p (0, 1) (0, 1) -
      diskGram (RiemannianBundle.g (E := TangentSpace I)) φ p (1, 0) (0, 1) ^ 2) := by
  rw [← partialChartField_apply φ hp (1, 0), ← partialChartField_apply φ hp (0, 1)]
  change frameDet (gramSchmidtFrame _ _ _ _ _) _ _ _ = _
  rw [gramSchmidtFrame_det _ _ _ _ _ (φ.map_source hp)]
  simp only [gramSchmidtDensity, partialChartField_apply φ hp, diskGram]
  rfl

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
