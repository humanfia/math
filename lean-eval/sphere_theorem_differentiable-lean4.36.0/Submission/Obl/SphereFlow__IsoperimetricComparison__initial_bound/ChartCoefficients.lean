import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ChartFrame

open Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

lemma gramSchmidt_coordinates {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (u v : W) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ha2 : a ^ 2 = inner ℝ u u)
    (hr2 : r ^ 2 = inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2) (x y : ℝ) :
    let X := a⁻¹ • u
    let Y := (a / r) • v - (inner ℝ u v / (a * r)) • u
    inner ℝ (x • u + y • v) X = a * x + inner ℝ u v / a * y ∧
      inner ℝ (x • u + y • v) Y = r / a * y := by
  dsimp only
  have hva : inner ℝ v u = inner ℝ u v := real_inner_comm u v
  have he : a ^ 2 * inner ℝ v v - inner ℝ u v ^ 2 = r ^ 2 := by
    rw [ha2]
    exact hr2.symm
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hva]
  rw [← ha2]
  constructor
  · field_simp
  · field_simp
    linear_combination y * he

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

theorem partialChart_mfderiv_expand
    (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p w =
      w.1 • partialChartField φ (1, 0) (φ p) + w.2 • partialChartField φ (0, 1) (φ p) := by
  rw [partialChartField_apply φ hp, partialChartField_apply φ hp]
  have he : w = w.1 • ((1 : ℝ), 0) + w.2 • ((0 : ℝ), 1) := by ext <;> simp
  let A : (ℝ × ℝ) →L[ℝ] TangentSpace I (φ p) := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p
  change A w = w.1 • A (1, 0) + w.2 • A (0, 1)
  have h := congrArg A he
  simpa only [map_add, map_smul] using h

/-- The coframe of the chart Gram--Schmidt frame is upper triangular with
positive diagonal. This is the precise form needed for winding invariance. -/
theorem partialChartFrame_triangular
    (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < C ∧ ∀ w : ℝ × ℝ,
      inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p w) ((partialChartFrame φ).first (φ p)) = A * w.1 + B * w.2 ∧
      inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p w) ((partialChartFrame φ).second (φ p)) = C * w.2 := by
  let u := partialChartField φ (1, 0) (φ p)
  let v := partialChartField φ (0, 1) (φ p)
  let a := Real.sqrt (inner ℝ u u)
  let r := Real.sqrt (inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (partialChartField_first_pos φ (φ.map_source hp))
  have hr : 0 < r := Real.sqrt_pos.mpr (partialChartField_det_pos φ (φ.map_source hp))
  refine ⟨a, inner ℝ u v / a, r / a, ha, div_pos hr ha, fun w => ?_⟩
  rw [partialChart_mfderiv_expand φ hp]
  exact gramSchmidt_coordinates u v ha hr
    (Real.sq_sqrt (partialChartField_first_pos φ (φ.map_source hp)).le)
    (Real.sq_sqrt (partialChartField_det_pos φ (φ.map_source hp)).le) w.1 w.2

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
