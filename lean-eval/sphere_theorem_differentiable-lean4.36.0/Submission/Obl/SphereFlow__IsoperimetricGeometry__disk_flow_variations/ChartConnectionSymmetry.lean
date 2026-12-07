import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.CovariantChart

open Set Filter Bundle CovariantDerivative VectorField
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (partialChartField contMDiffOn_partialChartField partialChartField_apply partialChartField_commute)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

set_option backward.isDefEq.respectTransparency false in
theorem chartConnectionTerm_symm (htor : cov.torsion = 0)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v w : ℝ × ℝ) :
    chartConnectionTerm cov φ p v w = chartConnectionTerm cov φ p w v := by
  let P := partialChartField φ ((1, 0) : ℝ × ℝ)
  let Q := partialChartField φ ((0, 1) : ℝ × ℝ)
  let L : (ℝ × ℝ) →L[ℝ] TangentSpace I (φ p) := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p
  have hx := φ.open_target.mem_nhds (φ.map_source hp)
  have hP := ((contMDiffOn_partialChartField φ (1, 0)).contMDiffAt hx).mdifferentiableAt (by simp)
  have hQ := ((contMDiffOn_partialChartField φ (0, 1)).contMDiffAt hx).mdifferentiableAt (by simp)
  have hcross : cov Q (φ p) (L (1, 0)) = cov P (φ p) (L (0, 1)) := by
    have h := (cov.torsion_eq_zero_iff.mp htor) hP hQ
    rw [partialChartField_commute φ (1, 0) (0, 1) (φ.map_source hp),
      partialChartField_apply φ hp, partialChartField_apply φ hp] at h
    exact sub_eq_zero.mp h
  have hL (v : ℝ × ℝ) : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by ext <;> simp
    calc
      _ = L (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1)) := congrArg L hv
      _ = _ := by rw [map_add, map_smul, map_smul]
  change w.1 • cov P (φ p) (L v) + w.2 • cov Q (φ p) (L v) =
    v.1 • cov P (φ p) (L w) + v.2 • cov Q (φ p) (L w)
  rw [hL v, hL w]
  simp only [map_add, map_smul]
  rw [hcross]
  module

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
