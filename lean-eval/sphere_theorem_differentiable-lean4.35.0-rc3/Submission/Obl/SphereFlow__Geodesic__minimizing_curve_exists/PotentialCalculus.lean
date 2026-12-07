import Mathlib

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Chain rule for a real function of a real-valued manifold function, with ordinary scalar
values on the target. -/
theorem mvfderiv_comp_real_apply {f : M → ℝ} {φ : ℝ → ℝ} {x : M} {d : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hφ : HasDerivAt φ d (f x))
    (v : TangentSpace I x) :
    mvfderiv I (φ ∘ f) x v = d * mvfderiv I f x v := by
  rw [mvfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr hφ.differentiableAt) hf,
    mvfderiv_eq_fderiv, hφ.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mvfderiv]
  ring

/-- Smoothness of the regularized square root of a nonnegative smooth potential. -/
theorem contMDiffOn_regularized_sqrt {U : Set M} (hU : IsOpen U) {S : M → ℝ}
    (hS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ S U) (hS0 : ∀ y ∈ U, 0 ≤ S y)
    {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => Real.sqrt (S y + ε ^ 2)) U := by
  intro y hy
  have hpos : 0 < S y + ε ^ 2 := add_pos_of_nonneg_of_pos (hS0 y hy) (sq_pos_of_pos hε)
  exact ((Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp y
    ((hS.contMDiffAt (hU.mem_nhds hy)).add contMDiffAt_const)).contMDiffWithinAt

/-- Differential formula for the regularized square root. -/
theorem mvfderiv_regularized_sqrt {S : M → ℝ} {y : M}
    (hS : MDifferentiableAt I 𝓘(ℝ, ℝ) S y) {ε : ℝ}
    (hpos : 0 < S y + ε ^ 2) (v : TangentSpace I y) :
    mvfderiv I (fun z => Real.sqrt (S z + ε ^ 2)) y v =
      mvfderiv I S y v / (2 * Real.sqrt (S y + ε ^ 2)) := by
  have hd : HasDerivAt (fun r : ℝ => Real.sqrt (r + ε ^ 2))
      (1 / (2 * Real.sqrt (S y + ε ^ 2))) (S y) := by
    simpa only [one_mul, mul_one, id_eq, Function.comp_def] using
      (Real.hasDerivAt_sqrt hpos.ne').comp (S y) ((hasDerivAt_id (S y)).add_const (ε ^ 2))
  change mvfderiv I ((fun r : ℝ => Real.sqrt (r + ε ^ 2)) ∘ S) y v = _
  rw [mvfderiv_comp_real_apply hS hd]
  ring

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
