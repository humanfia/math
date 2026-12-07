import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TensorNormGeometry

/-! Scalar regularity of intrinsic bilinear fields from fixed-chart coefficients. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I]

/-- A bilinear tensor written as a continuous bilinear form in fixed coordinates. -/
noncomputable def chartBilinear (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ) (x : M) (z : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ((B ((extChartAt I x).symm z)).compl₁₂
    (frameMap I x ((extChartAt I x).symm z)).toLinearMap
    (frameMap I x ((extChartAt I x).symm z)).toLinearMap).toContinuousBilinearMap

lemma chartBilinear_apply (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ) (x : M) (z u v : E) :
    chartBilinear (I := I) B x z u v = B ((extChartAt I x).symm z)
      (frameMap I x ((extChartAt I x).symm z) u) (frameMap I x ((extChartAt I x).symm z) v) := rfl

/-- Smooth scalar coefficients are equivalent to smoothness of the bilinear
coordinate form in finite dimensions. -/
lemma chartBilinear_contDiffOn (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ) (x : M) {U : Set E}
    (hB : ∀ u v, ContDiffOn ℝ ∞ (fun z => B ((extChartAt I x).symm z)
      (frameMap I x ((extChartAt I x).symm z) u) (frameMap I x ((extChartAt I x).symm z) v)) U) :
    ContDiffOn ℝ ∞ (chartBilinear (I := I) B x) U := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  exact hB u

/-- It suffices to check a bilinear family on a fixed finite basis. -/
lemma bilinear_contDiffOn_of_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) {U : Set X}
    (F : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hF : ∀ i j, ContDiffOn ℝ ∞ (fun x => F x (b i) (b j)) U) :
    ContDiffOn ℝ ∞ F U := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  have he : (fun x => F x u v) =
      (fun x => ∑ i, ∑ j, (b.repr u i * b.repr v j) * F x (b i) (b j)) := by
    funext x
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact contDiffOn_const.mul (hF i j)

/-- A bilinear field with smooth chart coefficients pairs differentiable local
sections to a differentiable scalar. This supplies the tensoriality criterion
for its covariant derivative. -/
lemma pairing_mdifferentiableAt_of_chartBilinear
    (B : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ) (x : M)
    (hB : ContDiffAt ℝ ∞ (chartBilinear (I := I) B x) (extChartAt I x x))
    (Y Z : (y : M) → TangentSpace I y)
    (hY : MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Y y)) x)
    (hZ : MDifferentiableAt I I.tangent (fun y => Bundle.TotalSpace.mk' E y (Z y)) x) :
    MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) (fun y => B y (Y y) (Z y)) x := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hYc := (e.mdifferentiableAt_section_iff I Y hx).mp hY
  have hZc := (e.mdifferentiableAt_section_iff I Z hx).mp hZ
  have hc := hB.contMDiffAt.comp x (contMDiffAt_extChartAt' (mem_chart_source H x))
  have hp := ((hc.mdifferentiableAt (by simp)).clm_apply hYc).clm_apply hZc
  apply hp.congr_of_eventuallyEq
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  change B y (Y y) (Z y) = chartBilinear (I := I) B x (extChartAt I x y)
    (e ⟨y, Y y⟩).2 (e ⟨y, Z y⟩).2
  rw [chartBilinear_apply, (extChartAt I x).left_inv (by simpa using hy)]
  have hb := mem_baseSet_of_mem_chart (I := I) hy
  simp only [frameMap, e, Trivialization.symmL_apply _ hb,
    Trivialization.symm_apply_apply_mk _ hb]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
