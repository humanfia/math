import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ChartCoordinates

open Set Filter Bundle CovariantDerivative
open scoped Topology Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (partialChartField partialChart_mfderiv_inverse partialChartField_apply)

open Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

lemma planarChartField_coordinates
    (Y : (x : M) → TangentSpace I x) {x : M} (hx : x ∈ φ.target) :
    planarChartField φ ((partialChartCoordinates φ Y) ∘ φ) x = Y x := by
  have h := planarChartField_apply φ
    (X := (partialChartCoordinates φ Y) ∘ φ) (φ.map_target hx)
  rw [Function.comp_apply] at h
  have hi := partialChart_mfderiv_inverse_apply φ (φ.map_target hx) (Y (φ (φ.symm x)))
  have he : planarChartField φ ((partialChartCoordinates φ Y) ∘ φ) (φ (φ.symm x)) =
      Y (φ (φ.symm x)) := h.trans hi
  change planarChartField φ ((partialChartCoordinates φ Y) ∘ φ)
    (φ (φ.invFun x)) = Y (φ (φ.invFun x)) at he
  have hr : φ.toPartialEquiv (φ.invFun x) = x := φ.right_inv hx
  rw [hr] at he
  exact he

/-- Coordinate components of a covariant derivative of a locally smooth field. -/
theorem cov_partialChartCoordinates
    {Y : (x : M) → TangentSpace I x}
    (hY : ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) φ.target)
    {p : ℝ × ℝ} (hp : p ∈ φ.source) (v : ℝ × ℝ) :
    partialChartCoordinates φ (fun x => cov Y x (partialChartField φ v x)) (φ p) =
      fderiv ℝ ((partialChartCoordinates φ Y) ∘ φ) p v +
        partialChartChristoffel φ cov p v (partialChartCoordinates φ Y (φ p)) := by
  let X : ℝ × ℝ → ℝ × ℝ := (partialChartCoordinates φ Y) ∘ φ
  have hX : ContDiffOn ℝ ∞ X φ.source :=
    ((contMDiffOn_partialChartCoordinates φ hY).comp φ.contMDiffOn_toFun
      (fun _ h => φ.map_source h)).contDiffOn
  obtain ⟨X', hX', heX'⟩ := exists_contDiff_vector_extension_near_closed
    (K := {p}) isClosed_singleton φ.open_source (by simpa) hX
  have heX : X' =ᶠ[𝓝 p] X := heX' p (mem_singleton p)
  have hcont : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have hc : ContinuousAt (φ.symm : M → ℝ × ℝ) (φ p) :=
      (φ.symm.isLocalDiffeomorphAt _ _ _ (φ.map_source hp)).contMDiffAt.continuousAt
    have he : (φ.symm : M → ℝ × ℝ) (φ p) = p := φ.left_inv hp
    change Tendsto (φ.symm : M → ℝ × ℝ) (𝓝 (φ p)) (𝓝 ((φ.symm : M → ℝ × ℝ) (φ p))) at hc
    rw [he] at hc
    exact hc
  have heY : planarChartField φ X' =ᶠ[𝓝 (φ p)] Y := by
    filter_upwards [hcont.eventually heX, φ.open_target.mem_nhds (φ.map_source hp)] with x hx hxt
    have he : planarChartField φ X' x = planarChartField φ X x := by
      simp only [planarChartField, hx]
    exact he.trans (planarChartField_coordinates φ Y hxt)
  have hc := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (((contMDiffOn_planarChartField φ hX').contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp))).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).mdifferentiableAt (by simp))
    univ_mem heY
  let R : TangentSpace I (φ p) →L[ℝ] (ℝ × ℝ) :=
    mfderiv I 𝓘(ℝ, ℝ × ℝ) φ.symm (φ p)
  change R (cov Y (φ p) (partialChartField φ v (φ p))) = _
  rw [← hc, partialChartField_apply φ hp, cov_planarChartField cov φ hX' hp,
    map_add]
  have hR : R (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (fderiv ℝ X' p v)) = fderiv ℝ X' p v :=
    DFunLike.congr_fun (partialChart_mfderiv_inverse φ hp) (fderiv ℝ X' p v)
  rw [hR]
  rw [show R (chartConnectionTerm cov φ p v (X' p)) =
      partialChartChristoffel φ cov p v (X' p) from
    (partialChartChristoffel_apply φ cov p v (X' p)).symm]
  rw [heX.fderiv_eq, heX.self_of_nhds]
  rfl

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
