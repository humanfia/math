import Submission.Obl.constant_curvature_sphere.ChartConnection

/-! Smooth vector fields with a prescribed value and zero covariant first derivative. -/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A connection admits globally smooth test fields parallel to first order at
one specified point.  This requires no curvature or completeness assumption. -/
theorem exists_smooth_vectorField_eq_cov_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (x : M) (v : TangentSpace I x) :
    ∃ Y : (y : M) → TangentSpace I y,
      ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y)) ∧
      Y x = v ∧ cov Y x = 0 := by
  let v₀ : E := (triv (I := I) x).continuousLinearMapAt ℝ x v
  let L : E →L[ℝ] E := (gamma cov x x).flip v₀
  let A : E → E := fun z => v₀ - L (z - extChartAt I x x)
  let F : M → E := A ∘ extChartAt I x
  let Y : (y : M) → TangentSpace I y := lift x F
  have hA : ContDiff ℝ ∞ A :=
    contDiff_const.sub (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hF : ContMDiffOn I (modelWithCornersSelf ℝ E) ∞ F (domain (I := I) x) := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    exact hA.contMDiff.contMDiffAt.comp y
      (contMDiffAt_extChartAt' (by simpa only [domain_eq] using hy))
  have hY : ContMDiffOn I I.tangent ∞ (fun y => TotalSpace.mk' E y (Y y))
      (domain (I := I) x) := by
    intro y hy
    exact (contMDiffAt_lift x hy
      (hF.contMDiffAt ((open_domain x).mem_nhds hy))).contMDiffWithinAt
  have hx : x ∈ domain (I := I) x := mem_domain x
  have hYx : Y x = v := by
    simpa only [Y, lift, F, Function.comp_apply, A, sub_self, map_zero, sub_zero, v₀]
      using (triv (I := I) x).symmL_continuousLinearMapAt hx v
  have hco : coord x Y =ᶠ[𝓝 x] F := by
    filter_upwards [(open_domain (I := I) x).mem_nhds hx] with y hy
    exact coord_lift x F hy
  have hAder : HasFDerivAt A (-L) (extChartAt I x x) := by
    convert (hasFDerivAt_const v₀ (extChartAt I x x)).sub
      (L.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const (extChartAt I x x))) using 1
    · rfl
    · simp only [ContinuousLinearMap.comp_id, zero_sub]
  have hFder (w : TangentSpace I x) : mvfderiv I F x w =
      - L ((triv (I := I) x).continuousLinearMapAt ℝ x w) := by
    change mvfderiv I (A ∘ extChartAt I x) x w = _
    rw [mvfderiv_comp x (hA.contMDiff.mdifferentiable (by simp) _)
      ((contMDiffAt_extChartAt' (n := ∞) (mem_chart_source H x)).mdifferentiableAt (by simp)),
      mvfderiv_eq_fderiv, hAder.fderiv,
      TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source H x)]
    rfl
  have hcov : cov Y x = 0 := by
    ext w
    have h := coord_cov cov x hx
      ((hY.contMDiffAt ((open_domain x).mem_nhds hx)).mdifferentiableAt (by simp)) w
    have hcoD : mvfderiv I (coord x Y) x = mvfderiv I F x := by
      unfold mvfderiv
      rw [hco.mfderiv_eq]
      rfl
    rw [hcoD, hFder, show coord x Y x = v₀ from (hco.self_of_nhds.trans (by simp [F, A]))] at h
    have hz : (triv (I := I) x).continuousLinearMapAt ℝ x (cov Y x w) = 0 := by
      simpa only [L, ContinuousLinearMap.flip_apply, neg_add_cancel] using h
    have := congrArg ((triv (I := I) x).symmL ℝ x) hz
    simpa only [(triv (I := I) x).symmL_continuousLinearMapAt hx, map_zero,
      zero_apply] using this
  obtain ⟨Z, hZ, hZY⟩ := exists_contMDiff_section_eventuallyEq
    (open_domain (I := I) x) hx hY
  refine ⟨Z, hZ, (Filter.Eventually.self_of_nhds hZY).trans hYx, ?_⟩
  rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hZ x).mdifferentiableAt (by simp))
    ((hY.contMDiffAt ((open_domain x).mem_nhds hx)).mdifferentiableAt (by simp))
    univ_mem hZY]
  exact hcov

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Unit vectors have smooth extensions that remain unit near the base point
and whose covariant first derivative vanishes there. -/
theorem exists_smooth_unit_vectorField_eq_cov_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (v : TangentSpace I x) (hv : ‖v‖ = 1) :
    ∃ W : (y : M) → TangentSpace I y,
      ContMDiff I I.tangent ∞ (fun y => TotalSpace.mk' E y (W y)) ∧
      W x = v ∧ cov W x = 0 ∧ ∀ᶠ y in 𝓝 x, ‖W y‖ = 1 := by
  obtain ⟨Y, hY, hYx, hcov⟩ := exists_smooth_vectorField_eq_cov_zero cov x v
  let q : M → ℝ := fun y => inner ℝ (Y y) (Y y)
  have hq : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ q :=
    ContMDiff.inner_bundle (E := TangentSpace I) hY hY
  have hqx : q x = 1 := by simp [q, hYx, hv]
  have hqD : mvfderiv I q x = 0 := by
    ext w
    have h := hmet Y Y hY hY x w
    simpa only [q, hcov, zero_apply, inner_zero_left, inner_zero_right, add_zero] using h
  let U : Set M := {y | 0 < q y}
  have hU : IsOpen U := isOpen_lt continuous_const hq.continuous
  have hxU : x ∈ U := by change 0 < q x; rw [hqx]; norm_num
  let a : ℝ → ℝ := fun z => (Real.sqrt z)⁻¹
  let α : M → ℝ := a ∘ q
  have ha (y : M) (hy : y ∈ U) : ContDiffAt ℝ ∞ a (q y) :=
    (Real.contDiffAt_sqrt (ne_of_gt hy)).inv (ne_of_gt (Real.sqrt_pos.mpr hy))
  have hα (y : M) (hy : y ∈ U) :
      ContMDiffAt I (modelWithCornersSelf ℝ ℝ) ∞ α y :=
    (ha y hy).contMDiffAt.comp y hq.contMDiffAt
  have hαx : α x = 1 := by simp [α, a, hqx]
  have hαD : mvfderiv I α x = 0 := by
    ext w
    change mvfderiv I (a ∘ q) x w = 0
    rw [mvfderiv_comp x ((ha x hxU).contMDiffAt.mdifferentiableAt (by simp))
      (hq.mdifferentiable (by simp) x), mvfderiv_eq_fderiv]
    change fderiv ℝ a (q x) (mvfderiv I q x w) = 0
    rw [hqD, zero_apply, map_zero]
  let Z : (y : M) → TangentSpace I y := α • Y
  have hZ : ContMDiffOn I I.tangent ∞ (fun y => TotalSpace.mk' E y (Z y)) U := by
    intro y hy
    exact ((hα y hy).smul_section (hY y)).contMDiffWithinAt
  have hZx : Z x = v := by simp [Z, hαx, hYx]
  have hZcov : cov Z x = 0 := by
    change cov (α • Y) x = 0
    rw [cov.isCovariantDerivativeOnUniv.leibniz
      ((hY x).mdifferentiableAt (by simp)) ((hα x hxU).mdifferentiableAt (by simp)),
      hcov, hαD]
    simp
  have hZunit (y : M) (hy : y ∈ U) : ‖Z y‖ = 1 := by
    have hsq : q y = ‖Y y‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hn : ‖Y y‖ ≠ 0 := by
      intro hz
      have : q y = 0 := by rw [hsq, hz]; norm_num
      exact (ne_of_gt hy) this
    have hsqrt : Real.sqrt (q y) = ‖Y y‖ := by
      rw [hsq, Real.sqrt_sq (norm_nonneg _)]
    change ‖α y • Y y‖ = 1
    rw [norm_smul, Real.norm_eq_abs]
    change |(Real.sqrt (q y))⁻¹| * ‖Y y‖ = 1
    rw [hsqrt, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]
  obtain ⟨W, hW, hWZ⟩ := exists_contMDiff_section_eventuallyEq hU hxU hZ
  refine ⟨W, hW, hWZ.self_of_nhds.trans hZx, ?_, ?_⟩
  · rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hW x).mdifferentiableAt (by simp))
      ((hZ.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)) univ_mem hWZ]
    exact hZcov
  · filter_upwards [hWZ, hU.mem_nhds hxU] with y he hy
    rw [he]
    exact hZunit y hy

end Submission.Obl.SphereFlow__pic2_rounding
