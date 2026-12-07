import Mathlib
import Submission.Vendor.LeanPool.NavierStokesAndEuler.NavierStokes.SmoothPathFamily

open Set Filter Function
open scoped ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere

universe u

namespace LinearFrobenius

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The linear connection coefficient restricted to a radial segment. -/
def radialCoefficient (A : E → E →L[ℝ] V →L[ℝ] V) (p : E × ℝ) : V →L[ℝ] V :=
  A (p.2 • p.1) p.1

omit [CompleteSpace V] in
theorem contDiff_radialCoefficient {A : E → E →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radialCoefficient A) :=
  (hA.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst

/-- The radial coefficient as a continuous path on the unit interval. -/
noncomputable def radialPath (A : E → E →L[ℝ] V →L[ℝ] V) (x : E) :
    NavierStokes.ParametricODE.Coefficient 0 1 V :=
  NavierStokes.SmoothPathFamily.pathFamily (radialCoefficient A) x

omit [CompleteSpace V] in
theorem radialPath_apply {A : E → E →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A)
    (x : E) (t : Icc (0 : ℝ) 1) : radialPath A x t = A ((t : ℝ) • x) x := by
  apply NavierStokes.SmoothPathFamily.pathFamily_apply
  exact (contDiff_radialCoefficient hA).continuous.comp
    (continuous_const.prodMk continuous_subtype_val)

omit [CompleteSpace V] in
theorem contDiff_radialPath {A : E → E →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radialPath A) := by
  apply contDiffOn_univ.mp
  exact NavierStokes.SmoothPathFamily.contDiffOn_pathFamily_of_joint univ univ
    isOpen_univ isOpen_univ (subset_univ _) (radialCoefficient A)
    (contDiff_radialCoefficient hA).contDiffOn

/-- Parallel transport along a radial segment, as a path depending on its endpoint. -/
noncomputable def radialSolution (A : E → E →L[ℝ] V →L[ℝ] V) (v : V) (x : E) :
    NavierStokes.ParametricODE.Curve 0 1 V :=
  NavierStokes.ParametricODE.solution zero_le_one (radialPath A x) v 0

theorem contDiff_radialSolution {A : E → E →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A) (v : V) :
    ContDiff ℝ ∞ (radialSolution A v) :=
  NavierStokes.ParametricODE.contDiff_solution_family zero_le_one (radialPath A)
    (fun _ ↦ v) (fun _ ↦ 0) (contDiff_radialPath hA) contDiff_const contDiff_const

theorem radialSolution_initial (A : E → E →L[ℝ] V →L[ℝ] V) (v : V) (x : E) :
    radialSolution A v x ⟨0, le_rfl, zero_le_one⟩ = v :=
  NavierStokes.ParametricODE.solution_initial zero_le_one (radialPath A x) v 0

omit [CompleteSpace V] in
/-- Uniqueness for continuous paths solving the same linear ODE on a closed interval. -/
theorem linear_solution_unique_within {a b : ℝ} (hab : a ≤ b)
    (A : ℝ → V →L[ℝ] V) (g : ℝ → V) (hA : ContinuousOn A (Icc a b))
    {u w : ℝ → V} (hu : ContinuousOn u (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hdu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t) + g t) (Icc a b) t)
    (hdw : ∀ t ∈ Icc a b, HasDerivWithinAt w (A t (w t) + g t) (Icc a b) t)
    (hinit : u a = w a) : EqOn u w (Icc a b) := by
  obtain ⟨L, hL⟩ := NavierStokes.TangentODE.linear_uniform_lipschitz hab A g hA
  have hmem (t : ℝ) (ht : t ∈ Ico a b) : Icc a b ∈ 𝓝[Ici t] t := by
    filter_upwards [Icc_mem_nhdsGE ht.2] with s hs
    exact ⟨ht.1.trans hs.1, hs.2⟩
  exact ODE_solution_unique_of_mem_Icc_right
    (s := fun _ ↦ Set.univ) (v := fun t x ↦ A t x + g t)
    (fun t ht ↦ (hL t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    hu (fun t ht ↦ (hdu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem t ht))
    (fun _ _ ↦ Set.mem_univ _)
    hw (fun t ht ↦ (hdw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem t ht))
    (fun _ _ ↦ Set.mem_univ _) hinit

omit [CompleteSpace V] in
theorem fderiv_eval {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {f : E → C(T, V)} {x : E} (hf : DifferentiableAt ℝ f x) (t : T) (w : E) :
    fderiv ℝ (fun y ↦ f y t) x w = fderiv ℝ f x w t := by
  have h := ((ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact congrArg (fun d : E →L[ℝ] V ↦ d w) h

set_option maxSynthPendingDepth 4 in
omit [CompleteSpace V] in
/-- The parameter derivative of the radial coefficient path. -/
theorem fderiv_radialPath {A : E → E →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A)
    (x w : E) (t : Icc (0 : ℝ) 1) :
    fderiv ℝ (radialPath A) x w t =
      (t : ℝ) • fderiv ℝ A ((t : ℝ) • x) w x + A ((t : ℝ) • x) w := by
  rw [← fderiv_eval ((contDiff_radialPath hA).differentiable (by simp) x) t w]
  simp_rw [radialPath_apply hA]
  have hd := (((hA.differentiable (by simp) ((t : ℝ) • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).const_smul (t : ℝ))).clm_apply (hasFDerivAt_id x)
  have h := congrArg (fun d : E →L[ℝ] V →L[ℝ] V ↦ d w) hd.fderiv
  simpa [ContinuousLinearMap.comp_apply, map_smul, add_comm] using h

theorem radialSolution_hasDerivWithinAt {A : E → E →L[ℝ] V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) (v : V) (x : E) (t : Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (NavierStokes.ParametricODE.extend zero_le_one (radialSolution A v x))
      (A ((t : ℝ) • x) x (radialSolution A v x t)) (Icc (0 : ℝ) 1) t := by
  simpa only [radialSolution, radialPath_apply hA, ContinuousMap.zero_apply, add_zero] using
    NavierStokes.ParametricODE.solution_hasDerivWithinAt zero_le_one (radialPath A x) v 0 t

theorem variation_hasDerivWithinAt {A : E → E →L[ℝ] V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) (v : V) (x w : E) (t : Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (NavierStokes.ParametricODE.extend zero_le_one (fderiv ℝ (radialSolution A v) x w))
      (A ((t : ℝ) • x) x (fderiv ℝ (radialSolution A v) x w t) +
        ((t : ℝ) • fderiv ℝ A ((t : ℝ) • x) w x + A ((t : ℝ) • x) w)
          (radialSolution A v x t)) (Icc (0 : ℝ) 1) t := by
  have h := NavierStokes.ParametricODE.parameter_derivative_hasDerivWithinAt zero_le_one
    (radialPath A) (fun _ : E ↦ v) (fun _ : E ↦ 0)
    ((contDiff_radialPath hA).differentiable (by simp) x).hasFDerivAt
    (hasFDerivAt_const v x) (hasFDerivAt_const (0 : NavierStokes.ParametricODE.Curve 0 1 V) x) w t
  unfold radialSolution
  simpa only [radialPath_apply hA, fderiv_radialPath hA,
    zero_apply, ContinuousMap.zero_apply, add_zero] using h

theorem variation_initial {A : E → E →L[ℝ] V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) (v : V) (x w : E) :
    fderiv ℝ (radialSolution A v) x w ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  rw [← fderiv_eval ((contDiff_radialSolution hA v).differentiable (by simp) x)]
  simp only [radialSolution_initial]
  rw [(hasFDerivAt_const v x).fderiv]
  rfl

omit [CompleteSpace V] in
/-- Integrability for the equation `Ds = A s`. -/
def IsFlatOn (A : E → E →L[ℝ] V →L[ℝ] V) (U : Set E) : Prop :=
  ∀ y ∈ U, ∀ h k : E, ∀ z : V,
    fderiv ℝ A y h k z - fderiv ℝ A y k h z = A y h (A y k z) - A y k (A y h z)

set_option maxSynthPendingDepth 4 in
theorem candidate_hasDerivWithinAt {A : E → E →L[ℝ] V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) {U : Set E} (hflat : IsFlatOn A U) (v : V) (x w : E)
    (t : Icc (0 : ℝ) 1) (htx : (t : ℝ) • x ∈ U) :
    HasDerivWithinAt
      (fun s : ℝ ↦ s • (A (s • x) w
        (NavierStokes.ParametricODE.extend zero_le_one (radialSolution A v x) s)))
      (A ((t : ℝ) • x) x ((t : ℝ) • (A ((t : ℝ) • x) w (radialSolution A v x t))) +
        ((t : ℝ) • fderiv ℝ A ((t : ℝ) • x) w x + A ((t : ℝ) • x) w)
          (radialSolution A v x t)) (Icc (0 : ℝ) 1) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s • x) x (t : ℝ) := by
    simpa using (hasDerivAt_id (t : ℝ)).smul_const x
  have hdA : HasDerivAt (fun s : ℝ ↦ A (s • x)) (fderiv ℝ A ((t : ℝ) • x) x) (t : ℝ) :=
    ((hA.differentiable (by simp) ((t : ℝ) • x)).hasFDerivAt).comp_hasDerivAt (t : ℝ) hs
  have hdAw := hdA.clm_apply (hasDerivAt_const (t : ℝ) w)
  have hprod := hdAw.hasDerivWithinAt.clm_apply (radialSolution_hasDerivWithinAt hA v x t)
  have h := (hasDerivWithinAt_id (t : ℝ) (Icc (0 : ℝ) 1)).smul hprod
  have he : fderiv ℝ A ((t : ℝ) • x) x w (radialSolution A v x t) =
      A ((t : ℝ) • x) x (A ((t : ℝ) • x) w (radialSolution A v x t)) -
        A ((t : ℝ) • x) w (A ((t : ℝ) • x) x (radialSolution A v x t)) +
          fderiv ℝ A ((t : ℝ) • x) w x (radialSolution A v x t) := by
    have hf := hflat ((t : ℝ) • x) htx x w (radialSolution A v x t)
    exact eq_add_of_sub_eq hf
  convert h using 1
  · rfl
  · simp only [NavierStokes.ParametricODE.extend_coe, one_smul, map_smul, add_apply,
      smul_apply, map_zero, add_zero, id_eq]
    rw [he]
    module

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem extend_of_mem {a b : ℝ} (hab : a ≤ b)
    (f : NavierStokes.ParametricODE.Curve a b V) {s : ℝ} (hs : s ∈ Icc a b) :
    NavierStokes.ParametricODE.extend hab f s = f ⟨s, hs⟩ :=
  NavierStokes.ParametricODE.extend_coe hab f ⟨s, hs⟩

/-- Under flatness, the endpoint variation of radial transport solves the full first-order
parallel-section equation. -/
theorem variation_eq {A : E → E →L[ℝ] V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) {U : Set E} (hflat : IsFlatOn A U) (v : V) (x w : E)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) (t : Icc (0 : ℝ) 1) :
    fderiv ℝ (radialSolution A v) x w t =
      (t : ℝ) • (A ((t : ℝ) • x) w (radialSolution A v x t)) := by
  let u := NavierStokes.ParametricODE.extend zero_le_one (radialSolution A v x)
  let z := NavierStokes.ParametricODE.extend zero_le_one (fderiv ℝ (radialSolution A v) x w)
  let q : ℝ → V := fun s ↦ s • (A (s • x) w (u s))
  have hu : Continuous u := NavierStokes.ParametricODE.continuous_extend zero_le_one _
  have hz : Continuous z := NavierStokes.ParametricODE.continuous_extend zero_le_one _
  have hq : Continuous q := continuous_id.smul
    (((hA.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).clm_apply hu)
  let C : ℝ → V →L[ℝ] V := fun s ↦ A (s • x) x
  let g : ℝ → V := fun s ↦ (s • fderiv ℝ A (s • x) w x + A (s • x) w) (u s)
  have hC : Continuous C := (hA.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hdZ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt z (C s (z s) + g s) (Icc 0 1) s := by
    simpa only [z, C, g, u, extend_of_mem zero_le_one _ hs] using
      variation_hasDerivWithinAt hA v x w ⟨s, hs⟩
  have hdQ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt q (C s (q s) + g s) (Icc 0 1) s := by
    simpa only [q, C, g, u, extend_of_mem zero_le_one _ hs] using
      candidate_hasDerivWithinAt hA hflat v x w ⟨s, hs⟩ (hx s hs)
  have hzero : z 0 = q 0 := by
    have h := variation_initial hA v x w
    simpa only [z, q, zero_smul, extend_of_mem zero_le_one _ (show (0 : ℝ) ∈ Icc 0 1 by simp)] using h
  have he := linear_solution_unique_within zero_le_one C g hC.continuousOn hz.continuousOn
    hq.continuousOn hdZ hdQ hzero t.2
  simpa only [z, q, u, NavierStokes.ParametricODE.extend_coe] using he

/-- Radial transport at time one, linear in the initial value. -/
noncomputable def transport (A : E → E →L[ℝ] V →L[ℝ] V) (x : E) : V →L[ℝ] V :=
  (ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)).comp
    ((NavierStokes.ParametricODE.resolvent zero_le_one (radialPath A x)).comp
      NavierStokes.ParametricODE.constantCurve)

theorem transport_apply (A : E → E →L[ℝ] V →L[ℝ] V) (x : E) (v : V) :
    transport A x v = radialSolution A v x ⟨1, zero_le_one, le_rfl⟩ := by
  simp [transport, radialSolution, NavierStokes.ParametricODE.solution,
    NavierStokes.ParametricODE.source]

theorem contDiff_transport {A : E → E →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (transport A) := by
  unfold transport
  exact contDiff_const.clm_comp
    (((NavierStokes.ParametricODE.contDiff_resolvent zero_le_one).comp
      (contDiff_radialPath hA)).clm_comp contDiff_const)

theorem fderiv_transport_apply {A : E → E →L[ℝ] V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) {U : Set E} (hflat : IsFlatOn A U) (v : V) (x w : E)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) :
    fderiv ℝ (fun y ↦ transport A y v) x w = A x w (transport A x v) := by
  simp_rw [transport_apply]
  rw [fderiv_eval ((contDiff_radialSolution hA v).differentiable (by simp) x)]
  simpa only [one_smul] using variation_eq hA hflat v x w hx ⟨1, zero_le_one, le_rfl⟩

theorem transport_zero {A : E → E →L[ℝ] V →L[ℝ] V} (hA : ContDiff ℝ ∞ A) :
    transport A 0 = ContinuousLinearMap.id ℝ V := by
  have hp : radialPath A 0 = 0 := by
    ext t z
    rw [radialPath_apply hA]
    simp
  ext v
  rw [transport_apply]
  have h := NavierStokes.ParametricODE.solution_integralEquation zero_le_one (radialPath A 0) v 0
  have hc : NavierStokes.ParametricODE.applyCoefficient (radialPath A 0) (radialSolution A v 0) = 0 := by
    ext t
    simp [NavierStokes.ParametricODE.applyCoefficient, hp]
  change radialSolution A v 0 = NavierStokes.ParametricODE.constantCurve v +
    NavierStokes.ParametricODE.integrator zero_le_one
      (NavierStokes.ParametricODE.applyCoefficient (radialPath A 0) (radialSolution A v 0) + 0) at h
  rw [hc, zero_add, map_zero, add_zero] at h
  exact congrArg (fun c : NavierStokes.ParametricODE.Curve 0 1 V ↦ c ⟨1, zero_le_one, le_rfl⟩) h

/-- Local linear Frobenius: a smooth integrable system has a smooth invertible fundamental
matrix near the origin. -/
theorem exists_parallel_frame {A : E → E →L[ℝ] V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) {U : Set E} (hU : IsOpen U) (h₀ : (0 : E) ∈ U)
    (hflat : IsFlatOn A U) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ U ∧
      ∃ T : E → V →L[ℝ] V, ContDiff ℝ ∞ T ∧ T 0 = ContinuousLinearMap.id ℝ V ∧
        (∀ x ∈ W, (T x).IsInvertible) ∧
        ∀ x ∈ W, ∀ h : E, ∀ v : V, fderiv ℝ (fun y ↦ T y v) x h = A x h (T x v) := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h₀)
  let W := Metric.ball (0 : E) r ∩ {x | (transport A x).IsInvertible}
  have hW : IsOpen W := Metric.isOpen_ball.inter
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (contDiff_transport hA).continuous)
  have hz : (transport A 0).IsInvertible := by
    rw [transport_zero hA]
    exact ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
  refine ⟨W, hW, ⟨Metric.mem_ball_self hr, hz⟩, fun _ hx ↦ hrU hx.1,
    transport A, contDiff_transport hA, transport_zero hA, fun _ hx ↦ hx.2, ?_⟩
  intro x hx h v
  apply fderiv_transport_apply hA hflat v x h
  intro t ht
  apply hrU
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hxnorm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx.1
  exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt hxnorm

end LinearFrobenius

end Submission.Obl.constant_curvature_sphere
