import Submission.Lib.CliffordMean.Gaussian
import Submission.Lib.CliffordLift
import Submission.Lib.CliffordChart
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Instances.Matrix

/-! # Homogeneity and compact bounds for the Jacobian of the lifted parametrization -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordMean
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open MeasureTheory Submission.Lib.CliffordChart

open Submission.Lib.CliffordLift

abbrev Jet := Y × ℝ →L[ℝ] X

def col (D : Jet) (r : ℝ) (i : Option (Fin 4)) : X :=
  match i with
  | some j => D (axis j,0)
  | none => (2*r) • D (0,1)

def gramVal (p : Jet × ℝ) : ℝ :=
  Real.sqrt (Matrix.of (fun i j => dot (col p.1 p.2 i) (col p.1 p.2 j) +
    if i = none ∧ j = none then 1 else 0)).det

theorem continuous_gram : Continuous gramVal := by
  have hc (i : Option (Fin 4)) : Continuous (fun p : Jet × ℝ => col p.1 p.2 i) := by
    cases i with
    | some i =>
      change Continuous (fun p : Jet × ℝ => p.1 (axis i,0))
      fun_prop
    | none =>
      change Continuous (fun p : Jet × ℝ => (2*p.2) • p.1 (0,1))
      fun_prop
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun p : Jet × ℝ => dot (col p.1 p.2 i) (col p.1 p.2 j) +
    if i = none ∧ j = none then 1 else 0)
  have h : Continuous (fun p : Jet × ℝ =>
      ∑ a, col p.1 p.2 i a * col p.1 p.2 j a) :=
    continuous_finsetSum _ (fun a _ =>
      ((continuous_apply a).comp (hc i)).mul ((continuous_apply a).comp (hc j)))
  exact h.add continuous_const

theorem jac_eval (J : Param) (l : ℝ) (v : Y) (s : ℝ) :
    jac J l v s = ENNReal.ofReal (gramVal (fderiv ℝ J (v,s), Real.sqrt (l*s))) := by
  have hc : column J l v s = col (fderiv ℝ J (v,s)) (Real.sqrt (l*s)) := by
    funext i
    cases i <;> rfl
  delta jac
  rw [hc]
  rfl

theorem measurable_jac (J : Param) (l : ℝ) :
    Measurable (fun p : Y × ℝ => jac J l p.1 p.2) := by
  simp only [jac_eval, Prod.mk.eta]
  exact (continuous_gram.measurable.comp ((measurable_fderiv ℝ J).prodMk
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_snd)))).ennreal_ofReal

variable {H : Profile} {J : Param} {v : Y} {s a : ℝ}

theorem stretch_deriv (hj : Parametrizes H J) (v : Y) (hs : 0 < s) (ha : 0 < a)
    (w : Y) (t : ℝ) :
    fderiv ℝ J (a • v,a^2 * s) (w,a*t) = fderiv ℝ J (v,s) (w,t) := by
  let L : (Y × ℝ) →L[ℝ] Y × ℝ :=
    (a • ContinuousLinearMap.fst ℝ Y ℝ).prod ((a^2) • ContinuousLinearMap.snd ℝ Y ℝ)
  have hd : DifferentiableAt ℝ J (v,s) :=
    (away hj.smooth (fun h => hs.ne' (congrArg Prod.snd h))).differentiableAt (by simp)
  have he : DifferentiableAt ℝ J (L (v,s)) :=
    (away hj.smooth (fun h => (mul_pos (sq_pos_of_pos ha) hs).ne'
      (congrArg Prod.snd h))).differentiableAt (by simp)
  have hh : J ∘ L =ᶠ[𝓝 (v,s)] (a • J) := by
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hs)] with p hp
    exact hj.homog p.1 p.2 hp.le a ha
  have hd' := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ he L.differentiableAt, L.fderiv,
    (hd.hasFDerivAt.const_smul a).fderiv] at hd'
  have heq := DFunLike.congr_fun hd' (w,t)
  rw [ContinuousLinearMap.comp_apply, smul_apply,
    show L (w,t) = a • (w,a*t) by
      refine Prod.ext rfl ?_
      change a^2 * t = a * (a*t)
      ring, map_smul] at heq
  exact (smul_right_injective X ha.ne') heq

theorem jac_scale (hj : Parametrizes H J) (l : ℝ) (v : Y) (hs : 0 < s) (ha : 0 < a) :
    jac J l (a • v) (a^2 * s) = jac J l v s := by
  have hc : column J l (a • v) (a^2 * s) = column J l v s := by
    funext i
    cases i with
    | some i =>
      have h := stretch_deriv hj v hs ha (axis i) 0
      rw [mul_zero] at h
      exact h
    | none =>
      change (2 * Real.sqrt (l * (a^2 * s))) • fderiv ℝ J (a • v,a^2*s) (0,1) =
        (2 * Real.sqrt (l * s)) • fderiv ℝ J (v,s) (0,1)
      rw [show l * (a^2 * s) = a^2 * (l*s) by ring,
        Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
        show (2 : ℝ) * (a * Real.sqrt (l*s)) = 2 * Real.sqrt (l*s) * a by ring,
        mul_smul, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, stretch_deriv hj v hs ha]
  delta jac
  rw [hc]

def normalize (v : Y) (s : ℝ) := (Real.sqrt s)⁻¹ • v

theorem jac_normalize (hj : Parametrizes H J) (l : ℝ) (v : Y) (hs : 0 < s) :
    jac J l v s = jac J l (normalize v s) 1 := by
  have h := jac_scale hj l v hs (inv_pos.mpr (Real.sqrt_pos.mpr hs))
  rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne'] at h
  exact h.symm


theorem mem_radius_ball {v : Y} {r : ℝ} (h : dot v v ≤ r) :
    v ∈ Metric.closedBall (0 : Y) (Real.sqrt r) := by
  have hr := (dot_nonneg v).trans h
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hr, Real.norm_eq_abs,
    sq_abs, sq]
  exact (Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)).trans h

def sectionSet : Set (Y × ℝ) := {p | 0 ≤ p.2 ∧ dot p.1 p.1 + p.2 = 1}

theorem compact_section : IsCompact sectionSet := by
  have hc : Continuous (fun p : Y × ℝ => dot p.1 p.1 + p.2) := by delta dot; fun_prop
  apply ((isCompact_closedBall (0 : Y) (Real.sqrt 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_eq hc continuous_const)
  · rintro ⟨v,s⟩ ⟨hs,he⟩
    change 0 ≤ s at hs
    change dot v v + s = 1 at he
    exact ⟨mem_radius_ball (show dot v v ≤ 1 by linarith), hs,
      show s ≤ 1 by linarith [dot_nonneg v]⟩

theorem jac_global_bound (hj : Parametrizes H J) (l : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : Y, ∀ s : ℝ, 0 < s → jac J l v s ≤ C := by
  have hd : ContinuousOn (fderiv ℝ J) sectionSet := by
    intro p hp
    have hn : p ≠ 0 := by
      rintro rfl
      have e := hp.2
      simp [dot_def] at e
    exact (deriv_smooth (away hj.smooth hn)).continuousAt.continuousWithinAt
  have hr' : Continuous (fun p : Y × ℝ => Real.sqrt (l*p.2)) := by fun_prop
  have hb := continuous_gram.comp_continuousOn (hd.prodMk hr'.continuousOn)
  obtain ⟨B,hB⟩ := compact_section.bddAbove_image hb
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, ?_⟩
  intro v s hs
  have hr := add_pos_of_nonneg_of_pos (dot_nonneg v) hs
  let a := (Real.sqrt (dot v v + s))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hr)
  have hm : (a • v, a^2 * s) ∈ sectionSet := by
    refine ⟨mul_nonneg (sq_nonneg _) hs.le, ?_⟩
    change dot (a • v) (a • v) + a^2 * s = 1
    rw [dot_left, dot_right, ← mul_assoc, ← sq, ← mul_add]
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  rw [← jac_scale hj l v hs ha, jac_eval]
  exact ENNReal.ofReal_le_ofReal (hB ⟨_, hm, rfl⟩)

variable {A : ℕ → Param}

theorem dj_slice (hj : Parametrizes H J) :
    Continuous (fun v : Y => fderiv ℝ J (v,1)) :=
  continuous_iff_continuousAt.mpr fun v =>
    (deriv_smooth (away hj.smooth (one_ne v))).continuousAt.comp
      (f := fun u => (u,1)) (by fun_prop)

theorem slice_uniform_bound (hj : Parametrizes H J) (hc : ParamConvergence A J)
    (r : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ k in atTop,
      ∀ v : Y, dot v v ≤ r → jac (A k) (scale k) v 1 ≤ C := by
  have hb := isCompact_closedBall (0 : Y) (Real.sqrt r)
  obtain ⟨M,hM⟩ := hb.exists_bound_of_continuousOn (dj_slice hj).continuousOn
  obtain ⟨K,hK⟩ := hc _ hb 1 one_pos
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : Jet) (1+M)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image continuous_gram.continuousOn
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [eventually_ge_atTop K, scale_limit.eventually (gt_mem_nhds one_pos)]
    with k hk hsc v hv
  have hm := mem_radius_ball hv
  rw [jac_eval]
  apply ENNReal.ofReal_le_ofReal
  apply hB
  refine ⟨_,⟨?_,Real.sqrt_nonneg _,?_⟩,rfl⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (norm_le_norm_sub_add _ (fderiv ℝ J (v,1)))
      (add_le_add (hK _ hk _ hm).le (hM _ hm))
  · rw [mul_one, Real.sqrt_le_iff]
    exact ⟨zero_le_one, by rw [one_pow]; exact hsc.le⟩


theorem local_bound (hj : Parametrizes H J) (hc : ParamConvergence A J) (r : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ k in atTop, (∃ P, Parametrizes P (A k)) →
      ∀ v : Y, ∀ s : ℝ, 0 < s → dot v v ≤ r*s → jac (A k) (scale k) v s ≤ C := by
  obtain ⟨C,hC,hb⟩ := slice_uniform_bound hj hc r
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with k hk ⟨P,hP⟩ v s hs hv
  rw [jac_normalize hP _ _ hs]
  apply hk
  delta normalize
  rw [dot_left, dot_right, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hs.le,
    inv_mul_le_iff₀ hs, mul_comm s]
  exact hv

theorem dj_limit (hj : Parametrizes H J) (hc : ParamConvergence A J)
    {y : ℕ → Y} (hy : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun k => fderiv ℝ (A k) (y k,1)) atTop (𝓝 (fderiv ℝ J (v,1))) := by
  have hv := ((dj_slice hj).tendsto v).comp hy
  have he : Tendsto (fun k => fderiv ℝ (A k) (y k,1) - fderiv ℝ J (y k,1)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨K,hK⟩ := hc _ (isCompact_closedBall v 1) ε hε
    filter_upwards [eventually_ge_atTop K, hy.eventually (Metric.closedBall_mem_nhds v one_pos)]
      with k hk hyk
    rw [dist_zero_right]
    exact hK _ hk _ hyk
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he.add hv

theorem jac_limit (hj : Parametrizes H J) (hc : ParamConvergence A J)
    (hA : ∀ᶠ k in atTop, ∃ P, Parametrizes P (A k))
    (v : Y) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 1)) :
    Tendsto (fun k => jac (A k) (scale k) v (u k)) atTop (𝓝 (jac J 0 v 1)) := by
  have hv : Tendsto (fun k => normalize v (u k)) atTop (𝓝 v) := by
    simpa only [normalize, Real.sqrt_one, inv_one, one_smul] using
      ((hu.sqrt.inv₀ (by simp)).smul (tendsto_const_nhds (x := v)))
  have hs := (dj_limit hj hc hv).prodMk_nhds
    ((scale_limit.mul (tendsto_const_nhds (x := (1 : ℝ)))).sqrt)
  have h := (ENNReal.continuous_ofReal.comp continuous_gram).continuousAt.tendsto.comp hs
  rw [jac_eval]
  refine h.congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds zero_lt_one), hA] with k hk ⟨P,hP⟩
  rw [jac_normalize hP _ _ hk, jac_eval]
  rfl

end Submission.Lib.CliffordMean

