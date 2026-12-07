import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamilyBase

/-!
# Regularized family: generic tools

* global solutions of `α' = G α` for a globally Lipschitz bounded field on a Banach space;
* a barrier (comparison) lemma for `f' ≤ c (a + f)`;
* a clamp on `C(M, ℝ)`;
* the derivative of `t ↦ ∫ (u t - v t)²` for differentiable curves in `C(M, ℝ)`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace RF

/-- Global solutions for a globally Lipschitz, bounded autonomous field (Picard–Lindelöf), on
`(-1, T + 1)`; the curve is continuous on all of `ℝ` (constant outside `[-1, T + 1]`). -/
theorem exists_sol_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (G : E → E) (Lc : NNReal) (hG : LipschitzWith Lc G) (Bd : ℝ)
    (hB : ∀ x, ‖G x‖ ≤ Bd) (x₀ : E) (T : ℝ) (hT : 0 ≤ T) :
    ∃ α : ℝ → E, Continuous α ∧ α 0 = x₀ ∧
      ∀ t ∈ Ioo (-1 : ℝ) (T + 1), HasDerivAt α (G (α t)) t := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hle : (-1 : ℝ) ≤ T + 1 := by linarith
  -- Picard–Lindelöf on `[-1, T + 1]` around `t₀ = 0`, on a ball of radius `max Bd 0 * (T + 2)`
  set L : NNReal := ⟨max Bd 0, le_max_right _ _⟩ with hL
  set a : NNReal := ⟨max Bd 0 * (T + 2), by positivity⟩ with ha
  have hPL : IsPicardLindelof (fun _ => G) (tmin := -1) (tmax := T + 1) ⟨0, h0⟩ x₀ a 0 L Lc := by
    apply IsPicardLindelof.of_time_independent
    · intro x _
      exact (hB x).trans (le_max_left _ _)
    · exact hG.lipschitzOnWith
    · simp only [hL, ha, NNReal.coe_zero, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
      apply max_le <;> linarith
  obtain ⟨α, hα0, hα⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hPL
  have hαc : ContinuousOn α (Icc (-1 : ℝ) (T + 1)) := fun t ht => (hα t ht).continuousWithinAt
  -- extend the solution by constants outside `[-1, T + 1]`
  set β : ℝ → E := fun t => α (projIcc (-1 : ℝ) (T + 1) hle t) with hβ
  have hβα : ∀ t ∈ Icc (-1 : ℝ) (T + 1), β t = α t := by
    intro t ht
    simp only [hβ, projIcc_of_mem hle ht]
  refine ⟨β, ?_, ?_, ?_⟩
  · exact hαc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (projIcc (-1 : ℝ) (T + 1) hle t).2)
  · rw [hβα 0 h0]
    exact hα0
  · intro t ht
    have hmem : Icc (-1 : ℝ) (T + 1) ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h1 : HasDerivAt α (G (α t)) t := (hα t (Ioo_subset_Icc_self ht)).hasDerivAt hmem
    rw [hβα t (Ioo_subset_Icc_self ht)]
    apply h1.congr_of_eventuallyEq
    filter_upwards [hmem] with s hs
    exact hβα s hs

/-- Barrier lemma: if `f' < c (a + f)` whenever `f` touches the barrier
`(a + b) e^{c t} - a`, and `f 0 ≤ b`, then `f` stays below the barrier. -/
theorem barrier_le {f f' : ℝ → ℝ} {T a b c : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (h0 : f 0 ≤ b)
    (hbd : ∀ t ∈ Ico 0 T, f t = (a + b) * Real.exp (c * t) - a → f' t < c * (a + f t)) :
    ∀ t ∈ Icc 0 T, f t ≤ (a + b) * Real.exp (c * t) - a := by
  have hB : ∀ t, HasDerivAt (fun s => (a + b) * Real.exp (c * s) - a)
      ((a + b) * (Real.exp (c * t) * (c * 1))) t := by
    intro t
    exact ((((hasDerivAt_id t).const_mul c).exp).const_mul (a + b)).sub_const a
  intro t ht
  refine image_le_of_deriv_right_lt_deriv_boundary
    (f := f) (f' := f') (a := 0) (b := T)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (B := fun s => (a + b) * Real.exp (c * s) - a) ?_ hB ?_ ht
  · simpa using h0
  · intro s hs hfs
    have := hbd s hs hfs
    rw [hfs] at this
    calc f' s < c * (a + ((a + b) * Real.exp (c * s) - a)) := this
      _ = (a + b) * (Real.exp (c * s) * (c * 1)) := by ring

section Clamp

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]

/-- The pointwise clamp of a continuous function to `[-R, R]`. -/
noncomputable def clampC (R : ℝ) (f : C(M, ℝ)) : C(M, ℝ) :=
  ⟨fun x => max (-R) (min R (f x)), by fun_prop⟩

namespace Ode

/-- The clamp `x ↦ max (-R) (min R x)` is `1`-Lipschitz. -/
theorem abs_clamp_sub_le (R x y : ℝ) :
    |max (-R) (min R x) - max (-R) (min R y)| ≤ |x - y| := by
  have h1 := abs_max_sub_max_le_max (-R) (min R x) (-R) (min R y)
  have h2 := abs_min_sub_min_le_max R x R y
  simp only [sub_self, abs_zero] at h1 h2
  rw [max_eq_right (abs_nonneg (min R x - min R y))] at h1
  rw [max_eq_right (abs_nonneg (x - y))] at h2
  exact h1.trans h2

end Ode

theorem clampC_norm_le {R : ℝ} (hR : 0 ≤ R) (f : C(M, ℝ)) : ‖clampC R f‖ ≤ R := by
  rw [ContinuousMap.norm_le _ hR]
  intro x
  simp only [clampC, ContinuousMap.coe_mk, Real.norm_eq_abs]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampC_lipschitz (R : ℝ) (f g : C(M, ℝ)) :
    ‖clampC R f - clampC R g‖ ≤ ‖f - g‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x
  have h1 := (f - g).norm_coe_le_norm x
  simp only [ContinuousMap.sub_apply, Real.norm_eq_abs] at h1 ⊢
  simp only [clampC, ContinuousMap.coe_mk]
  exact (Ode.abs_clamp_sub_le R (f x) (g x)).trans h1

theorem clampC_eq {R : ℝ} (f : C(M, ℝ)) (h : ‖f‖ ≤ R) : clampC R f = f := by
  ext x
  have h1 := (f.norm_coe_le_norm x).trans h
  rw [Real.norm_eq_abs, abs_le] at h1
  simp only [clampC, ContinuousMap.coe_mk]
  rw [min_eq_right h1.2, max_eq_right h1.1]

end Clamp

section L2

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

/-- The derivative of the squared `L²` distance of two differentiable curves in `C(M, ℝ)`. -/
theorem hasDerivAt_integral_sq (u v : ℝ → C(M, ℝ)) (u' v' : C(M, ℝ)) (t : ℝ)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => A.integral ((⇑(u s) - ⇑(v s)) ^ 2))
      (2 * A.integral ((⇑(u t) - ⇑(v t)) * (⇑u' - ⇑v'))) t := by
  -- product rule in the normed algebra `C(M, ℝ)`, then the continuous linear functional `Iclm A`
  have hw : HasDerivAt (fun s => u s - v s) (u' - v') t := hu.sub hv
  have hww := hw.fun_mul hw
  have hI := (Iclm A).hasFDerivAt.comp_hasDerivAt t hww
  have hfun : (fun s => A.integral ((⇑(u s) - ⇑(v s)) ^ 2)) =
      (⇑(Iclm A) ∘ fun s => (u s - v s) * (u s - v s)) := by
    funext s
    simp only [Function.comp_apply, Iclm_apply, ContinuousMap.coe_mul, ContinuousMap.coe_sub, sq]
  rw [hfun]
  convert hI using 1
  have hcomm : (u' - v') * (u t - v t) + (u t - v t) * (u' - v') =
      (2 : ℝ) • ((u t - v t) * (u' - v')) := by
    rw [mul_comm (u' - v') (u t - v t), two_smul]
  rw [hcomm, map_smul, Iclm_apply, smul_eq_mul]
  simp only [ContinuousMap.coe_mul, ContinuousMap.coe_sub]

end L2

end RF

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
