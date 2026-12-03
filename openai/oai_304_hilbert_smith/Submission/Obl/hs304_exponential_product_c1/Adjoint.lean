import Mathlib

set_option linter.unusedSectionVars false

/-!
# The linear adjoint action on exponential parameters

The classification of one-parameter subgroups and the Trotter formula make conjugation act
linearly on the parameter space; finite dimensionality makes the action continuous, and an
exponential chart turns this into continuity of `g ↦ Ad g` in operator norm.

Adapted from this tree's obligation o038 (`hs304_smooth_identity_chart`), branch `x0120`,
files `Submission/Obl/hs304_smooth_identity_chart/Parameters.lean` and
`Submission/Obl/hs304_smooth_identity_chart/RepresentationContinuity.lean` (session x0120's
own code), renamed into this namespace.
-/

namespace Submission.Obl.hs304_exponential_product_c1

open Filter Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The one-parameter subgroup part of the exponential-coordinate assumptions. -/
structure OneParameterSystem (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] where
  curve : E → ℝ → G
  continuous : Continuous (fun p : E × ℝ => curve p.1 p.2)
  add_time : ∀ v s t, curve v (s + t) = curve v s * curve v t
  zero_vector : ∀ t, curve 0 t = 1
  smul_time : ∀ v s t, curve (s • v) t = curve v (s * t)
  classify : ∀ φ : ℝ → G, Continuous φ →
    (∀ s t, φ (s + t) = φ s * φ t) → ∃! v : E, ∀ t, φ t = curve v t
  trotter : ∀ v w t, Tendsto
    (fun n : ℕ => (curve v (t / ((n + 1 : ℕ) : ℝ)) *
      curve w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) atTop (𝓝 (curve (v + w) t))

namespace OneParameterSystem

variable (d : OneParameterSystem E G)

lemma continuous_curve (v : E) : Continuous (d.curve v) :=
  d.continuous.comp (continuous_const.prodMk continuous_id)

lemma curve_zero_time (v : E) : d.curve v 0 = 1 := by
  have h := d.add_time v 0 0
  simpa using (mul_left_cancel (a := d.curve v 0) (show
    d.curve v 0 * d.curve v 0 = d.curve v 0 * 1 by simpa using h.symm))

lemma curve_neg_time (v : E) (t : ℝ) : d.curve v (-t) = (d.curve v t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← d.add_time, neg_add_cancel, d.curve_zero_time]

lemma curve_neg_vector (v : E) (t : ℝ) : d.curve (-v) t = (d.curve v t)⁻¹ := by
  rw [← neg_one_smul ℝ v, d.smul_time, neg_one_mul, d.curve_neg_time]

lemma curve_nat_mul (v : E) (t : ℝ) (n : ℕ) : d.curve v (n * t) = d.curve v t ^ n := by
  induction n with
  | zero => simp [d.curve_zero_time]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, d.add_time, ih, pow_succ]

lemma parameter_ext {v w : E} (h : ∀ t, d.curve v t = d.curve w t) : v = w := by
  obtain ⟨u, hu, huniq⟩ := d.classify (d.curve v) (d.continuous_curve v) (d.add_time v)
  exact (huniq v (fun _ => rfl)).trans (huniq w h).symm

private lemma conjugate_curve_continuous (g : G) (v : E) :
    Continuous (fun t => g * d.curve v t * g⁻¹) :=
  (continuous_const.mul (d.continuous_curve v)).mul continuous_const

private lemma conjugate_curve_add (g : G) (v : E) (s t : ℝ) :
    g * d.curve v (s + t) * g⁻¹ =
      (g * d.curve v s * g⁻¹) * (g * d.curve v t * g⁻¹) := by
  rw [d.add_time]
  group

/-- The parameter of the conjugate of a one-parameter subgroup. -/
noncomputable def conjugateParameter (g : G) (v : E) : E :=
  Classical.choose (d.classify (fun t => g * d.curve v t * g⁻¹)
    (d.conjugate_curve_continuous g v) (d.conjugate_curve_add g v))

lemma curve_conjugateParameter (g : G) (v : E) (t : ℝ) :
    d.curve (d.conjugateParameter g v) t = g * d.curve v t * g⁻¹ :=
  ((Classical.choose_spec (d.classify (fun t => g * d.curve v t * g⁻¹)
    (d.conjugate_curve_continuous g v) (d.conjugate_curve_add g v))).1 t).symm

lemma conjugateParameter_smul (g : G) (s : ℝ) (v : E) :
    d.conjugateParameter g (s • v) = s • d.conjugateParameter g v := by
  apply d.parameter_ext
  intro t
  rw [d.curve_conjugateParameter, d.smul_time, d.smul_time, d.curve_conjugateParameter]

lemma conjugateParameter_add [T2Space G] (g : G) (v w : E) :
    d.conjugateParameter g (v + w) = d.conjugateParameter g v + d.conjugateParameter g w := by
  apply d.parameter_ext
  intro t
  rw [d.curve_conjugateParameter]
  have hconj : Continuous (fun x : G => g * x * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h₁ := hconj.continuousAt.tendsto.comp (d.trotter v w t)
  have h₂ := d.trotter (d.conjugateParameter g v) (d.conjugateParameter g w) t
  apply tendsto_nhds_unique h₁
  convert h₂ using 1
  ext n
  simp only [Function.comp_apply, d.curve_conjugateParameter]
  have hmul (a b : G) : (g * a * g⁻¹) * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by
    group
  rw [hmul, conj_pow]

/-- Conjugation acts linearly on the space of one-parameter subgroup parameters. -/
noncomputable def conjugateLinearMap [T2Space G] (g : G) : E →ₗ[ℝ] E where
  toFun := d.conjugateParameter g
  map_add' := d.conjugateParameter_add g
  map_smul' := d.conjugateParameter_smul g

/-- The linear parameter action (the adjoint action), continuous in finite dimension. -/
noncomputable def conjugateCLM [T2Space G] [FiniteDimensional ℝ E] (g : G) : E →L[ℝ] E :=
  (d.conjugateLinearMap g).toContinuousLinearMap

lemma curve_conjugateCLM [T2Space G] [FiniteDimensional ℝ E]
    (g : G) (v : E) (t : ℝ) :
    d.curve (d.conjugateCLM g v) t = g * d.curve v t * g⁻¹ :=
  d.curve_conjugateParameter g v t

section Continuity

variable [T2Space G] [FiniteDimensional ℝ E]

lemma conjugateCLM_one : d.conjugateCLM (1 : G) = ContinuousLinearMap.id ℝ E := by
  ext v
  apply d.parameter_ext
  intro t
  simp only [d.curve_conjugateCLM, one_mul, inv_one, mul_one,
    ContinuousLinearMap.id_apply]

lemma conjugateCLM_mul (g h : G) :
    d.conjugateCLM (g * h) = (d.conjugateCLM g) * (d.conjugateCLM h) := by
  ext v
  apply d.parameter_ext
  intro t
  change d.curve (d.conjugateCLM (g * h) v) t =
    d.curve (d.conjugateCLM g (d.conjugateCLM h v)) t
  simp only [d.curve_conjugateCLM]
  group

/-- The conjugation action is continuous at each vector, by bounding the whole
short conjugated one-parameter path inside one exponential ball. -/
lemma continuousAt_conjugateCLM_apply
    (e : OpenPartialHomeomorph E G)
    (he : ∀ v ∈ e.source, e v = d.curve v 1)
    (r : ℝ) (hr : 0 < r) (hball : Metric.ball (0 : E) r ⊆ e.source)
    (g₀ : G) (v : E) :
    ContinuousAt (fun g : G => d.conjugateCLM g v) g₀ := by
  let s : ℝ := (r / 4) / (‖d.conjugateCLM g₀ v‖ + 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hse : s * (‖d.conjugateCLM g₀ v‖ + 1) = r / 4 :=
    div_mul_cancel₀ _ (by positivity)
  have hw₀ : ‖d.conjugateCLM g₀ (s • v)‖ < r / 2 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    nlinarith
  let W : Set G := e.target ∩ e.symm ⁻¹' Metric.ball 0 (r / 2)
  have hW : IsOpen W := e.isOpen_inter_preimage_symm Metric.isOpen_ball
  have hbase (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      g₀ * d.curve (s • v) t * g₀⁻¹ ∈ W := by
    have htw : ‖t • d.conjugateCLM g₀ (s • v)‖ < r / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hw₀
    have hsrc : t • d.conjugateCLM g₀ (s • v) ∈ e.source :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm] using (show
        ‖t • d.conjugateCLM g₀ (s • v)‖ < r by linarith))
    have heq : g₀ * d.curve (s • v) t * g₀⁻¹ =
        e (t • d.conjugateCLM g₀ (s • v)) := by
      rw [he _ hsrc, d.smul_time (d.conjugateCLM g₀ (s • v)) t 1, mul_one,
        d.curve_conjugateCLM]
    rw [heq]
    refine ⟨e.map_source hsrc, ?_⟩
    change e.symm (e (t • d.conjugateCLM g₀ (s • v))) ∈ Metric.ball 0 (r / 2)
    rw [e.left_inv hsrc]
    simpa [Metric.mem_ball, dist_eq_norm] using htw
  have hpath : Continuous (fun p : G × ℝ => p.1 * d.curve (s • v) p.2 * p.1⁻¹) :=
    (continuous_fst.mul ((d.continuous_curve (s • v)).comp continuous_snd)).mul
      continuous_fst.inv
  have huniform : ∀ᶠ g in 𝓝 g₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g * d.curve (s • v) t * g⁻¹ ∈ W :=
    isCompact_Icc.eventually_forall_of_forall_eventually
      (fun t ht => hpath.continuousAt.eventually (hW.mem_nhds (hbase t ht)))
  have hbound : ∀ᶠ g in 𝓝 g₀, ‖d.conjugateCLM g (s • v)‖ < r / 2 := by
    filter_upwards [huniform] with g hg
    by_contra hnot
    have hnorm : r / 2 ≤ ‖d.conjugateCLM g (s • v)‖ := le_of_not_gt hnot
    have hnormpos : 0 < ‖d.conjugateCLM g (s • v)‖ := by linarith
    let t : ℝ := (r / 2) / ‖d.conjugateCLM g (s • v)‖
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by dsimp [t]; positivity, ?_⟩
      exact (div_le_one hnormpos).mpr hnorm
    have htnorm : ‖t • d.conjugateCLM g (s • v)‖ = r / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact div_mul_cancel₀ _ hnormpos.ne'
    have hsrc : t • d.conjugateCLM g (s • v) ∈ e.source := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, htnorm]
      linarith
    have heq : g * d.curve (s • v) t * g⁻¹ = e (t • d.conjugateCLM g (s • v)) := by
      rw [he _ hsrc, d.smul_time (d.conjugateCLM g (s • v)) t 1, mul_one,
        d.curve_conjugateCLM]
    have hsmall := (hg t ht).2
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, heq,
      e.left_inv hsrc, sub_zero, htnorm] at hsmall
    exact lt_irrefl _ hsmall
  have htarget : g₀ * d.curve (s • v) 1 * g₀⁻¹ ∈ e.target :=
    (hbase 1 (by simp)).1
  have hφ : ContinuousAt (fun g : G => g * d.curve (s • v) 1 * g⁻¹) g₀ :=
    ((continuous_id.mul continuous_const).mul continuous_id.inv).continuousAt
  have hψ : ContinuousAt (fun g : G => e.symm (g * d.curve (s • v) 1 * g⁻¹)) g₀ :=
    ContinuousAt.comp (f := fun g : G => g * d.curve (s • v) 1 * g⁻¹)
      (e.continuousAt_symm htarget) hφ
  have hcont : ContinuousAt (fun g : G =>
      s⁻¹ • e.symm (g * d.curve (s • v) 1 * g⁻¹)) g₀ := hψ.const_smul _
  apply hcont.congr_of_eventuallyEq
  filter_upwards [hbound] with g hg
  have hsrc : d.conjugateCLM g (s • v) ∈ e.source :=
    hball (by simpa [Metric.mem_ball, dist_eq_norm] using (show
      ‖d.conjugateCLM g (s • v)‖ < r by linarith))
  rw [← d.curve_conjugateCLM, ← he _ hsrc, e.left_inv hsrc, map_smul,
    smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- The parameter action is a continuous representation in finite dimension. -/
lemma continuous_conjugateCLM
    (e : OpenPartialHomeomorph E G)
    (he : ∀ v ∈ e.source, e v = d.curve v 1)
    (r : ℝ) (hr : 0 < r) (hball : Metric.ball (0 : E) r ⊆ e.source) :
    Continuous (d.conjugateCLM : G → E →L[ℝ] E) := by
  rw [continuous_clm_apply]
  intro v
  exact continuous_iff_continuousAt.mpr (fun g =>
    d.continuousAt_conjugateCLM_apply e he r hr hball g v)

end Continuity

end OneParameterSystem

end Submission.Obl.hs304_exponential_product_c1
