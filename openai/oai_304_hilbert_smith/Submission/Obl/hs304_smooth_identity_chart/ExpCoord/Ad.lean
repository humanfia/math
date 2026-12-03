import Submission.Obl.hs304_smooth_identity_chart.ExpCoord.Basic

/-!
# The adjoint representation in exponential coordinates

For `g : G`, `t ↦ g * exp (t • X) * g⁻¹` is a one-parameter subgroup, hence equal to
`t ↦ exp (t • X')` for a unique `X'`; `E.Ad g X := X'`. The Trotter formula makes `Ad g`
additive, so `Ad g` is a continuous linear map, and `g ↦ Ad g` is a continuous monoid
homomorphism.
-/

open Filter Topology Metric Set

set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_smooth_identity_chart

namespace LocalExp

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
variable (E : LocalExp L G)

lemma eq_of_forall_exp_smul_eq {X Y : L} (h : ∀ t : ℝ, E.exp (t • X) = E.exp (t • Y)) :
    X = Y := by
  set t : ℝ := E.r / (2 * (‖X‖ + ‖Y‖ + 1)) with ht_def
  have hr := E.r_pos
  have ht : 0 < t := by positivity
  have hden : 0 < 2 * (‖X‖ + ‖Y‖ + 1) := by positivity
  have hkey : t * (‖X‖ + ‖Y‖ + 1) = E.r / 2 := by
    rw [ht_def]; field_simp
  have hX : ‖t • X‖ < E.r := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    nlinarith [norm_nonneg X, norm_nonneg Y]
  have hY : ‖t • Y‖ < E.r := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    nlinarith [norm_nonneg X, norm_nonneg Y]
  exact smul_right_injective L ht.ne' (E.eq_of_exp_eq hX hY (h t))

lemma exists_conj (g : G) (X : L) :
    ∃ X' : L, ∀ t : ℝ, g * E.exp (t • X) * g⁻¹ = E.exp (t • X') := by
  apply E.exists_eq_exp_smul (fun t => g * E.exp (t • X) * g⁻¹)
  · exact (continuous_const.mul (E.continuous_exp.comp (continuous_id.smul continuous_const))).mul
      continuous_const
  · intro s t; simp only [E.exp_add_smul]; group

/-- The adjoint action, as a function (see `Ad` for the continuous linear map). -/
noncomputable def adFun (g : G) (X : L) : L := (E.exists_conj g X).choose

lemma conj_exp_smul (g : G) (X : L) (t : ℝ) :
    g * E.exp (t • X) * g⁻¹ = E.exp (t • E.adFun g X) :=
  (E.exists_conj g X).choose_spec t

lemma conj_exp (g : G) (X : L) : g * E.exp X * g⁻¹ = E.exp (E.adFun g X) := by
  simpa using E.conj_exp_smul g X 1

lemma adFun_unique {g : G} {X X' : L} (h : ∀ t : ℝ, g * E.exp (t • X) * g⁻¹ = E.exp (t • X')) :
    E.adFun g X = X' :=
  E.eq_of_forall_exp_smul_eq (fun t => by rw [← E.conj_exp_smul, h])

lemma adFun_smul (g : G) (c : ℝ) (X : L) : E.adFun g (c • X) = c • E.adFun g X :=
  E.adFun_unique (fun t => by rw [smul_smul, E.conj_exp_smul, smul_smul])

variable [T2Space G]

lemma adFun_add (g : G) (X Y : L) : E.adFun g (X + Y) = E.adFun g X + E.adFun g Y := by
  apply E.adFun_unique
  intro t
  have h1 := E.trotter (t • X) (t • Y)
  have h2 := E.trotter (t • E.adFun g X) (t • E.adFun g Y)
  have hconj : Continuous (fun x : G => g * x * g⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h3 := (hconj.tendsto _).comp h1
  rw [smul_add]
  refine tendsto_nhds_unique h3 ?_
  rw [smul_add]
  convert h2 using 1
  ext n
  simp only [Function.comp]
  rw [← MulAut.conj_apply, map_pow, map_mul, MulAut.conj_apply, MulAut.conj_apply, smul_smul,
    smul_smul, E.conj_exp_smul, E.conj_exp_smul, ← smul_smul, ← smul_smul]

/-- The adjoint action of `g` as a linear map. -/
noncomputable def adLin (g : G) : L →ₗ[ℝ] L where
  toFun := E.adFun g
  map_add' := E.adFun_add g
  map_smul' := E.adFun_smul g

variable [FiniteDimensional ℝ L]

/-- The adjoint action of `g` as a continuous linear map. -/
noncomputable def Ad (g : G) : L →L[ℝ] L := LinearMap.toContinuousLinearMap (E.adLin g)

lemma Ad_apply (g : G) (X : L) : E.Ad g X = E.adFun g X := rfl

lemma conj_exp_Ad (g : G) (X : L) : g * E.exp X * g⁻¹ = E.exp (E.Ad g X) := E.conj_exp g X

lemma Ad_mul (g h : G) : E.Ad (g * h) = E.Ad g * E.Ad h := by
  ext X
  change E.adFun (g * h) X = E.adFun g (E.adFun h X)
  apply E.adFun_unique
  intro t
  rw [show g * h * E.exp (t • X) * (g * h)⁻¹ = g * (h * E.exp (t • X) * h⁻¹) * g⁻¹ by group,
    E.conj_exp_smul, E.conj_exp_smul]

lemma Ad_one : E.Ad 1 = 1 := by
  ext X
  change E.adFun 1 X = X
  exact E.adFun_unique (fun t => by group)

lemma Ad_eq_log {g : G} {X : L}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, g * E.exp (s • X) * g⁻¹ ∈ E.exp '' ball 0 (E.r / 2)) :
    E.Ad g X = E.log (g * E.exp X * g⁻¹) := by
  have hn : ‖E.Ad g X‖ < E.r / 2 :=
    E.norm_lt_of_forall_exp_smul_mem (fun s hs => by
      rw [Ad_apply, ← E.conj_exp_smul]; exact h s hs)
  rw [E.conj_exp_Ad, E.log_exp (by linarith [E.r_pos])]

/-- Near `1`, `Ad g X = log (g * exp X * g⁻¹)` for all `X` of norm `≤ r / 4`. -/
lemma eventually_Ad_eq_log :
    ∀ᶠ g in 𝓝 (1 : G), ∀ X ∈ closedBall (0 : L) (E.r / 4),
      g * E.exp X * g⁻¹ ∈ E.exp '' ball 0 (E.r / 2) ∧
      E.Ad g X = E.log (g * E.exp X * g⁻¹) := by
  have hr := E.r_pos
  have hO : IsOpen (E.exp '' ball (0 : L) (E.r / 2)) :=
    E.isOpen_image_of_subset isOpen_ball (ball_subset_ball (by linarith))
  have hK : IsCompact (closedBall (0 : L) (E.r / 4)) := isCompact_closedBall _ _
  have hev : ∀ᶠ g in 𝓝 (1 : G), ∀ X ∈ closedBall (0 : L) (E.r / 4),
      g * E.exp X * g⁻¹ ∈ E.exp '' ball 0 (E.r / 2) := by
    apply hK.eventually_forall_of_forall_eventually
    intro X hX
    have hc : Continuous (fun z : G × L => z.1 * E.exp z.2 * z.1⁻¹) :=
      (continuous_fst.mul (E.continuous_exp.comp continuous_snd)).mul continuous_fst.inv
    have hmem : (1 : G) * E.exp X * (1 : G)⁻¹ ∈ E.exp '' ball 0 (E.r / 2) := by
      simp only [one_mul, inv_one, mul_one]
      refine ⟨X, ?_, rfl⟩
      rw [mem_closedBall, dist_zero_right] at hX
      rw [mem_ball, dist_zero_right]; linarith
    exact hc.continuousAt.preimage_mem_nhds (hO.mem_nhds hmem)
  filter_upwards [hev] with g hg X hX
  refine ⟨hg X hX, E.Ad_eq_log (fun s hs => hg _ ?_)⟩
  rw [mem_closedBall, dist_zero_right] at hX ⊢
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  calc s * ‖X‖ ≤ 1 * ‖X‖ := by gcongr; exact hs.2
    _ = ‖X‖ := one_mul _
    _ ≤ E.r / 4 := hX

lemma continuousAt_Ad_one : ContinuousAt E.Ad 1 := by
  have hr := E.r_pos
  set V := {g : G | ∀ X ∈ closedBall (0 : L) (E.r / 4),
      g * E.exp X * g⁻¹ ∈ E.exp '' ball 0 (E.r / 2) ∧
      E.Ad g X = E.log (g * E.exp X * g⁻¹)} with hV
  have hVn : V ∈ 𝓝 (1 : G) := E.eventually_Ad_eq_log
  refine ContinuousOn.continuousAt ?_ hVn
  rw [continuousOn_clm_apply]
  intro y
  set c : ℝ := E.r / 4 / (‖y‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcy : c • y ∈ closedBall (0 : L) (E.r / 4) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc0.le, hc]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg y]
  have heq : ∀ g ∈ V, E.Ad g y = c⁻¹ • E.log (g * E.exp (c • y) * g⁻¹) := by
    intro g hg
    rw [← (hg _ hcy).2, map_smul, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.const_smul ?_ _
  refine E.continuousOn_log.comp ?_ ?_
  · exact ((continuous_id.mul continuous_const).mul continuous_inv).continuousOn
  · intro g hg
    exact image_mono (ball_subset_ball (by linarith)) (hg _ hcy).1

lemma continuous_Ad : Continuous E.Ad := by
  rw [continuous_iff_continuousAt]
  intro g₀
  have h : E.Ad = fun g => E.Ad g₀ * E.Ad (g₀⁻¹ * g) := by
    ext1 g; rw [← E.Ad_mul, mul_inv_cancel_left]
  rw [h]
  have h1 : ContinuousAt (fun g => E.Ad (g₀⁻¹ * g)) g₀ := by
    have h2 : ContinuousAt E.Ad (g₀⁻¹ * g₀) := by
      rw [inv_mul_cancel]; exact E.continuousAt_Ad_one
    exact h2.comp (continuous_const.mul continuous_id).continuousAt
  exact continuousAt_const.mul h1

/-- `α W = Ad (exp W)`. -/
noncomputable def alpha (W : L) : L →L[ℝ] L := E.Ad (E.exp W)

lemma continuous_alpha : Continuous E.alpha := E.continuous_Ad.comp E.continuous_exp

lemma alpha_add_smul (W : L) (s t : ℝ) :
    E.alpha ((s + t) • W) = E.alpha (s • W) * E.alpha (t • W) := by
  rw [alpha, E.exp_add_smul, E.Ad_mul]; rfl

lemma alpha_zero : E.alpha 0 = 1 := by
  rw [alpha, E.exp_zero, E.Ad_one]

lemma alpha_self (W : L) (s : ℝ) : E.alpha W (s • W) = s • W := by
  rw [alpha, Ad_apply]
  apply E.adFun_unique
  intro t
  rw [smul_smul, show E.exp W = E.exp ((1 : ℝ) • W) by rw [one_smul], E.exp_smul_comm,
    mul_inv_cancel_right]

end LocalExp

end Submission.Obl.hs304_smooth_identity_chart
