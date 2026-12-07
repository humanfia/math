import Mathlib


open Set Function Metric
open scoped ComplexConjugate

noncomputable section

namespace Complex.UnitDisc

public section

lemma shift_den_ne_zero (z w : 𝔻) : 1 + conj (z : ℂ) * w ≠ 0 :=
  (star z * w).one_add_coe_ne_zero

lemma shift_den_ne_zero' (z w : 𝔻) : 1 + z * conj (w : ℂ) ≠ 0 :=
  (z * star w).one_add_coe_ne_zero

end

theorem norm_shiftFun_le (z w : 𝔻) :
    ‖(z + w : ℂ) / (1 + conj ↑z * w)‖ ≤ (‖(z : ℂ)‖ + ‖(w : ℂ)‖) / (1 + ‖(z : ℂ)‖ * ‖(w : ℂ)‖) := by
  have hz := z.sq_norm_lt_one
  have hw := w.sq_norm_lt_one
  have hzw : z.re * w.re + z.im * w.im ≤ ‖(z : ℂ)‖ * ‖(w : ℂ)‖ := by
    rw [norm_def, norm_def, ← Real.sqrt_mul, normSq_apply, normSq_apply]
    · apply Real.le_sqrt_of_sq_le
      linear_combination (norm := {apply le_of_eq; simp; ring})
        sq_nonneg (z.re * w.im - z.im * w.re)
    · apply normSq_nonneg
  rw [norm_div, div_le_div_iff₀, ← sq_le_sq₀]
  · rw [← sub_nonneg] at hzw
    simp [mul_pow, RCLike.norm_sq_eq_def, add_sq] at hz hw ⊢
    linear_combination 2 * mul_nonneg hzw (mul_nonneg (sub_nonneg.2 hz.le) (sub_nonneg.2 hw.le))
  any_goals positivity
  simpa using shift_den_ne_zero z w

/-- Auxiliary definition for `shift` below. This function is not a part of the public API. -/
def shiftFun (z w : 𝔻) : 𝔻 :=
  mk ((z + w : ℂ) / (1 + conj ↑z * w)) <| by
    refine (norm_shiftFun_le _ _).trans_lt ?_
    rw [div_lt_one (by positivity)]
    nlinarith only [z.norm_lt_one, w.norm_lt_one]

theorem coe_shiftFun (z w : 𝔻) : (shiftFun z w : ℂ) = (z + w) / (1 + conj ↑z * w) := rfl

theorem shiftFun_eq_iff {z w u : 𝔻} : shiftFun z w = u ↔ (z + w : ℂ) = u + u * conj ↑z * w := by
  rw [← coe_inj, coe_shiftFun, div_eq_iff (shift_den_ne_zero _ _)]
  ring_nf

theorem shiftFun_neg_apply_shiftFun (z w : 𝔻) : shiftFun (-z) (shiftFun z w) = w := by
  rw [shiftFun_eq_iff, coe_shiftFun, add_div_eq_mul_add_div, ← mul_div_assoc,
    add_div_eq_mul_add_div]
  · simp; ring
  all_goals exact shift_den_ne_zero z w

public section

/-- The automorphism of the unit disc that sends zero to `z`. -/
def shift (z : 𝔻) : 𝔻 ≃ 𝔻 where
  toFun := shiftFun z
  invFun := shiftFun (-z)
  left_inv := shiftFun_neg_apply_shiftFun _
  right_inv := fun w ↦ by simpa using shiftFun_neg_apply_shiftFun (-z) w

/-- An explicit formula for `shift z w`.

Note that the definition of `shift` is not exposed, so this is not a `dsimp` lemma. -/
theorem coe_shift (z w : 𝔻) : (shift z w : ℂ) = (z + w) / (1 + conj ↑z * w) := by rfl

theorem shift_eq_iff {z w u : 𝔻} : shift z w = u ↔ (z + w : ℂ) = u + u * conj ↑z * w :=
  shiftFun_eq_iff

theorem symm_shift (z : 𝔻) : (shift z).symm = shift (-z) := by
  ext1
  rfl

@[simp]
theorem star_shift (z w : 𝔻) : star (shift z w) = shift (star z) (star w) :=
  coe_injective <| by simp [coe_shift]

theorem norm_shift_swap (z w : 𝔻) : ‖(shift z w : ℂ)‖ = ‖(shift w z : ℂ)‖ := by
  rw [coe_shift, norm_div, ← norm_conj (1 + _)]
  simp [coe_shift, add_comm, mul_comm]

theorem neg_shift (z w : 𝔻) : -shift z w = shift (-z) (-w) := by
  ext1
  simp [coe_shift, ← neg_add_rev, add_comm, neg_div]

@[simp]
theorem shift_zero : shift 0 = .refl 𝔻 := by
  ext z
  simp [coe_shift]

@[simp]
theorem shift_apply_zero (z : 𝔻) : shift z 0 = z := by simp [shift_eq_iff]

@[simp]
theorem shift_eq_zero_iff {z w : 𝔻} : shift z w = 0 ↔ w = -z := by
  rw [← Equiv.eq_symm_apply, symm_shift, shift_apply_zero]

@[simp]
theorem shift_apply_neg_self (z : 𝔻) : shift z (-z) = 0 := by simp

@[simp]
theorem shift_neg_apply_self (z : 𝔻) : shift (-z) z = 0 := by simp

@[simp]
theorem shift_neg_apply_shift (z w : 𝔻) : shift (-z) (shift z w) = w := by
  rw [← symm_shift, Equiv.symm_apply_apply]

@[simp]
theorem shift_apply_shift_neg (z w : 𝔻) : shift z (shift (-z) w) = w := by
  simpa using shift_neg_apply_shift (-z) w

theorem neg_shift_neg (z w : 𝔻) : -z.shift (-w) = (-z).shift w := by
  rw [eq_comm, shift_eq_iff, coe_neg, coe_neg, coe_shift]
  field_simp (disch := apply shift_den_ne_zero')
  simp; ring

theorem involutive_shift_comp_neg (z : 𝔻) : (shift z <| -·).Involutive := by
  intro x
  simp [neg_shift_neg]

theorem norm_shift_le (z w : 𝔻) :
    ‖(z.shift w : ℂ)‖ ≤ (‖(z : ℂ)‖ + ‖(w : ℂ)‖) / (1 + ‖(z : ℂ)‖ * ‖(w : ℂ)‖) :=
  norm_shiftFun_le z w

/-- A shift by `0` is the identity map, and all other shifts have no fixed points. -/
@[simp]
theorem shift_eq_self_iff {z w : 𝔻} : shift z w = w ↔ z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  suffices (z : ℂ) ≠ w * conj ↑z * w by
    simpa [shift_eq_iff, hz, add_comm (z : ℂ)] using this
  refine ne_of_apply_ne norm (ne_of_gt ?_)
  calc
    _ = ‖(z : ℂ)‖ * ‖(w : ℂ)‖ ^ 2 := by simp; ring
    _ < ‖(z : ℂ)‖ := mul_lt_of_lt_one_right (by simpa) <| by
      rw [← Complex.normSq_eq_norm_sq]; exact w.normSq_lt_one

lemma shift_apply_circle_smul (c : Circle) (z w : 𝔻) :
    shift z (c • w) = c • shift (c⁻¹ • z) w := by
  ext1
  simp only [coe_shift, coe_circle_smul, ← mul_div_assoc, mul_add,
    map_mul, Circle.coe_inv_eq_conj, Complex.conj_conj, ← mul_assoc]
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]
  simp [mul_comm (c : ℂ)]

/-- The composition of two shifts is a rotation by `shiftCompCoeff z w` composed with a shift. -/
def shiftCompCoeff (z w : 𝔻) : Circle :=
  Circle.ofConjDivSelf (1 + conj (z : ℂ) * (w : ℂ)) (shift_den_ne_zero z w)

@[simp]
theorem shiftCompCoeff_coe (z w : 𝔻) :
    (shiftCompCoeff z w : ℂ) =
      conj (1 + conj (z : ℂ) * (w : ℂ)) / (1 + conj (z : ℂ) * (w : ℂ)) := rfl

theorem shift_apply_shift (z w u : 𝔻) :
    shift z (shift w u) = shiftCompCoeff z w • shift (shift w z) u := by
  ext1
  have H₁ (z w u : 𝔻) : 1 + u * conj (w : ℂ) + (w + u) * conj (z : ℂ) ≠ 0 := by
    have := shift_den_ne_zero' (shift w u) z
    rw [coe_shift, div_mul_eq_mul_div₀, add_div_eq_mul_add_div, div_ne_zero_iff] at this
    · simpa [mul_comm] using this.left
    · apply shift_den_ne_zero
  have H₂ : 1 + w * conj (z : ℂ) + u * (conj ↑w + conj ↑z) ≠ 0 := by
    simpa [mul_comm] using H₁ (star u) (star w) (star z)
  simp [coe_shift]
  field_simp
    (disch := first | apply shift_den_ne_zero | apply shift_den_ne_zero' | apply H₁ | exact H₂)
  ring

theorem shift_trans_shift (z w : 𝔻) :
    (shift z).trans (shift w) =
      (shift (shift z w)).trans (MulAction.toPerm (shiftCompCoeff w z)) := by
  ext1 u
  simp [shift_apply_shift]

end

end UnitDisc

end Complex
namespace Complex.UnitDisc

@[fun_prop]
theorem continuous_shift (z : 𝔻) : Continuous z.shift := by
  simp only [isEmbedding_coe.continuous_iff, Function.comp_def, coe_shift]
  refine Continuous.div₀ (by fun_prop) (by fun_prop) ?_
  intro x
  exact shift_den_ne_zero z x

def shiftHomeomorph (z : 𝔻) : 𝔻 ≃ₜ 𝔻 where
  toEquiv := shift z
  continuous_toFun := continuous_shift z
  continuous_invFun := by
    change Continuous (shift (-z))
    exact continuous_shift (-z)

end Complex.UnitDisc
open Set Metric Function Filter
open scoped Pointwise Topology ComplexConjugate Real BigOperators Uniformity

public section

theorem TendstoUniformly.fun_const_of_tendsto {ι α X : Type*} [UniformSpace X] {f : ι → X}
    {l : Filter ι} {x : X} (h : Tendsto f l (𝓝 x)) :
    TendstoUniformly (fun i (_ : α) ↦ f i) (fun _ : α ↦ x) l := by
  intro U hU
  filter_upwards [(tendsto_left_nhds_uniformity (a := x)).comp h hU] with i hi y using hi

alias Filter.Tendsto.tendstoUniformly_fun_const := TendstoUniformly.fun_const_of_tendsto

namespace Complex

theorem _root_.AnalyticOnNhd.exists_finset_eq_prod_smul_nonzero
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {s : Set 𝕜}
    (hfs : AnalyticOnNhd 𝕜 f s) (hs_comp : IsCompact s) (hs_conn : IsPreconnected s)
    (hf₀ : ¬EqOn f 0 s) :
    ∃ (t : Finset 𝕜), (∀ x, x ∈ t ↔ x ∈ s ∧ f x = 0) ∧
      ∃ (g : 𝕜 → E), AnalyticOnNhd 𝕜 g s ∧
        (f = fun z ↦ (∏ x ∈ t, (z - x) ^ analyticOrderNatAt f x) • g z) ∧
        (∀ z ∈ s, g z ≠ 0) := by
  have hf_top : ∀ {f : 𝕜 → E}, AnalyticOnNhd 𝕜 f s → ¬EqOn f 0 s → ∀ x ∈ s,
      analyticOrderAt f x ≠ ⊤ := by
    intro f hfs hf₀ x hx hfx
    rw [analyticOrderAt_eq_top] at hfx
    exact hf₀ <| hfs.eqOn_zero_of_preconnected_of_eventuallyEq_zero hs_conn hx hfx
  obtain ⟨t, hts⟩ : ∃ t : Finset 𝕜, ∀ x, x ∈ t ↔ x ∈ s ∧ f x = 0 := by
    use hs_comp.finite_sdiff_of_mem_codiscreteWithin
      hfs.codiscreteWithin_setOf_analyticOrderAt_eq_zero_or_top |>.toFinset
    simp only [Finite.mem_toFinset, Set.mem_sdiff, analyticOrderAt_eq_zero,
      and_congr_right_iff]
    intro x hx
    simp [hfs _ hx, hf_top hfs hf₀ x hx]
  use t, hts
  induction t using Finset.cons_induction generalizing f with
  | empty =>
    use f, hfs
    simpa using hts
  | cons a t hat iht =>
    simp only [Finset.mem_cons] at hts
    have has : a ∈ s := (hts a).mp (.inl rfl) |>.1
    -- TODO: upgrade `AnalyticAt.analyticOrderAt_ne_top`
    obtain ⟨g, hga, hg₀, hfg⟩ : ∃ g, AnalyticOnNhd 𝕜 g s ∧ g a ≠ 0 ∧
        f = fun z ↦ (z - a) ^ analyticOrderNatAt f a • g z := by
      classical
      rcases hfs a has |>.analyticOrderAt_ne_top |>.mp
        (hf_top hfs hf₀ a has) with ⟨g, hga, hg₀, hfg⟩
      set g' := update (fun z ↦ (z - a) ^ (-analyticOrderNatAt f a : ℤ) • f z) a (g a)
      have hgg' : g =ᶠ[𝓝 a] g' := by
        refine hfg.mono fun z hz ↦ ?_
        rcases eq_or_ne z a with rfl | hza
        · simp [g']
        · simp [g', hza, hz, sub_eq_zero]
      refine ⟨g', ?_, ?_, ?_⟩
      · intro z hz
        rcases eq_or_ne z a with rfl | hza
        · exact hga.congr hgg'
        · have : g' =ᶠ[𝓝 z] fun z ↦ (z - a) ^ (-analyticOrderNatAt f a : ℤ) • f z :=
            eventually_ne_nhds hza |>.mono fun w hw ↦ by simp [g', hw]
          rw [analyticAt_congr this]
          refine .smul (.zpow ?_ (by rwa [sub_ne_zero])) (hfs z hz)
          fun_prop
      · simp [g', hg₀]
      · ext z
        rcases eq_or_ne z a with rfl | hza
        · simpa [g'] using hfg.self_of_nhds
        · simp [g', hza, sub_eq_zero]
    have hgt : ∀ z, z ∈ t ↔ z ∈ s ∧ g z = 0 := by
      rw [hfg] at hts
      intro z
      rcases eq_or_ne z a with rfl | hza
      · simp [hg₀, hat]
      · simpa [hza, sub_eq_zero] using hts z
    have hgs₀ : ¬EqOn g 0 s := by
      intro hgs₀
      exact hg₀ <| hgs₀ has
    rcases iht hga hgs₀ hgt with ⟨g', hg's, hgg', hg'₀⟩
    use g', hg's, ?_, hg'₀
    ext z
    rw [congrFun hfg, congrFun hgg', Finset.prod_cons, mul_smul]
    congr 2
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    congr 1
    -- TODO: avoid unfolding `analyticOrderNatAt` by adding lemmas
    conv_rhs => rw [hfg, analyticOrderNatAt]
    rw [← Pi.smul_def', analyticOrderAt_smul]
    · suffices analyticOrderAt (fun z ↦ (z - a) ^ analyticOrderNatAt f a) x = 0 by
        rw [this]; simp [analyticOrderNatAt]
      rw [analyticOrderAt_eq_zero]
      right
      simp [sub_eq_zero, ne_of_mem_of_not_mem hx hat]
    · fun_prop
    · exact hga _ <| ((hts _).mp <| .inr hx).1

-- TODO: replace `AnalyticOnNhd` with `AnalyticOn`?
theorem circleIntegral_logDeriv_eq_finsum_analyticOrderNatAdd {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hf₀ : ∀ z ∈ sphere c R, f z ≠ 0) (hR : 0 ≤ R) :
    ∮ z in C(c, R), logDeriv f z = (2 * π * I) * ∑ᶠ z ∈ ball c R, analyticOrderNatAt f z := by
  rcases hf.exists_finset_eq_prod_smul_nonzero (isCompact_closedBall _ _) isPreconnected_closedBall
    (fun hf₀' ↦ ((NormedSpace.sphere_nonempty (x := c)).mpr hR).elim fun x hx ↦
      hf₀ x hx <| hf₀' <| sphere_subset_closedBall hx)
    with ⟨t, htR, g, hgR, hfg, hg₀⟩
  have hne : ∀ z ∈ sphere c R, ∀ w ∈ t, z - w ≠ 0 := by
    intro z hz w hw
    rw [sub_ne_zero]
    rintro rfl
    rw [htR] at hw
    exact hf₀ _ hz hw.2
  have ht_sub : ↑t ⊆ ball c R := by
    intro w hw
    rw [Finset.mem_coe, htR, ← sphere_union_ball, mem_union] at hw
    exact hw.1.resolve_left fun hw' ↦ hf₀ w hw' hw.2
  have hleft : EqOn (logDeriv f)
      (fun z ↦ (∑ w ∈ t, analyticOrderNatAt f w / (z - w)) + logDeriv g z) (sphere c R) := by
    intro z hz
    conv_lhs => rw [hfg]
    simp only [smul_eq_mul]
    rw [logDeriv_fun_mul, logDeriv_fun_prod]
    · congr 1
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [logDeriv_fun_pow (by fun_prop), logDeriv, Pi.div_apply, deriv_sub_const, deriv_id'']
      simp [div_eq_mul_inv]
    · intro w hw
      apply pow_ne_zero
      exact hne z hz w hw
    · intros
      fun_prop
    · rw [Finset.prod_ne_zero_iff]
      exact fun w hw ↦ pow_ne_zero _ (hne z hz w hw)
    · exact hg₀ z (sphere_subset_closedBall hz)
    · fun_prop
    · exact hgR _ (sphere_subset_closedBall hz) |>.differentiableAt
  rw [finsum_mem_eq_sum_of_subset (t := t), circleIntegral.integral_congr hR hleft]
  · have hdg : AnalyticOnNhd ℂ (logDeriv g) (closedBall c R) :=
      hgR.deriv.div hgR hg₀
    have hi : ∀ w ∈ t, CircleIntegrable (fun z ↦ analyticOrderNatAt f w / (z - w)) c R := by
      intro w hw
      simp only [div_eq_mul_inv]
      refine .const_mul (circleIntegrable_sub_inv_iff.mpr <| .inr fun hw' ↦ ?_) _
      rw [abs_of_nonneg hR] at hw'
      exact hne w hw' w hw (sub_self _)
    rw [circleIntegral.integral_add, circleIntegral.integral_fun_sum,
      DiffContOnCl.circleIntegral_eq_zero hR, add_zero, Nat.cast_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [circleIntegral_div_sub_of_differentiable_on_off_countable countable_empty]
      · exact ht_sub hw
      · fun_prop
      · intros; fun_prop
    · exact hdg.differentiableOn.diffContOnCl_ball subset_rfl
    · exact hi
    · exact .fun_sum _ hi
    · exact hdg.continuousOn.mono sphere_subset_closedBall |>.circleIntegrable hR
  · rintro z ⟨hzc, hz⟩
    rw [mem_support, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or,
      analyticOrderAt_eq_zero, not_or, not_not, ne_eq, not_not] at hz
    replace hz := hz.1.2
    rw [hfg, smul_eq_zero, Finset.prod_eq_zero_iff] at hz
    rcases hz.resolve_right (hg₀ z <| ball_subset_closedBall hzc) with ⟨w, hwt, hzw⟩
    have z_eq_w : z = w := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzw)
    simpa [z_eq_w] using hwt
  · exact ht_sub

theorem eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn {ι : Type*} {U : Set ℂ}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hF : ∀ᶠ i in l, ∀ x ∈ U, F i x ≠ 0)
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hf : TendstoLocallyUniformlyOn F f l U) :
    EqOn f 0 U ∨ ∀ x ∈ U, f x ≠ 0 := by
  have hfd : DifferentiableOn ℂ f U := hf.differentiableOn hFd hUo
  rw [or_iff_not_imp_left]
  intro hf₀ c hc hfc
  rcases hfd.analyticAt (hUo.mem_nhds hc) |>.eventually_eq_zero_or_eventually_ne_zero
    with hfc₀ | hfc₀
  · exact hf₀ <| hfd.analyticOnNhd hUo |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hc hfc₀
  · obtain ⟨R, hR₀, hRU, hfR⟩ : ∃ R > 0, closedBall c R ⊆ U ∧ ∀ w ∈ sphere c R, f w ≠ 0 := by
      rw [eventually_nhdsWithin_iff] at hfc₀
      rcases Metric.nhds_basis_closedBall.eventually_iff.mp (hfc₀.and <| hUo.eventually_mem hc)
        with ⟨R, hR₀, hR⟩
      refine ⟨R, hR₀, fun w hw ↦ (hR hw).2, fun w hw ↦ (hR <| sphere_subset_closedBall hw).1 ?_⟩
      exact ne_of_mem_sphere hw hR₀.ne'
    have hRU' : sphere c R ⊆ U := sphere_subset_closedBall.trans hRU
    have hlogDeriv : TendstoUniformlyOn (fun i ↦ logDeriv (F i)) (logDeriv f) l (sphere c R) := by
      simp only [logDeriv]
      have := (hf.deriv hFd hUo).mono hRU'
      rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_sphere c R)]
      refine this.fun_div₀ (hf.mono hRU') ?_ ?_ ?_
      · exact hfd.analyticOnNhd hUo |>.deriv |>.continuousOn |>.mono hRU'
      · exact hfd.continuousOn.mono hRU'
      · exact hfR
    have hcirc : Tendsto (fun i ↦ ∮ z in C(c, R), logDeriv (F i) z) l
        (𝓝 (∮ z in C(c, R), logDeriv f z)) := by
      apply hlogDeriv.tendsto_circleIntegral_of_continuousOn hR₀.le
      filter_upwards [hF, hFd] with i hi₀ hiD
      refine .div ?_ (hiD.continuousOn.mono hRU') ?_
      · exact hiD.analyticOnNhd hUo |>.deriv |>.continuousOn |>.mono hRU'
      · exact fun x hx ↦ hi₀ x (hRU' hx)
    have H₀ : ∀ᶠ i in l, ∮ (z : ℂ) in C(c, R), logDeriv (F i) z = 0 := by
      filter_upwards [hF, hFd] with i hi hid
      apply DiffContOnCl.circleIntegral_eq_zero hR₀.le
      exact (hid.deriv hUo).div hid hi |>.diffContOnCl_ball hRU
    have := hcirc.congr' H₀
    rw [tendsto_const_nhds_iff, eq_comm,
      circleIntegral_logDeriv_eq_finsum_analyticOrderNatAdd, mul_eq_zero] at this
    · replace this := this.resolve_left (by simp)
      norm_cast at this
      refine ne_of_gt ?_ this
      apply finsum_cond_pos
      · simp
      · use c
        suffices ∃ᶠ (x : ℂ) in 𝓝 c, f x ≠ 0 by
          simpa [pos_iff_ne_zero, analyticOrderNatAt, analyticOrderAt_eq_zero, hfc,
            analyticOrderAt_eq_top, hfd.analyticAt (hUo.mem_nhds hc), hR₀]
        rw [eventually_nhdsWithin_iff] at hfc₀
        refine Frequently.mp ?_ hfc₀
        rw [frequently_iff_neBot, setOf_mem_eq, ← nhdsWithin]
        infer_instance
      · have := (isCompact_closedBall c R).finite_sdiff_of_mem_codiscreteWithin
          ((hfd.analyticOnNhd hUo).mono hRU).codiscreteWithin_setOf_analyticOrderAt_eq_zero_or_top
        refine this.subset ?_
        simp +contextual [subset_def, analyticOrderNatAt, le_of_lt]
    · exact hfd.analyticOnNhd hUo |>.mono hRU
    · exact hfR
    · exact hR₀.le

theorem eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn {ι : Type*} {U : Set ℂ}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hF : ∀ᶠ i in l, InjOn (F i) U)
    (hFd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hf : TendstoLocallyUniformlyOn F f l U) :
    (∃ C, ∀ x ∈ U, f x = C) ∨ InjOn f U := by
  rw [or_iff_not_imp_left]
  intro hfU x hx y hy hxy
  by_contra! hne
  obtain ⟨r, hr₀, hrU, hry⟩ : ∃ r > 0, ball x r ⊆ U ∧ y ∉ ball x r := by
    simp_rw [← subset_compl_singleton_iff, ← subset_inter_iff, ← Metric.mem_nhds_iff]
    simp [hUo.mem_nhds hx, hne]
  have hf_sub : TendstoLocallyUniformlyOn (fun i z ↦ F i z - F i y) (f · - f y) l (ball x r) := by
    refine (hf.mono hrU).fun_sub <|
      (Tendsto.tendstoUniformly_fun_const ?_).tendstoUniformlyOn.tendstoLocallyUniformlyOn
    exact hf.tendsto_at hy
  refine eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn isOpen_ball isPreconnected_ball
    (hF.mono fun i hi z hz ↦ ?_) ?_ hf_sub |>.resolve_left ?_ x (by simpa) (by rwa [sub_eq_zero])
  · rw [sub_ne_zero, hi.ne_iff (hrU hz) hy]
    exact ne_of_mem_of_not_mem hz hry
  · exact hFd.mono fun i hi ↦ hi.mono hrU |>.sub_const _
  · intro heq
    refine hfU ⟨f y, ?_⟩
    refine hf.differentiableOn hFd hUo |>.analyticOnNhd hUo
      |>.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hx ?_
    exact heq.eventuallyEq_of_mem (ball_mem_nhds _ hr₀) |>.mono fun z hz ↦ sub_eq_zero.mp hz

theorem exists_branch_log {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {U : Set X}
    (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    {g : X → ℂ} (hgc : ContinuousOn g U) (hU₀ : 0 ∉ g '' U) :
    ∃ f : X → ℂ, ContinuousOn f U ∧ EqOn (exp ∘ f) g U := by
  classical
  have := hUc.simplyConnectedSpace
  have := hUo.locallyPathConnectedSpace
  rcases hUc.nonempty with ⟨x₀, hx₀U⟩
  have hx₀ : g x₀ ≠ 0 := ne_of_mem_of_not_mem (mem_image_of_mem g hx₀U) hU₀
  lift x₀ to U using hx₀U
  rcases isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨U.restrict g, continuousOn_iff_continuous_restrict.mp hgc⟩ (exp_log hx₀)
    (fun x ↦ ne_of_mem_of_not_mem (mem_image_of_mem g x.2) hU₀) with ⟨f, ⟨-, hf⟩, -⟩
  obtain ⟨g, hg⟩ : ∃ g : X → ℂ, ∀ z : U, g z = f z :=
    ⟨fun z ↦ if hz : z ∈ U then f ⟨z, hz⟩ else 0, by simp⟩
  refine ⟨g, ?hg_cont, ?hg_inv⟩
  case hg_cont =>
    rw [continuousOn_iff_continuous_restrict]
    convert map_continuous f
    ext z
    exact hg z
  case hg_inv =>
    intro x hx
    lift x to U using hx
    change Complex.exp (g (x : X)) = _
    rw [hg x]
    exact congrFun hf x

theorem exists_branch_nthRoot {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {U : Set X}
    (hUc : IsSimplyConnected U) (hUo : IsOpen U) {g : X → ℂ} (hgc : ContinuousOn g U)
    (hU₀ : 0 ∉ g '' U) {n : ℕ} (hn : n ≠ 0) :
    ∃ f : X → ℂ, ContinuousOn f U ∧ ∀ x, f x ^ n = g x := by
  classical
  rcases exists_branch_log hUc hUo hgc hU₀ with ⟨f, hfc, hf⟩
  refine ⟨U.piecewise (exp <| f · / n) (g · ^ (1 / n : ℂ)), ?_, fun z ↦ ?_⟩
  · rw [continuousOn_iff_continuous_restrict, restrict_piecewise,
      ← continuousOn_iff_continuous_restrict]
    fun_prop
  · by_cases hz : z ∈ U
    · simp [hz, ← exp_nat_mul, mul_div_cancel₀ (b := ↑n) (f z) (mod_cast hn), ← hf hz,
        Function.comp_apply]
    · simp [hz, ← cpow_mul_nat, hn]

namespace UnitDisc

protected theorem exists_branch_nthRoot {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {U : Set X} (hUc : IsSimplyConnected U) (hUo : IsOpen U) {g : X → UnitDisc}
    (hgc : ContinuousOn g U) (hU₀ : 0 ∉ g '' U) (n : ℕ+) :
    ∃ f : X → UnitDisc, ContinuousOn f U ∧ ∀ x, f x ^ n = g x := by
  rcases exists_branch_nthRoot hUc hUo
    (continuous_coe.comp_continuousOn hgc)
    (by simpa using hU₀) n.ne_zero with ⟨f, hfc, hf⟩
  suffices ∀ x, ‖f x‖ < 1 by
    lift f to X → 𝔻 using this
    refine ⟨f, isEmbedding_coe.continuousOn_iff.mpr hfc, fun x ↦ ?_⟩
    simpa only [← coe_pow, Function.comp_apply, coe_inj] using hf x
  intro x
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) n.ne_zero, ← norm_pow, hf]
  exact (g x).norm_lt_one

end UnitDisc

theorem exists_mapsTo_unitBall_injOn_deriv_ne_zero {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) {x : ℂ} (hx : x ∈ U) :
    ∃ f : ℂ → ℂ, MapsTo f U (ball 0 1) ∧ InjOn f U ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  wlog hU₀ : 0 ∉ U
  · rw [ne_univ_iff_exists_notMem] at hU
    rcases hU with ⟨a, ha⟩
    specialize this (hUo.vadd (-a)) (by simpa) (by simp [hU]) (x := -a + x)
      (by simpa [mem_vadd_set_iff_neg_vadd_mem]) (by simpa [mem_vadd_set_iff_neg_vadd_mem])
    rcases this with ⟨f, hf₁, hf_inj, hdf⟩
    refine ⟨f ∘ (-a + ·), hf₁.comp (mapsTo_image _ _),
      hf_inj.comp (by simp [InjOn]) (mapsTo_image _ _), fun z hz ↦ ?_⟩
    simpa [Function.comp_def, deriv_comp_const_add] using hdf (-a + z) (mapsTo_image _ _ hz)
  rcases exists_branch_nthRoot hUc hUo continuousOn_id (by rwa [image_id]) two_ne_zero
    with ⟨f, hfc, hf_inv⟩
  replace hf_inv : LeftInverse (· ^ 2) f := hf_inv
  have hf₀ : ∀ z ∈ U, f z ≠ 0 := by
    intro z hz hfz
    simpa [hfz, (ne_of_mem_of_not_mem hz hU₀).symm] using hf_inv z
  have hdf : ∀ z ∈ U, HasStrictDerivAt f (2 * f z)⁻¹ z := by
    intro z hz
    apply HasStrictDerivAt.of_local_left_inverse
    · exact hfc.continuousAt <| hUo.mem_nhds hz
    · simpa using hasStrictDerivAt_pow 2 (f z)
    · simpa using hf₀ z hz
    · exact .of_forall hf_inv
  have hdf' : DifferentiableOn ℂ f U := fun z hz ↦
    (hdf z hz).hasDerivAt.hasDerivWithinAt.differentiableWithinAt
  have hfUx : f '' U ∈ 𝓝 (f x) := by
    rw [← (hdf x hx).map_nhds_eq (by simpa using hf₀ x hx)]
    exact Filter.image_mem_map <| hUo.mem_nhds hx
  have hdisj : ∀ a ∈ U, ∀ b ∈ U, f a + f b ≠ 0 := by
    intro a ha b hb hfab
    obtain rfl : b = a := by
      rw [← hf_inv a, ← hf_inv b]
      simp [eq_neg_iff_add_eq_zero.mpr hfab]
    have : f b = 0 := by linear_combination hfab / 2
    exact hf₀ b hb this
  have hfUxc : (f '' U)ᶜ ∈ 𝓝 (-f x) := by
    rw [nhds_neg, Filter.mem_neg]
    filter_upwards [hfUx]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hdisj a ha b hb (by linear_combination hab)
  rcases Metric.nhds_basis_closedBall.mem_iff.mp hfUxc with ⟨ε, hε₀, hε⟩
  use fun z ↦ ε / (f x + f z)
  refine ⟨?mapsTo, ?injOn, ?deriv⟩
  case mapsTo =>
    intro z hz
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hε₀.le, div_lt_one₀]
    · by_contra! hle
      refine @hε (f z) ?_ (mem_image_of_mem f hz)
      simpa [dist_eq_norm, add_comm] using hle
    · simpa using hdisj x hx z hz
  case injOn =>
    intro z hz w hw heq
    simpa [div_eq_mul_inv, hε₀.ne', hf_inv.injective.eq_iff] using heq
  case deriv =>
    intro z hz
    rw [(hasDerivAt_const _ _).fun_div ((hdf z hz).hasDerivAt.const_add _) _ |>.deriv]
    · simp [hε₀.ne', hf₀ z hz, hdisj x hx z hz]
    · exact hdisj x hx z hz

theorem UnitDisc.hasDerivWithinAt_shift_comp {f : ℂ → UnitDisc} {z f' : ℂ} {s : Set ℂ}
    (w : UnitDisc) (hf : HasDerivWithinAt (fun x ↦ ↑(f x)) f' s z) :
    HasDerivWithinAt (fun x ↦ w.shift (f x) : ℂ → ℂ)
      ((1 - ‖(w : ℂ)‖ ^ 2) / (1 + conj ↑w * f z) ^ 2 * f') s z := by
  simp only [coe_shift]
  refine ((hf.const_add _).fun_div ((hf.const_mul _).const_add _)
    (UnitDisc.shift_den_ne_zero _ _)).congr_deriv ?_
  field_simp
  simp only [← Complex.mul_conj']
  ring

theorem UnitDisc.hasDerivAt_shift_comp {f : ℂ → UnitDisc} {z f' : ℂ} (w : UnitDisc)
    (hf : HasDerivAt (fun x ↦ ↑(f x)) f' z) :
    HasDerivAt (fun x ↦ w.shift (f x) : ℂ → ℂ)
      ((1 - ‖(w : ℂ)‖ ^ 2) / (1 + conj ↑w * f z) ^ 2 * f') z :=
  (hasDerivWithinAt_shift_comp w hf.hasDerivWithinAt).hasDerivAt univ_mem

@[simp]
theorem UnitDisc.differentiableWithinAt_shift_comp_iff {f : ℂ → UnitDisc} {z : ℂ} {s : Set ℂ}
    (w : UnitDisc) :
    DifferentiableWithinAt ℂ (fun x ↦ w.shift (f x) : ℂ → ℂ) s z ↔
      DifferentiableWithinAt ℂ (f · : ℂ → ℂ) s z := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (hasDerivWithinAt_shift_comp w h.hasDerivWithinAt).differentiableWithinAt⟩
  simpa using (hasDerivWithinAt_shift_comp (-w) h.hasDerivWithinAt).differentiableWithinAt

@[simp]
theorem UnitDisc.differentiableOn_shift_comp_iff {f : ℂ → UnitDisc} {s : Set ℂ} (w : UnitDisc) :
    DifferentiableOn ℂ (fun x ↦ w.shift (f x) : ℂ → ℂ) s ↔
      DifferentiableOn ℂ (f · : ℂ → ℂ) s := by
  simp [DifferentiableOn]

@[simp]
theorem UnitDisc.differentiableAt_shift_comp_iff {f : ℂ → UnitDisc} {z : ℂ} (w : UnitDisc) :
    DifferentiableAt ℂ (fun x ↦ w.shift (f x) : ℂ → ℂ) z ↔
      DifferentiableAt ℂ (f · : ℂ → ℂ) z := by
  refine ⟨fun h ↦ ?_, fun h ↦ (hasDerivAt_shift_comp w h.hasDerivAt).differentiableAt⟩
  simpa using (hasDerivAt_shift_comp (-w) h.hasDerivAt).differentiableAt

@[simp]
theorem UnitDisc.deriv_shift_comp (f : ℂ → UnitDisc) (z : ℂ) (w : UnitDisc) :
    deriv (fun x ↦ w.shift (f x) : ℂ → ℂ) z =
      (1 - ‖(w : ℂ)‖ ^ 2) / (1 + conj ↑w * f z) ^ 2 * deriv (f · : ℂ → ℂ) z := by
  by_cases hfd : DifferentiableAt ℂ (f · : ℂ → ℂ) z
  · exact (hasDerivAt_shift_comp w hfd.hasDerivAt).deriv
  · rw [deriv_zero_of_not_differentiableAt hfd, deriv_zero_of_not_differentiableAt, mul_zero]
    simpa using hfd

theorem UnitDisc.deriv_shift_comp_eq_zero (f : ℂ → UnitDisc) (z : ℂ) (w : UnitDisc) :
    deriv (fun x ↦ w.shift (f x) : ℂ → ℂ) z = 0 ↔ deriv (f · : ℂ → ℂ) z = 0 := by
  simp only [deriv_shift_comp, mul_eq_zero, div_eq_zero_iff, pow_eq_zero_iff two_ne_zero,
    shift_den_ne_zero, or_false]
  apply or_iff_right
  exact mod_cast sub_ne_zero.mpr w.sq_norm_lt_one.ne'

theorem exists_map_unitDisc_injOn_deriv_ne_zero₀ {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) {x : ℂ} (hx : x ∈ U) :
    ∃ f : ℂ → UnitDisc, f x = 0 ∧ InjOn f U ∧ (∀ z ∈ U, deriv (UnitDisc.coe ∘ f) z ≠ 0) := by
  classical
  obtain ⟨f, hf_inj, hf_deriv⟩ :
      ∃ f : ℂ → UnitDisc, InjOn f U ∧ ∀ z ∈ U, deriv (UnitDisc.coe ∘ f) z ≠ 0 := by
    rcases exists_mapsTo_unitBall_injOn_deriv_ne_zero hUo hUc hU hx with ⟨f, hfU, hf_inj, hdf⟩
    use fun z ↦ if hz : z ∈ U then .mk (f z) (by simpa using hfU hz) else 0
    constructor
    · simp +contextual [InjOn, UnitDisc.mk_inj, hf_inj.eq_iff]
    · intro z hz
      convert hdf z hz using 1
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hUo.mem_nhds hz] with w hw
      simp [hw]
  use fun z ↦ (-f x).shift (f z)
  refine ⟨?map_x, (-f x).shift.injective.comp_injOn hf_inj, ?deriv⟩
  case map_x => simp
  case deriv =>
    simpa only [Function.comp_def, ne_eq, UnitDisc.deriv_shift_comp_eq_zero]

theorem exist_map_unitDisc_injOn_norm_deriv_gt {U : Set ℂ} (hUo : IsOpen U)
    (hUc : IsSimplyConnected U) (hU : U ≠ univ) {x : ℂ} (hx : x ∈ U) {f : ℂ → UnitDisc}
    (hdf : DifferentiableOn ℂ (UnitDisc.coe ∘ f) U) (hf₀ : f x = 0) (hf_inj : InjOn f U)
    (hsurj : ¬SurjOn f U univ) :
    ∃ g : ℂ → UnitDisc, g x = 0 ∧ InjOn g U ∧ DifferentiableOn ℂ (UnitDisc.coe ∘ g) U ∧
      ‖deriv (UnitDisc.coe ∘ f) x‖ < ‖deriv (UnitDisc.coe ∘ g) x‖ := by
  by_cases hdf₀ : deriv (UnitDisc.coe ∘ f) x = 0
  · rcases exists_map_unitDisc_injOn_deriv_ne_zero₀ hUo hUc hU hx with ⟨g, hg₀, hg_inj, hdg⟩
    refine ⟨g, hg₀, hg_inj, fun z hz ↦ ?_, ?_⟩
    · exact (differentiableAt_of_deriv_ne_zero (hdg z hz)).differentiableWithinAt
    · simpa [hdf₀] using hdg x hx
  obtain ⟨c, hc⟩ : ∃ c, ∀ z ∈ U, f z ≠ c := by simpa [SurjOn, eq_univ_iff_forall] using hsurj
  have hcf : ContinuousOn f U := by
    rw [UnitDisc.isEmbedding_coe.continuousOn_iff]
    exact hdf.continuousOn
  rcases UnitDisc.exists_branch_nthRoot hUc hUo ((-c).continuous_shift.comp_continuousOn hcf)
    (by simpa) 2 with ⟨g, hgc, hgf⟩
  have hg₀ : ∀ z ∈ U, g z ≠ 0 := by
    intro z hz
    suffices g z ^ (2 : ℕ+) ≠ 0 by simpa using this
    simp [hgf, hc z hz]
  have hdg : ∀ z ∈ U, HasDerivAt (g · : ℂ → ℂ)
      ((1 - ‖(c : ℂ)‖ ^ 2) / (2 * g z * (1 - conj ↑c * f z) ^ 2) *
        deriv (f · : ℂ → ℂ) z) z := by
    intro z hz
    have shift_deriv := UnitDisc.hasDerivAt_shift_comp (-c)
      (hdf.hasDerivAt <| hUo.mem_nhds hz)
    have power_deriv := hasDerivAt_pow 2 (g z : ℂ)
    have composition_eq :
        (fun value : ℂ ↦ value ^ 2) ∘ (fun point ↦ (g point : ℂ)) =ᶠ[𝓝 z]
          (fun point ↦ ((-c).shift (f point) : ℂ)) :=
      .of_forall fun point ↦ congrArg UnitDisc.coe (hgf point)
    have raw_deriv := power_deriv.of_comp_left
      (UnitDisc.continuous_coe.continuousAt.comp <| hgc.continuousAt <| hUo.mem_nhds hz)
      shift_deriv (by
        norm_num
        exact hg₀ z hz)
      composition_eq
    refine raw_deriv.congr_deriv ?_
    have derivative_eq : deriv (UnitDisc.coe ∘ f) z =
        deriv (fun point ↦ (f point : ℂ)) z := by rfl
    rw [derivative_eq, UnitDisc.coe_neg, norm_neg, map_neg]
    norm_num
    field_simp [UnitDisc.coe_eq_zero.not.mpr (hg₀ z hz),
      UnitDisc.shift_den_ne_zero]
    ring
  have hg_sq_norm (z : ℂ) : ‖(g z : ℂ)‖ ^ 2 = ‖((-c).shift (f z) : ℂ)‖ := by
    rw [← norm_pow, ← PNat.val_ofNat, ← UnitDisc.coe_pow, hgf, Function.comp_apply]
  have hg_norm (z : ℂ) : ‖(g z : ℂ)‖ = √‖((-c).shift (f z) : ℂ)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hg_sq_norm]
  refine ⟨(-g x).shift ∘ g, ?map_x, ?injOn, ?deriv, ?norm_deriv⟩
  case map_x => simp
  case injOn =>
    refine (-g x).shift.injective.comp_injOn fun z hz w hw hzw ↦ ?_
    simpa [hgf, hf_inj.eq_iff hz hw] using congr($hzw ^ (2 : ℕ+))
  case deriv =>
    exact (-g x).differentiableOn_shift_comp_iff.mpr fun z hz ↦
      (hdg z hz).differentiableAt.differentiableWithinAt
  case norm_deriv =>
    have hkey : ‖deriv (UnitDisc.coe ∘ ⇑(-g x).shift ∘ g) x‖ =
        ‖deriv (f · : ℂ → ℂ) x‖ * (√‖(c : ℂ)‖ + √‖(c⁻¹ : ℂ)‖) / 2 := by
      have hgx : ‖(g x : ℂ)‖ = √‖(c : ℂ)‖ := by simp [hg_norm, hf₀]
      simp only [Function.comp_def, UnitDisc.deriv_shift_comp, (hdg x hx).deriv, norm_mul, norm_div,
        ← mul_assoc, conj_mul', UnitDisc.coe_neg, map_neg, neg_mul]
      conv_rhs => rw [mul_comm, mul_div_right_comm]
      congr 1
      norm_cast
      have hpos₁ : 0 < 1 - ‖(c : ℂ)‖ := sub_pos.2 c.norm_lt_one
      have hpos₂ : 0 < 1 - ‖(c : ℂ)‖ ^ 2 := sub_pos.2 c.sq_norm_lt_one
      simp [field, hgx, hf₀, ← sub_eq_add_neg, abs_of_pos, hpos₁, hpos₂]
      ring
    rw [hkey, mul_div_assoc]
    apply lt_mul_of_one_lt_right
    · simpa using hdf₀
    · have hc₀ : 0 < ‖(c : ℂ)‖ := by simpa [hf₀] using (hc x hx).symm
      suffices √‖(c : ℂ)‖ * 2 < ‖(c : ℂ)‖ + 1 by simpa [field] using this
      have : √‖(c : ℂ)‖ ≠ 1 := by simp [c.norm_ne_one]
      rw [← sub_ne_zero, ← sq_pos_iff, sub_sq, Real.sq_sqrt] at this
      · linear_combination this
      · apply norm_nonneg

theorem uniformEquicontinuousOn_of_thickening_subset_of_forall_norm_le {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ι → E → F} {s U : Set E} {r : ℝ} (hr₀ : 0 < r) (hU : thickening r s ⊆ U)
    (hfd : ∀ i, DifferentiableOn ℂ (f i) U) (hf : ∃ C, ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ C) :
    UniformEquicontinuousOn f s := by
  have hsU : s ⊆ U := (self_subset_thickening hr₀ _).trans hU
  rw [(uniformity_basis_dist.inf_principal _).uniformEquicontinuousOn_iff uniformity_basis_dist_le]
  intro ε hε
  rcases hf with ⟨C, hC⟩
  rcases exists_pos_mul_lt hε (2 * C / r) with ⟨δ, hδ₀, hδ⟩
  use min δ r, by positivity
  simp only [mem_setOf, mem_inter_iff, prodMk_mem_set_prod_eq]
  rintro x y ⟨hdist, hx, hy⟩ i
  rw [lt_min_iff] at hdist
  rw [thickening_eq_biUnion_ball, iUnion₂_subset_iff] at hU
  calc
    dist (f i x) (f i y) ≤ (2 * C / r) * dist x y := by
      apply dist_le_div_mul_dist_of_mapsTo_ball
      · exact (hfd i).mono (hU _ hy)
      · intro z hz
        rw [mem_closedBall, two_mul]
        exact dist_le_norm_add_norm _ _ |>.trans <|
          add_le_add (hC _ _ <| hU y hy hz) (hC _ _ <| hsU hy)
      · exact hdist.2
    _ ≤ _ := by
      grw [hdist.1]
      · exact hδ.le
      · have := (norm_nonneg _).trans (hC i x (hsU hx))
        positivity

theorem equicontinuousAt_of_forall_norm_le {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ι → E → F} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hfd : ∀ i, DifferentiableOn ℂ (f i) U) (hf : ∃ C, ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ C) :
    EquicontinuousAt f x := by
  rcases nhds_basis_ball.mem_iff.mp hU with ⟨r, hr₀, hr⟩
  have : thickening (r / 2) (ball x (r / 2)) ⊆ U := by
    grw [Metric.thickening_ball]
    rwa [add_halves]
  have := uniformEquicontinuousOn_of_thickening_subset_of_forall_norm_le (by positivity) this
    hfd hf |>.equicontinuousOn x (by simpa)
  rwa [EquicontinuousWithinAt, nhdsWithin_eq_nhds.mpr (ball_mem_nhds _ (by positivity))] at this

open scoped UniformConvergence in
theorem exists_bijOn_unitBall_map_eq_zero {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    (hU : U ≠ univ) {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ BijOn f U (ball 0 1) ∧ f x₀ = 0 := by
  set 𝔖 : Set (Set ℂ) := {K | K ⊆ U ∧ IsCompact K}
  have h𝔖K : ∀ K ∈ 𝔖, IsCompact K := fun _ ↦ And.right
  have hcnt : (𝓤 (ℂ →ᵤ[𝔖] ℂ)).IsCountablyGenerated := by
    have := hUo.locallyCompactSpace
    have : SigmaCompactSpace U := sigmaCompactSpace_of_locallyCompact_secondCountable
    set φ : CompactExhaustion U := default
    apply UniformOnFun.isCountablyGenerated_uniformity (t := fun n ↦ (↑) '' φ n)
    · intro n
      exact ⟨image_val_subset, φ.isCompact n |>.image continuous_subtype_val⟩
    · exact monotone_image.comp φ.subset
    · rintro K ⟨hKU, hKc⟩
      lift K to Set U using hKU
      rw [← Subtype.isCompact_iff] at hKc
      exact (φ.exists_superset_of_isCompact hKc).imp fun n hn ↦ by gcongr
  set F : (ℂ →ᵤ[𝔖] ℂ) → (ℂ → ℂ) := fun f ↦ UniformOnFun.toFun _ f
  have hF : ∀ {f : ℂ →ᵤ[𝔖] ℂ} {s}, TendstoLocallyUniformlyOn F (F f) (𝓝[s] f) U := by
    intro f s
    have : Tendsto id (𝓝[s] f) (𝓝 f) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa [tendstoLocallyUniformlyOn_iff_forall_isCompact hUo,
      UniformOnFun.tendsto_iff_tendstoUniformlyOn, 𝔖] using this
  set s : Set (ℂ →ᵤ[𝔖] ℂ) :=
    {f : ℂ →ᵤ[𝔖] ℂ |
      MapsTo (F f) U (ball 0 1) ∧
      InjOn (F f) U ∧
      DifferentiableOn ℂ (F f) U ∧
      deriv (F f) x₀ ≠ 0 ∧
      F f x₀ = 0}
  have hsd : ∀ f ∈ s, DifferentiableOn ℂ (F f) U := fun f hf ↦ hf.2.2.1
  have hs_ne : s.Nonempty := by
    rcases exists_map_unitDisc_injOn_deriv_ne_zero₀ hUo hUc hU hx₀ with ⟨f, hf₀, hf_inj, hfd⟩
    exact ⟨UniformOnFun.ofFun 𝔖 (f ·), fun x hx ↦ (f x).2,
      by simpa [F, InjOn] using hf_inj, fun z hz ↦
        differentiableAt_of_deriv_ne_zero (hfd z hz) |>.differentiableWithinAt,
      hfd x₀ hx₀, by simp [F, hf₀]⟩
  have hcmpct := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding h𝔖K (α := ℂ) (s := s) (F := F)
    .id ?eqcont ?bdd
  case eqcont =>
    rintro K ⟨hKU, -⟩ z hz
    refine equicontinuousAt_of_forall_norm_le (hUo.mem_nhds <| hKU hz) (fun i ↦ hsd _ i.2)
      ⟨1, fun i z hz ↦ le_of_lt ?_⟩ |>.equicontinuousWithinAt _
    simpa using i.2.1 hz
  case bdd =>
    intro K hK x hx
    exact ⟨closedBall 0 1, isCompact_closedBall _ _, fun i hi ↦
      ball_subset_closedBall <| hi.1 (hK.1 hx)⟩
  have hcl : closure s ⊆
      {f | MapsTo (F f) U (ball 0 1) ∧
           ((∃ C, EqOn (F f) (const ℂ C) U) ∨ InjOn (F f) U) ∧
           DifferentiableOn ℂ (F f) U ∧
           F f x₀ = 0} := by
    intro f hf
    rw [mem_closure_iff_nhdsWithin_neBot] at hf
    have htendsto : TendstoLocallyUniformlyOn F (F f) (𝓝[s] f) U := hF
    have hdf : DifferentiableOn ℂ (F f) U := htendsto.differentiableOn
      (eventually_mem_nhdsWithin.mono hsd) hUo
    have hf_le : ∀ z ∈ U, ‖F f z‖ ≤ 1 := by
      intro z hz
      refine le_of_tendsto (htendsto.tendsto_at hz).norm <| eventually_mem_nhdsWithin.mono ?_
      intro g hg
      apply le_of_lt
      simpa using hg.1 hz
    have hfx₀ : F f x₀ = 0 := by
      refine tendsto_nhds_unique (htendsto.tendsto_at hx₀) ?_
      refine tendsto_const_nhds.congr' <| eventually_mem_nhdsWithin.mono fun g hg ↦ ?_
      exact hg.2.2.2.2.symm
    refine ⟨?_, ?_, hdf, hfx₀⟩
    · by_contra hf_ball
      obtain ⟨z, hzU, hz⟩ : ∃ z ∈ U, 1 ≤ ‖F f z‖ := by simpa [MapsTo] using hf_ball
      have : IsMaxOn (‖F f ·‖) U z := by
        intro y hy
        simpa using (hf_le y hy).trans hz
      have : F f x₀ = F f z := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        hUc.isPathConnected.isConnected.isPreconnected hUo hdf hzU this hx₀
      norm_num [← this, hfx₀] at hz
    · exact eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn hUo
        hUc.isPathConnected.isConnected.isPreconnected
        (eventually_mem_nhdsWithin.mono fun g (hg : g ∈ s) ↦ hg.2.1)
        (eventually_mem_nhdsWithin.mono hsd)
        htendsto
  have hcont : ContinuousOn (fun f ↦ ‖deriv (F f) x₀‖) (closure s) := by
    refine .mono (.norm fun f hf ↦ ?_) hcl
    refine TendstoLocallyUniformlyOn.tendsto_at (.deriv hF ?_ hUo) hx₀
    refine eventually_mem_nhdsWithin.mono fun g hg ↦ ?_
    exact hg.2.2.1
  rcases hcmpct.exists_isMaxOn hs_ne.closure hcont with ⟨f₀, hf₀_mem, hf₀_max⟩
  have hdf₀_x₀ : 0 < ‖deriv (F f₀) x₀‖ := by
    rcases hs_ne with ⟨f', hf'⟩
    refine lt_of_lt_of_le ?_ (hf₀_max <| subset_closure hf')
    simpa using hf'.2.2.2.1
  rcases hcl hf₀_mem with ⟨hf₀_mapsTo, hf₀_inj, hf₀_diff, hf₀_x₀⟩
  replace hf₀_inj : InjOn (F f₀) U := by
    refine hf₀_inj.resolve_left ?_
    rintro ⟨C, hC⟩
    rw [hC.eventuallyEq_of_mem (hUo.mem_nhds hx₀) |>.deriv_eq] at hdf₀_x₀
    unfold const at hdf₀_x₀
    simp at hdf₀_x₀
  refine ⟨F f₀, hf₀_diff, ⟨hf₀_mapsTo, hf₀_inj, ?_⟩, hf₀_x₀⟩
  by_contra! hsurj
  clear hf₀_mem hdf₀_x₀
  rw [isMaxOn_iff] at hf₀_max
  wlog hf₀_lt : ∀ z, ‖F f₀ z‖ < 1 generalizing f₀
  · classical
    apply this (UniformOnFun.ofFun _ <| U.indicator (F f₀))
    · have : deriv (U.indicator (F f₀)) x₀ = deriv (F f₀) x₀ :=
        U.eqOn_indicator.eventuallyEq_of_mem (hUo.mem_nhds hx₀) |>.deriv_eq
      simpa [this, F] using hf₀_max
    · simpa [F, U.eqOn_indicator.mapsTo_iff]
    · simpa [F, differentiableOn_congr U.eqOn_indicator]
    · simp [F, hf₀_x₀]
    · simpa [F, U.eqOn_indicator.injOn_iff]
    · simpa [F, U.eqOn_indicator.surjOn_iff]
    · intro z
      by_cases hz : z ∈ U <;> simp [F, hz, mem_ball_zero_iff.mp (hf₀_mapsTo _)]
  lift F f₀ to ℂ → UnitDisc using hf₀_lt with f hf
  replace hsurj : ¬SurjOn f U univ := by
    simpa [SurjOn, eq_univ_iff_forall, subset_def, UnitDisc.exists, ← UnitDisc.coe_inj] using hsurj
  rcases exist_map_unitDisc_injOn_norm_deriv_gt hUo hUc hU hx₀ hf₀_diff (by simpa using hf₀_x₀)
    (by simpa [InjOn] using hf₀_inj) hsurj with ⟨g, hg₀, hg_inj, hdg, hg_lt⟩
  refine hf₀_max (UniformOnFun.ofFun _ (g · : ℂ → ℂ)) (subset_closure ?_) |>.not_gt hg_lt
  refine ⟨fun z _ ↦ (g z).2, by simpa [F, InjOn] using hg_inj, hdg, ?_, by simpa [F] using hg₀⟩
  rw [← norm_pos_iff]
  exact (norm_nonneg _).trans_lt hg_lt

end Complex

open Set Metric Function Filter
open scoped Pointwise Topology ComplexConjugate Real BigOperators Uniformity

namespace Complex

private theorem not_injOn_pow_of_mem_nhds {n : ℕ} (hn : 2 ≤ n) {s : Set ℂ}
    (hs : s ∈ 𝓝 0) : ¬Set.InjOn (fun z : ℂ ↦ z ^ n) s := by
  obtain ⟨ε, ε_pos, ball_subset⟩ := Metric.mem_nhds_iff.mp hs
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have ζ_primitive : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
  have ζ_pow : ζ ^ n = 1 := ζ_primitive.pow_eq_one
  have ζ_ne_one : ζ ≠ 1 := ζ_primitive.ne_one (by omega)
  let point : ℂ := (ε / 2 : ℝ)
  have point_ne : point ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero ε_pos.ne' (by norm_num))
  have ζ_norm : ‖ζ‖ = 1 := by
    simp [ζ, Complex.norm_exp]
  have point_mem : point ∈ s := ball_subset (by
    rw [mem_ball, dist_zero_right]
    simpa [point, abs_of_pos ε_pos] using half_lt_self ε_pos)
  have rotated_mem : ζ * point ∈ s := ball_subset (by
    rw [mem_ball, dist_zero_right, norm_mul, ζ_norm, one_mul]
    simpa [point, abs_of_pos ε_pos] using half_lt_self ε_pos)
  intro injective
  have points_eq : ζ * point = point := injective rotated_mem point_mem (by
    change (ζ * point) ^ n = point ^ n
    rw [mul_pow, ζ_pow, one_mul])
  apply ζ_ne_one
  apply mul_right_cancel₀ point_ne
  simpa using points_eq

theorem not_injOn_of_analyticAt_local_power_factor
    {f factor : ℂ → ℂ} {U : Set ℂ} {x : ℂ} {n : ℕ}
    (U_mem : U ∈ 𝓝 x) (f_injective : Set.InjOn f U)
    (factor_analytic : AnalyticAt ℂ factor x) (factor_ne_zero : factor x ≠ 0)
    (local_factorization :
      ∀ᶠ z in 𝓝 x, f z - f x = (z - x) ^ n * factor z)
    (two_le : 2 ≤ n) : False := by
  have factor_eventually_ne : ∀ᶠ z in 𝓝 x, factor z ≠ 0 :=
    factor_analytic.continuousAt (isOpen_compl_singleton.mem_nhds factor_ne_zero)
  have local_data : ∀ᶠ z in 𝓝 x,
      z ∈ U ∧ AnalyticAt ℂ factor z ∧ factor z ≠ 0 ∧
        f z - f x = (z - x) ^ n * factor z := by
    filter_upwards [U_mem, factor_analytic.eventually_analyticAt,
      factor_eventually_ne, local_factorization] with z hzU hzA hz0 hzfactor
    exact ⟨hzU, hzA, hz0, hzfactor⟩
  obtain ⟨radius, radius_pos, ball_data⟩ :=
    Metric.nhds_basis_ball.eventually_iff.mp local_data
  let domain : Set ℂ := Metric.ball x radius
  have x_mem_domain : x ∈ domain := Metric.mem_ball_self radius_pos
  have domain_simplyConnected : IsSimplyConnected domain := by
    letI := (convex_ball x radius).contractibleSpace ⟨x, x_mem_domain⟩
    exact (inferInstance : SimplyConnectedSpace domain)
  have zero_not_factor_image : 0 ∉ factor '' domain := by
    rintro ⟨point, point_mem, point_image⟩
    exact (ball_data point_mem).2.2.1 point_image
  obtain ⟨root, root_continuous, root_pow⟩ :=
    Complex.exists_continuousOn_pow_eq domain_simplyConnected isOpen_ball
      (fun point point_mem ↦ (ball_data point_mem).2.1.continuousAt.continuousWithinAt)
      zero_not_factor_image (by omega : n ≠ 0)
  have root_ne_zero (point : ℂ) (point_mem : point ∈ domain) : root point ≠ 0 := by
    intro root_eq
    have factor_eq : factor point = 0 := by
      have point_power := root_pow point
      rw [root_eq, zero_pow (by omega)] at point_power
      exact point_power.symm
    exact (ball_data point_mem).2.2.1 factor_eq
  have root_differentiable : DifferentiableOn ℂ root domain := by
    intro point point_mem
    have power_deriv_ne : (n : ℂ) * root point ^ (n - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (pow_ne_zero _ (root_ne_zero point point_mem))
    exact ((hasDerivAt_pow n (root point)).of_comp_left
      (root_continuous.continuousAt (isOpen_ball.mem_nhds point_mem))
      (ball_data point_mem).2.1.differentiableAt.hasDerivAt power_deriv_ne
      (.of_forall fun z ↦ root_pow z)).differentiableAt.differentiableWithinAt
  let coordinate : ℂ → ℂ := (fun point ↦ point - x) * root
  have coordinate_differentiable : DifferentiableOn ℂ coordinate domain := by
    exact (differentiableOn_id.sub_const x).mul root_differentiable
  have coordinate_deriv : HasDerivAt coordinate (root x) x := by
    have product_deriv := ((hasDerivAt_id x).sub_const x).mul
      ((root_differentiable x x_mem_domain).differentiableAt
        (isOpen_ball.mem_nhds x_mem_domain)).hasDerivAt
    simpa [coordinate, id_eq] using product_deriv
  have coordinate_image_open : IsOpen (coordinate '' domain) := by
    apply ((coordinate_differentiable.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      isPreconnected_ball).resolve_left
    · rintro ⟨value, value_spec⟩
      have coordinate_eventually_constant : coordinate =ᶠ[𝓝 x] fun _ ↦ value :=
        Set.EqOn.eventuallyEq_of_mem value_spec (isOpen_ball.mem_nhds x_mem_domain)
      have coordinate_deriv_zero : deriv coordinate x = 0 := by
        rw [coordinate_eventually_constant.deriv_eq, deriv_const]
      exact root_ne_zero x x_mem_domain
        (coordinate_deriv.deriv.symm.trans coordinate_deriv_zero)
    · exact Set.Subset.rfl
    · exact isOpen_ball
  have zero_mem_coordinate_image : 0 ∈ coordinate '' domain := by
    exact ⟨x, x_mem_domain, by simp [coordinate]⟩
  have power_injective : Set.InjOn (fun z : ℂ ↦ z ^ n) (coordinate '' domain) := by
    rintro left ⟨leftPoint, leftPoint_mem, rfl⟩ right
      ⟨rightPoint, rightPoint_mem, rfl⟩ powers_eq
    have factorization (point : ℂ) (point_mem : point ∈ domain) :
        f point - f x = coordinate point ^ n := by
      calc
        f point - f x = (point - x) ^ n * factor point :=
          (ball_data point_mem).2.2.2
        _ = (point - x) ^ n * root point ^ n := by rw [root_pow]
        _ = coordinate point ^ n := by
          rw [show coordinate point = (point - x) * root point by rfl, mul_pow]
    have images_eq : f leftPoint = f rightPoint := by
      apply sub_left_inj.mp
      change f leftPoint - f x = f rightPoint - f x
      rw [factorization leftPoint leftPoint_mem, factorization rightPoint rightPoint_mem]
      exact powers_eq
    exact congrArg coordinate <|
      f_injective (ball_data leftPoint_mem).1 (ball_data rightPoint_mem).1 images_eq
  exact not_injOn_pow_of_mem_nhds two_le
    (coordinate_image_open.mem_nhds zero_mem_coordinate_image) power_injective

/-- A complex differentiable injection on an open set has nonvanishing derivative. -/
theorem deriv_ne_zero_of_differentiableOn_injOn {f : ℂ → ℂ} {U : Set ℂ}
    (U_open : IsOpen U) (f_differentiable : DifferentiableOn ℂ f U)
    (f_injective : Set.InjOn f U) {x : ℂ} (x_mem : x ∈ U) :
    deriv f x ≠ 0 := by
  intro deriv_eq_zero
  let difference : ℂ → ℂ := fun point ↦ f point - f x
  have difference_analytic : AnalyticAt ℂ difference x := by
    exact (f_differentiable.analyticOnNhd U_open x x_mem).sub analyticAt_const
  have difference_order_finite : analyticOrderAt difference x ≠ ⊤ := by
    intro order_top
    have difference_eventually_zero : ∀ᶠ point in 𝓝 x, difference point = 0 :=
      analyticOrderAt_eq_top.mp order_top
    have difference_eventually_zero_ne : ∀ᶠ point in 𝓝[≠] x, difference point = 0 :=
      difference_eventually_zero.filter_mono inf_le_left
    have eventually_mem_U_ne : ∀ᶠ point in 𝓝[≠] x, point ∈ U :=
      Filter.Eventually.filter_mono inf_le_left (U_open.mem_nhds x_mem)
    obtain ⟨point, point_difference, point_mem, point_ne⟩ :=
      (difference_eventually_zero_ne.and
        (eventually_mem_U_ne.and self_mem_nhdsWithin)).exists
    apply point_ne
    apply f_injective point_mem x_mem
    exact sub_eq_zero.mp point_difference
  have two_le_order : (2 : ℕ∞) ≤ analyticOrderAt difference x := by
    change ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt difference x
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero difference_analytic]
    intro index index_lt
    interval_cases index
    · simp [difference]
    · simp [difference, deriv_eq_zero]
  let order : ℕ := analyticOrderNatAt difference x
  have order_spec : analyticOrderAt difference x = (order : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt difference_order_finite).symm
  have two_le_order_nat : 2 ≤ order := by
    exact_mod_cast (order_spec ▸ two_le_order)
  obtain ⟨factor, factor_analytic, factor_ne_zero, factorization⟩ :=
    difference_analytic.analyticOrderAt_eq_natCast.mp order_spec
  exact not_injOn_of_analyticAt_local_power_factor (U_open.mem_nhds x_mem)
    f_injective factor_analytic factor_ne_zero (by
      filter_upwards [factorization] with point point_factorization
      simpa [difference] using point_factorization) two_le_order_nat

structure RiemannHomeomorphData (U : Set ℂ) where
  domain_isOpen : IsOpen U
  map : ℂ → ℂ
  map_differentiable : DifferentiableOn ℂ map U
  map_deriv_ne_zero (point : ℂ) (point_mem : point ∈ U) : deriv map point ≠ 0
  homeomorph : U ≃ₜ Metric.ball (0 : ℂ) 1
  homeomorph_apply (point : U) : (homeomorph point : ℂ) = map point

noncomputable def RiemannHomeomorphData.inverseMap {U : Set ℂ}
    (data : RiemannHomeomorphData U) : ℂ → ℂ := by
  classical
  exact fun point ↦
    if point_mem : point ∈ Metric.ball (0 : ℂ) 1 then
      data.homeomorph.symm ⟨point, point_mem⟩
    else 0

@[simp]
theorem RiemannHomeomorphData.inverseMap_of_mem {U : Set ℂ}
    (data : RiemannHomeomorphData U) {point : ℂ}
    (point_mem : point ∈ Metric.ball (0 : ℂ) 1) :
    data.inverseMap point = data.homeomorph.symm ⟨point, point_mem⟩ := by
  simp [inverseMap, point_mem]

theorem RiemannHomeomorphData.inverseMap_continuousOn {U : Set ℂ}
    (data : RiemannHomeomorphData U) :
    ContinuousOn data.inverseMap (Metric.ball (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_restrict]
  have restriction_eq :
      (Metric.ball (0 : ℂ) 1).domRestrict data.inverseMap =
        (fun point ↦ (data.homeomorph.symm point : ℂ)) := by
    funext point
    exact data.inverseMap_of_mem point.property
  rw [restriction_eq]
  exact continuous_subtype_val.comp data.homeomorph.symm.continuous

theorem RiemannHomeomorphData.hasDerivAt_inverseMap {U : Set ℂ}
    (data : RiemannHomeomorphData U) {target : ℂ}
    (target_mem : target ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt data.inverseMap
      (deriv data.map (data.homeomorph.symm ⟨target, target_mem⟩))⁻¹ target := by
  have inverse_continuousAt : ContinuousAt data.inverseMap target :=
    (data.inverseMap_continuousOn target target_mem).continuousAt
      (isOpen_ball.mem_nhds target_mem)
  let source : U := data.homeomorph.symm ⟨target, target_mem⟩
  have source_eq : data.inverseMap target = source := data.inverseMap_of_mem target_mem
  have map_deriv : HasDerivAt data.map (deriv data.map source) source :=
    (data.map_differentiable source source.property).differentiableAt
      (data.domain_isOpen.mem_nhds source.property) |>.hasDerivAt
  have local_inverse : ∀ᶠ point in 𝓝 target,
      data.map (data.inverseMap point) = point := by
    filter_upwards [isOpen_ball.mem_nhds target_mem] with point point_mem
    rw [data.inverseMap_of_mem point_mem, ← data.homeomorph_apply]
    exact congrArg Subtype.val (data.homeomorph.apply_symm_apply ⟨point, point_mem⟩)
  have map_deriv' :
      HasDerivAt data.map (deriv data.map source) (data.inverseMap target) := by
    convert map_deriv using 1
  exact map_deriv'.of_local_left_inverse inverse_continuousAt
    (data.map_deriv_ne_zero source source.property) local_inverse

theorem RiemannHomeomorphData.inverseMap_differentiable {U : Set ℂ}
    (data : RiemannHomeomorphData U) :
    DifferentiableOn ℂ data.inverseMap (Metric.ball (0 : ℂ) 1) :=
  fun _ target_mem ↦
    (data.hasDerivAt_inverseMap target_mem).differentiableAt.differentiableWithinAt

theorem exists_riemannHomeomorphData_map_eq_zero {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hU : U ≠ Set.univ)
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ∃ data : RiemannHomeomorphData U, data.map x₀ = 0 := by
  obtain ⟨f, f_differentiable, f_bijective, f_zero⟩ :=
    exists_bijOn_unitBall_map_eq_zero hUo hUc hU hx₀
  let equivalence : U ≃ Metric.ball (0 : ℂ) 1 := f_bijective.equiv f
  have f_analytic : AnalyticOnNhd ℂ f U := f_differentiable.analyticOnNhd hUo
  have f_not_constant : ¬∃ value, ∀ point ∈ U, f point = value := by
    rintro ⟨value, value_spec⟩
    let half : ℂ := 1 / 2
    have zero_mem : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
    have half_mem : half ∈ Metric.ball 0 1 := by
      norm_num [half, Metric.mem_ball, dist_zero_right]
    obtain ⟨zeroPreimage, zeroPreimage_mem, zero_image⟩ := f_bijective.2.2 zero_mem
    obtain ⟨halfPreimage, halfPreimage_mem, half_image⟩ := f_bijective.2.2 half_mem
    have : (0 : ℂ) = half := by
      calc
        0 = f zeroPreimage := zero_image.symm
        _ = value := value_spec zeroPreimage zeroPreimage_mem
        _ = f halfPreimage := (value_spec halfPreimage halfPreimage_mem).symm
        _ = half := half_image
    norm_num [half] at this
  have f_open_on : ∀ source ⊆ U, IsOpen source → IsOpen (f '' source) :=
    (f_analytic.is_constant_or_isOpen hUc.isPathConnected.isConnected.isPreconnected).resolve_left
      f_not_constant
  have restricted_open : IsOpenMap (fun point : U ↦ f point) := by
    intro source source_isOpen
    have source_image_isOpen : IsOpen (Subtype.val '' source) :=
      hUo.isOpenMap_subtype_val source source_isOpen
    have source_image_subset : Subtype.val '' source ⊆ U := by
      rintro point ⟨sourcePoint, _, rfl⟩
      exact sourcePoint.property
    simpa [Set.image_image] using
      f_open_on (Subtype.val '' source) source_image_subset source_image_isOpen
  have equivalence_open : IsOpenMap equivalence := by
    intro source source_isOpen
    rw [isOpen_induced_iff]
    refine ⟨Subtype.val '' equivalence '' source, ?_, ?_⟩
    · rw [Set.image_image]
      change IsOpen ((fun point : U ↦ f point) '' source)
      exact restricted_open source source_isOpen
    · ext target
      simp [equivalence]
  let homeomorph : U ≃ₜ Metric.ball (0 : ℂ) 1 :=
    { toEquiv := equivalence
      continuous_toFun := by
        apply Continuous.subtype_mk
          (continuousOn_iff_continuous_restrict.mp f_differentiable.continuousOn)
      continuous_invFun := equivalence.continuous_symm_iff.mpr equivalence_open }
  refine ⟨{
    domain_isOpen := hUo
    map := f
    map_differentiable := f_differentiable
    map_deriv_ne_zero := fun _ point_mem ↦
      deriv_ne_zero_of_differentiableOn_injOn hUo
        f_differentiable f_bijective.2.1 point_mem
    homeomorph := homeomorph
    homeomorph_apply := fun _ ↦ rfl }, f_zero⟩

theorem exists_homeomorph_unitBall_map_eq_zero {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hU : U ≠ Set.univ)
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) :
    ∃ homeomorph : U ≃ₜ Metric.ball (0 : ℂ) 1,
      (homeomorph ⟨x₀, hx₀⟩ : ℂ) = 0 := by
  obtain ⟨data, basePoint_image⟩ :=
    exists_riemannHomeomorphData_map_eq_zero hUo hUc hU hx₀
  exact ⟨data.homeomorph, data.homeomorph_apply ⟨x₀, hx₀⟩ ▸ basePoint_image⟩

end Complex
