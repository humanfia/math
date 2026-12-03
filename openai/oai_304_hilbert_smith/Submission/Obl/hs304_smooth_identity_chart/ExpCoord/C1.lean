import Submission.Obl.hs304_smooth_identity_chart.ExpCoord.DerivExp

/-!
# The local group law is `C¹`

From the derivative of the exponential map we get the partial derivatives of `mu`:
`∂₂ mu X Y = Ψ (mu X Y)⁻¹ ∘ Ψ Y` and (by `mu X Y = - mu (-Y) (-X)`)
`∂₁ mu X Y = Ψ (- mu X Y)⁻¹ ∘ Ψ (-X)`, both continuous, so `mu` is strictly differentiable
near `(0, 0)` (`hasStrictFDerivAt_uncurry_coprod`).
-/

open Filter Topology Metric Set Asymptotics

set_option linter.unusedSectionVars false

namespace Submission.Obl.hs304_smooth_identity_chart

namespace LocalExp

variable {L G : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℝ L]
variable (E : LocalExp L G)

/-! ### Constants -/

/-- The radius of the derivative-of-exp estimate. -/
noncomputable def ρD : ℝ := E.exists_deriv_exp_bound.choose

lemma ρD_pos : 0 < E.ρD := E.exists_deriv_exp_bound.choose_spec.1

lemma ρD_le : E.ρD ≤ E.δ / 2 := E.exists_deriv_exp_bound.choose_spec.2.1

/-- The constant of the derivative-of-exp estimate. -/
noncomputable def KD : ℝ := max E.exists_deriv_exp_bound.choose_spec.2.2.choose 0

lemma KD_nonneg : 0 ≤ E.KD := le_max_right _ _

lemma deriv_exp_bound {W V : L} (hW : ‖W‖ < E.ρD) (hV : ‖V‖ < E.ρD) :
    ‖E.mu (-W) (W + V) - E.Psi W V‖ ≤ E.KD * ‖V‖ ^ 2 :=
  (E.exists_deriv_exp_bound.choose_spec.2.2.choose_spec W V hW hV).trans
    (by gcongr; exact le_max_left _ _)

lemma exists_Psi_near_one : ∃ ρ > 0, ∀ W : L, ‖W‖ < ρ → ‖E.Psi W - 1‖ < 1 / 2 := by
  have h := E.continuous_Psi.continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at h
  obtain ⟨ρ, hρ, h⟩ := h (1 / 2) (by norm_num)
  refine ⟨ρ, hρ, fun W hW => ?_⟩
  have := h (x := W) (by rwa [dist_zero_right])
  rwa [dist_eq_norm, E.Psi_zero] at this

/-- A radius on which `Ψ` is within `1 / 2` of the identity. -/
noncomputable def ρΨ : ℝ := E.exists_Psi_near_one.choose

lemma ρΨ_pos : 0 < E.ρΨ := E.exists_Psi_near_one.choose_spec.1

lemma Psi_near_one {W : L} (hW : ‖W‖ < E.ρΨ) : ‖E.Psi W - 1‖ < 1 / 2 :=
  E.exists_Psi_near_one.choose_spec.2 W hW

/-- `ρ₁ = min ρD ρΨ`. -/
noncomputable def ρ₁ : ℝ := min E.ρD E.ρΨ

lemma ρ₁_pos : 0 < E.ρ₁ := lt_min E.ρD_pos E.ρΨ_pos

lemma ρ₁_le_ρD : E.ρ₁ ≤ E.ρD := min_le_left _ _

lemma ρ₁_le_ρΨ : E.ρ₁ ≤ E.ρΨ := min_le_right _ _

lemma ρ₁_le : E.ρ₁ ≤ E.δ / 2 := E.ρ₁_le_ρD.trans E.ρD_le

/-! ### The inverse of `Ψ` -/

/-- `Φ W = Ψ W⁻¹`. -/
noncomputable def Phi (W : L) : L →L[ℝ] L := Ring.inverse (E.Psi W)

lemma isUnit_of_norm_sub_one_lt {T : L →L[ℝ] L} (h : ‖T - 1‖ < 1 / 2) : IsUnit T := by
  have h1 : ‖1 - T‖ < 1 := by rw [norm_sub_rev]; linarith
  have := (Units.oneSub (1 - T) h1).isUnit
  simpa using this

lemma norm_inverse_le_two {T : L →L[ℝ] L} (h : ‖T - 1‖ < 1 / 2) : ‖Ring.inverse T‖ ≤ 2 := by
  obtain ⟨u, rfl⟩ := isUnit_of_norm_sub_one_lt h
  rw [Ring.inverse_unit]
  have heq : (↑u⁻¹ : L →L[ℝ] L) = 1 - ↑u⁻¹ * ((u : L →L[ℝ] L) - 1) := by
    rw [mul_sub, Units.inv_mul, mul_one, sub_sub_cancel]
  have h1 : ‖(1 : L →L[ℝ] L)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖(↑u⁻¹ : L →L[ℝ] L)‖ ≤ 1 + ‖(↑u⁻¹ : L →L[ℝ] L)‖ * (1 / 2) := by
    calc ‖(↑u⁻¹ : L →L[ℝ] L)‖ = ‖1 - ↑u⁻¹ * ((u : L →L[ℝ] L) - 1)‖ := by rw [← heq]
      _ ≤ ‖(1 : L →L[ℝ] L)‖ + ‖↑u⁻¹ * ((u : L →L[ℝ] L) - 1)‖ := norm_sub_le _ _
      _ ≤ 1 + ‖(↑u⁻¹ : L →L[ℝ] L)‖ * ‖(u : L →L[ℝ] L) - 1‖ := by
          gcongr; exact norm_mul_le _ _
      _ ≤ 1 + ‖(↑u⁻¹ : L →L[ℝ] L)‖ * (1 / 2) := by gcongr
  linarith

lemma norm_le_three_halves {T : L →L[ℝ] L} (h : ‖T - 1‖ < 1 / 2) : ‖T‖ ≤ 3 / 2 := by
  have h1 : ‖(1 : L →L[ℝ] L)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc ‖T‖ = ‖(T - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖T - 1‖ + ‖(1 : L →L[ℝ] L)‖ := norm_add_le _ _
    _ ≤ 3 / 2 := by linarith

lemma Phi_mul_Psi {W : L} (hW : ‖W‖ < E.ρΨ) : E.Phi W * E.Psi W = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_of_norm_sub_one_lt (E.Psi_near_one hW))

lemma norm_Phi_le {W : L} (hW : ‖W‖ < E.ρΨ) : ‖E.Phi W‖ ≤ 2 :=
  norm_inverse_le_two (E.Psi_near_one hW)

lemma norm_Psi_le {W : L} (hW : ‖W‖ < E.ρΨ) : ‖E.Psi W‖ ≤ 3 / 2 :=
  norm_le_three_halves (E.Psi_near_one hW)

/-! ### The right derivative at `(Z, 0)` -/

/-- `mu Z D = Z + Φ Z D + O(‖D‖²)`. -/
lemma right_bound {Z D : L} (hZ : ‖Z‖ < E.ρ₁) (hD : ‖D‖ < E.ρ₁ / 2) :
    ‖E.mu Z D - Z - E.Phi Z D‖ ≤ 8 * E.KD * ‖D‖ ^ 2 := by
  have hδ := E.δ_pos
  have hρ₁ := E.ρ₁_le
  have hZδ : ‖Z‖ < E.δ := by linarith
  have hDδ : ‖D‖ < E.δ := by linarith [E.ρ₁_pos, norm_nonneg D]
  set V' := E.mu Z D - Z with hV'
  have hspec := E.mu_spec hZδ hDδ
  -- `‖V'‖ ≤ 2 ‖D‖`
  have hV'n : ‖V'‖ ≤ 2 * ‖D‖ := by
    have h1 : ‖V'‖ ≤ ‖E.mu Z D - Z - D‖ + ‖D‖ := by
      calc ‖V'‖ = ‖(E.mu Z D - Z - D) + D‖ := by rw [hV']; abel_nf
        _ ≤ _ := norm_add_le _ _
    have h2 : E.C * ‖Z‖ * ‖D‖ ≤ ‖D‖ := by
      have : E.C * ‖Z‖ ≤ E.C * E.δ := by gcongr; exact E.C_pos.le
      have := E.C_mul_δ_le
      nlinarith [norm_nonneg D]
    linarith [hspec.2.2]
  have hV'ρ : ‖V'‖ < E.ρD := by linarith [E.ρ₁_le_ρD]
  have hZρ : ‖Z‖ < E.ρD := lt_of_lt_of_le hZ E.ρ₁_le_ρD
  -- `mu (-Z) (Z + V') = D`
  have hmuD : E.mu (-Z) (Z + V') = D := by
    have hδr := E.δ_le
    apply E.mu_eq (by linarith)
    rw [hV', add_sub_cancel, hspec.2.1, E.exp_neg, inv_mul_cancel_left]
  have hDE := E.deriv_exp_bound hZρ hV'ρ
  rw [hmuD] at hDE
  -- `V' - Φ Z D = Φ Z (Ψ Z V' - D)`
  have hZΨ : ‖Z‖ < E.ρΨ := lt_of_lt_of_le hZ E.ρ₁_le_ρΨ
  have hΦΨ : E.Phi Z (E.Psi Z V') = V' := by
    have h := congrArg (fun T : L →L[ℝ] L => T V') (E.Phi_mul_Psi hZΨ)
    simpa using h
  have hkey : V' - E.Phi Z D = E.Phi Z (E.Psi Z V' - D) := by
    rw [map_sub, hΦΨ]
  calc ‖E.mu Z D - Z - E.Phi Z D‖ = ‖V' - E.Phi Z D‖ := by rw [hV']
    _ = ‖E.Phi Z (E.Psi Z V' - D)‖ := by rw [hkey]
    _ ≤ ‖E.Phi Z‖ * ‖E.Psi Z V' - D‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * (E.KD * ‖V'‖ ^ 2) := by
        gcongr
        · exact E.norm_Phi_le hZΨ
        · rw [norm_sub_rev]; exact hDE
    _ ≤ 2 * (E.KD * (2 * ‖D‖) ^ 2) := by
        have := E.KD_nonneg
        gcongr
    _ = 8 * E.KD * ‖D‖ ^ 2 := by ring

/-! ### The partial derivatives -/

/-- `B X Y = Φ (mu X Y) ∘ Ψ Y`, the second partial derivative of `mu`. -/
noncomputable def B (X Y : L) : L →L[ℝ] L := E.Phi (E.mu X Y) * E.Psi Y

/-- `A X Y = Φ (- mu X Y) ∘ Ψ (-X)`, the first partial derivative of `mu`. -/
noncomputable def A (X Y : L) : L →L[ℝ] L := E.Phi (-E.mu X Y) * E.Psi (-X)

/-- The radius on which `mu` is shown to be differentiable. -/
noncomputable def η : ℝ := min (E.ρ₁ / 6) (1 / (2 * E.KD + 2))

lemma η_pos : 0 < E.η := lt_min (by linarith [E.ρ₁_pos]) (by have := E.KD_nonneg; positivity)

lemma η_le : E.η ≤ E.ρ₁ / 6 := min_le_left _ _

lemma KD_mul_η : E.KD * E.η ≤ 1 / 2 := by
  have h1 : E.η ≤ 1 / (2 * E.KD + 2) := min_le_right _ _
  have hK := E.KD_nonneg
  have h2 : E.KD * E.η ≤ E.KD * (1 / (2 * E.KD + 2)) := by gcongr
  have h3 : E.KD * (1 / (2 * E.KD + 2)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  linarith

lemma mu_neg_swap {X Y : L} (hX : ‖X‖ < E.δ) (hY : ‖Y‖ < E.δ) :
    E.mu (-Y) (-X) = -E.mu X Y := by
  have hX' : ‖-X‖ < E.δ := by rwa [norm_neg]
  have hY' : ‖-Y‖ < E.δ := by rwa [norm_neg]
  have h := E.mu_spec hY' hX'
  have hδr := E.δ_le
  have hr := E.r_pos
  have : E.mu X Y = -E.mu (-Y) (-X) := by
    apply E.mu_eq (by rw [norm_neg]; linarith [h.1])
    rw [E.exp_neg, h.2.1, mul_inv_rev, E.exp_neg, E.exp_neg, inv_inv, inv_inv]
  rw [this, neg_neg]

/-- The second partial derivative, with a quadratic remainder. -/
lemma partial2_bound {X Y V : L} (hX : ‖X‖ < E.η) (hY : ‖Y‖ < E.η) (hV : ‖V‖ < E.η) :
    ‖E.mu X (Y + V) - E.mu X Y - E.B X Y V‖ ≤ 34 * E.KD * ‖V‖ ^ 2 := by
  have hδ := E.δ_pos
  have hδr := E.δ_le
  have hr := E.r_pos
  have hρ₁ := E.ρ₁_pos
  have hρ₁δ := E.ρ₁_le
  have hηρ := E.η_le
  have hK := E.KD_nonneg
  have hKη := E.KD_mul_η
  have hXδ : ‖X‖ < E.δ := by linarith
  have hYδ : ‖Y‖ < E.δ := by linarith
  have hYVδ : ‖Y + V‖ < E.δ := by
    calc ‖Y + V‖ ≤ ‖Y‖ + ‖V‖ := norm_add_le _ _
      _ < E.δ := by linarith
  have hnY : ‖-Y‖ < E.δ := by rwa [norm_neg]
  set Z := E.mu X Y with hZdef
  set D := E.mu (-Y) (Y + V) with hDdef
  have hspecZ := E.mu_spec hXδ hYδ
  have hspecD := E.mu_spec hnY hYVδ
  -- `‖Z‖ < ρ₁`
  have hZ : ‖Z‖ < E.ρ₁ := by
    have h1 : ‖Z‖ ≤ ‖Z - X - Y‖ + ‖X‖ + ‖Y‖ := by
      calc ‖Z‖ = ‖(Z - X - Y) + X + Y‖ := by abel_nf
        _ ≤ ‖(Z - X - Y) + X‖ + ‖Y‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    have h2 : E.C * ‖X‖ * ‖Y‖ ≤ ‖Y‖ := by
      have : E.C * ‖X‖ ≤ E.C * E.δ := by gcongr; exact E.C_pos.le
      have := E.C_mul_δ_le
      nlinarith [norm_nonneg Y]
    linarith [hspecZ.2.2]
  -- `D = Ψ Y V + O(‖V‖²)` and `‖D‖ ≤ 2 ‖V‖`
  have hYρD : ‖Y‖ < E.ρD := by linarith [E.ρ₁_le_ρD]
  have hVρD : ‖V‖ < E.ρD := by linarith [E.ρ₁_le_ρD]
  have hDE : ‖D - E.Psi Y V‖ ≤ E.KD * ‖V‖ ^ 2 := E.deriv_exp_bound hYρD hVρD
  have hYΨ : ‖Y‖ < E.ρΨ := by linarith [E.ρ₁_le_ρΨ]
  have hPsiV : ‖E.Psi Y V‖ ≤ 3 / 2 * ‖V‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact E.norm_Psi_le hYΨ)
  have hDn : ‖D‖ ≤ 2 * ‖V‖ := by
    have h1 : ‖D‖ ≤ ‖D - E.Psi Y V‖ + ‖E.Psi Y V‖ := by
      calc ‖D‖ = ‖(D - E.Psi Y V) + E.Psi Y V‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    have h2 : E.KD * ‖V‖ ^ 2 ≤ 1 / 2 * ‖V‖ := by
      have : E.KD * ‖V‖ ≤ 1 / 2 := by
        have : E.KD * ‖V‖ ≤ E.KD * E.η := by gcongr
        linarith
      nlinarith [norm_nonneg V]
    linarith
  have hD : ‖D‖ < E.ρ₁ / 2 := by linarith [norm_nonneg V]
  -- `mu X (Y + V) = mu Z D`
  have hZδ : ‖Z‖ < E.δ := by linarith
  have hDδ : ‖D‖ < E.δ := by linarith
  have hspecZD := E.mu_spec hZδ hDδ
  have hassoc : E.mu X (Y + V) = E.mu Z D := by
    apply E.mu_eq (by linarith [hspecZD.1])
    rw [hspecZD.2.1, hspecZ.2.1, hspecD.2.1, E.exp_neg, mul_assoc, mul_inv_cancel_left]
  have hR := E.right_bound hZ hD
  have hZΨ : ‖Z‖ < E.ρΨ := by linarith [E.ρ₁_le_ρΨ]
  have hsplit : E.mu X (Y + V) - Z - E.B X Y V =
      (E.mu Z D - Z - E.Phi Z D) + E.Phi Z (D - E.Psi Y V) := by
    rw [hassoc, map_sub]
    simp only [B, ← hZdef]
    abel
  rw [hsplit]
  calc ‖(E.mu Z D - Z - E.Phi Z D) + E.Phi Z (D - E.Psi Y V)‖
      ≤ ‖E.mu Z D - Z - E.Phi Z D‖ + ‖E.Phi Z (D - E.Psi Y V)‖ := norm_add_le _ _
    _ ≤ 8 * E.KD * ‖D‖ ^ 2 + ‖E.Phi Z‖ * ‖D - E.Psi Y V‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ 8 * E.KD * (2 * ‖V‖) ^ 2 + 2 * (E.KD * ‖V‖ ^ 2) := by
        gcongr
        exact E.norm_Phi_le hZΨ
    _ = 34 * E.KD * ‖V‖ ^ 2 := by ring

/-- A quadratic remainder bound gives a Fréchet derivative. -/
lemma _root_.Submission.Obl.hs304_smooth_identity_chart.hasFDerivAt_of_sq_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : L → F} {f' : L →L[ℝ] F} {x : L} {K ε : ℝ}
    (hε : 0 < ε) (h : ∀ v : L, ‖v‖ < ε → ‖f (x + v) - f x - f' v‖ ≤ K * ‖v‖ ^ 2) :
    HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun v => f (x + v) - f x - f' v) =O[𝓝 0] (fun v : L => ‖v‖ ^ 2) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Metric.ball_mem_nhds (0 : L) hε] with v hv
    rw [mem_ball, dist_zero_right] at hv
    refine (h v hv).trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (by positivity)]
  exact h1.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

lemma hasFDerivAt_mu_right {X Y : L} (hX : ‖X‖ < E.η) (hY : ‖Y‖ < E.η) :
    HasFDerivAt (fun Y' => E.mu X Y') (E.B X Y) Y := by
  apply hasFDerivAt_of_sq_bound (K := 34 * E.KD) (ε := E.η) E.η_pos
  intro v hv
  exact E.partial2_bound hX hY hv

lemma hasFDerivAt_mu_left {X Y : L} (hX : ‖X‖ < E.η) (hY : ‖Y‖ < E.η) :
    HasFDerivAt (fun X' => E.mu X' Y) (E.A X Y) X := by
  have hδ := E.δ_pos
  have hηδ : E.η ≤ E.δ := by
    have := E.η_le; have := E.ρ₁_le; have := E.ρ₁_pos; linarith
  have hnX : ‖-X‖ < E.η := by rwa [norm_neg]
  have hnY : ‖-Y‖ < E.η := by rwa [norm_neg]
  have h1 := E.hasFDerivAt_mu_right hnY hnX
  have h2 : HasFDerivAt (fun X' => -E.mu (-Y) (-X')) (-((E.B (-Y) (-X)).comp
      (-ContinuousLinearMap.id ℝ L))) X := by
    have h3 := h1.comp X ((hasFDerivAt_id X).neg)
    exact h3.neg
  have hBA : -((E.B (-Y) (-X)).comp (-ContinuousLinearMap.id ℝ L)) = E.A X Y := by
    ext v
    simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_neg, neg_neg]
    simp only [B, A, E.mu_neg_swap (lt_of_lt_of_le hX hηδ) (lt_of_lt_of_le hY hηδ)]
  rw [hBA] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds X (show 0 < E.η - ‖X‖ by linarith)] with X' hX'
  have hX'η : ‖X'‖ < E.η := by
    rw [mem_ball, dist_eq_norm] at hX'
    calc ‖X'‖ = ‖(X' - X) + X‖ := by rw [sub_add_cancel]
      _ ≤ ‖X' - X‖ + ‖X‖ := norm_add_le _ _
      _ < E.η := by linarith
  rw [E.mu_neg_swap (lt_of_lt_of_le hX'η hηδ) (lt_of_lt_of_le hY hηδ), neg_neg]

/-! ### Continuity of the partial derivatives -/

lemma continuousAt_mu {X Y : L} (hX : ‖X‖ < E.δ) (hY : ‖Y‖ < E.δ) :
    ContinuousAt (fun p : L × L => E.mu p.1 p.2) (X, Y) := by
  have hspec := E.mu_spec hX hY
  have hδr := E.δ_le
  have hr := E.r_pos
  have hq : E.exp X * E.exp Y ∈ E.exp '' ball 0 E.r :=
    ⟨E.mu X Y, by rw [mem_ball, dist_zero_right]; linarith [hspec.1], hspec.2.1⟩
  have hlog : ContinuousAt E.log (E.exp X * E.exp Y) :=
    E.continuousOn_log.continuousAt (E.isOpen_target.mem_nhds hq)
  exact ContinuousAt.comp (f := fun p : L × L => E.exp p.1 * E.exp p.2) (x := (X, Y)) hlog
    ((E.continuous_exp.comp continuous_fst).mul (E.continuous_exp.comp continuous_snd)).continuousAt

lemma continuousAt_Phi {W : L} (hW : ‖W‖ < E.ρΨ) : ContinuousAt E.Phi W := by
  obtain ⟨u, hu⟩ := isUnit_of_norm_sub_one_lt (E.Psi_near_one hW)
  have h := NormedRing.inverse_continuousAt u
  rw [hu] at h
  exact h.comp E.continuous_Psi.continuousAt

lemma norm_mu_lt_ρΨ {X Y : L} (hX : ‖X‖ < E.η) (hY : ‖Y‖ < E.η) : ‖E.mu X Y‖ < E.ρΨ := by
  have hδ := E.δ_pos
  have hηρ := E.η_le
  have hρ₁ := E.ρ₁_pos
  have hρ₁δ := E.ρ₁_le
  have hXδ : ‖X‖ < E.δ := by linarith
  have hYδ : ‖Y‖ < E.δ := by linarith
  have hspec := E.mu_spec hXδ hYδ
  have h1 : ‖E.mu X Y‖ ≤ ‖E.mu X Y - X - Y‖ + ‖X‖ + ‖Y‖ := by
    calc ‖E.mu X Y‖ = ‖(E.mu X Y - X - Y) + X + Y‖ := by abel_nf
      _ ≤ ‖(E.mu X Y - X - Y) + X‖ + ‖Y‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have h2 : E.C * ‖X‖ * ‖Y‖ ≤ ‖Y‖ := by
    have : E.C * ‖X‖ ≤ E.C * E.δ := by gcongr; exact E.C_pos.le
    have := E.C_mul_δ_le
    nlinarith [norm_nonneg Y]
  linarith [hspec.2.2, E.ρ₁_le_ρΨ]

lemma continuousAt_B {X Y : L} (hX : ‖X‖ < E.η) (hY : ‖Y‖ < E.η) :
    ContinuousAt (fun p : L × L => E.B p.1 p.2) (X, Y) := by
  have hδ := E.δ_pos
  have hηρ := E.η_le
  have hρ₁ := E.ρ₁_pos
  have hρ₁δ := E.ρ₁_le
  have hXδ : ‖X‖ < E.δ := by linarith
  have hYδ : ‖Y‖ < E.δ := by linarith
  have h1 : ContinuousAt (fun p : L × L => E.Phi (E.mu p.1 p.2)) (X, Y) :=
    ContinuousAt.comp (f := fun p : L × L => E.mu p.1 p.2) (x := (X, Y))
      (E.continuousAt_Phi (E.norm_mu_lt_ρΨ hX hY)) (E.continuousAt_mu hXδ hYδ)
  exact h1.mul (E.continuous_Psi.comp continuous_snd).continuousAt

lemma continuousAt_A {X Y : L} (hX : ‖X‖ < E.η) (hY : ‖Y‖ < E.η) :
    ContinuousAt (fun p : L × L => E.A p.1 p.2) (X, Y) := by
  have hδ := E.δ_pos
  have hηρ := E.η_le
  have hρ₁ := E.ρ₁_pos
  have hρ₁δ := E.ρ₁_le
  have hXδ : ‖X‖ < E.δ := by linarith
  have hYδ : ‖Y‖ < E.δ := by linarith
  have h0 : ‖-E.mu X Y‖ < E.ρΨ := by rw [norm_neg]; exact E.norm_mu_lt_ρΨ hX hY
  have h1 : ContinuousAt (fun p : L × L => E.Phi (-E.mu p.1 p.2)) (X, Y) :=
    ContinuousAt.comp (f := fun p : L × L => -E.mu p.1 p.2) (x := (X, Y))
      (E.continuousAt_Phi h0) (E.continuousAt_mu hXδ hYδ).neg
  exact h1.mul (E.continuous_Psi.comp continuous_fst.neg).continuousAt

/-! ### `mu` is `C¹` -/

/-- The derivative of the local group law. -/
noncomputable def Dmu (p : L × L) : L × L →L[ℝ] L := (E.A p.1 p.2).coprod (E.B p.1 p.2)

/-- The domain on which we prove smoothness of `mu`. -/
def Ω : Set (L × L) := ball 0 E.η ×ˢ ball 0 E.η

lemma isOpen_Ω : IsOpen E.Ω := isOpen_ball.prod isOpen_ball

lemma mem_Ω {p : L × L} : p ∈ E.Ω ↔ ‖p.1‖ < E.η ∧ ‖p.2‖ < E.η := by
  simp [Ω, mem_ball, dist_zero_right]

lemma hasStrictFDerivAt_mu {p : L × L} (hp : p ∈ E.Ω) :
    HasStrictFDerivAt (fun q : L × L => E.mu q.1 q.2) (E.Dmu p) p := by
  have hev : ∀ᶠ q in 𝓝 p, q ∈ E.Ω := E.isOpen_Ω.mem_nhds hp
  have h := hasStrictFDerivAt_uncurry_coprod (f := E.mu) (f₁ := E.A) (f₂ := E.B) (u := p)
    (hev.mono fun q hq => E.hasFDerivAt_mu_left (E.mem_Ω.mp hq).1 (E.mem_Ω.mp hq).2)
    (hev.mono fun q hq => E.hasFDerivAt_mu_right (E.mem_Ω.mp hq).1 (E.mem_Ω.mp hq).2)
    (E.continuousAt_A (E.mem_Ω.mp hp).1 (E.mem_Ω.mp hp).2)
    (E.continuousAt_B (E.mem_Ω.mp hp).1 (E.mem_Ω.mp hp).2)
  exact h

lemma continuousOn_Dmu : ContinuousOn E.Dmu E.Ω := by
  intro p hp
  have hA := E.continuousAt_A (E.mem_Ω.mp hp).1 (E.mem_Ω.mp hp).2
  have hB := E.continuousAt_B (E.mem_Ω.mp hp).1 (E.mem_Ω.mp hp).2
  have hc : Continuous (fun q : (L →L[ℝ] L) × (L →L[ℝ] L) => q.1.coprod q.2) := by
    have heq : (fun q : (L →L[ℝ] L) × (L →L[ℝ] L) => q.1.coprod q.2) = fun q =>
        q.1.comp (ContinuousLinearMap.fst ℝ L L) + q.2.comp (ContinuousLinearMap.snd ℝ L L) := by
      ext q v <;> simp
    rw [heq]
    exact (continuous_fst.clm_comp continuous_const).add (continuous_snd.clm_comp continuous_const)
  exact (hc.continuousAt.comp (hA.prodMk hB)).continuousWithinAt

lemma fderiv_mu {p : L × L} (hp : p ∈ E.Ω) :
    fderiv ℝ (fun q : L × L => E.mu q.1 q.2) p = E.Dmu p :=
  (E.hasStrictFDerivAt_mu hp).hasFDerivAt.fderiv

theorem contDiffOn_mu_one : ContDiffOn ℝ 1 (fun q : L × L => E.mu q.1 q.2) E.Ω := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen E.isOpen_Ω]
  refine ⟨fun p hp => (E.hasStrictFDerivAt_mu hp).hasFDerivAt.differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact E.continuousOn_Dmu.congr fun p hp => E.fderiv_mu hp

end LocalExp

end Submission.Obl.hs304_smooth_identity_chart
