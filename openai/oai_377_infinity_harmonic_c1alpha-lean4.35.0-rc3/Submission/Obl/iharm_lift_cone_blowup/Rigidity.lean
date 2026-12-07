import Mathlib

/-! Adapted from this LOT tree, obligation o004, session x0012,
branch x0012, commit b4ab018, Submission/Obl/iharm_c1alpha_of_liouville/Rigidity.lean. -/

/-!
# Rigidity of blow-up limits (end of the proof of Prop 2.3)

`linear_of_cone_growth`: a function on a real inner product space with the cone property at every
center and every radius (for itself and its negative), whose maximum and minimum on each closed
ball `B_T(0)` are exactly `Lp * T` and `-(Lm * T)`, is linear. The proof first shows `Lp = Lm`
with the cone property at a maximizer (instead of the paper's continuity of slopes in the center),
then that the function is `L`-Lipschitz, attains `±L t` on a line, and is `L ⟪e, ·⟫`.
-/

namespace Submission.Obl.iharm_lift_cone_blowup

open Filter Topology Set Metric InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `|x| ≤ C / t` for every `t ≥ t₀ > 0`, then `x = 0`. -/
theorem eq_zero_of_abs_le_div {x C t₀ : ℝ} (ht₀ : 0 < t₀) (h : ∀ t, t₀ ≤ t → |x| ≤ C / t) :
    x = 0 := by
  by_contra hx
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hC : 0 ≤ C := by
    have := h t₀ le_rfl
    have : 0 ≤ C / t₀ := le_trans (abs_nonneg x) this
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr ht₀))
  set t := t₀ + C / |x| + 1 with ht
  have hCx : 0 ≤ C / |x| := by positivity
  have ht0 : t₀ ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have h1 := h t ht0
  rw [le_div_iff₀ htpos] at h1
  have h2 : C < |x| * t := by
    have : |x| * t = |x| * t₀ + C + |x| := by
      rw [ht]; field_simp
    rw [this]
    have : 0 < |x| * t₀ := by positivity
    linarith
  linarith

/-- An inequality used to identify the limit `t - ‖Y - t • e‖ → ⟪e, Y⟫`. -/
theorem norm_sub_smul_le {e Y : E} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t)
    (hta : |inner ℝ e Y| ≤ t) :
    ‖Y - t • e‖ ≤ t - inner ℝ e Y + ‖Y‖ ^ 2 / t := by
  set a := inner ℝ e Y
  set s := ‖Y - t • e‖
  have hs2 : s ^ 2 = ‖Y‖ ^ 2 - 2 * t * a + t ^ 2 := by
    simp only [s]
    rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he, real_inner_smul_right,
      real_inner_comm]
    ring
  have hR : 0 ≤ t - a + ‖Y‖ ^ 2 / t := by
    have : a ≤ t := le_trans (le_abs_self a) hta
    have : 0 ≤ ‖Y‖ ^ 2 / t := by positivity
    linarith
  have hdiff : (t - a + ‖Y‖ ^ 2 / t) ^ 2 - s ^ 2 = (a - ‖Y‖ ^ 2 / t) ^ 2 + ‖Y‖ ^ 2 := by
    rw [hs2]; field_simp; ring
  have hsq : s ^ 2 ≤ (t - a + ‖Y‖ ^ 2 / t) ^ 2 := by
    have : 0 ≤ (a - ‖Y‖ ^ 2 / t) ^ 2 + ‖Y‖ ^ 2 := by positivity
    linarith
  have hs0 : 0 ≤ s := norm_nonneg _
  nlinarith

/-- **Rigidity of blow-up limits** (the end of the proof of Prop 2.3). A function with the cone
property at every center and radius, for itself and its negative, whose maximum and minimum on
every closed ball `B_T(0)` are exactly `Lp * T` and `-(Lm * T)`, is linear. -/
theorem linear_of_cone_growth {V : E → ℝ} {Lp Lm : ℝ}
    (hcone : ∀ q : E, ∀ T : ℝ, 0 < T → ∀ M : ℝ, (∀ Y ∈ closedBall q T, V Y - V q ≤ M) →
      ∀ Y ∈ closedBall q T, V Y - V q ≤ M / T * ‖Y - q‖)
    (hcone' : ∀ q : E, ∀ T : ℝ, 0 < T → ∀ M : ℝ, (∀ Y ∈ closedBall q T, V q - V Y ≤ M) →
      ∀ Y ∈ closedBall q T, V q - V Y ≤ M / T * ‖Y - q‖)
    (hmax : ∀ T : ℝ, 0 < T → (∀ X ∈ closedBall (0:E) T, V X ≤ Lp * T) ∧
      ∃ X ∈ closedBall (0:E) T, V X = Lp * T)
    (hmin : ∀ T : ℝ, 0 < T → (∀ X ∈ closedBall (0:E) T, -(Lm * T) ≤ V X) ∧
      ∃ X ∈ closedBall (0:E) T, V X = -(Lm * T)) :
    ∃ P : E, ∀ X, V X = inner ℝ P X := by
  have h0mem : ∀ T : ℝ, 0 < T → (0:E) ∈ closedBall (0:E) T := fun T hT => mem_closedBall_self hT.le
  -- V 0 = 0
  have hV0 : V 0 = 0 := by
    have hle : ∀ T : ℝ, 0 < T → |V 0| ≤ (|Lp| + |Lm|) * T := by
      intro T hT
      have h1 := (hmax T hT).1 0 (h0mem T hT)
      have h2 := (hmin T hT).1 0 (h0mem T hT)
      rw [abs_le]
      constructor
      · have : Lm * T ≤ |Lm| * T := mul_le_mul_of_nonneg_right (le_abs_self _) hT.le
        nlinarith [abs_nonneg Lp]
      · have : Lp * T ≤ |Lp| * T := mul_le_mul_of_nonneg_right (le_abs_self _) hT.le
        nlinarith [abs_nonneg Lm]
    by_contra hne
    have hpos : 0 < |V 0| := abs_pos.mpr hne
    have := hle (|V 0| / (|Lp| + |Lm| + 1)) (by positivity)
    have h3 : (|Lp| + |Lm|) * (|V 0| / (|Lp| + |Lm| + 1)) < |V 0| := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hLp0 : 0 ≤ Lp := by
    have := (hmax 1 one_pos).1 0 (h0mem 1 one_pos); rw [hV0] at this; linarith
  have hLm0 : 0 ≤ Lm := by
    have := (hmin 1 one_pos).1 0 (h0mem 1 one_pos); rw [hV0] at this; linarith
  -- growth bounds
  have hup : ∀ X : E, V X ≤ Lp * ‖X‖ := by
    intro X
    rcases eq_or_lt_of_le (norm_nonneg X) with h | h
    · rw [← h, norm_eq_zero.mp h.symm, hV0]; simp
    · exact (hmax ‖X‖ h).1 X (by simp)
  have hlow : ∀ X : E, -(Lm * ‖X‖) ≤ V X := by
    intro X
    rcases eq_or_lt_of_le (norm_nonneg X) with h | h
    · rw [← h, norm_eq_zero.mp h.symm, hV0]; simp
    · exact (hmin ‖X‖ h).1 X (by simp)
  -- Lp ≤ Lm
  have hLpLm : Lp ≤ Lm := by
    obtain ⟨x₁, hx₁, hVx₁⟩ := (hmax 1 one_pos).2
    rw [mem_closedBall, dist_zero_right] at hx₁
    have key : ∀ R : ℝ, 1 ≤ R → Lp * R ≤ Lp + Lm * (R + 1) := by
      intro R hR
      have hRpos : 0 < R := by linarith
      have hM : ∀ Y ∈ closedBall x₁ R, V x₁ - V Y ≤ Lp + Lm * (R + 1) := by
        intro Y hY
        rw [mem_closedBall, dist_eq_norm] at hY
        have hY' : ‖Y‖ ≤ R + 1 := by
          calc ‖Y‖ = ‖(Y - x₁) + x₁‖ := by rw [sub_add_cancel]
            _ ≤ ‖Y - x₁‖ + ‖x₁‖ := norm_add_le _ _
            _ ≤ R + 1 := by linarith
        have := hlow Y
        have : Lm * ‖Y‖ ≤ Lm * (R + 1) := mul_le_mul_of_nonneg_left hY' hLm0
        linarith
      have h0 : (0:E) ∈ closedBall x₁ R := by
        rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg]; linarith
      have := hcone' x₁ R hRpos _ hM 0 h0
      rw [hV0, hVx₁] at this
      simp only [zero_sub, norm_neg] at this
      have h2 : (Lp + Lm * (R + 1)) / R * ‖x₁‖ ≤ (Lp + Lm * (R + 1)) / R := by
        have : 0 ≤ (Lp + Lm * (R + 1)) / R := by positivity
        nlinarith
      have h3 : Lp ≤ (Lp + Lm * (R + 1)) / R := by linarith
      rw [le_div_iff₀ hRpos] at h3
      linarith
    by_contra hlt
    push Not at hlt
    have hd : 0 < Lp - Lm := by linarith
    have hA : 0 ≤ (Lp + Lm) / (Lp - Lm) := by positivity
    have := key ((Lp + Lm) / (Lp - Lm) + 1) (by linarith)
    have h4 : (Lp - Lm) * ((Lp + Lm) / (Lp - Lm) + 1) = Lp + Lm + (Lp - Lm) := by
      field_simp
    nlinarith
  -- Lm ≤ Lp
  have hLmLp : Lm ≤ Lp := by
    obtain ⟨y₁, hy₁, hVy₁⟩ := (hmin 1 one_pos).2
    rw [mem_closedBall, dist_zero_right] at hy₁
    have key : ∀ R : ℝ, 1 ≤ R → Lm * R ≤ Lp * (R + 1) + Lm := by
      intro R hR
      have hRpos : 0 < R := by linarith
      have hM : ∀ Y ∈ closedBall y₁ R, V Y - V y₁ ≤ Lp * (R + 1) + Lm := by
        intro Y hY
        rw [mem_closedBall, dist_eq_norm] at hY
        have hY' : ‖Y‖ ≤ R + 1 := by
          calc ‖Y‖ = ‖(Y - y₁) + y₁‖ := by rw [sub_add_cancel]
            _ ≤ ‖Y - y₁‖ + ‖y₁‖ := norm_add_le _ _
            _ ≤ R + 1 := by linarith
        have := hup Y
        have : Lp * ‖Y‖ ≤ Lp * (R + 1) := mul_le_mul_of_nonneg_left hY' hLp0
        linarith
      have h0 : (0:E) ∈ closedBall y₁ R := by
        rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg]; linarith
      have := hcone y₁ R hRpos _ hM 0 h0
      rw [hV0, hVy₁] at this
      simp only [zero_sub, norm_neg] at this
      have h2 : (Lp * (R + 1) + Lm) / R * ‖y₁‖ ≤ (Lp * (R + 1) + Lm) / R := by
        have : 0 ≤ (Lp * (R + 1) + Lm) / R := by positivity
        nlinarith
      have h3 : Lm ≤ (Lp * (R + 1) + Lm) / R := by linarith
      rw [le_div_iff₀ hRpos] at h3
      linarith
    by_contra hlt
    push Not at hlt
    have hd : 0 < Lm - Lp := by linarith
    have hA : 0 ≤ (Lp + Lm) / (Lm - Lp) := by positivity
    have := key ((Lp + Lm) / (Lm - Lp) + 1) (by linarith)
    have h4 : (Lm - Lp) * ((Lp + Lm) / (Lm - Lp) + 1) = Lp + Lm + (Lm - Lp) := by
      field_simp
    nlinarith
  have hLeq : Lm = Lp := le_antisymm hLmLp hLpLm
  subst hLeq
  set L := Lm with hL
  -- global Lipschitz bound with constant L
  have hlip : ∀ Y q : E, V Y - V q ≤ L * ‖Y - q‖ ∧ V q - V Y ≤ L * ‖Y - q‖ := by
    intro Y q
    have hbound : ∀ T : ℝ, ‖Y - q‖ + 1 ≤ T →
        V Y - V q ≤ L * ‖Y - q‖ + 2 * L * ‖q‖ * ‖Y - q‖ / T ∧
        V q - V Y ≤ L * ‖Y - q‖ + 2 * L * ‖q‖ * ‖Y - q‖ / T := by
      intro T hT
      have hTpos : 0 < T := by have := norm_nonneg (Y - q); linarith
      have hYin : Y ∈ closedBall q T := by
        rw [mem_closedBall, dist_eq_norm]; linarith
      have hnorm : ∀ Y' ∈ closedBall q T, ‖Y'‖ ≤ T + ‖q‖ := by
        intro Y' hY'
        rw [mem_closedBall, dist_eq_norm] at hY'
        calc ‖Y'‖ = ‖(Y' - q) + q‖ := by rw [sub_add_cancel]
          _ ≤ ‖Y' - q‖ + ‖q‖ := norm_add_le _ _
          _ ≤ T + ‖q‖ := by linarith
      have hM1 : ∀ Y' ∈ closedBall q T, V Y' - V q ≤ L * (T + ‖q‖) + L * ‖q‖ := by
        intro Y' hY'
        have h1 := hup Y'
        have h2 := hlow q
        have : L * ‖Y'‖ ≤ L * (T + ‖q‖) := mul_le_mul_of_nonneg_left (hnorm Y' hY') hLm0
        linarith
      have hM2 : ∀ Y' ∈ closedBall q T, V q - V Y' ≤ L * (T + ‖q‖) + L * ‖q‖ := by
        intro Y' hY'
        have h1 := hlow Y'
        have h2 := hup q
        have : L * ‖Y'‖ ≤ L * (T + ‖q‖) := mul_le_mul_of_nonneg_left (hnorm Y' hY') hLm0
        linarith
      have e : (L * (T + ‖q‖) + L * ‖q‖) / T * ‖Y - q‖ =
          L * ‖Y - q‖ + 2 * L * ‖q‖ * ‖Y - q‖ / T := by
        field_simp; ring
      exact ⟨by have := hcone q T hTpos _ hM1 Y hYin; linarith,
        by have := hcone' q T hTpos _ hM2 Y hYin; linarith⟩
    constructor
    · by_contra hc
      push Not at hc
      have := eq_zero_of_abs_le_div (x := V Y - V q - L * ‖Y - q‖)
        (C := 2 * L * ‖q‖ * ‖Y - q‖) (t₀ := ‖Y - q‖ + 1) (by positivity) (fun t ht => by
          have h1 := (hbound t ht).1
          have htpos : 0 < t := by have := norm_nonneg (Y - q); linarith
          rw [abs_of_pos (by linarith)]
          linarith)
      linarith
    · by_contra hc
      push Not at hc
      have := eq_zero_of_abs_le_div (x := V q - V Y - L * ‖Y - q‖)
        (C := 2 * L * ‖q‖ * ‖Y - q‖) (t₀ := ‖Y - q‖ + 1) (by positivity) (fun t ht => by
          have h1 := (hbound t ht).2
          rw [abs_of_pos (by linarith)]
          linarith)
      linarith
  -- the degenerate case
  rcases eq_or_lt_of_le hLm0 with hL0 | hLpos
  · refine ⟨0, fun X => ?_⟩
    have h1 := hup X
    have h2 := hlow X
    rw [← hL0] at h1 h2
    simp only [zero_mul, neg_zero] at h1 h2
    simp only [inner_zero_left]
    linarith
  -- the direction
  obtain ⟨x₁, hx₁, hVx₁⟩ := (hmax 1 one_pos).2
  rw [mul_one] at hVx₁
  rw [mem_closedBall, dist_zero_right] at hx₁
  have hx₁n : ‖x₁‖ = 1 := by
    have := hup x₁
    rw [hVx₁] at this
    have : 1 ≤ ‖x₁‖ := by
      by_contra h; push Not at h
      have : L * ‖x₁‖ < L * 1 := mul_lt_mul_of_pos_left h hLpos
      linarith
    linarith
  -- V (-S x₁) = -L S
  have hneg : ∀ S : ℝ, 0 < S → V (-(S • x₁)) = -(L * S) := by
    intro S hS
    obtain ⟨y, hy, hVy⟩ := (hmin S hS).2
    rw [mem_closedBall, dist_zero_right] at hy
    have h1 := (hlip x₁ y).1
    rw [hVx₁, hVy] at h1
    have htri : ‖x₁ - y‖ ≤ 1 + S := by
      calc ‖x₁ - y‖ ≤ ‖x₁‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ 1 + S := by linarith
    have heq : ‖x₁ - y‖ = 1 + S := by
      have : L * (1 + S) ≤ L * ‖x₁ - y‖ := by linarith
      have := le_of_mul_le_mul_left this hLpos
      linarith
    have hy' : ‖y‖ = S := by
      have : 1 + S ≤ ‖x₁‖ + ‖y‖ := by rw [← heq]; exact norm_sub_le _ _
      linarith
    have hinner : inner ℝ x₁ y = -S := by
      have := @norm_sub_sq_real E _ _ x₁ y
      rw [heq, hx₁n, hy'] at this
      nlinarith
    have hzero : ‖y + S • x₁‖ ^ 2 = 0 := by
      rw [@norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hS, hx₁n, hy',
        real_inner_smul_right, real_inner_comm, hinner]
      ring
    have : y = -(S • x₁) := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzero
      rw [norm_eq_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [← this, hVy]
  have hpos : ∀ R : ℝ, 0 < R → V (R • x₁) = L * R := by
    intro R hR
    obtain ⟨x, hx, hVx⟩ := (hmax R hR).2
    rw [mem_closedBall, dist_zero_right] at hx
    have hm1 : V (-((1:ℝ) • x₁)) = -(L * 1) := hneg 1 one_pos
    rw [one_smul, mul_one] at hm1
    have h1 := (hlip x (-x₁)).1
    rw [hVx, hm1] at h1
    simp only [sub_neg_eq_add] at h1
    have htri : ‖x + x₁‖ ≤ R + 1 := by
      calc ‖x + x₁‖ ≤ ‖x‖ + ‖x₁‖ := norm_add_le _ _
        _ ≤ R + 1 := by linarith
    have heq : ‖x + x₁‖ = R + 1 := by
      have : L * (R + 1) ≤ L * ‖x + x₁‖ := by linarith
      have := le_of_mul_le_mul_left this hLpos
      linarith
    have hx' : ‖x‖ = R := by
      have : R + 1 ≤ ‖x‖ + ‖x₁‖ := by rw [← heq]; exact norm_add_le _ _
      linarith
    have hinner : inner ℝ x x₁ = R := by
      have := @norm_add_sq_real E _ _ x x₁
      rw [heq, hx₁n, hx'] at this
      nlinarith
    have hzero : ‖x - R • x₁‖ ^ 2 = 0 := by
      rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hx₁n, hx',
        real_inner_smul_right, hinner]
      ring
    have : x = R • x₁ := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hzero
      rw [norm_eq_zero] at this
      exact sub_eq_zero.mp this
    rw [← this, hVx]
  -- identification
  refine ⟨L • x₁, fun Y => ?_⟩
  rw [real_inner_smul_left]
  set a := inner ℝ x₁ Y with ha
  have hmain : ∀ t : ℝ, |a| + 1 ≤ t → |V Y - L * a| ≤ L * ‖Y‖ ^ 2 / t := by
    intro t ht
    have htpos : 0 < t := by have := abs_nonneg a; linarith
    have hta : |inner ℝ x₁ Y| ≤ t := by linarith
    have h1 := norm_sub_smul_le hx₁n htpos hta
    have hneg1 : |inner ℝ (-x₁) Y| ≤ t := by rw [inner_neg_left, abs_neg]; linarith
    have hnx : ‖-x₁‖ = 1 := by rw [norm_neg, hx₁n]
    have h2 := norm_sub_smul_le hnx htpos hneg1
    rw [inner_neg_left, smul_neg, sub_neg_eq_add] at h2
    have hl1 := (hlip (t • x₁) Y).1
    rw [hpos t htpos] at hl1
    have hl2 := (hlip (-(t • x₁)) Y).2
    rw [hneg t htpos] at hl2
    have e1 : ‖t • x₁ - Y‖ = ‖Y - t • x₁‖ := norm_sub_rev _ _
    have e2 : ‖-(t • x₁) - Y‖ = ‖Y + t • x₁‖ := by
      rw [← norm_neg]; congr 1; abel
    rw [e1] at hl1
    rw [e2] at hl2
    rw [abs_le]
    have hdiv : L * ‖Y‖ ^ 2 / t = L * (‖Y‖ ^ 2 / t) := by ring
    rw [hdiv]
    constructor
    · have : L * ‖Y - t • x₁‖ ≤ L * (t - a + ‖Y‖ ^ 2 / t) :=
        mul_le_mul_of_nonneg_left h1 hLm0
      nlinarith
    · have : L * ‖Y + t • x₁‖ ≤ L * (t - -a + ‖Y‖ ^ 2 / t) :=
        mul_le_mul_of_nonneg_left h2 hLm0
      nlinarith
  have := eq_zero_of_abs_le_div (x := V Y - L * a) (C := L * ‖Y‖ ^ 2) (t₀ := |a| + 1)
    (by positivity) hmain
  linarith

end Submission.Obl.iharm_lift_cone_blowup
