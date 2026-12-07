import Mathlib

namespace Submission.Obl.k4_clean_cover_graph_atlas

open Filter

/-- Uniform choices in the order needed by the finite construction. A fixed positive
power absorbs constants and every later smaller input slack. The parameter `X` is
`gain * L`; `A` bounds the finitely many loss coefficients. -/
theorem uniform_small_slack_parameters {d A η : ℝ}
    (hd : d < 1) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ d + ρ < 1 ∧ A * ρ ≤ η / 16 ∧
    ∀ X β : ℝ, 0 < X → 0 < β →
    ∃ τ ε₀ σ₀ : ℝ,
      0 < τ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ε₀ ≤ β / (4 * A) ∧
      0 < σ₀ ∧ σ₀ ≤ 1 ∧ σ₀ ≤ β / (4 * A) ∧
      ∀ C : ℝ, ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ ε σ : ℝ, 0 ≤ ε → ε ≤ ε₀ → 0 ≤ σ → σ ≤ σ₀ →
        A * (ρ * X + ε + σ + τ) ≤ η * X / 2 ∧
        C * N ^ (A * (ρ * X + ε + σ + τ)) ≤ N ^ (η * X) := by
  have hA0 : 0 < A := by linarith
  let ρ := min (η / (16 * A)) (min ((1 - d) / 2) (1 / 4))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by linarith) (by norm_num))
  have hρ4 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hρd : ρ ≤ (1 - d) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hAρ : A * ρ ≤ η / 16 := by
    have hρb : ρ ≤ η / (16 * A) := min_le_left _ _
    calc A * ρ ≤ A * (η / (16 * A)) := mul_le_mul_of_nonneg_left hρb hA0.le
      _ = η / 16 := by field_simp
  refine ⟨ρ, hρ, hρ4, by linarith, hAρ, ?_⟩
  intro X β hX hβ
  let t := η * X / (16 * A)
  let ε₀ := min 1 (min (β / (4 * A)) t)
  let σ₀ := min 1 (min (β / (4 * A)) t)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) ht)
  have hσ₀ : 0 < σ₀ := hε₀
  refine ⟨t, ε₀, σ₀, ht, hε₀, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), hσ₀, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro C
  have hev : ∀ᶠ N : ℝ in atTop, C ≤ N ^ (η * X / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < η * X / 2)).eventually_ge_atTop C
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  refine ⟨max 2 N₁, le_max_left _ _, ?_⟩
  intro N hN ε σ hε0 hε hσ0 hσ
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hεt : ε ≤ t := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσt : σ ≤ t := hσ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρθ : A * (ρ * X) ≤ η * X / 16 := by
    have hh := mul_le_mul_of_nonneg_right hAρ hX.le
    nlinarith
  have hεθ : A * ε ≤ η * X / 16 := by
    have hh := mul_le_mul_of_nonneg_left hεt hA0.le
    dsimp only [t] at hh
    field_simp at hh
    nlinarith
  have hσθ : A * σ ≤ η * X / 16 := by
    have hh := mul_le_mul_of_nonneg_left hσt hA0.le
    dsimp only [t] at hh
    field_simp at hh
    nlinarith
  have htθ : A * t = η * X / 16 := by dsimp only [t]; field_simp
  have hexp : A * (ρ * X + ε + σ + t) ≤ η * X / 2 := by
    nlinarith [mul_pos hη hX]
  refine ⟨hexp, ?_⟩
  calc
    _ ≤ N ^ (η * X / 2) * N ^ (A * (ρ * X + ε + σ + t)) :=
      mul_le_mul_of_nonneg_right (hN₁ N ((le_max_right _ _).trans hN)) (by positivity)
    _ ≤ N ^ (η * X / 2) * N ^ (η * X / 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hexp) (by positivity)
    _ = N ^ (η * X) := by rw [← Real.rpow_add hN0]; congr 1; ring

/-- Final list constants and fixed-power errors are absorbed uniformly for all
smaller input slacks, while retaining a fixed fraction of the original success floor. -/
theorem list_success_thresholds {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (Clist Cerror : ℝ) :
    ∃ ε₀ σ₀ N₀ : ℝ,
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ ε₀ ≤ β / 2 ∧ ε₀ ≤ a / 2 ∧
      0 < σ₀ ∧ σ₀ ≤ 1 ∧ σ₀ ≤ β / 6 ∧ 2 ≤ N₀ ∧
      ∀ N ε σ κ : ℝ, N₀ ≤ N → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ σ → σ ≤ σ₀ →
        0 ≤ κ → κ ≤ N ^ σ →
        Clist * κ ^ 3 ≤ N ^ β ∧
        Cerror * N ^ (-a) ≤ N ^ (-ε) / 16 ∧
        N ^ (-β) ≤ N ^ (-ε) / 16 := by
  let ε₀ := min 1 (min (β / 2) (a / 2))
  let σ₀ := min 1 (β / 6)
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hσ₀ : 0 < σ₀ := lt_min (by norm_num) (by positivity)
  have hlist : ∀ᶠ N : ℝ in atTop, Clist ≤ N ^ (β / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < β / 2)).eventually_ge_atTop Clist
  have herr : ∀ᶠ N : ℝ in atTop, 16 * Cerror ≤ N ^ (a / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < a / 2)).eventually_ge_atTop (16 * Cerror)
  have hfloor : ∀ᶠ N : ℝ in atTop, 16 ≤ N ^ (β / 2) :=
    (tendsto_rpow_atTop (by positivity : 0 < β / 2)).eventually_ge_atTop 16
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlist.and (herr.and hfloor))
  refine ⟨ε₀, σ₀, max 2 N₁, hε₀, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), hσ₀, min_le_left _ _,
    min_le_right _ _, le_max_left _ _, ?_⟩
  intro N ε σ κ hN hε0 hε hσ0 hσ hκ0 hκ
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  obtain ⟨hClist, hCerror, h16⟩ := hN₁ N ((le_max_right _ _).trans hN)
  have hεβ : ε ≤ β / 2 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεa : ε ≤ a / 2 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσβ : σ ≤ β / 6 := hσ.trans (min_le_right _ _)
  have hκ3 : κ ^ 3 ≤ N ^ (β / 2) := by
    calc
      _ ≤ (N ^ σ) ^ 3 := pow_le_pow_left₀ hκ0 hκ 3
      _ = N ^ (σ * 3) := by rw [Real.rpow_mul hN0.le]; norm_num
      _ ≤ N ^ (β / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · calc
      Clist * κ ^ 3 ≤ N ^ (β / 2) * κ ^ 3 :=
        mul_le_mul_of_nonneg_right hClist (by positivity)
      _ ≤ N ^ (β / 2) * N ^ (β / 2) :=
        mul_le_mul_of_nonneg_left hκ3 (by positivity)
      _ = N ^ β := by rw [← Real.rpow_add hN0]; congr 1; ring
  · have hmul := mul_le_mul_of_nonneg_right hCerror (Real.rpow_pos_of_pos hN0 (-a)).le
    have he : N ^ (a / 2) * N ^ (-a) = N ^ (-(a / 2)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    rw [he] at hmul
    have hpow : N ^ (-(a / 2)) ≤ N ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith
  · have hmul := mul_le_mul_of_nonneg_right h16 (Real.rpow_pos_of_pos hN0 (-β)).le
    have he : N ^ (β / 2) * N ^ (-β) = N ^ (-(β / 2)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    rw [he] at hmul
    have hpow : N ^ (-(β / 2)) ≤ N ^ (-ε) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    linarith

end Submission.Obl.k4_clean_cover_graph_atlas
