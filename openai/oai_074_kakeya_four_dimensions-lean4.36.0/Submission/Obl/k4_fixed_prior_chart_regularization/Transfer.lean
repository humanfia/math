import Submission.Obl.k4_fixed_prior_chart_regularization.Defs

namespace Submission.Obl.k4_fixed_prior_chart_regularization

open MeasureTheory Set

variable {Ω : Type} [MeasurableSpace Ω]

/-- Mixed ceilings persist when labels are deleted. -/
theorem MixedCaps.mono {ν : Measure Ω} {y : Ω → Fin 2 → ℝ} {β γ : Ω → ℝ}
    {E E' : Set (Ω × ℝ)} {ζ d K : ℝ}
    (h : MixedCaps ν y β γ E ζ d K) (hsub : E' ⊆ E) :
    MixedCaps ν y β γ E' ζ d K := by
  intro t r w hr hr1 hw hw1 z j
  refine (measure_mono ?_).trans (h t r w hr hr1 hw hw1 z j)
  intro l hl
  exact ⟨hsub hl.1, hl.2⟩

/-- The diagonal mixed ceiling is the absolute spatial ceiling. -/
theorem MixedCaps.absolute {ν : Measure Ω} {y : Ω → Fin 2 → ℝ} {β γ : Ω → ℝ}
    {E : Set (Ω × ℝ)} {ζ d K : ℝ} (hζ : 0 < ζ)
    (h : MixedCaps ν y β γ E ζ d K) : AbsoluteCaps ν y β γ E ζ d K := by
  intro t q hq hq1 z
  have hq0 : 0 < q := hζ.trans_le hq
  have hc := h t q q hq hq1 hq hq1 ![z 1, z 2] (z 0)
  have heq : q ^ (2 : ℕ) * q ^ d = q ^ (2 + d) := by
    rw [Real.rpow_add hq0, Real.rpow_two]
  simpa only [spatialCell, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc, heq] using hc

/-- Increasing the absolute cap constant is harmless. -/
theorem AbsoluteCaps.enlarge {ν : Measure Ω} {y : Ω → Fin 2 → ℝ} {β γ : Ω → ℝ}
    {E : Set (Ω × ℝ)} {ζ d K K' : ℝ}
    (h : AbsoluteCaps ν y β γ E ζ d K) (hζ : 0 ≤ ζ) (hK : K ≤ K') :
    AbsoluteCaps ν y β γ E ζ d K' := by
  intro t q hq hq1 z
  exact (h t q hq hq1 z).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (hζ.trans hq) _)))

/-- A ceiling and a positive fixed-prior floor imply a relative ceiling. -/
theorem relative_cap_of_floor {ν : Measure Ω} {A B : Set Ω}
    {q r s K H L : ℝ} (hq : 0 < q) (hr : 0 < r) (hH : 0 < H)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hbudget : K * H ≤ L)
    (hcap : ν A ≤ ENNReal.ofReal (K * q ^ s))
    (hfloor : ENNReal.ofReal (r ^ s / H) ≤ ν B) :
    ν A ≤ ENNReal.ofReal (L * (q / r) ^ s) * ν B := by
  have heq : (L * (q / r) ^ s) * (r ^ s / H) = (L / H) * q ^ s := by
    rw [Real.div_rpow hq.le hr.le]
    field_simp
  have hKL : K ≤ L / H := (le_div_iff₀ hH).mpr hbudget
  calc ν A ≤ ENNReal.ofReal (K * q ^ s) := hcap
    _ ≤ ENNReal.ofReal ((L / H) * q ^ s) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hKL (Real.rpow_nonneg hq.le _))
    _ = ENNReal.ofReal (L * (q / r) ^ s) * ENNReal.ofReal (r ^ s / H) := by
      rw [← ENNReal.ofReal_mul (by positivity), heq]
    _ ≤ ENNReal.ofReal (L * (q / r) ^ s) * ν B := by gcongr

/-- Participating-cell floors give all dyadic conditional caps. -/
theorem relativeCaps_of_coeffFloors {ν : Measure Ω} {y : Ω → Fin 2 → ℝ} {β γ : Ω → ℝ}
    {E : Set (Ω × ℝ)} {ζ d K H L : ℝ}
    (hζ : 0 < ζ) (hH : 0 < H) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbudget : K * H ≤ L) (hcap : AbsoluteCaps ν y β γ E ζ d K)
    (hfloor : CoeffFloors ν y β γ E ζ d H) : RelativeCaps ν y β γ E ζ d L := by
  intro q n hq hqr b t z
  let r : ℝ := (2 : ℝ) ^ (-(n : ℤ))
  have hr : 0 < r := zpow_pos (by norm_num) _
  by_cases he : (coeffCell y β γ r b ∩ spatialCell y β γ E q t z).Nonempty
  · obtain ⟨l, hlB, hlS⟩ := he
    have hfl := hfloor n (hq.trans hqr) b ⟨l, t, hlB, hlS.1⟩
    have hr1 : r ≤ 1 := by
      dsimp [r]
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have habs := hcap t q hq (hqr.trans hr1) z
    have h := relative_cap_of_floor (A := coeffCell y β γ r b ∩ spatialCell y β γ E q t z) (hζ.trans_le hq) hr hH hK
      hL hbudget
      ((measure_mono inter_subset_right).trans habs) hfl
    exact h
  · rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty]
    exact zero_le

end Submission.Obl.k4_fixed_prior_chart_regularization
