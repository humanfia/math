import Submission.Obl.br3_high_low_gram_decay.Gram

namespace Submission.Obl.br3_high_low_gram_decay

/-!
# The Fubini/substitution formula and the radial decay of `gram`

`gram_radial`: there is `C₂ > 0` with
`|gram a R l l'| ≤ C₂ * R * (R / max R (dist l l')) ^ 3` whenever `0 < a ≤ R`.

Proof: `gram_eq_autocorr` (Fubini and a vertical translation) gives the support condition
`gram_eq_zero_of_far` and the trivial bound `abs_gram_le`. For non-parallel lines
`gram_eq_formula` (swap and the substitution `v = u + s y₀ + β`) writes the kernel as
`|s|⁻¹ ∫∫ hp u hp v window ((v - u - β) / s)`; since `hp` has integral `0` and is even, the
affine part of `window` cancels, and the Taylor bound of `window` gives
`abs_gram_le_far : |gram| ≤ 16 Λ R⁴ / |s|³`.
-/

open MeasureTheory

noncomputable def autocorr (a R τ : ℝ) : ℝ := ∫ u, hp a R u * hp a R (u + τ)

theorem tube_measurable (a R : ℝ) (l : EuclideanSpace ℝ (Fin 2)) :
    Measurable (tube a R l) := by
  unfold tube
  exact (hp_measurable a R).comp (by fun_prop)

theorem abs_window_le (t : ℝ) : |window t| ≤ 1 := by
  rw [abs_of_nonneg (window_nonneg _)]; exact window_le_one _

theorem gram_integrand_integrable {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R)
    (l l' : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y : ℝ × ℝ => window y.1 * (tube a R l y * tube a R l' y)) := by
  apply integrable_of_bounded_box (B := 1) (N₁ := 3) (N₂ := 3 * |l 0| + |l 1| + R)
  · exact (window_measurable.comp measurable_fst).mul
      ((tube_measurable a R l).mul (tube_measurable a R l'))
  · intro y
    rw [abs_mul, abs_mul]
    have h1 : |tube a R l y| ≤ 1 := abs_hp_le ha haR
    have h2 : |tube a R l' y| ≤ 1 := abs_hp_le ha haR
    have h0 := abs_window_le y.1
    calc |window y.1| * (|tube a R l y| * |tube a R l' y|) ≤ 1 * (1 * 1) := by
          gcongr
      _ = 1 := by norm_num
  · intro y hy
    have hw : window y.1 ≠ 0 := left_ne_zero_of_mul hy
    have ht : tube a R l y ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hy)
    have h1 := abs_lt_of_window_ne_zero hw
    have h2 : |y.2 - l 0 * y.1 - l 1| ≤ R := abs_le_of_hp_ne_zero haR ht
    refine ⟨h1.le, ?_⟩
    have h4 : |y.2| ≤ |y.2 - l 0 * y.1 - l 1| + |l 0| * |y.1| + |l 1| := by
      calc |y.2| = |(y.2 - l 0 * y.1 - l 1) + l 0 * y.1 + l 1| := by ring_nf
        _ ≤ |y.2 - l 0 * y.1 - l 1| + |l 0 * y.1| + |l 1| := abs_add_three _ _ _
        _ = _ := by rw [abs_mul]
    have h3 : |l 0| * |y.1| ≤ |l 0| * 3 := mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
    linarith

theorem gram_eq_autocorr {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R)
    (l l' : EuclideanSpace ℝ (Fin 2)) :
    gram a R l l' = ∫ y₀, window y₀ * autocorr a R ((l 0 - l' 0) * y₀ + (l 1 - l' 1)) := by
  unfold gram
  have hint := gram_integrand_integrable ha haR l l'
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  congr 1
  funext y₀
  simp only [tube]
  rw [integral_const_mul]
  congr 1
  unfold autocorr
  rw [← integral_sub_right_eq_self (μ := volume)
    (fun u => hp a R u * hp a R (u + ((l 0 - l' 0) * y₀ + (l 1 - l' 1)))) (l 0 * y₀ + l 1)]
  congr 1
  funext y₁
  congr 2 <;> ring


theorem indicator_one_nonneg (S : Set ℝ) (t : ℝ) :
    0 ≤ S.indicator (fun _ => (1 : ℝ)) t :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem abs_autocorr_le {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) (τ : ℝ) :
    |autocorr a R τ| ≤ 2 * R := by
  unfold autocorr
  have hR : 0 ≤ R := ha.trans haR
  have h := abs_integral_le_of_le_indicator (f := fun u => hp a R u * hp a R (u + τ))
    (M := 1) hR (fun u => by
      rw [abs_mul, one_mul]
      calc |hp a R u| * |hp a R (u + τ)| ≤ (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) u * 1 :=
            mul_le_mul (abs_hp_le_indicator ha haR u) (abs_hp_le ha haR) (abs_nonneg _)
              (indicator_one_nonneg _ _)
        _ = _ := mul_one _)
  linarith

theorem autocorr_eq_zero {a R τ : ℝ} (haR : a ≤ R) (hτ : 2 * R < |τ|) :
    autocorr a R τ = 0 := by
  unfold autocorr
  have h : ∀ u, hp a R u * hp a R (u + τ) = 0 := by
    intro u
    by_cases hu : hp a R u = 0
    · rw [hu, zero_mul]
    · have h1 := abs_le_of_hp_ne_zero haR hu
      have h2 : R < |u + τ| := by
        have : |τ| ≤ |u + τ| + |u| := by
          calc |τ| = |(u + τ) - u| := by ring_nf
            _ ≤ |u + τ| + |u| := abs_sub _ _
        linarith
      rw [hp_eq_zero haR h2, mul_zero]
  simp [h]

/-- The Gram kernel vanishes unless the two strips meet over the window. -/
theorem gram_eq_zero_of_far {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R)
    {l l' : EuclideanSpace ℝ (Fin 2)}
    (h : 2 * R + 3 * |l 0 - l' 0| < |l 1 - l' 1|) : gram a R l l' = 0 := by
  rw [gram_eq_autocorr ha haR]
  have hz : ∀ y₀ : ℝ, window y₀ * autocorr a R ((l 0 - l' 0) * y₀ + (l 1 - l' 1)) = 0 := by
    intro y₀
    by_cases hw : window y₀ = 0
    · rw [hw, zero_mul]
    · have h1 := abs_lt_of_window_ne_zero hw
      have h2 : 2 * R < |(l 0 - l' 0) * y₀ + (l 1 - l' 1)| := by
        have h3 : |l 1 - l' 1| ≤ |(l 0 - l' 0) * y₀ + (l 1 - l' 1)| + |l 0 - l' 0| * |y₀| := by
          calc |l 1 - l' 1| = |((l 0 - l' 0) * y₀ + (l 1 - l' 1)) - (l 0 - l' 0) * y₀| := by
                ring_nf
            _ ≤ |(l 0 - l' 0) * y₀ + (l 1 - l' 1)| + |(l 0 - l' 0) * y₀| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        have h4 : |l 0 - l' 0| * |y₀| ≤ |l 0 - l' 0| * 3 :=
          mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
        linarith
      rw [autocorr_eq_zero haR h2, mul_zero]
  simp [hz]

/-- The trivial bound for the Gram kernel. -/
theorem abs_gram_le {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) (l l' : EuclideanSpace ℝ (Fin 2)) :
    |gram a R l l'| ≤ 12 * R := by
  rw [gram_eq_autocorr ha haR]
  have hR : 0 ≤ R := ha.trans haR
  have h := abs_integral_le_of_le_indicator
    (f := fun y₀ => window y₀ * autocorr a R ((l 0 - l' 0) * y₀ + (l 1 - l' 1)))
    (M := 2 * R) (R := 3) (by norm_num) (fun y₀ => by
      rw [abs_mul]
      by_cases hw : window y₀ = 0
      · rw [hw, abs_zero, zero_mul]
        exact mul_nonneg (by linarith) (indicator_one_nonneg _ _)
      · have h1 := abs_lt_of_window_ne_zero hw
        have hmem : y₀ ∈ Set.Icc (-3 : ℝ) 3 := abs_le.mp h1.le
        rw [Set.indicator_of_mem hmem, mul_one]
        calc |window y₀| * |autocorr a R ((l 0 - l' 0) * y₀ + (l 1 - l' 1))| ≤ 1 * (2 * R) :=
              mul_le_mul (abs_window_le _) (abs_autocorr_le ha haR _) (abs_nonneg _)
                zero_le_one
          _ = 2 * R := one_mul _)
  linarith


theorem mem_Icc_of_abs_le {t R : ℝ} (h : |t| ≤ R) : t ∈ Set.Icc (-R) R := abs_le.mp h

theorem integrable_indicator_Icc (c a b : ℝ) :
    Integrable ((Set.Icc a b).indicator (fun _ => c)) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (by simp [Real.volume_Icc]))

theorem hp_integrable (a R : ℝ) : Integrable (hp a R) := by
  have h1 := integrable_indicator_Icc 1 (-a) a
  have h2 := (integrable_indicator_Icc 1 (-R) R).const_mul (a / R)
  exact h1.sub h2

theorem integral_hp {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) : ∫ t, hp a R t = 0 := by
  have h1 := integrable_indicator_Icc 1 (-a) a
  have h2 := (integrable_indicator_Icc 1 (-R) R).const_mul (a / R)
  have e : (fun t => hp a R t) = fun t => (Set.Icc (-a) a).indicator (fun _ => (1 : ℝ)) t -
      a / R * (Set.Icc (-R) R).indicator (fun _ => (1 : ℝ)) t := rfl
  rw [e, integral_sub h1 h2, integral_const_mul, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc, setIntegral_const, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
  field_simp
  ring

theorem hp_neg (a R t : ℝ) : hp a R (-t) = hp a R t := by
  have key : ∀ c : ℝ, (-t ∈ Set.Icc (-c) c ↔ t ∈ Set.Icc (-c) c) := by
    intro c
    simp only [Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  unfold hp
  simp only [Set.indicator_apply, key]

theorem integral_mul_hp (a R : ℝ) : ∫ v, v * hp a R v = 0 := by
  have h := integral_neg_eq_self (fun v => v * hp a R v) volume
  have h2 : (fun v => -v * hp a R (-v)) = fun v => -(v * hp a R v) := by
    funext v; rw [hp_neg]; ring
  simp only [h2, integral_neg] at h
  linarith


theorem integrable_mul_hp {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) :
    Integrable (fun v => v * hp a R v) := by
  refine integrable_of_le_indicator (measurable_id.mul (hp_measurable a R)).aestronglyMeasurable
    (S := Set.Icc (-R) R) measurableSet_Icc (by simp [Real.volume_Icc]) (B := R) (fun v => ?_)
  by_cases hv : hp a R v = 0
  · rw [hv, mul_zero, abs_zero]
    exact mul_nonneg (ha.trans haR) (indicator_one_nonneg _ _)
  · have hv1 := abs_le_of_hp_ne_zero haR hv
    rw [Set.indicator_of_mem (mem_Icc_of_abs_le hv1), mul_one, abs_mul]
    calc |v| * |hp a R v| ≤ R * 1 := mul_le_mul hv1 (abs_hp_le ha haR) (abs_nonneg _)
          (ha.trans haR)
      _ = R := mul_one R

theorem integral_affine_mul_hp {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) (hR : 0 < R)
    (c₀ c₁ u : ℝ) : ∫ v, (c₀ + c₁ * (v - u)) * hp a R v = 0 := by
  have e : (fun v => (c₀ + c₁ * (v - u)) * hp a R v) =
      fun v => (c₀ - c₁ * u) * hp a R v + c₁ * (v * hp a R v) := by
    funext v; ring
  rw [e, integral_add ((hp_integrable a R).const_mul _) ((integrable_mul_hp ha haR).const_mul _),
    integral_const_mul, integral_const_mul, integral_hp ha hR, integral_mul_hp]
  ring

/-- The Gram kernel of two non-parallel lines, after Fubini and the substitution
`v = u + s y₀ + β` along the horizontal variable. -/
theorem gram_eq_formula {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R)
    {l l' : EuclideanSpace ℝ (Fin 2)} (hs : l 0 - l' 0 ≠ 0) :
    gram a R l l' = |(l 0 - l' 0)⁻¹| *
      ∫ u, hp a R u * ∫ v, window ((v - u - (l 1 - l' 1)) / (l 0 - l' 0)) * hp a R v := by
  rw [gram_eq_autocorr ha haR]
  set s := l 0 - l' 0 with hs_def
  set β := l 1 - l' 1 with hβ_def
  unfold autocorr
  have step1 : (fun y₀ => window y₀ * ∫ u, hp a R u * hp a R (u + (s * y₀ + β))) =
      fun y₀ => ∫ u, window y₀ * (hp a R u * hp a R (u + (s * y₀ + β))) := by
    funext y₀; exact (integral_const_mul _ _).symm
  rw [step1]
  have hint : Integrable (Function.uncurry fun (y₀ u : ℝ) =>
      window y₀ * (hp a R u * hp a R (u + (s * y₀ + β)))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    apply integrable_of_bounded_box (B := 1) (N₁ := 3) (N₂ := R)
    · show Measurable (fun y : ℝ × ℝ => window y.1 * (hp a R y.2 * hp a R (y.2 + (s * y.1 + β))))
      exact (window_measurable.comp measurable_fst).mul
        (((hp_measurable a R).comp measurable_snd).mul ((hp_measurable a R).comp (by fun_prop)))
    · intro y
      show |window y.1 * (hp a R y.2 * hp a R (y.2 + (s * y.1 + β)))| ≤ 1
      rw [abs_mul, abs_mul]
      calc |window y.1| * (|hp a R y.2| * |hp a R (y.2 + (s * y.1 + β))|) ≤ 1 * (1 * 1) :=
            mul_le_mul (abs_window_le _) (mul_le_mul (abs_hp_le ha haR) (abs_hp_le ha haR)
              (abs_nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = 1 := by norm_num
    · intro y hy
      change window y.1 * (hp a R y.2 * hp a R (y.2 + (s * y.1 + β))) ≠ 0 at hy
      exact ⟨(abs_lt_of_window_ne_zero (left_ne_zero_of_mul hy)).le,
        abs_le_of_hp_ne_zero haR (left_ne_zero_of_mul (right_ne_zero_of_mul hy))⟩
  rw [integral_integral_swap hint, ← integral_const_mul]
  congr 1
  funext u
  have e1 : (fun y₀ => window y₀ * (hp a R u * hp a R (u + (s * y₀ + β)))) =
      fun y₀ => hp a R u * (window y₀ * hp a R (u + (s * y₀ + β))) := by
    funext y₀; ring
  rw [e1, integral_const_mul]
  set g : ℝ → ℝ := fun z => window (z / s) * hp a R (u + (z + β)) with hg
  have e2 : (fun y₀ => window y₀ * hp a R (u + (s * y₀ + β))) = fun y₀ => g (s * y₀) := by
    funext y₀; simp only [hg]; rw [mul_div_cancel_left₀ y₀ hs]
  rw [e2, Measure.integral_comp_mul_left g s, ← integral_sub_right_eq_self g (u + β)]
  have e3 : (fun v => g (v - (u + β))) = fun v => window ((v - u - β) / s) * hp a R v := by
    funext v
    simp only [hg]
    rw [show v - (u + β) = v - u - β by ring, show u + (v - u - β + β) = v by ring]
  rw [e3, smul_eq_mul]
  ring

/-- The doubly cancelled bound for the Gram kernel of two non-parallel lines. -/
theorem abs_gram_le_far {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R) (hR : 0 < R) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x y : ℝ, |window y - window x - deriv window x * (y - x)| ≤ Λ * (y - x) ^ 2)
    {l l' : EuclideanSpace ℝ (Fin 2)} (hs : l 0 - l' 0 ≠ 0) :
    |gram a R l l'| ≤ 16 * Λ * R ^ 4 / |l 0 - l' 0| ^ 3 := by
  rw [gram_eq_formula ha haR hs]
  set s := l 0 - l' 0 with hs_def
  set β := l 1 - l' 1 with hβ_def
  set x₀ := -β / s with hx₀
  have hspos : 0 < |s| := abs_pos.mpr hs
  have hJ : ∀ u, |u| ≤ R →
      |∫ v, window ((v - u - β) / s) * hp a R v| ≤ 4 * Λ * R ^ 2 / s ^ 2 * (2 * R) := by
    intro u hu
    have hcanc := integral_affine_mul_hp ha haR hR (window x₀) (deriv window x₀ / s) u
    have hI1 : Integrable (fun v => window ((v - u - β) / s) * hp a R v) := by
      refine integrable_of_le_indicator
        ((window_measurable.comp (by fun_prop)).mul (hp_measurable a R)).aestronglyMeasurable
        measurableSet_Icc (by simp [Real.volume_Icc]) (S := Set.Icc (-R) R) (B := 1)
        (fun v => ?_)
      by_cases hv : hp a R v = 0
      · rw [hv, mul_zero, abs_zero]
        exact mul_nonneg zero_le_one (indicator_one_nonneg _ _)
      · rw [Set.indicator_of_mem (mem_Icc_of_abs_le (abs_le_of_hp_ne_zero haR hv)), mul_one, abs_mul]
        calc |window ((v - u - β) / s)| * |hp a R v| ≤ 1 * 1 :=
              mul_le_mul (abs_window_le _) (abs_hp_le ha haR) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hI2 : Integrable (fun v => (window x₀ + deriv window x₀ / s * (v - u)) * hp a R v) := by
      have h := ((hp_integrable a R).const_mul (window x₀ - deriv window x₀ / s * u)).add
        ((integrable_mul_hp ha haR).const_mul (deriv window x₀ / s))
      convert h using 1
      funext v
      simp only [Pi.add_apply]
      ring
    have e : ∫ v, window ((v - u - β) / s) * hp a R v =
        ∫ v, (window ((v - u - β) / s) - window x₀ - deriv window x₀ * ((v - u) / s)) *
          hp a R v := by
      rw [← sub_zero (∫ v, window ((v - u - β) / s) * hp a R v), ← hcanc,
        ← integral_sub hI1 hI2]
      congr 1; funext v; ring
    rw [e]
    apply abs_integral_le_of_le_indicator hR.le
    intro v
    by_cases hv : hp a R v = 0
    · rw [hv, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (indicator_one_nonneg _ _)
    · have hv1 := abs_le_of_hp_ne_zero haR hv
      rw [Set.indicator_of_mem (mem_Icc_of_abs_le hv1), mul_one, abs_mul]
      have hT := hΛ x₀ ((v - u - β) / s)
      have hdiff : (v - u - β) / s - x₀ = (v - u) / s := by
        rw [hx₀]; field_simp; ring
      rw [hdiff] at hT
      have hvu : |v - u| ≤ 2 * R := by
        calc |v - u| ≤ |v| + |u| := abs_sub _ _
          _ ≤ 2 * R := by linarith
      have hsq : ((v - u) / s) ^ 2 ≤ 4 * R ^ 2 / s ^ 2 := by
        rw [div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg s)
        have h0 := abs_nonneg (v - u)
        nlinarith [sq_abs (v - u)]
      calc |window ((v - u - β) / s) - window x₀ - deriv window x₀ * ((v - u) / s)| *
            |hp a R v| ≤ Λ * ((v - u) / s) ^ 2 * 1 :=
            mul_le_mul hT (abs_hp_le ha haR) (abs_nonneg _) (by positivity)
        _ ≤ Λ * (4 * R ^ 2 / s ^ 2) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hsq hΛ0
        _ = 4 * Λ * R ^ 2 / s ^ 2 := by ring
  have hO : |∫ u, hp a R u * ∫ v, window ((v - u - β) / s) * hp a R v| ≤
      (4 * Λ * R ^ 2 / s ^ 2 * (2 * R)) * (2 * R) := by
    apply abs_integral_le_of_le_indicator hR.le
    intro u
    by_cases hu : hp a R u = 0
    · rw [hu, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (indicator_one_nonneg _ _)
    · have hu1 := abs_le_of_hp_ne_zero haR hu
      rw [Set.indicator_of_mem (mem_Icc_of_abs_le hu1), mul_one, abs_mul]
      calc |hp a R u| * |∫ v, window ((v - u - β) / s) * hp a R v| ≤
            1 * (4 * Λ * R ^ 2 / s ^ 2 * (2 * R)) :=
            mul_le_mul (abs_hp_le ha haR) (hJ u hu1) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
  rw [abs_mul, abs_abs, abs_inv]
  calc |s|⁻¹ * |∫ u, hp a R u * ∫ v, window ((v - u - β) / s) * hp a R v| ≤
        |s|⁻¹ * ((4 * Λ * R ^ 2 / s ^ 2 * (2 * R)) * (2 * R)) :=
        mul_le_mul_of_nonneg_left hO (by positivity)
    _ = 16 * Λ * R ^ 4 / |s| ^ 3 := by
        rw [← sq_abs s]
        field_simp
        ring

theorem dist_le_abs_add_abs (l l' : EuclideanSpace ℝ (Fin 2)) :
    dist l l' ≤ |l 0 - l' 0| + |l 1 - l' 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have h : (l 0 - l' 0) ^ 2 + (l 1 - l' 1) ^ 2 ≤ (|l 0 - l' 0| + |l 1 - l' 1|) ^ 2 := by
    have h1 := abs_nonneg (l 0 - l' 0)
    have h2 := abs_nonneg (l 1 - l' 1)
    nlinarith [sq_abs (l 0 - l' 0), sq_abs (l 1 - l' 1)]
  calc Real.sqrt ((l 0 - l' 0) ^ 2 + (l 1 - l' 1) ^ 2) ≤
        Real.sqrt ((|l 0 - l' 0| + |l 1 - l' 1|) ^ 2) := Real.sqrt_le_sqrt h
    _ = |l 0 - l' 0| + |l 1 - l' 1| := Real.sqrt_sq (by positivity)

/-- The radial decay of the Gram kernel. -/
theorem gram_radial : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ a R : ℝ, 0 < a → a ≤ R →
    ∀ l l' : EuclideanSpace ℝ (Fin 2),
      |gram a R l l'| ≤ C₂ * R * (R / max R (dist l l')) ^ 3 := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := window_taylor
  refine ⟨216 * (12 + 16 * Λ), by positivity, fun a R ha haR l l' => ?_⟩
  have hR : 0 < R := ha.trans_le haR
  set s := l 0 - l' 0 with hs_def
  set β := l 1 - l' 1 with hβ_def
  by_cases hz : gram a R l l' = 0
  · rw [hz, abs_zero]; positivity
  have hβ : |β| ≤ 2 * R + 3 * |s| := by
    by_contra h
    exact hz (gram_eq_zero_of_far ha.le haR (not_le.mp h))
  have hd := dist_le_abs_add_abs l l'
  set M := max R |s| with hM
  have hMpos : 0 < M := lt_of_lt_of_le hR (le_max_left _ _)
  have hmax : max R (dist l l') ≤ 6 * M := by
    apply max_le
    · linarith [le_max_left R |s|]
    · linarith [le_max_left R |s|, le_max_right R |s|]
  have hmaxpos : 0 < max R (dist l l') := lt_of_lt_of_le hR (le_max_left _ _)
  have hratio : R / (6 * M) ≤ R / max R (dist l l') :=
    div_le_div_of_nonneg_left hR.le hmaxpos hmax
  have hcube : (R / (6 * M)) ^ 3 ≤ (R / max R (dist l l')) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hratio 3
  have hlow : 216 * (12 + 16 * Λ) * R * (R / (6 * M)) ^ 3 ≤
      216 * (12 + 16 * Λ) * R * (R / max R (dist l l')) ^ 3 :=
    mul_le_mul_of_nonneg_left hcube (by positivity)
  refine le_trans ?_ hlow
  have heq : 216 * (12 + 16 * Λ) * R * (R / (6 * M)) ^ 3 = (12 + 16 * Λ) * R * (R / M) ^ 3 := by
    field_simp
    ring
  rw [heq]
  by_cases hsR : |s| ≤ R
  · have hM' : M = R := max_eq_left hsR
    rw [hM', div_self hR.ne', one_pow, mul_one]
    have := abs_gram_le ha.le haR l l'
    nlinarith
  · have hsR' : R < |s| := not_le.mp hsR
    have hM' : M = |s| := max_eq_right hsR'.le
    have hs0 : s ≠ 0 := by
      intro h; rw [h, abs_zero] at hsR'; linarith
    have hfar := abs_gram_le_far ha.le haR hR hΛ0 hΛ hs0
    rw [hM']
    have hspos : 0 < |s| := abs_pos.mpr hs0
    have e : 16 * Λ * R ^ 4 / |s| ^ 3 = 16 * Λ * R * (R / |s|) ^ 3 := by
      field_simp
    rw [e] at hfar
    have h12 : 0 ≤ 12 * R * (R / |s|) ^ 3 := by positivity
    nlinarith

end Submission.Obl.br3_high_low_gram_decay
