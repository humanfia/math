import Submission.Lib.K4ScalarActualSwitching.LongRowFits

/-!
# The two sheets of a factored hidden quadratic along one line

After the global identity, along every group line the equation factors as
`F₁ F₂ ≈ 0`, where `F₁ = x - φ₂(z)` and `F₂ = a (x + φ₂(z)) + b(z)` are polynomials of degree
at most two in the line parameter, and `F₂ + a F₁ = u` is the hidden derivative. At an event
time `t₀` the hidden derivative is at least `κ⁻¹`. Then, according to which summand dominates
at `t₀`, either `F₁` or `F₂ / a` is small on the WHOLE unit block:

* `quadratic_extrapolate_of_window`: a degree-two polynomial small on a window of length `λ`
  inside `[0,1]` is at most `(48/λ)²` times as large on `[0,1]` (univariate Remez);
* `sheet_core`: a lower bound for `G` at `t₀` and a derivative bound keep `G` away from zero
  on a window, so the small product forces `H` small there, hence everywhere;
* `sheet_test_along_line`: the two cases, decided at `t₀`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open Set MeasureTheory

noncomputable section

/-- A polynomial of degree at most two that is small on a window inside `[0,1]` is small on
all of `[0,1]`, at the price `(48/λ)²`. -/
theorem quadratic_extrapolate_of_window (H : Polynomial ℝ) (hH : H.natDegree ≤ 2)
    (c ℓ ε : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hc : 0 ≤ c) (hcℓ : c + ℓ ≤ 1) (hε : 0 ≤ ε)
    (hb : ∀ t ∈ Icc c (c + ℓ), |H.eval t| ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) 1, |H.eval t| ≤ (48 / ℓ) ^ 2 * ε := by
  intro t ht
  have hS : Icc c (c + ℓ) ⊆ Icc (-1 : ℝ) 1 := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmass : ENNReal.ofReal ℓ ≤ volume (Icc c (c + ℓ)) := by
    rw [Real.volume_Icc]
    apply le_of_eq
    congr 1
    ring
  have h := Submission.Lib.K4ScalarActualSwitching.polynomial_remez_signed_interval H 2 hH
    (Icc c (c + ℓ)) hℓ hℓ1 hε hS hmass hb t ⟨by linarith [ht.1], ht.2⟩
  have hconst : (16 * (((2 : ℕ) : ℝ) + 1) / ℓ) ^ 2 = (48 / ℓ) ^ 2 := by
    norm_num
  rw [hconst] at h
  exact h

/-- The window argument. A lower bound `(2κ)⁻¹ ≤ |G t₀|` and `|G'| ≤ Dr` keep `|G| ≥ (4κ)⁻¹`
on a window of length `(2 + 4κDr)⁻¹` around `t₀`; a small product `H G` then makes `H` small
there, and the extrapolation makes it small on the whole block. -/
theorem sheet_core (G H : Polynomial ℝ) (hH : H.natDegree ≤ 2) (κ ε Dr : ℝ)
    (hκ : 0 < κ) (hε : 0 ≤ ε) (hDr : 0 ≤ Dr)
    (hprod : ∀ t ∈ Icc (0 : ℝ) 1, |H.eval t * G.eval t| ≤ ε)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hG₀ : (2 * κ)⁻¹ ≤ |G.eval t₀|)
    (hder : ∀ t ∈ Icc (0 : ℝ) 1, |G.derivative.eval t| ≤ Dr) :
    ∀ t ∈ Icc (0 : ℝ) 1, |H.eval t| ≤ 147456 * (1 + κ * Dr) ^ 2 * κ * ε := by
  set ℓ : ℝ := (2 + 4 * κ * Dr)⁻¹ with hℓdef
  have hden : 0 < 2 + 4 * κ * Dr := by positivity
  have hℓ0 : 0 < ℓ := inv_pos.mpr hden
  have hℓhalf : ℓ ≤ 1 / 2 := by
    rw [hℓdef]
    rw [inv_le_comm₀ hden (by norm_num : (0 : ℝ) < 1 / 2)]
    have : 0 ≤ 4 * κ * Dr := by positivity
    norm_num
    linarith
  have hDrℓ : Dr * ℓ ≤ (4 * κ)⁻¹ := by
    rw [hℓdef, ← div_eq_mul_inv, div_le_iff₀ hden]
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * κ)]
    nlinarith [mul_nonneg hκ.le hDr]
  -- the window
  obtain ⟨c, hc0, hc1, hnear⟩ : ∃ c : ℝ, 0 ≤ c ∧ c + ℓ ≤ 1 ∧
      ∀ t ∈ Icc c (c + ℓ), |t - t₀| ≤ ℓ := by
    by_cases ht : t₀ ≤ 1 / 2
    · refine ⟨t₀, ht₀.1, by linarith, ?_⟩
      intro t htt
      rw [abs_le]
      constructor <;> linarith [htt.1, htt.2]
    · push Not at ht
      refine ⟨t₀ - ℓ, by linarith, by linarith [ht₀.2], ?_⟩
      intro t htt
      rw [abs_le]
      constructor <;> linarith [htt.1, htt.2]
  -- the mean value inequality for `G` on the block
  have hmvt : ∀ t ∈ Icc (0 : ℝ) 1, |G.eval t - G.eval t₀| ≤ Dr * |t - t₀| := by
    intro t ht
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => G.eval s) (C := Dr)
      (s := Icc (0 : ℝ) 1) (x := t₀) (y := t)
      (fun s _ => G.differentiableAt)
      (fun s hs => by
        rw [Polynomial.deriv, Real.norm_eq_abs]
        exact hder s hs)
      (convex_Icc 0 1) ht₀ ht
    simpa only [Real.norm_eq_abs] using h
  have hwin : ∀ t ∈ Icc c (c + ℓ), |H.eval t| ≤ 4 * κ * ε := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd := hmvt t htI
    have hclose : Dr * |t - t₀| ≤ (4 * κ)⁻¹ :=
      (mul_le_mul_of_nonneg_left (hnear t ht) hDr).trans hDrℓ
    have hGlow : (4 * κ)⁻¹ ≤ |G.eval t| := by
      have htri : |G.eval t₀| ≤ |G.eval t| + |G.eval t - G.eval t₀| := by
        have := abs_sub_abs_le_abs_sub (G.eval t₀) (G.eval t)
        rw [abs_sub_comm (G.eval t₀) (G.eval t)] at this
        linarith
      have h2 : (2 * κ)⁻¹ = (4 * κ)⁻¹ + (4 * κ)⁻¹ := by
        field_simp
        ring
      linarith
    have hpos : 0 < |G.eval t| := lt_of_lt_of_le (by positivity) hGlow
    have hp := hprod t htI
    rw [abs_mul] at hp
    have hHle : |H.eval t| ≤ ε / |G.eval t| := by
      rw [le_div_iff₀ hpos]
      exact hp
    calc |H.eval t| ≤ ε / |G.eval t| := hHle
      _ ≤ ε / (4 * κ)⁻¹ := div_le_div_of_nonneg_left hε (by positivity) hGlow
      _ = 4 * κ * ε := by
        rw [div_inv_eq_mul]
        ring
  have hext := quadratic_extrapolate_of_window H hH c ℓ (4 * κ * ε) hℓ0
    (by linarith) hc0 hc1 (by positivity) hwin
  intro t ht
  refine (hext t ht).trans ?_
  -- numerics: (48/ℓ)² · 4κε ≤ 147456 (1 + κDr)² κ ε
  have hinv : 48 / ℓ = 48 * (2 + 4 * κ * Dr) := by
    rw [hℓdef, div_inv_eq_mul]
  rw [hinv]
  have hbase : 48 * (2 + 4 * κ * Dr) ≤ 192 * (1 + κ * Dr) := by
    nlinarith [mul_nonneg hκ.le hDr]
  have hsq : (48 * (2 + 4 * κ * Dr)) ^ 2 ≤ (192 * (1 + κ * Dr)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbase 2
  have hκε : 0 ≤ 4 * κ * ε := by positivity
  calc (48 * (2 + 4 * κ * Dr)) ^ 2 * (4 * κ * ε)
      ≤ (192 * (1 + κ * Dr)) ^ 2 * (4 * κ * ε) := mul_le_mul_of_nonneg_right hsq hκε
    _ = 147456 * (1 + κ * Dr) ^ 2 * κ * ε := by ring

/-- **The two sheets along one line.** Write `F₁ = x - φ₂(z)` and `F₂ = a (x + φ₂(z)) + b(z)`
along the line, so that `F₂ + a F₁` is the hidden derivative. If the product is at most `η` on
the block, the hidden derivative is at least `κ⁻¹` at the event time `t₀`, and both summands
have derivative at most `Dr`, then:
* if `|a F₁(t₀)| ≤ |F₂(t₀)|`, the first sheet test `F₁` is small on the whole block;
* otherwise `a ≠ 0` and the second sheet test `F₂ / a` is small on the whole block. -/
theorem sheet_test_along_line (a : ℝ) (F₁ F₂ : Polynomial ℝ)
    (hF₁ : F₁.natDegree ≤ 2) (hF₂ : F₂.natDegree ≤ 2)
    (κ η Dr : ℝ) (hκ : 0 < κ) (hη : 0 ≤ η) (hDr : 0 ≤ Dr)
    (hprod : ∀ t ∈ Icc (0 : ℝ) 1, |F₁.eval t * F₂.eval t| ≤ η)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hu : κ⁻¹ ≤ |F₂.eval t₀ + a * F₁.eval t₀|)
    (hder : ∀ t ∈ Icc (0 : ℝ) 1,
      |F₂.derivative.eval t| ≤ Dr ∧ |a * F₁.derivative.eval t| ≤ Dr) :
    (|a * F₁.eval t₀| ≤ |F₂.eval t₀| →
      ∀ t ∈ Icc (0 : ℝ) 1, |F₁.eval t| ≤ 147456 * (1 + κ * Dr) ^ 2 * κ * η) ∧
    (|F₂.eval t₀| < |a * F₁.eval t₀| → a ≠ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |F₂.eval t / a| ≤ 147456 * (1 + κ * Dr) ^ 2 * κ * η) := by
  have htri : |F₂.eval t₀ + a * F₁.eval t₀| ≤ |F₂.eval t₀| + |a * F₁.eval t₀| :=
    abs_add_le _ _
  have hhalf : (2 * κ)⁻¹ = κ⁻¹ / 2 := by
    rw [mul_inv, div_eq_mul_inv]
    ring
  constructor
  · intro hcase
    have hG₀ : (2 * κ)⁻¹ ≤ |F₂.eval t₀| := by
      rw [hhalf]
      linarith
    exact sheet_core F₂ F₁ hF₁ κ η Dr hκ hη hDr hprod t₀ ht₀ hG₀ (fun t ht => (hder t ht).1)
  · intro hcase
    have ha : a ≠ 0 := by
      rintro rfl
      simp only [zero_mul, abs_zero] at hcase
      exact absurd hcase (not_lt.mpr (abs_nonneg _))
    refine ⟨ha, ?_⟩
    have hG₀ : (2 * κ)⁻¹ ≤ |(Polynomial.C a * F₁).eval t₀| := by
      rw [Polynomial.eval_mul, Polynomial.eval_C, hhalf]
      linarith
    have hHdeg : (Polynomial.C a⁻¹ * F₂).natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hF₂
    have hprod' : ∀ t ∈ Icc (0 : ℝ) 1,
        |(Polynomial.C a⁻¹ * F₂).eval t * (Polynomial.C a * F₁).eval t| ≤ η := by
      intro t ht
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C]
      have hrw : a⁻¹ * F₂.eval t * (a * F₁.eval t) = F₁.eval t * F₂.eval t := by
        field_simp
      rw [hrw]
      exact hprod t ht
    have hder' : ∀ t ∈ Icc (0 : ℝ) 1, |(Polynomial.C a * F₁).derivative.eval t| ≤ Dr := by
      intro t ht
      rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      exact (hder t ht).2
    have h := sheet_core (Polynomial.C a * F₁) (Polynomial.C a⁻¹ * F₂) hHdeg κ η Dr hκ hη hDr
      hprod' t₀ ht₀ hG₀ hder'
    intro t ht
    have ht' := h t ht
    rw [Polynomial.eval_mul, Polynomial.eval_C] at ht'
    rwa [div_eq_inv_mul]

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
