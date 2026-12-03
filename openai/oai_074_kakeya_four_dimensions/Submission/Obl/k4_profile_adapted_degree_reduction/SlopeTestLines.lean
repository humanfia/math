import Submission.Obl.k4_profile_adapted_degree_reduction.EngineDefs
import Submission.Lib.K4ChartLifting.PolyAlgebra

/-!
# The steep-sheet test: values, hidden derivatives, degree and coefficients

`slopeTest r T₂ L L'' lam₀ S₀ c₀ = r - T₂ - H L - lam₀ H² - c₀` with `H = (w - L'')/S₀`.

* `slopeTest_value`: the exact decomposition of its value into the equation residual
  `r - p - c`, the potential decomposition error `p - T₂ - M L - lam₀ M²`
  (with `M = qformPoly M zc`), the intercept offset `c - c₀`, and the height error
  `θ = H - M`. `abs_slopeTest_le` and `abs_slopeTest_le_of_bounds` give the bounds.
* `eval_pderiv_last_slopeTest`, `eval_pderiv_last_pderiv_last_slopeTest`: the hidden derivative
  and curvature differ from those of `r` by `-(L + 2 lam₀ H)/S₀` and `-2 lam₀/S₀²`.
* `totalDegree_slopeTest`: total degree at most two.
* `coeffL1_slopeTest_le`: an `ℓ¹` coefficient bound.

`S₀` is any real number; the far sheet uses `-S₀`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set
open Submission.Lib.K4ChartLifting (coeffL1 coeffL1_nonneg coeffL1_add_le coeffL1_sub_le
  coeffL1_mul_le coeffL1_C coeffL1_X coeffL1_pow_le coeffL1_C_mul_le coeffL1_bind₁_le
  abs_coeff_le_coeffL1)

noncomputable section

/-! ### Values -/

/-- The value identity, with an arbitrary comparison height `m`. -/
theorem slopeTest_value_of_real (r : MvPolynomial (Fin 4) ℝ)
    (p T₂ L L'' : MvPolynomial (Fin 3) ℝ) (lam₀ S₀ c₀ c m : ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ) (slopeTest r T₂ L L'' lam₀ S₀ c₀) =
      (eval (Fin.snoc z w : Fin 4 → ℝ) r - eval z p - c) +
        (eval z p - eval z T₂ - m * eval z L - lam₀ * m ^ 2) + (c - c₀) -
        ((w - eval z L'') / S₀ - m) *
          (eval z L + lam₀ * (2 * m + ((w - eval z L'') / S₀ - m))) := by
  rw [eval_slopeTest]
  ring

/-- **The value identity.** With `ρr` the equation residual, `εd` the potential decomposition
error, `Mz = (z - zc)ᵀ M (z - zc)` and `θ = (w - L'')/S₀ - Mz`,
`P_new = ρr + εd + (c - c₀) - θ (L + lam₀ (2 Mz + θ))`. -/
theorem slopeTest_value (r : MvPolynomial (Fin 4) ℝ) (p T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (zc : Fin 3 → ℝ) (lam₀ S₀ c₀ c : ℝ)
    (z : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ) (slopeTest r T₂ L L'' lam₀ S₀ c₀) =
      (eval (Fin.snoc z w : Fin 4 → ℝ) r - eval z p - c) +
        (eval z p - eval z T₂ - eval z (qformPoly M zc) * eval z L -
          lam₀ * eval z (qformPoly M zc) ^ 2) + (c - c₀) -
        ((w - eval z L'') / S₀ - eval z (qformPoly M zc)) *
          (eval z L + lam₀ * (2 * eval z (qformPoly M zc) +
            ((w - eval z L'') / S₀ - eval z (qformPoly M zc)))) :=
  slopeTest_value_of_real r p T₂ L L'' lam₀ S₀ c₀ c _ z w

/-- The value bound, with an arbitrary comparison height `m`. -/
theorem abs_slopeTest_le_of_real (r : MvPolynomial (Fin 4) ℝ)
    (p T₂ L L'' : MvPolynomial (Fin 3) ℝ) (lam₀ S₀ c₀ c m : ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    |eval (Fin.snoc z w : Fin 4 → ℝ) (slopeTest r T₂ L L'' lam₀ S₀ c₀)| ≤
      |eval (Fin.snoc z w : Fin 4 → ℝ) r - eval z p - c| +
        |eval z p - eval z T₂ - m * eval z L - lam₀ * m ^ 2| + |c - c₀| +
        |(w - eval z L'') / S₀ - m| *
          (|eval z L| + |lam₀| * (2 * |m| + |(w - eval z L'') / S₀ - m|)) := by
  rw [slopeTest_value_of_real r p T₂ L L'' lam₀ S₀ c₀ c m z w]
  set ρ := eval (Fin.snoc z w : Fin 4 → ℝ) r - eval z p - c
  set ε := eval z p - eval z T₂ - m * eval z L - lam₀ * m ^ 2
  set θ := (w - eval z L'') / S₀ - m
  set ℓ := eval z L
  have hfac : |ℓ + lam₀ * (2 * m + θ)| ≤ |ℓ| + |lam₀| * (2 * |m| + |θ|) := by
    calc |ℓ + lam₀ * (2 * m + θ)| ≤ |ℓ| + |lam₀ * (2 * m + θ)| := abs_add_le _ _
      _ = |ℓ| + |lam₀| * |2 * m + θ| := by rw [abs_mul]
      _ ≤ |ℓ| + |lam₀| * (2 * |m| + |θ|) := by
          gcongr
          calc |2 * m + θ| ≤ |2 * m| + |θ| := abs_add_le _ _
            _ = 2 * |m| + |θ| := by rw [abs_mul, abs_two]
  calc |ρ + ε + (c - c₀) - θ * (ℓ + lam₀ * (2 * m + θ))|
      ≤ |ρ + ε + (c - c₀)| + |θ * (ℓ + lam₀ * (2 * m + θ))| := abs_sub _ _
    _ ≤ |ρ| + |ε| + |c - c₀| + |θ| * (|ℓ| + |lam₀| * (2 * |m| + |θ|)) := by
        have h1 : |ρ + ε + (c - c₀)| ≤ |ρ| + |ε| + |c - c₀| := by
          calc |ρ + ε + (c - c₀)| ≤ |ρ + ε| + |c - c₀| := abs_add_le _ _
            _ ≤ |ρ| + |ε| + |c - c₀| := by gcongr; exact abs_add_le _ _
        have h2 : |θ * (ℓ + lam₀ * (2 * m + θ))| ≤ |θ| * (|ℓ| + |lam₀| * (2 * |m| + |θ|)) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
        linarith

/-- **The value bound** of the steep-sheet test. -/
theorem abs_slopeTest_le (r : MvPolynomial (Fin 4) ℝ) (p T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (zc : Fin 3 → ℝ) (lam₀ S₀ c₀ c : ℝ)
    (z : Fin 3 → ℝ) (w : ℝ) :
    |eval (Fin.snoc z w : Fin 4 → ℝ) (slopeTest r T₂ L L'' lam₀ S₀ c₀)| ≤
      |eval (Fin.snoc z w : Fin 4 → ℝ) r - eval z p - c| +
        |eval z p - eval z T₂ - eval z (qformPoly M zc) * eval z L -
          lam₀ * eval z (qformPoly M zc) ^ 2| + |c - c₀| +
        |(w - eval z L'') / S₀ - eval z (qformPoly M zc)| *
          (|eval z L| + |lam₀| * (2 * |eval z (qformPoly M zc)| +
            |(w - eval z L'') / S₀ - eval z (qformPoly M zc)|)) :=
  abs_slopeTest_le_of_real r p T₂ L L'' lam₀ S₀ c₀ c _ z w

/-- The value bound from separate bounds on the four error sources. -/
theorem abs_slopeTest_le_of_bounds (r : MvPolynomial (Fin 4) ℝ)
    (p T₂ L L'' : MvPolynomial (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (zc : Fin 3 → ℝ)
    (lam₀ S₀ c₀ c : ℝ) (z : Fin 3 → ℝ) (w : ℝ) {ρb εb W θb BL Blam BM : ℝ}
    (hρ : |eval (Fin.snoc z w : Fin 4 → ℝ) r - eval z p - c| ≤ ρb)
    (hε : |eval z p - eval z T₂ - eval z (qformPoly M zc) * eval z L -
      lam₀ * eval z (qformPoly M zc) ^ 2| ≤ εb)
    (hc : |c - c₀| ≤ W)
    (hθ : |(w - eval z L'') / S₀ - eval z (qformPoly M zc)| ≤ θb)
    (hL : |eval z L| ≤ BL) (hlam : |lam₀| ≤ Blam) (hM : |eval z (qformPoly M zc)| ≤ BM) :
    |eval (Fin.snoc z w : Fin 4 → ℝ) (slopeTest r T₂ L L'' lam₀ S₀ c₀)| ≤
      ρb + εb + W + θb * (BL + Blam * (2 * BM + θb)) := by
  refine (abs_slopeTest_le r p T₂ L L'' M zc lam₀ S₀ c₀ c z w).trans ?_
  have hθ0 : 0 ≤ θb := (abs_nonneg _).trans hθ
  have hBlam : 0 ≤ Blam := (abs_nonneg _).trans hlam
  have hinner : |eval z L| + |lam₀| * (2 * |eval z (qformPoly M zc)| +
      |(w - eval z L'') / S₀ - eval z (qformPoly M zc)|) ≤ BL + Blam * (2 * BM + θb) := by
    gcongr
  have hprod : |(w - eval z L'') / S₀ - eval z (qformPoly M zc)| *
      (|eval z L| + |lam₀| * (2 * |eval z (qformPoly M zc)| +
        |(w - eval z L'') / S₀ - eval z (qformPoly M zc)|)) ≤
        θb * (BL + Blam * (2 * BM + θb)) := by
    apply mul_le_mul hθ hinner (by positivity)
    have hBL : 0 ≤ BL := (abs_nonneg _).trans hL
    have hBM : 0 ≤ BM := (abs_nonneg _).trans hM
    positivity
  linarith

/-- **Line version.** Along a native line `t ↦ (z₀ + t d, w₀ + t w₁)`, the separate bounds at
every `t ∈ [0, 1]` give the value bound on the whole unit time interval. -/
theorem abs_slopeTest_line_le (r : MvPolynomial (Fin 4) ℝ)
    (p T₂ L L'' : MvPolynomial (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (zc : Fin 3 → ℝ)
    (lam₀ S₀ c₀ c : ℝ) (z₀ d : Fin 3 → ℝ) (w₀ w₁ : ℝ) {ρb εb W θb BL Blam BM : ℝ}
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (Fin.snoc (fun i => z₀ i + t * d i) (w₀ + t * w₁) : Fin 4 → ℝ) r -
        eval (fun i => z₀ i + t * d i) p - c| ≤ ρb)
    (hε : ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (fun i => z₀ i + t * d i) p - eval (fun i => z₀ i + t * d i) T₂ -
        eval (fun i => z₀ i + t * d i) (qformPoly M zc) * eval (fun i => z₀ i + t * d i) L -
        lam₀ * eval (fun i => z₀ i + t * d i) (qformPoly M zc) ^ 2| ≤ εb)
    (hc : |c - c₀| ≤ W)
    (hθ : ∀ t ∈ Icc (0 : ℝ) 1,
      |(w₀ + t * w₁ - eval (fun i => z₀ i + t * d i) L'') / S₀ -
        eval (fun i => z₀ i + t * d i) (qformPoly M zc)| ≤ θb)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, |eval (fun i => z₀ i + t * d i) L| ≤ BL)
    (hlam : |lam₀| ≤ Blam)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |eval (fun i => z₀ i + t * d i) (qformPoly M zc)| ≤ BM) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (Fin.snoc (fun i => z₀ i + t * d i) (w₀ + t * w₁) : Fin 4 → ℝ)
        (slopeTest r T₂ L L'' lam₀ S₀ c₀)| ≤ ρb + εb + W + θb * (BL + Blam * (2 * BM + θb)) :=
  fun t ht => abs_slopeTest_le_of_bounds r p T₂ L L'' M zc lam₀ S₀ c₀ c _ _
    (hρ t ht) (hε t ht) hc (hθ t ht) (hL t ht) hlam (hM t ht)

/-! ### Hidden derivatives -/

/-- A base polynomial does not depend on the hidden variable. -/
theorem pderiv_last_hiddenLift (P : MvPolynomial (Fin 3) ℝ) :
    pderiv (Fin.last 3) (hiddenLift P) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have h' := vars_rename (Fin.castSucc : Fin 3 → Fin 4) P h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h'
  exact (Fin.castSucc_lt_last i).ne hi

/-- The normalized height has hidden derivative `1/S₀`. -/
theorem pderiv_last_heightPoly (L'' : MvPolynomial (Fin 3) ℝ) (S₀ : ℝ) :
    pderiv (Fin.last 3) (heightPoly L'' S₀) = C S₀⁻¹ := by
  rw [heightPoly, pderiv_C_mul, map_sub, pderiv_X_self, pderiv_last_hiddenLift, sub_zero,
    mul_one]

/-- The hidden derivative of the steep-sheet test, as a polynomial. -/
theorem pderiv_last_slopeTest (r : MvPolynomial (Fin 4) ℝ) (T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (lam₀ S₀ c₀ : ℝ) :
    pderiv (Fin.last 3) (slopeTest r T₂ L L'' lam₀ S₀ c₀) =
      pderiv (Fin.last 3) r - C S₀⁻¹ * hiddenLift L -
        2 * C lam₀ * C S₀⁻¹ * heightPoly L'' S₀ := by
  have hpow : pderiv (Fin.last 3) (heightPoly L'' S₀ ^ 2) =
      2 * heightPoly L'' S₀ * C S₀⁻¹ := by
    rw [pderiv_pow, pderiv_last_heightPoly]
    norm_num
  rw [slopeTest, map_sub, map_sub, map_sub, map_sub, pderiv_mul, pderiv_C_mul, hpow,
    pderiv_C, pderiv_last_hiddenLift, pderiv_last_hiddenLift, pderiv_last_heightPoly]
  ring

/-- The hidden curvature of the steep-sheet test, as a polynomial. -/
theorem pderiv_last_pderiv_last_slopeTest (r : MvPolynomial (Fin 4) ℝ)
    (T₂ L L'' : MvPolynomial (Fin 3) ℝ) (lam₀ S₀ c₀ : ℝ) :
    pderiv (Fin.last 3) (pderiv (Fin.last 3) (slopeTest r T₂ L L'' lam₀ S₀ c₀)) =
      pderiv (Fin.last 3) (pderiv (Fin.last 3) r) - 2 * C lam₀ * C S₀⁻¹ * C S₀⁻¹ := by
  have h2 : pderiv (Fin.last 3) (2 * C lam₀ * C S₀⁻¹ : MvPolynomial (Fin 4) ℝ) = 0 := by
    have : (2 * C lam₀ * C S₀⁻¹ : MvPolynomial (Fin 4) ℝ) = C (2 * lam₀ * S₀⁻¹) := by
      rw [C_mul, C_mul, map_ofNat C]
    rw [this, pderiv_C]
  rw [pderiv_last_slopeTest, map_sub, map_sub, pderiv_C_mul, pderiv_last_hiddenLift,
    pderiv_mul, h2, pderiv_last_heightPoly]
  ring

/-- **Hidden derivative.** `∂_w P_new = ∂_w r - (L + 2 lam₀ (w - L'')/S₀)/S₀`. -/
theorem eval_pderiv_last_slopeTest (r : MvPolynomial (Fin 4) ℝ)
    (T₂ L L'' : MvPolynomial (Fin 3) ℝ) (lam₀ S₀ c₀ : ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) (slopeTest r T₂ L L'' lam₀ S₀ c₀)) =
      eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) r) -
        (eval z L + 2 * lam₀ * ((w - eval z L'') / S₀)) / S₀ := by
  rw [pderiv_last_slopeTest]
  simp only [eval_sub, eval_mul, eval_C, eval_hiddenLift, eval_heightPoly, eval_ofNat]
  ring

/-- **Hidden curvature.** `∂²_w P_new = ∂²_w r - 2 lam₀/S₀²`. -/
theorem eval_pderiv_last_pderiv_last_slopeTest (r : MvPolynomial (Fin 4) ℝ)
    (T₂ L L'' : MvPolynomial (Fin 3) ℝ) (lam₀ S₀ c₀ : ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ)
        (pderiv (Fin.last 3) (pderiv (Fin.last 3) (slopeTest r T₂ L L'' lam₀ S₀ c₀))) =
      eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) (pderiv (Fin.last 3) r)) -
        2 * lam₀ / S₀ ^ 2 := by
  rw [pderiv_last_pderiv_last_slopeTest]
  simp only [eval_sub, eval_mul, eval_C, eval_ofNat]
  ring

/-- The hidden derivative moves by at most `(BL + 2 Blam BH)/S`. -/
theorem abs_hidden_slope_sub_le (r : MvPolynomial (Fin 4) ℝ)
    (T₂ L L'' : MvPolynomial (Fin 3) ℝ) (lam₀ S₀ c₀ : ℝ) (z : Fin 3 → ℝ) (w : ℝ)
    {BL Blam BH S : ℝ} (hS : 0 < S) (hS₀ : S ≤ |S₀|) (hL : |eval z L| ≤ BL)
    (hlam : |lam₀| ≤ Blam) (hH : |(w - eval z L'') / S₀| ≤ BH) :
    |eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) (slopeTest r T₂ L L'' lam₀ S₀ c₀)) -
        eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) r)| ≤
      (BL + 2 * Blam * BH) / S := by
  rw [eval_pderiv_last_slopeTest]
  have hS₀pos : 0 < |S₀| := hS.trans_le hS₀
  have hBlam : 0 ≤ Blam := (abs_nonneg _).trans hlam
  have hBH : 0 ≤ BH := (abs_nonneg _).trans hH
  have hBL : 0 ≤ BL := (abs_nonneg _).trans hL
  have hnum : |eval z L + 2 * lam₀ * ((w - eval z L'') / S₀)| ≤ BL + 2 * Blam * BH := by
    calc |eval z L + 2 * lam₀ * ((w - eval z L'') / S₀)|
        ≤ |eval z L| + |2 * lam₀ * ((w - eval z L'') / S₀)| := abs_add_le _ _
      _ = |eval z L| + 2 * |lam₀| * |(w - eval z L'') / S₀| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ BL + 2 * Blam * BH := by
          have := mul_le_mul hlam hH (abs_nonneg _) hBlam
          nlinarith
  have hrw : eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) r) -
      (eval z L + 2 * lam₀ * ((w - eval z L'') / S₀)) / S₀ -
        eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) r) =
      -((eval z L + 2 * lam₀ * ((w - eval z L'') / S₀)) / S₀) := by ring
  rw [hrw, abs_neg, abs_div]
  calc |eval z L + 2 * lam₀ * ((w - eval z L'') / S₀)| / |S₀|
      ≤ (BL + 2 * Blam * BH) / |S₀| := div_le_div_of_nonneg_right hnum hS₀pos.le
    _ ≤ (BL + 2 * Blam * BH) / S := div_le_div_of_nonneg_left (by positivity) hS hS₀

/-- The hidden curvature moves by at most `2 Blam/S²`. -/
theorem abs_hidden_curvature_sub_le (r : MvPolynomial (Fin 4) ℝ)
    (T₂ L L'' : MvPolynomial (Fin 3) ℝ) (lam₀ S₀ c₀ : ℝ) (z : Fin 3 → ℝ) (w : ℝ)
    {Blam S : ℝ} (hS : 0 < S) (hS₀ : S ≤ |S₀|) (hlam : |lam₀| ≤ Blam) :
    |eval (Fin.snoc z w : Fin 4 → ℝ)
        (pderiv (Fin.last 3) (pderiv (Fin.last 3) (slopeTest r T₂ L L'' lam₀ S₀ c₀))) -
        eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) (pderiv (Fin.last 3) r))| ≤
      2 * Blam / S ^ 2 := by
  rw [eval_pderiv_last_pderiv_last_slopeTest]
  have hS₀pos : 0 < |S₀| := hS.trans_le hS₀
  have hBlam : 0 ≤ Blam := (abs_nonneg _).trans hlam
  have hrw : eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) (pderiv (Fin.last 3) r)) -
      2 * lam₀ / S₀ ^ 2 -
        eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) (pderiv (Fin.last 3) r)) =
      -(2 * lam₀ / S₀ ^ 2) := by ring
  rw [hrw, abs_neg, abs_div, abs_mul, abs_two, abs_pow]
  have hsq : S ^ 2 ≤ |S₀| ^ 2 := pow_le_pow_left₀ hS.le hS₀ 2
  calc 2 * |lam₀| / |S₀| ^ 2 ≤ 2 * Blam / |S₀| ^ 2 := by
        gcongr
    _ ≤ 2 * Blam / S ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq

/-! ### Degree and coefficients -/

theorem totalDegree_hiddenLift (P : MvPolynomial (Fin 3) ℝ) :
    (hiddenLift P).totalDegree ≤ P.totalDegree :=
  totalDegree_rename_le _ _

theorem totalDegree_heightPoly (L'' : MvPolynomial (Fin 3) ℝ) (S₀ : ℝ)
    (hL : L''.totalDegree ≤ 1) : (heightPoly L'' S₀).totalDegree ≤ 1 := by
  unfold heightPoly
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_hiddenLift L'').trans hL))
  rw [totalDegree_X]

/-- **Degree.** The steep-sheet test is quadratic. -/
theorem totalDegree_slopeTest (r : MvPolynomial (Fin 4) ℝ) (T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (lam₀ S₀ c₀ : ℝ) (hr : r.totalDegree ≤ 2) (hT : T₂.totalDegree ≤ 2)
    (hL : L.totalDegree ≤ 1) (hL'' : L''.totalDegree ≤ 1) :
    (slopeTest r T₂ L L'' lam₀ S₀ c₀).totalDegree ≤ 2 := by
  have hH := totalDegree_heightPoly L'' S₀ hL''
  have hHL : (heightPoly L'' S₀ * hiddenLift L).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by
      have := (totalDegree_hiddenLift L).trans hL
      omega)
  have hH2 : (C lam₀ * heightPoly L'' S₀ ^ 2).totalDegree ≤ 2 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_pow _ _).trans ?_
    omega
  unfold slopeTest
  refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
  refine (totalDegree_sub _ _).trans (max_le ?_ hH2)
  refine (totalDegree_sub _ _).trans (max_le ?_ hHL)
  exact (totalDegree_sub _ _).trans (max_le hr ((totalDegree_hiddenLift T₂).trans hT))

/-- Renaming the base variables into the native ones does not increase the `ℓ¹` norm. -/
theorem coeffL1_hiddenLift (P : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (hiddenLift P) ≤ coeffL1 P := by
  have hb : hiddenLift P =
      bind₁ (fun i : Fin 3 => (X (Fin.castSucc i) : MvPolynomial (Fin 4) ℝ)) P := by
    have h := bind₁_rename (X : Fin 4 → MvPolynomial (Fin 4) ℝ) (Fin.castSucc : Fin 3 → Fin 4) P
    rw [bind₁_X_left, AlgHom.id_apply] at h
    exact h
  rw [hb]
  have h := coeffL1_bind₁_le (fun i : Fin 3 => (X (Fin.castSucc i) : MvPolynomial (Fin 4) ℝ)) 1
    le_rfl (fun i => by rw [coeffL1_X]) P
  simpa only [one_pow, mul_one] using h

theorem coeffL1_heightPoly (L'' : MvPolynomial (Fin 3) ℝ) (S₀ : ℝ) :
    coeffL1 (heightPoly L'' S₀) ≤ |S₀|⁻¹ * (1 + coeffL1 L'') := by
  unfold heightPoly
  refine (coeffL1_C_mul_le _ _).trans ?_
  rw [abs_inv]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg _))
  refine (coeffL1_sub_le _ _).trans ?_
  rw [coeffL1_X]
  gcongr
  exact coeffL1_hiddenLift L''

/-- **Coefficients.** An `ℓ¹` bound for the steep-sheet test. -/
theorem coeffL1_slopeTest_le (r : MvPolynomial (Fin 4) ℝ) (T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (lam₀ S₀ c₀ : ℝ) :
    coeffL1 (slopeTest r T₂ L L'' lam₀ S₀ c₀) ≤
      coeffL1 r + coeffL1 T₂ + |S₀|⁻¹ * (1 + coeffL1 L'') * coeffL1 L +
        |lam₀| * (|S₀|⁻¹ * (1 + coeffL1 L'')) ^ 2 + |c₀| := by
  have hH := coeffL1_heightPoly L'' S₀
  have hH0 : 0 ≤ coeffL1 (heightPoly L'' S₀) := coeffL1_nonneg _
  have hHL : coeffL1 (heightPoly L'' S₀ * hiddenLift L) ≤
      |S₀|⁻¹ * (1 + coeffL1 L'') * coeffL1 L :=
    (coeffL1_mul_le _ _).trans
      (mul_le_mul hH (coeffL1_hiddenLift L) (coeffL1_nonneg _) (le_trans hH0 hH))
  have hH2 : coeffL1 (C lam₀ * heightPoly L'' S₀ ^ 2) ≤
      |lam₀| * (|S₀|⁻¹ * (1 + coeffL1 L'')) ^ 2 := by
    refine (coeffL1_C_mul_le _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (coeffL1_pow_le _ 2).trans (pow_le_pow_left₀ hH0 hH 2)
  have hT := coeffL1_hiddenLift T₂
  unfold slopeTest
  have e1 := coeffL1_sub_le (r - hiddenLift T₂ - heightPoly L'' S₀ * hiddenLift L -
    C lam₀ * heightPoly L'' S₀ ^ 2) (C c₀)
  have e2 := coeffL1_sub_le (r - hiddenLift T₂ - heightPoly L'' S₀ * hiddenLift L)
    (C lam₀ * heightPoly L'' S₀ ^ 2)
  have e3 := coeffL1_sub_le (r - hiddenLift T₂) (heightPoly L'' S₀ * hiddenLift L)
  have e4 := coeffL1_sub_le r (hiddenLift T₂)
  rw [coeffL1_C] at e1
  linarith

/-- **Coefficients.** Every coefficient of the steep-sheet test obeys the `ℓ¹` bound. -/
theorem abs_coeff_slopeTest_le (r : MvPolynomial (Fin 4) ℝ) (T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (lam₀ S₀ c₀ : ℝ) (e : Fin 4 →₀ ℕ) :
    |(slopeTest r T₂ L L'' lam₀ S₀ c₀).coeff e| ≤
      coeffL1 r + coeffL1 T₂ + |S₀|⁻¹ * (1 + coeffL1 L'') * coeffL1 L +
        |lam₀| * (|S₀|⁻¹ * (1 + coeffL1 L'')) ^ 2 + |c₀| :=
  (abs_coeff_le_coeffL1 _ e).trans (coeffL1_slopeTest_le r T₂ L L'' lam₀ S₀ c₀)

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
