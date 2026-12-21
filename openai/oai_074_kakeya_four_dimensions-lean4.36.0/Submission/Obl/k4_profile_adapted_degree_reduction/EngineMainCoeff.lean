import Submission.Obl.k4_profile_adapted_degree_reduction.EngineMain

/-!
# The broad engine with coefficient bounds

`engine_main_coeff` is `engine_main_disc` with a coefficient bound `Kc` of `b`, `Q₀`, `P` and of
the hidden coordinates (of the discovery events and along the window lines): the two tests then
have coefficients at most `Cm (A Kc)^Cm`.

The statements of stages III and IV do not say what the sheet and the tests are, so this file
carries copies of their proofs with the needed extra conclusions:

* `emc_es_main`, `emc_sheets`: `es_main` and `engine_sheets_steep` (copied from
  `EngineSheets.lean`), which also say that `ℓ` is the tangent shear at the event and bound `φ₂`
  on the box by the sheared hidden constant (`emc_sheet_size`: the branch `-2G/(B + σ√disc)` on
  the frame cube, and growth);
* `emc_tests`: `engine_tests` (copied from `EngineTests.lean`), which also bounds the
  coefficient norms of the two tests, the far one through `|a⁻¹|`, and says that the far test is
  only used on lines where `|a F₁(tev)| > (2A)⁻¹`;
* `emc_graph_tests`: the same for `em_graph_tests`.

The coefficient norm `coeffL1` (`Submission.Lib.K4ChartLifting`) bounds the coefficients; it is
controlled on the box by `exists_coeffL1_bound_on_unit_cube` (`K4QuadraticSheetCore`). Since on a
far-sheet line `|a| |F₁(tev)| > (2A)⁻¹` with `|F₁(tev)| ≤ Kc + |ℓ + φ₂|`, either `|a⁻¹|` is
bounded by a power of `A Kc`, or no line needs the far test and it is replaced by the near one.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MvPolynomial Set MeasureTheory
open Submission.Lib.K4CubicTests
open Submission.Lib.K4ChartLifting (coeffL1 coeffL1_nonneg coeffL1_add_le coeffL1_sub_le
  coeffL1_neg coeffL1_mul_le coeffL1_C coeffL1_X coeffL1_C_mul_le coeffL1_pow_le coeffL1_sum_le
  coeffL1_bind₁_le coeffL1_le_of_coeff_le abs_coeff_le_coeffL1)

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

/-! ### Coefficient norms of the engine's polynomials -/

theorem emc_coeffL1_hiddenLift (p : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (hiddenLift p) ≤ coeffL1 p := by
  have h : hiddenLift p = bind₁ (fun i => (X (Fin.castSucc i) : MvPolynomial (Fin 4) ℝ)) p := by
    unfold hiddenLift
    calc rename Fin.castSucc p = bind₁ X (rename Fin.castSucc p) := by
          rw [bind₁_X_left, AlgHom.id_apply]
      _ = bind₁ (X ∘ Fin.castSucc) p := bind₁_rename X Fin.castSucc p
  rw [h]
  refine (coeffL1_bind₁_le _ 1 le_rfl (fun i => by rw [coeffL1_X]) p).trans ?_
  rw [one_pow, mul_one]

theorem emc_abs_eval_le_coeffL1 (p : MvPolynomial (Fin 3) ℝ) {z : Fin 3 → ℝ}
    (hz : z ∈ Icc (0 : Fin 3 → ℝ) 1) : |eval z p| ≤ coeffL1 p :=
  Submission.Lib.K4QuadraticSheetCore.abs_eval_le_coeffL1 p z fun i => abs_le.mpr
    ⟨by have := hz.1 i; simp only [Pi.zero_apply] at this; linarith,
      by have := hz.2 i; simpa using this⟩

theorem emc_coeffL1_graphTest (Φ : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (et_graphTest Φ) ≤ 1 + coeffL1 Φ := by
  unfold et_graphTest
  refine (coeffL1_sub_le _ _).trans ?_
  rw [coeffL1_X]
  linarith [emc_coeffL1_hiddenLift Φ]

theorem emc_coeffL1_shearB (a : ℝ) (b ℓ : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (shearB a b ℓ) ≤ coeffL1 b + 2 * |a| * coeffL1 ℓ := by
  unfold shearB
  refine (coeffL1_add_le _ _).trans ?_
  have h := coeffL1_C_mul_le (2 * a) ℓ
  rw [abs_mul, abs_two] at h
  linarith

theorem emc_coeffL1_quadPoly (a : ℝ) (b Q₀ : MvPolynomial (Fin 3) ℝ) :
    coeffL1 (quadPoly a b Q₀) ≤ |a| + coeffL1 b + coeffL1 Q₀ := by
  unfold quadPoly
  have h1 := coeffL1_add_le (C a * X (Fin.last 3) ^ 2 + hiddenLift b * X (Fin.last 3))
    (hiddenLift Q₀)
  have h2 := coeffL1_add_le (C a * X (Fin.last 3) ^ 2 : MvPolynomial (Fin 4) ℝ)
    (hiddenLift b * X (Fin.last 3))
  have h3 : coeffL1 (C a * X (Fin.last 3) ^ 2 : MvPolynomial (Fin 4) ℝ) ≤ |a| := by
    refine (coeffL1_C_mul_le _ _).trans ?_
    have := (coeffL1_pow_le (X (Fin.last 3) : MvPolynomial (Fin 4) ℝ) 2)
    rw [coeffL1_X, one_pow] at this
    nlinarith [abs_nonneg a]
  have h4 : coeffL1 (hiddenLift b * X (Fin.last 3)) ≤ coeffL1 b := by
    refine (coeffL1_mul_le _ _).trans ?_
    rw [coeffL1_X, mul_one]
    exact emc_coeffL1_hiddenLift b
  linarith [emc_coeffL1_hiddenLift Q₀]

theorem emc_coeffL1_heightPoly (L'' : MvPolynomial (Fin 3) ℝ) (S₀ : ℝ) :
    coeffL1 (heightPoly L'' S₀) ≤ |S₀⁻¹| * (1 + coeffL1 L'') := by
  unfold heightPoly
  refine (coeffL1_C_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine (coeffL1_sub_le _ _).trans ?_
  rw [coeffL1_X]
  linarith [emc_coeffL1_hiddenLift L'']

theorem emc_coeffL1_slopeTest (r : MvPolynomial (Fin 4) ℝ) (T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (lam₀ S₀ c₀ : ℝ) :
    coeffL1 (slopeTest r T₂ L L'' lam₀ S₀ c₀) ≤ coeffL1 r + coeffL1 T₂ +
      coeffL1 (heightPoly L'' S₀) * coeffL1 L + |lam₀| * coeffL1 (heightPoly L'' S₀) ^ 2 +
        |c₀| := by
  unfold slopeTest
  have h1 := coeffL1_sub_le (r - hiddenLift T₂ - heightPoly L'' S₀ * hiddenLift L -
    C lam₀ * heightPoly L'' S₀ ^ 2) (C c₀)
  have h2 := coeffL1_sub_le (r - hiddenLift T₂ - heightPoly L'' S₀ * hiddenLift L)
    (C lam₀ * heightPoly L'' S₀ ^ 2)
  have h3 := coeffL1_sub_le (r - hiddenLift T₂) (heightPoly L'' S₀ * hiddenLift L)
  have h4 := coeffL1_sub_le r (hiddenLift T₂)
  have h5 := emc_coeffL1_hiddenLift T₂
  have h6 : coeffL1 (heightPoly L'' S₀ * hiddenLift L) ≤
      coeffL1 (heightPoly L'' S₀) * coeffL1 L :=
    (coeffL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left (emc_coeffL1_hiddenLift L)
      (coeffL1_nonneg _))
  have h7 : coeffL1 (C lam₀ * heightPoly L'' S₀ ^ 2) ≤ |lam₀| * coeffL1 (heightPoly L'' S₀) ^ 2 :=
    (coeffL1_C_mul_le _ _).trans (mul_le_mul_of_nonneg_left (coeffL1_pow_le _ 2)
      (abs_nonneg _))
  have h8 : coeffL1 (C c₀ : MvPolynomial (Fin 4) ℝ) = |c₀| := coeffL1_C c₀
  linarith

theorem emc_coeffL1_affTaylor (φ : MvPolynomial (Fin 3) ℝ) (hφ : φ.totalDegree ≤ 2)
    {zc : Fin 3 → ℝ} (hzc : zc ∈ Icc (0 : Fin 3 → ℝ) 1) :
    coeffL1 (affTaylor φ zc) ≤ 13 * coeffL1 φ := by
  unfold affTaylor
  have hz1 : ∀ i, |zc i| ≤ 1 := fun i => abs_le.mpr
    ⟨by have := hzc.1 i; simp only [Pi.zero_apply] at this; linarith,
      by have := hzc.2 i; simpa using this⟩
  have hφ0 := coeffL1_nonneg φ
  have hd : ∀ i, |eval zc (pderiv i φ)| ≤ 2 * coeffL1 φ := fun i =>
    (Submission.Lib.K4QuadraticSheetCore.abs_eval_le_coeffL1 _ zc hz1).trans
      ((Submission.Lib.K4QuadraticSheetCore.coeffL1_pderiv_le φ i).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) hφ0))
  have hterm : ∀ i, coeffL1 (C (eval zc (pderiv i φ)) * (X i - C (zc i))) ≤
      2 * coeffL1 φ * 2 := by
    intro i
    refine (coeffL1_C_mul_le _ _).trans ?_
    have h1 : coeffL1 (X i - C (zc i) : MvPolynomial (Fin 3) ℝ) ≤ 2 := by
      refine (coeffL1_sub_le _ _).trans ?_
      rw [coeffL1_X, coeffL1_C]
      linarith [hz1 i]
    exact mul_le_mul (hd i) h1 (coeffL1_nonneg _) (by positivity)
  refine (coeffL1_add_le _ _).trans ?_
  rw [coeffL1_C]
  have h0 : |eval zc φ| ≤ coeffL1 φ :=
    Submission.Lib.K4QuadraticSheetCore.abs_eval_le_coeffL1 _ zc hz1
  have hsum := (coeffL1_sum_le Finset.univ
    (fun i => C (eval zc (pderiv i φ)) * (X i - C (zc i)))).trans
    (Finset.sum_le_sum fun i _ => hterm i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

theorem emc_abs_inv_mul_abs (a : ℝ) : |a⁻¹| * |a| ≤ 1 := by
  rw [← abs_mul]
  rcases eq_or_ne a 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h, abs_one]

theorem emc_far_fact {a A sl F₁v Bv : ℝ} (hsl : A⁻¹ ≤ |sl|)
    (hsum : Bv + a * F₁v = sl) (hcase : |Bv| < |a * F₁v|) : (2 * A)⁻¹ < |a * F₁v| := by
  have h2 := abs_add_le Bv (a * F₁v)
  rw [hsum] at h2
  have h3 : (2 * A)⁻¹ = A⁻¹ / 2 := by rw [mul_inv]; ring
  rw [h3]
  linarith

theorem emc_num_graph₁ {KA Bl c : ℝ} (hKA : 1 ≤ KA) (hBl : 0 ≤ Bl) (hc : c ≤ 1 + 2 * Bl) :
    c ≤ 2620 * KA * (1 + Bl) ^ 2 := by
  have h1 : 1 + 2 * Bl ≤ 2 * (1 + Bl) ^ 2 := by nlinarith
  have h2 : 2 * (1 + Bl) ^ 2 ≤ 2620 * KA * (1 + Bl) ^ 2 := by
    have : 0 ≤ (1 + Bl) ^ 2 := sq_nonneg _
    nlinarith
  linarith

theorem emc_num_graph₂ {KA Bl ai c : ℝ} (hKA : 1 ≤ KA) (hBl : 0 ≤ Bl) (hai : 0 ≤ ai)
    (hc : c ≤ 1 + 4 * Bl + ai * Bl) : c ≤ 2620 * KA * (1 + Bl) ^ 2 * (1 + ai) ^ 2 := by
  have hu : 1 ≤ (1 + Bl) * (1 + ai) := by nlinarith
  have h1 : 1 + 4 * Bl + ai * Bl ≤ 4 * ((1 + Bl) * (1 + ai)) := by nlinarith
  have h2 : (1 + Bl) * (1 + ai) ≤ ((1 + Bl) * (1 + ai)) ^ 2 := by nlinarith
  have h3 : 4 * ((1 + Bl) * (1 + ai)) ^ 2 ≤ 2620 * KA * ((1 + Bl) * (1 + ai)) ^ 2 := by
    have : 0 ≤ ((1 + Bl) * (1 + ai)) ^ 2 := sq_nonneg _
    nlinarith
  have h4 : ((1 + Bl) * (1 + ai)) ^ 2 = (1 + Bl) ^ 2 * (1 + ai) ^ 2 := by ring
  rw [h4] at h3
  nlinarith

theorem emc_num_slope {A BT Bl ai KA cr cT cL cH lam : ℝ} (hA : 1 ≤ A) (hBT : 0 ≤ BT)
    (hBl : 0 ≤ Bl) (hai : 0 ≤ ai) (hAK : A + BT ≤ 2 * KA) (hcr : cr ≤ A + 2 * Bl)
    (hcT : cT ≤ 27 * BT) (hcL : cL ≤ 8 * BT) (hcL0 : 0 ≤ cL) (hlam : |lam| ≤ BT)
    (hcH : cH ≤ 2 * (1 + 16 * Bl + ai * Bl)) (hcH0 : 0 ≤ cH) :
    cr + cT + cH * cL + |lam| * cH ^ 2 + |(0 : ℝ)| ≤ 2620 * KA * (1 + Bl) ^ 2 * (1 + ai) ^ 2 := by
  set u := (1 + Bl) * (1 + ai) with hu
  have hu1 : 1 ≤ u := by rw [hu]; nlinarith
  have hcHu : cH ≤ 32 * u := by rw [hu]; nlinarith
  have hS : 1 ≤ A + BT := by linarith
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have e1 : cr ≤ 3 * (A + BT) * u ^ 2 := by nlinarith
  have e2 : cT ≤ 27 * (A + BT) * u ^ 2 := by nlinarith
  have e3 : cH * cL ≤ 256 * (A + BT) * u ^ 2 := by
    have : cH * cL ≤ 32 * u * (8 * BT) := mul_le_mul hcHu hcL hcL0 (by positivity)
    nlinarith
  have e4 : |lam| * cH ^ 2 ≤ 1024 * (A + BT) * u ^ 2 := by
    have h1 : cH ^ 2 ≤ (32 * u) ^ 2 := pow_le_pow_left₀ hcH0 hcHu 2
    have h2 : |lam| * cH ^ 2 ≤ BT * (32 * u) ^ 2 :=
      mul_le_mul hlam h1 (sq_nonneg _) hBT
    nlinarith
  have e5 : (1310 : ℝ) * (A + BT) * u ^ 2 ≤ 2620 * KA * (1 + Bl) ^ 2 * (1 + ai) ^ 2 := by
    have h6 : u ^ 2 = (1 + Bl) ^ 2 * (1 + ai) ^ 2 := by rw [hu]; ring
    rw [h6]
    have : 0 ≤ (1 + Bl) ^ 2 * (1 + ai) ^ 2 := by positivity
    nlinarith
  simp only [abs_zero]
  linarith

/-- The local quadratic of the branch, pulled back to native coordinates, is bounded where the
frame coordinates are bounded: by the branch `-2G/(B + σ√disc)` on the frame cube and growth. -/
theorem emc_sheet_size {a : ℝ} {B G : MvPolynomial (Fin 3) ℝ} {σ : ℝ} {zc : Fin 3 → ℝ}
    {ρ m₀ δ Λ Gb : ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ} {φ₂ : MvPolynomial (Fin 3) ℝ}
    (hφ₂ : φ₂.totalDegree ≤ 2) (hloc : es_LocalOK a B G σ zc ρ P φ₂ m₀ δ) (hm₀ : 0 < m₀)
    (hm₀Λ : m₀ * Λ = 1)
    (hden : ∀ s ∈ unitCube, m₀ ≤ |eval (zmap zc ρ P s) B +
      σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G))|)
    (hG : ∀ s ∈ unitCube, |eval (zmap zc ρ P s) G| ≤ Gb) (hGb0 : 0 ≤ Gb) (hδ0 : 0 ≤ δ)
    (Rs : ℝ) (hRs : 1 ≤ Rs) (z : Fin 3 → ℝ) (hz : ∀ j, |es_sOf zc ρ Q z j| ≤ Rs) :
    |eval z (es_pullZ zc ρ Q φ₂)| ≤ growthConst 2 * Rs ^ 2 * (2 * Gb * Λ + δ) := by
  have hΛ0 : 0 ≤ Λ := by
    by_contra h
    push Not at h
    nlinarith
  have hcubeb : ∀ s ∈ unitCube, |eval s φ₂| ≤ 2 * Gb * Λ + δ := by
    intro s hs
    obtain ⟨-, -, hl⟩ := hloc s hs
    have hpos : 0 < |eval (zmap zc ρ P s) B +
        σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G))| := lt_of_lt_of_le hm₀ (hden s hs)
    have hbr : |branch a B G σ (zmap zc ρ P s)| ≤ 2 * Gb * Λ := by
      unfold branch
      rw [abs_div, div_le_iff₀ hpos]
      have h1 : |-2 * eval (zmap zc ρ P s) G| = 2 * |eval (zmap zc ρ P s) G| := by
        rw [abs_mul]; norm_num
      rw [h1]
      have h2 : 2 * Gb * Λ * m₀ ≤ 2 * Gb * Λ * |eval (zmap zc ρ P s) B +
          σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G))| :=
        mul_le_mul_of_nonneg_left (hden s hs) (by positivity)
      have h3 : 2 * Gb * Λ * m₀ = 2 * Gb := by
        rw [mul_assoc, mul_comm Λ m₀, hm₀Λ, mul_one]
      have h4 := hG s hs
      linarith
    have h' := abs_sub_abs_le_abs_sub (eval s φ₂) (branch a B G σ (zmap zc ρ P s))
    rw [abs_sub_comm] at h'
    linarith
  rw [es_eval_pullZ]
  exact abs_eval_le_of_unitCube 2 φ₂ hφ₂ _ (by positivity) hcubeb Rs hRs _ hz

theorem emc_sheet_numeric {Λ Gb R : ℝ} (hΛ : 10 ^ 10 ≤ Λ) (hg : growthConst 2 ≤ Λ)
    (hGb0 : 0 ≤ Gb) (hR : 0 ≤ R) :
    growthConst 2 * (Λ ^ 8) ^ 2 * (2 * Gb * Λ + 10 * Λ ^ 19 * R) ≤ Λ ^ 37 * (Gb + R) := by
  have hΛ1 : 1 ≤ Λ := by linarith
  have hΛ10 : (10 : ℝ) ≤ Λ := by linarith
  have hΛ19 : 2 * Λ ≤ 10 * Λ ^ 19 := by
    have : Λ ≤ Λ ^ 19 := es_le_pow_self hΛ1 (by norm_num)
    linarith
  have hin : 2 * Gb * Λ + 10 * Λ ^ 19 * R ≤ 10 * Λ ^ 19 * (Gb + R) := by
    have := mul_le_mul_of_nonneg_left hΛ19 hGb0
    linarith
  have hpos1 : 0 ≤ 2 * Gb * Λ + 10 * Λ ^ 19 * R := by positivity
  have hg0 : 0 ≤ growthConst 2 := (growthConst_pos 2).le
  calc growthConst 2 * (Λ ^ 8) ^ 2 * (2 * Gb * Λ + 10 * Λ ^ 19 * R)
      ≤ Λ * (Λ ^ 8) ^ 2 * (10 * Λ ^ 19 * (Gb + R)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hg (by positivity)) hin hpos1 (by positivity)
    _ = 10 * Λ ^ 36 * (Gb + R) := by ring
    _ ≤ Λ * Λ ^ 36 * (Gb + R) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right hΛ10 (by positivity)
    _ = Λ ^ 37 * (Gb + R) := by ring

set_option maxHeartbeats 4000000 in
/-- **Stage III with explicit constants and the size of the sheet.** `es_main` (copied from
`EngineSheets.lean`), which also says that `ℓ` is the tangent shear at the event and bounds
`φ₂` on the box by the sheared hidden constant `shearG a b g ℓ`. -/
theorem emc_es_main (q : ℕ) (hq : 3 ≤ q) :
    ∃ Kq : ℝ, 1 ≤ Kq ∧ ∀ (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
      (M : Matrix (Fin 3) (Fin 3) ℝ) (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3))
      (zc : Fin 3 → ℝ) (ξc A η R Nc W K₀ : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → g.totalDegree ≤ q → 2 ≤ A → |a| ≤ A → 0 ≤ η → 0 ≤ R → 0 ≤ W →
      M.IsSymm → qmass M = 1 →
      (∀ i, P7 i 0 = 1 ∧ ‖P7 i‖ ≤ 2 * A ∧ qform M (fun k => P7 i k) = 0) →
      (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b g)| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i, |eval z (clearedRow a b g (fun k => P7 i k))| ≤ R) →
      (∀ i, A⁻¹ ≤ zc i ∧ zc i + A⁻¹ ≤ 1) →
      |a * ξc ^ 2 + eval zc b * ξc + eval zc g| ≤ η →
      A⁻¹ ≤ |2 * a * ξc + eval zc b| →
      1 ≤ K₀ →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |eval z (clearedRow a b g e)| ≤ Nc * (∑ i, |e i|) ^ 2) →
      (∃ e : Fin 3 → ℝ, ∑ i, |e i| = 1 ∧ Nc ≤ K₀ * (|eval zc (clearedRow a b g e)| + R)) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineResidual a b g (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      16 * A ^ 3 * η ≤ 1 → |a| * R ≤ 1 →
      ∃ (ℓ φ₂ : MvPolynomial (Fin 3) ℝ) (μ : ℝ),
        ℓ.totalDegree ≤ 1 ∧ φ₂.totalDegree ≤ 2 ∧
        Nc ≤ (Kq * A) ^ (8 * max 4 q + 200) * K₀ ^ 3 * (|μ| + R) ∧
        |μ| ≤ (Kq * A) ^ (8 * max 4 q + 200) * (Nc + R + 1) ∧
        (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
          |eval z φ₂ - eval z (affTaylor φ₂ zc) - μ / 2 * eval z (qformPoly M zc)| ≤
            (Kq * A) ^ (8 * max 4 q + 200) * (η + R)) ∧
        ℓ = tangentShear b g zc ξc (2 * a * ξc + eval zc b) ∧
        (∀ Gb : ℝ, 0 ≤ Gb → (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (shearG a b g ℓ)| ≤ Gb) →
          ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z φ₂| ≤ (Kq * A) ^ 37 * (Gb + R)) ∧
        ∀ l,
          let X : ℝ → ℝ := fun t => x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ
          let F₁ : ℝ → ℝ := fun t => X t - eval (fun i => z₀ l i + t * d l i) φ₂
          let F₂ : ℝ → ℝ := fun t => a * (X t + eval (fun i => z₀ l i + t * d l i) φ₂) +
            eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ)
          (|a * F₁ (tev l)| ≤ |F₂ (tev l)| →
            ∀ t ∈ Icc (0 : ℝ) 1, |F₁ t| ≤ (Kq * A) ^ (8 * max 4 q + 200) * (η + R + W)) ∧
          (|F₂ (tev l)| < |a * F₁ (tev l)| →
            a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
              |F₂ t / a| ≤ (Kq * A) ^ (8 * max 4 q + 200) * (η + R + W)) := by
  obtain ⟨Cdc, hCdc, hdb⟩ := es_poly_bounds q
  obtain ⟨Crow, hCrow, hrb⟩ := es_poly_bounds (2 * q)
  obtain ⟨C₂, hC₂, hmarkov⟩ :=
    Submission.Lib.K4ScalarCoreTools.Simulation.Switching.exists_uniform_polynomial_derivative_constant
      2
  have hg1 := growthConst_pos (max 4 q)
  have hg2 := growthConst_pos 2
  obtain ⟨Kq, hKq⟩ : ∃ Kq : ℝ, Kq = 10 ^ 10 + 72 * (4 * Cdc + 1) + Crow + Cdc +
      growthConst (max 4 q) + growthConst 2 + C₂ := ⟨_, rfl⟩
  refine ⟨Kq, by rw [hKq]; linarith, ?_⟩
  intro a b g M P7 zc ξc A η R Nc W K₀ ι z₀ d x₀ x₁ κ tev hb hg hA ha hη hR hW hM hMmass hP7
    hdet7 hdisc hrowR hzc hres hu hK₀ hH1 hH2 hbox hlres hκ hslope hev hη' haR
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hKq10 : 10 ^ 10 ≤ Kq := by rw [hKq]; linarith
  have hKq1 : 1 ≤ Kq := by linarith
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = Kq * A := ⟨_, rfl⟩
  rw [← hΛdef]
  have hΛ : 10 ^ 10 ≤ Λ := by
    rw [hΛdef]
    calc (10 : ℝ) ^ 10 = 10 ^ 10 * 1 := by ring
      _ ≤ Kq * A := mul_le_mul hKq10 hA1 zero_le_one (by linarith)
  have hΛ0 : 0 < Λ := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have hAΛ : A ≤ Λ := by
    rw [hΛdef]
    calc A = 1 * A := by ring
      _ ≤ Kq * A := mul_le_mul_of_nonneg_right hKq1 hA0.le
  have hKqΛ : Kq ≤ Λ := by
    rw [hΛdef]
    calc Kq = Kq * 1 := by ring
      _ ≤ Kq * A := mul_le_mul_of_nonneg_left hA1 (by linarith)
  have hCdcΛ : Cdc ≤ Λ := by linarith
  have hCrowΛ : Crow ≤ Λ := by linarith
  have hC₂Λ : C₂ ≤ Λ := by linarith
  have hg1Λ : growthConst (max 4 q) ≤ Λ := by linarith
  have hg2Λ : growthConst 2 ≤ Λ := by linarith
  have hKpow : ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, c ≤ Kq → c * A ^ n ≤ Λ ^ n := by
    intro n hn c hc
    calc c * A ^ n ≤ Kq ^ n * A ^ n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hc.trans (es_le_pow_self hKq1 hn)
      _ = Λ ^ n := by rw [hΛdef, mul_pow]
  have hsqrtA : Real.sqrt A ≤ A := es_sqrt_le_self hA1
  -- the regular ball after the tangent shear
  obtain ⟨hσ, huc0, hucA, hρ0, hρA, hzcbox, hball, hBbox⟩ :=
    es_regular_setup hCdc hdb (by omega : 2 ≤ q) a b g hb hg zc ξc A η hA ha hη hη' hdisc hzc
      hres hu
  set uc : ℝ := 2 * a * ξc + eval zc b with huc
  set ℓ : MvPolynomial (Fin 3) ℝ := tangentShear b g zc ξc uc with hℓ
  set σ : ℝ := if 0 < uc then 1 else -1 with hσdef
  set ρ0 : ℝ := (A⁻¹) ^ 2 / (4 * (Cdc * A + 3 * (Cdc * A) + 1)) with hρ0def
  have hℓdeg : ℓ.totalDegree ≤ 1 := tangentShear_totalDegree b g zc ξc uc
  set B : MvPolynomial (Fin 3) ℝ := shearB a b ℓ with hBdef
  set G : MvPolynomial (Fin 3) ℝ := shearG a b g ℓ with hGdef
  have hBdeg : B.totalDegree ≤ 1 := es_shearB_degree a hb hℓdeg
  have hGdeg : G.totalDegree ≤ q := es_shearG_degree a (by omega) hb hg hℓdeg
  have hrowsh : ∀ e, clearedRow a B G e = clearedRow a b g e :=
    clearedRow_shear a b g ℓ hb hℓdeg
  have hdiscsh : disc a B G = disc a b g := disc_shear a b g ℓ
  -- the frame
  have hPcol := es_frameMat_col P7
  obtain ⟨hPent, hPdet, hPQ, hQP, hQent, α, hα, hPα⟩ :=
    es_frame hA P7 (fun i => (hP7 i).2.1) hdet7
  set P : Matrix (Fin 3) (Fin 3) ℝ := es_frameMat P7 with hPdef
  set Q : Matrix (Fin 3) (Fin 3) ℝ := P⁻¹ with hQdef
  -- the scales
  obtain ⟨m₀, hm₀def⟩ : ∃ m₀ : ℝ, m₀ = Λ⁻¹ := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (Λ ^ 4)⁻¹ := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀def⟩ : ∃ α₀ : ℝ, α₀ = (Λ ^ 8)⁻¹ := ⟨_, rfl⟩
  have hm₀ : 0 < m₀ := by rw [hm₀def]; exact inv_pos.mpr hΛ0
  have hρ : 0 < ρ := by rw [hρdef]; exact inv_pos.mpr (by positivity)
  have hα₀ : 0 < α₀ := by rw [hα₀def]; exact inv_pos.mpr (by positivity)
  have hδ : localError ρ R m₀ α₀ = 10 * Λ ^ 19 * R := by
    simp only [localError, hm₀def, hρdef, hα₀def]
    field_simp
  have h2AΛ : 2 * A ≤ Λ := by
    rw [hΛdef]; exact mul_le_mul_of_nonneg_right (by linarith) hA0.le
  have hm₀sq : m₀ ^ 2 ≤ (A⁻¹) ^ 2 / 2 := by
    have e1 : m₀ ^ 2 = (Λ ^ 2)⁻¹ := by rw [hm₀def, inv_pow]
    have e2 : (A⁻¹) ^ 2 / 2 = (2 * A ^ 2)⁻¹ := by field_simp
    rw [e1, e2]
    apply inv_anti₀ (by positivity)
    have h := pow_le_pow_left₀ (by positivity) h2AΛ 2
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
    linarith only [h, hA2]
  have hm₀A : m₀ ≤ A⁻¹ := by rw [hm₀def]; exact inv_anti₀ hA0 hAΛ
  have hρball : 18 * A * ρ ≤ ρ0 := by
    have key : 72 * A ^ 3 * (4 * Cdc * A + 1) ≤ Λ ^ 4 := by
      have h1 : 4 * Cdc * A + 1 ≤ (4 * Cdc + 1) * A := by linarith only [hA1]
      calc 72 * A ^ 3 * (4 * Cdc * A + 1) ≤ 72 * A ^ 3 * ((4 * Cdc + 1) * A) := by gcongr
        _ = 72 * (4 * Cdc + 1) * A ^ 4 := by ring
        _ ≤ Λ ^ 4 := hKpow 4 (by norm_num) _ (by linarith)
    have e1 : ρ0 = 1 / (4 * A ^ 2 * (4 * Cdc * A + 1)) := by
      rw [hρ0def]; field_simp; ring
    have e2 : 18 * A * ρ = 18 * A / Λ ^ 4 := by rw [hρdef]; field_simp
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
    have e3 : 18 * A * (4 * A ^ 2 * (4 * Cdc * A + 1)) = 72 * A ^ 3 * (4 * Cdc * A + 1) := by
      ring
    linarith
  have hρρ0 : ρ ≤ ρ0 := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 18 * A by linarith) hρ.le
    linarith only [h, hρball]
  have hcube : ∀ s ∈ unitCube, ∑ k, |zmap zc ρ P s k - zc k| ≤ ρ0 := fun s hs =>
    (es_zmap_l1 hρ.le hPent hs).trans (by linarith)
  have hball' : ∀ z : Fin 3 → ℝ, ∑ i, |z i - zc i| ≤ ρ0 →
      z ∈ Icc (0 : Fin 3 → ℝ) 1 ∧ m₀ ^ 2 ≤ eval z (disc a B G) ∧
      m₀ ≤ |eval z B + σ * Real.sqrt (eval z (disc a B G))| ∧ eval z (disc a B G) ≤ A := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hball z hz
    refine ⟨h1, hm₀sq.trans h2, hm₀A.trans h3, ?_⟩
    rw [hdiscsh]
    exact (abs_le.mp (hdisc z h1)).2
  have hzc0 : ∑ i, |zc i - zc i| ≤ ρ0 := by
    simp only [sub_self, abs_zero, Finset.sum_const_zero]
    exact hρ0.le
  have hαf : ∀ i, α₀ ≤ |α i| ∧ |α i| ≤ 1 := by
    intro i
    refine ⟨le_trans ?_ (hα i).1, (hα i).2⟩
    rw [hα₀def]
    apply inv_anti₀ (by positivity)
    calc (96 * A ^ 4) ^ 2 = 9216 * A ^ 8 := by ring
      _ ≤ Λ ^ 8 := hKpow 8 (by norm_num) _ (by linarith)
  -- the global identity on the frame parallelepiped
  obtain ⟨φ₂, hφ₂, hloc, hId, hAφ⟩ := es_global_step (q := q) a B G hBdeg hGdeg σ hσ zc P Q
    hPQ α (α₀ := α₀) (ρ := ρ) (m₀ := m₀) (R := R) (Bb := A + 2 * Cdc * A ^ 2) (Dmax := A)
    hα₀ hαf hρ hm₀
    (fun s hs => (hball' _ (hcube s hs)).2.1)
    (fun s hs => (hball' _ (hcube s hs)).2.2.2)
    (fun s hs => (hball' _ (hcube s hs)).2.2.1)
    (fun s hs i => by
      rw [hrowsh, hPcol]
      exact hrowR _ (hball' _ (hcube s hs)).1 _)
    (fun s hs => by
      rw [hrowsh, hPα, eval_clearedRow_smul_dir, abs_mul]
      have h1 := hrowR _ (hball' _ (hcube s hs)).1 3
      have hc : |((96 * A ^ 4)⁻¹) ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        apply pow_le_one₀ (by positivity)
        apply inv_le_one_of_one_le₀
        have : (1 : ℝ) ≤ A ^ 4 := one_le_pow₀ hA1
        linarith only [this]
      calc |((96 * A ^ 4)⁻¹) ^ 2| * _ ≤ 1 * R := mul_le_mul hc h1 (abs_nonneg _) zero_le_one
        _ = R := one_mul R)
    (fun s hs => hBbox _ (hball' _ (hcube s hs)).1)
  have hφz : (es_pullZ zc ρ Q φ₂).totalDegree ≤ 2 := (es_pullZ_degree zc ρ Q φ₂).trans hφ₂
  -- the second-difference tests
  obtain ⟨h₁, hh₁def⟩ : ∃ h₁ : ℝ, h₁ = (Λ ^ 8)⁻¹ := ⟨_, rfl⟩
  have hh₁ : 0 < h₁ := by rw [hh₁def]; exact inv_pos.mpr (by positivity)
  have hh₁v : ∀ v : Fin 3 → ℝ, ∑ k, |v k| ≤ 6 * A → h₁ * (16 * A ^ 3 * ∑ k, |v k|) ≤ ρ := by
    intro v hv
    have h1 : h₁ * (16 * A ^ 3 * ∑ k, |v k|) ≤ h₁ * (16 * A ^ 3 * (6 * A)) := by gcongr
    have h96 : 96 * A ^ 4 ≤ Λ ^ 4 := hKpow 4 (by norm_num) _ (by linarith)
    have h2 : h₁ * (16 * A ^ 3 * (6 * A)) ≤ ρ := by
      have e1 : h₁ * (16 * A ^ 3 * (6 * A)) = 96 * A ^ 4 / Λ ^ 8 := by
        rw [hh₁def]; field_simp; ring
      have e2 : ρ = Λ ^ 4 / Λ ^ 8 := by rw [hρdef]; field_simp
      rw [e1, e2]
      gcongr
    linarith
  have hseg : ∀ (v : Fin 3 → ℝ) (h t : ℝ), h * (16 * A ^ 3 * ∑ k, |v k|) ≤ ρ → |t| ≤ h →
      ∑ i, |(fun i => zc i + t * v i) i - zc i| ≤ ρ0 := by
    intro v h t hhv ht
    simp only [add_sub_cancel_left, abs_mul, ← Finset.mul_sum]
    have hS : 0 ≤ ∑ k, |v k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h16 : 1 ≤ 16 * A ^ 3 := by
      have : (1 : ℝ) ≤ A ^ 3 := one_le_pow₀ hA1
      linarith only [this]
    have hh0 : 0 ≤ h := (abs_nonneg t).trans ht
    calc |t| * ∑ k, |v k| ≤ h * ∑ k, |v k| := mul_le_mul_of_nonneg_right ht hS
      _ ≤ h * (16 * A ^ 3 * ∑ k, |v k|) := by
          apply mul_le_mul_of_nonneg_left _ hh0
          exact le_mul_of_one_le_left hS h16
      _ ≤ ρ := hhv
      _ ≤ ρ0 := hρρ0
  have htestgen : ∀ (v : Fin 3 → ℝ) (Rv : ℝ), ∑ k, |v k| ≤ 6 * A →
      (∀ t ∈ Icc (-h₁) h₁, |eval (fun i => zc i + t * v i) (clearedRow a b g v)| ≤ Rv) →
      |qform (hessMat (es_pullZ zc ρ Q φ₂)) v| ≤ 40 * Λ ^ 35 * R + Rv * Λ ^ 3 := by
    intro v Rv hv hrowv
    have h := es_hess_test hBdeg hσ hφ₂ hloc hρ hm₀ hPQ hQent v hh₁ (hh₁v v hv)
      (fun t ht => by rw [hrowsh]; exact hrowv t ht)
    rw [hδ] at h
    have e : (4 * (10 * Λ ^ 19 * R) + Rv / m₀ ^ 3 * h₁ ^ 2) / h₁ ^ 2 =
        40 * Λ ^ 35 * R + Rv * Λ ^ 3 := by
      rw [hm₀def, hh₁def]; field_simp; ring
    rw [e] at h
    exact h
  have hP7sum : ∀ i, ∑ k, |(fun k => P7 i k) k| ≤ 6 * A := by
    intro i
    have h := fun k => (es_coord_le (P7 i) k).trans (hP7 i).2.1
    simp only [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]
  have htest7 : ∀ i, |qform (hessMat (es_pullZ zc ρ Q φ₂)) (fun k => P7 i k)| ≤
      40 * Λ ^ 35 * R + R * Λ ^ 3 := by
    intro i
    apply htestgen _ R (hP7sum i)
    intro t ht
    have hz := hball' _ (hseg _ h₁ t (hh₁v _ (hP7sum i)) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
    exact hrowR _ hz.1 i
  -- the conic split
  have hη₁ : 0 ≤ 40 * Λ ^ 35 * R + R * Λ ^ 3 := by positivity
  obtain ⟨μ, hμ, hsplit, hqe⟩ := es_conic_step hA hη₁ (es_pullZ zc ρ Q φ₂) hφz M hM hMmass P7
    (fun i => (hP7 i).2.1) (fun i => (hP7 i).2.2) hdet7 htest7 zc
  -- the bound on `μ`
  have hNc0 : 0 ≤ Nc := by
    have := hH1 zc hzcbox (Pi.single 0 1)
    rw [es_sum_abs_single] at this
    linarith [abs_nonneg (eval zc (clearedRow a b g (Pi.single 0 1)))]
  have hT1 : ∀ c : Fin 3, |qform (hessMat (es_pullZ zc ρ Q φ₂)) (Pi.single c 1)| ≤
      40 * Λ ^ 35 * R + 4 * Nc * Λ ^ 3 := by
    intro c
    have hv : ∑ k, |(Pi.single c (1 : ℝ) : Fin 3 → ℝ) k| ≤ 6 * A := by
      rw [es_sum_abs_single]; linarith
    have h := htestgen _ Nc hv (fun t ht => by
      have hz := hball' _ (hseg _ h₁ t (hh₁v _ hv) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
      have := hH1 _ hz.1 (Pi.single c 1)
      rwa [es_sum_abs_single, one_pow, mul_one] at this)
    have : Nc * Λ ^ 3 ≤ 4 * Nc * Λ ^ 3 := by
      have : 0 ≤ Nc * Λ ^ 3 := by positivity
      linarith
    linarith
  have hT2 : ∀ c c' : Fin 3,
      |qform (hessMat (es_pullZ zc ρ Q φ₂)) (Pi.single c 1 + Pi.single c' 1)| ≤
        40 * Λ ^ 35 * R + 4 * Nc * Λ ^ 3 := by
    intro c c'
    have hv2 := es_sum_abs_single_add c c'
    have hv : ∑ k, |(Pi.single c (1 : ℝ) + Pi.single c' 1 : Fin 3 → ℝ) k| ≤ 6 * A := by
      linarith
    have h := htestgen _ (4 * Nc) hv (fun t ht => by
      have hz := hball' _ (hseg _ h₁ t (hh₁v _ hv) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
      have h1 := hH1 _ hz.1 (Pi.single c 1 + Pi.single c' 1)
      have h0 : 0 ≤ ∑ i, |(Pi.single c (1 : ℝ) + Pi.single c' 1 : Fin 3 → ℝ) i| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : (∑ i, |(Pi.single c (1 : ℝ) + Pi.single c' 1 : Fin 3 → ℝ) i|) ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ h0 hv2 2
        norm_num at this
        exact this
      calc _ ≤ Nc * (∑ i, |(Pi.single c (1 : ℝ) + Pi.single c' 1 : Fin 3 → ℝ) i|) ^ 2 := h1
        _ ≤ Nc * 4 := mul_le_mul_of_nonneg_left h2 hNc0
        _ = 4 * Nc := by ring)
    linarith
  have hqm := es_qmass_le_of_tests (hessMat (es_pullZ zc ρ Q φ₂)) (hessMat_isSymm _) hT1 hT2
  have hμb : |μ| ≤ 324 * (2 * A) ^ 8 * (14 * (40 * Λ ^ 35 * R + 4 * Nc * Λ ^ 3)) :=
    hμ.trans (mul_le_mul_of_nonneg_left hqm (by positivity))
  have hμfin : |μ| ≤ Λ ^ (8 * max 4 q + 200) * (Nc + R + 1) :=
    es_arith_mu hΛ hA0.le hAΛ hNc0 hR (by omega) hμb
  -- the curvature at the center: lower bound on `μ`
  obtain ⟨e, he1, hNce⟩ := hH2
  have hK0 : 0 < K₀ := by linarith
  obtain ⟨h₂, hh₂def⟩ : ∃ h₂ : ℝ, h₂ = (K₀ * Λ ^ 15)⁻¹ := ⟨_, rfl⟩
  have hh₂ : 0 < h₂ := by rw [hh₂def]; exact inv_pos.mpr (by positivity)
  have hh₂e : h₂ * (16 * A ^ 3 * ∑ k, |e k|) ≤ ρ := by
    rw [he1, mul_one]
    have h1 : 16 * A ^ 3 ≤ Λ ^ 3 := hKpow 3 (by norm_num) 16 (by linarith)
    have e1 : h₂ * (16 * A ^ 3) = 16 * A ^ 3 / (K₀ * Λ ^ 15) := by rw [hh₂def]; field_simp
    have e2 : ρ = 1 / Λ ^ 4 := by rw [hρdef]; field_simp
    rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc 16 * A ^ 3 * Λ ^ 4 ≤ Λ ^ 3 * Λ ^ 4 := by gcongr
      _ = Λ ^ 7 := by ring
      _ ≤ Λ ^ 15 := es_pow_mono hΛ1 (by norm_num)
      _ ≤ K₀ * Λ ^ 15 := le_mul_of_one_le_left (by positivity) hK₀
  have hz2 := hball' zc hzc0
  have hrowbox : ∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, |eval x (clearedRow a b g e)| ≤ Nc := by
    intro x hx
    have := hH1 x hx e
    rwa [he1, one_pow, mul_one] at this
  obtain ⟨hrlip, -⟩ := hrb (clearedRow a b g e) (es_row_degree a (by omega) hb hg e) Nc hNc0
    hrowbox
  obtain ⟨hdlip, -⟩ := hdb (disc a b g) (es_disc_degree a (by omega) hb hg) A hA0.le hdisc
  have hlip : ∀ t ∈ Icc (-h₂) h₂, |branchCurv a B G σ e (fun i => zc i + t * e i) -
      branchCurv a B G σ e zc| ≤ Nc * Λ ^ 11 * |t| := by
    intro t ht
    have hz1 := hball' _ (hseg e h₂ t hh₂e (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
    have hr := hrlip _ zc hz1.1 hzcbox
    have hd := hdlip _ zc hz1.1 hzcbox
    simp only [add_sub_cancel_left, abs_mul, ← Finset.mul_sum, he1, mul_one] at hr hd
    have h := es_curv_lip (a := a) (B := B) (G := G) hσ (e := e) (Dmax := A) (Nr := Nc)
      (Lr := Crow * Nc * |t|) (Ld := Cdc * A * |t|) hm₀ hz1.2.1 hz2.2.1
      hz1.2.2.2 hz2.2.2.2 (by rw [hrowsh]; exact hrowbox zc hzcbox)
      (by simp only [hrowsh]; exact hr) (by rw [hdiscsh]; exact hd)
    refine h.trans ?_
    rw [hm₀def]
    exact es_arith_lip hΛ hA0.le hAΛ hCrowΛ hCdcΛ hNc0 (abs_nonneg t)
      (Real.sqrt_nonneg A) (hsqrtA.trans hAΛ)
  have hcurv := es_curv_center hBdeg hσ hφ₂ hloc hρ hm₀ hPQ hQent e hh₂
    (by positivity : 0 ≤ Nc * Λ ^ 11) hh₂e hlip
  rw [hδ] at hcurv
  have e3 : 4 * (10 * Λ ^ 19 * R) / h₂ ^ 2 = 40 * K₀ ^ 2 * Λ ^ 49 * R := by
    rw [hh₂def]; field_simp; ring
  have e4 : Nc * Λ ^ 11 * h₂ = Nc / (K₀ * Λ ^ 4) := by
    rw [hh₂def]; field_simp
  rw [e3, e4] at hcurv
  have hrowκ : |eval zc (clearedRow a b g e)| ≤ A ^ 2 * |branchCurv a B G σ e zc| := by
    have hD0 : 0 < eval zc (disc a B G) := lt_of_lt_of_le (by positivity) hz2.2.1
    have hcb := es_cube_sqrt_abs hσ hD0.le
    have hX0 : (σ * Real.sqrt (eval zc (disc a B G))) ^ 3 ≠ 0 := by
      intro h
      rw [h, abs_zero] at hcb
      have := mul_pos hD0 (Real.sqrt_pos.mpr hD0)
      linarith only [this, hcb]
    have e5 : eval zc (clearedRow a b g e) =
        branchCurv a B G σ e zc * (σ * Real.sqrt (eval zc (disc a B G))) ^ 3 := by
      unfold branchCurv
      rw [div_mul_cancel₀ _ hX0, hrowsh]
    rw [e5, abs_mul, hcb]
    have hD : eval zc (disc a B G) ≤ A := hz2.2.2.2
    have hsD : Real.sqrt (eval zc (disc a B G)) ≤ A :=
      (Real.sqrt_le_sqrt hD).trans hsqrtA
    have h6 : eval zc (disc a B G) * Real.sqrt (eval zc (disc a B G)) ≤ A ^ 2 := by
      calc _ ≤ A * A := mul_le_mul hD hsD (Real.sqrt_nonneg _) hA0.le
        _ = A ^ 2 := by ring
    calc |branchCurv a B G σ e zc| *
          (eval zc (disc a B G) * Real.sqrt (eval zc (disc a B G))) ≤
          |branchCurv a B G σ e zc| * A ^ 2 := mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
      _ = A ^ 2 * |branchCurv a B G σ e zc| := by ring
  have hqMe : |qform M e| ≤ 1 := by
    have h1 := abs_qform_le hMmass.le e
    have hn : ‖e‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      calc |e i| ≤ ∑ j, |e j| :=
            Finset.single_le_sum (fun j _ => abs_nonneg (e j)) (Finset.mem_univ i)
        _ = 1 := he1
    have hn0 := norm_nonneg e
    calc |qform M e| ≤ ‖e‖ ^ 2 := h1
      _ ≤ 1 := pow_le_one₀ hn0 hn
  have hHe : |qform (hessMat (es_pullZ zc ρ Q φ₂)) e| ≤
      |μ| + 10 ^ 8 * (2 * A) ^ 30 * (40 * Λ ^ 35 * R + R * Λ ^ 3) := by
    have h1 := hqe e
    rw [he1, one_pow, mul_one] at h1
    have h2 : |μ * qform M e| ≤ |μ| := by
      rw [abs_mul]
      calc |μ| * |qform M e| ≤ |μ| * 1 := mul_le_mul_of_nonneg_left hqMe (abs_nonneg _)
        _ = |μ| := mul_one _
    have h3 := abs_sub_abs_le_abs_sub (qform (hessMat (es_pullZ zc ρ Q φ₂)) e) (μ * qform M e)
    linarith
  have hNcbound : Nc ≤ K₀ * (A ^ 2 * (|μ| + 10 ^ 8 * (2 * A) ^ 30 *
      (40 * Λ ^ 35 * R + R * Λ ^ 3) + 40 * K₀ ^ 2 * Λ ^ 49 * R + Nc / (K₀ * Λ ^ 4)) + R) := by
    have hκb : |branchCurv a B G σ e zc| ≤ |μ| + 10 ^ 8 * (2 * A) ^ 30 *
        (40 * Λ ^ 35 * R + R * Λ ^ 3) + 40 * K₀ ^ 2 * Λ ^ 49 * R + Nc / (K₀ * Λ ^ 4) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_left hκb (sq_nonneg A)
    calc Nc ≤ K₀ * (|eval zc (clearedRow a b g e)| + R) := hNce
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hK0.le
          linarith
  have hNcfin : Nc ≤ Λ ^ (8 * max 4 q + 200) * K₀ ^ 3 * (|μ| + R) :=
    es_arith_Nc hΛ hA0.le hAΛ hK₀ hNc0 hR (by omega) hNcbound
  -- the conic split on the box
  have hconic : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
      |eval z (es_pullZ zc ρ Q φ₂) - eval z (affTaylor (es_pullZ zc ρ Q φ₂) zc) -
        μ / 2 * eval z (qformPoly M zc)| ≤ Λ ^ (8 * max 4 q + 200) * (η + R) := by
    intro z hz
    have hS : ∑ i, |z i - zc i| ≤ 3 := by
      have h := fun i => es_box_sub_le hz hzcbox i
      simp only [Fin.sum_univ_three]
      linarith [h 0, h 1, h 2]
    have hS0 : 0 ≤ ∑ i, |z i - zc i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact (hsplit z).trans (es_arith_conic hΛ hA0.le hAΛ hR hη hS0 hS (by omega))
  -- the window lines
  have hBb0 : 0 ≤ A + 2 * Cdc * A ^ 2 := by positivity
  have hBbΛ : A + 2 * Cdc * A ^ 2 ≤ Λ ^ 2 := by
    have h1 : A ≤ A ^ 2 := es_le_pow_self hA1 (by norm_num)
    calc A + 2 * Cdc * A ^ 2 ≤ (1 + 2 * Cdc) * A ^ 2 := by linarith only [h1]
      _ ≤ Λ ^ 2 := hKpow 2 (by norm_num) _ (by linarith)
  have hRs : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ j, |es_sOf zc ρ Q z j| ≤ Λ ^ 8 := by
    intro z hz j
    have h := es_sOf_abs_le (zc := zc) hρ hQent z j
    have hS : ∑ k, |z k - zc k| ≤ 3 := by
      have h := fun i => es_box_sub_le hz hzcbox i
      simp only [Fin.sum_univ_three]
      linarith [h 0, h 1, h 2]
    have hρinv : ρ⁻¹ = Λ ^ 4 := by rw [hρdef, inv_inv]
    rw [hρinv] at h
    have h48 : 16 * A ^ 3 * 3 ≤ Λ ^ 4 := by
      have h1 : 48 * A ^ 3 ≤ Λ ^ 3 := hKpow 3 (by norm_num) 48 (by linarith)
      have h2 : Λ ^ 3 ≤ Λ ^ 4 := es_pow_mono hΛ1 (by norm_num)
      linarith
    calc |es_sOf zc ρ Q z j| ≤ Λ ^ 4 * (16 * A ^ 3 * ∑ k, |z k - zc k|) := h
      _ ≤ Λ ^ 4 * (16 * A ^ 3 * 3) := by gcongr
      _ ≤ Λ ^ 4 * Λ ^ 4 := by gcongr
      _ = Λ ^ 8 := by ring
  have hRs1 : (1 : ℝ) ≤ Λ ^ 8 := one_le_pow₀ hΛ1
  have hE := fun z (hz : z ∈ Icc (0 : Fin 3 → ℝ) 1) => hId (Λ ^ 8) hRs1 z (hRs z hz)
  have haφ := fun z (hz : z ∈ Icc (0 : Fin 3 → ℝ) 1) => hAφ (Λ ^ 8) hRs1 z (hRs z hz)
  have hδ0 : 0 ≤ localError ρ R m₀ α₀ := by rw [hδ]; positivity
  have hEb0 : 0 ≤ growthConst (max 4 q) * (Λ ^ 8) ^ (max 4 q) * (localError ρ R m₀ α₀ *
      (2 * (A + 2 * Cdc * A ^ 2) + Real.sqrt A + |a| * localError ρ R m₀ α₀)) := by
    positivity
  have hBa0 : 0 ≤ growthConst 2 * (Λ ^ 8) ^ 2 * ((A + 2 * Cdc * A ^ 2 + Real.sqrt A) / 2 +
      |a| * localError ρ R m₀ α₀) := by positivity
  have hfin := es_arith_window (Dg := max 4 q) (N := 8 * max 4 q + 200) hΛ hA0.le hAΛ hC₂.le
    hC₂Λ hg2.le hg2Λ hg1.le hg1Λ hBb0 hBbΛ (Real.sqrt_nonneg A) (hsqrtA.trans hAΛ) (abs_nonneg a)
    hR haR hη hW hδ (by omega)
  -- the size of the sheet on the box
  have hφbox : ∀ Gb : ℝ, 0 ≤ Gb →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (shearG a b g ℓ)| ≤ Gb) →
      ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (es_pullZ zc ρ Q φ₂)| ≤ Λ ^ 37 * (Gb + R) := by
    intro Gb hGb0 hGb z hz
    have h1 := emc_sheet_size hφ₂ hloc hm₀ (by rw [hm₀def]; exact inv_mul_cancel₀ hΛ0.ne')
      (fun s hs => (hball' _ (hcube s hs)).2.2.1)
      (fun s hs => hGb _ (hball' _ (hcube s hs)).1) hGb0 hδ0 (Λ ^ 8) hRs1 z (hRs z hz)
    rw [hδ] at h1
    exact h1.trans (emc_sheet_numeric hΛ hg2Λ hGb0 hR)
  refine ⟨ℓ, es_pullZ zc ρ Q φ₂, μ, hℓdeg, hφz, hNcfin, hμfin, hconic, rfl, hφbox, ?_⟩
  intro l X F₁ F₂
  have hw := es_window_line a b g ℓ (es_pullZ zc ρ Q φ₂) hb hφz hℓdeg hA hη hW hEb0 hBa0 hBb0
    hC₂ hmarkov hE haφ hBbox (z₀ l) (d l) (x₀ l) (x₁ l) (κ l) (tev l) (hbox l) (hlres l)
    (hκ l) (hslope l) (hev l)
  exact ⟨fun h t ht => (hw.1 h t ht).trans hfin,
    fun h => ⟨(hw.2 h).1, fun t ht => ((hw.2 h).2 t ht).trans hfin⟩⟩

set_option maxRecDepth 4096 in
/-- **Stage III (the steep sheets), with the size of the sheet.** `engine_sheets_steep` (copied
from `EngineSheets.lean`, on `emc_es_main`), which also says that `ℓ` is the tangent shear at the
event and bounds `φ₂` on the box by the sheared hidden constant `shearG a b g ℓ`. -/
theorem emc_sheets (q : ℕ) (hq : 3 ≤ q) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ)
      (M : Matrix (Fin 3) (Fin 3) ℝ) (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3))
      (zc : Fin 3 → ℝ) (ξc A η R Nc W K₀ : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → g.totalDegree ≤ q → 2 ≤ A → |a| ≤ A → 0 ≤ η → 0 ≤ R → 0 ≤ W →
      M.IsSymm → qmass M = 1 → (A ^ 760)⁻¹ ≤ |M.det| →
      (∀ i, P7 i 0 = 1 ∧ ‖P7 i‖ ≤ 2 * A ∧ qform M (fun k => P7 i k) = 0) →
      (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b g)| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i, |eval z (clearedRow a b g (fun k => P7 i k))| ≤ R) →
      -- the regular event, well inside the box
      (∀ i, A⁻¹ ≤ zc i ∧ zc i + A⁻¹ ≤ 1) →
      |a * ξc ^ 2 + eval zc b * ξc + eval zc g| ≤ η →
      A⁻¹ ≤ |2 * a * ξc + eval zc b| →
      -- the curvature scale `Nc`: it bounds the cleared rows on the box, and it is attained
      -- at `zc` up to the factor `K₀`
      1 ≤ K₀ →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |eval z (clearedRow a b g e)| ≤ Nc * (∑ i, |e i|) ^ 2) →
      (∃ e : Fin 3 → ℝ, ∑ i, |e i| = 1 ∧ Nc ≤ K₀ * (|eval zc (clearedRow a b g e)| + R)) →
      -- the window lines
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineResidual a b g (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      Cs * A ^ Cs * (η + |a| * R) ≤ 1 →
      ∃ (ℓ φ₂ : MvPolynomial (Fin 3) ℝ) (μ : ℝ),
        ℓ.totalDegree ≤ 1 ∧ φ₂.totalDegree ≤ 2 ∧
        Nc ≤ Cs * A ^ Cs * K₀ ^ 3 * (|μ| + R) ∧ |μ| ≤ Cs * A ^ Cs * (Nc + R + 1) ∧
        (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
          |eval z φ₂ - eval z (affTaylor φ₂ zc) - μ / 2 * eval z (qformPoly M zc)| ≤
            Cs * A ^ Cs * (η + R)) ∧
        ℓ = tangentShear b g zc ξc (2 * a * ξc + eval zc b) ∧
        (∀ Gb : ℝ, 0 ≤ Gb → (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (shearG a b g ℓ)| ≤ Gb) →
          ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z φ₂| ≤ Cs * A ^ Cs * (Gb + R)) ∧
        ∀ l,
          let X : ℝ → ℝ := fun t => x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ
          let F₁ : ℝ → ℝ := fun t => X t - eval (fun i => z₀ l i + t * d l i) φ₂
          let F₂ : ℝ → ℝ := fun t => a * (X t + eval (fun i => z₀ l i + t * d l i) φ₂) +
            eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ)
          (|a * F₁ (tev l)| ≤ |F₂ (tev l)| →
            ∀ t ∈ Icc (0 : ℝ) 1, |F₁ t| ≤ Cs * A ^ Cs * (η + R + W)) ∧
          (|F₂ (tev l)| < |a * F₁ (tev l)| →
            a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, |F₂ t / a| ≤ Cs * A ^ Cs * (η + R + W)) := by
  obtain ⟨Kq, hKq1, hmain⟩ := emc_es_main q hq
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 8 * max 4 q + 200 := ⟨_, rfl⟩
  rw [← hN] at hmain
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = Kq ^ N + N + 16 := ⟨_, rfl⟩
  have hKqN : 1 ≤ Kq ^ N := one_le_pow₀ hKq1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  refine ⟨Cs, by rw [hCs]; linarith, ?_⟩
  intro a b g M P7 zc ξc A η R Nc W K₀ ι z₀ d x₀ x₁ κ tev hb hg hA ha hη hR hW hM hMmass _hMdet
    hP7 hdet7 hdisc hrowR hzc hres hu hK₀ hH1 hH2 hbox _hdA hlres hκ hslope hev hsmall
  have hA1 : 1 ≤ A := by linarith
  have hCsN : (N : ℝ) ≤ Cs := by rw [hCs]; linarith
  have hCsK : Kq ^ N ≤ Cs := by rw [hCs]; linarith
  have hCs16 : 16 ≤ Cs := by rw [hCs]; linarith
  have hApow : ∀ n : ℕ, (n : ℝ) ≤ Cs → A ^ n ≤ A ^ Cs := by
    intro n hn
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA1 hn
  have hAC1 : 1 ≤ A ^ Cs := Real.one_le_rpow hA1 (by linarith)
  have hbig : (Kq * A) ^ N ≤ Cs * A ^ Cs := by
    rw [mul_pow]
    exact mul_le_mul hCsK (hApow N hCsN) (by positivity) (by linarith)
  have hCA1 : 1 ≤ Cs * A ^ Cs := hAC1.trans (le_mul_of_one_le_left (zero_le_one.trans hAC1) (by linarith only [hCs16]))
  have haR0 : 0 ≤ |a| * R := mul_nonneg (abs_nonneg a) hR
  have hη' : 16 * A ^ 3 * η ≤ 1 := by
    have h16 : 16 * A ^ 3 ≤ Cs * A ^ Cs :=
      mul_le_mul hCs16 (hApow 3 (by push_cast; linarith)) (by positivity) (by linarith)
    have h1 := mul_le_mul_of_nonneg_right h16 hη
    have h2 : Cs * A ^ Cs * η ≤ Cs * A ^ Cs * (η + |a| * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have haR : |a| * R ≤ 1 := by
    have h1 : |a| * R ≤ Cs * A ^ Cs * (|a| * R) := le_mul_of_one_le_left haR0 hCA1
    have h2 : Cs * A ^ Cs * (|a| * R) ≤ Cs * A ^ Cs * (η + |a| * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hzcbox : zc ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    have hAi : 0 < A⁻¹ := inv_pos.mpr (by linarith)
    constructor <;> intro i
    · show (0 : ℝ) ≤ zc i; linarith [(hzc i).1]
    · show zc i ≤ 1; linarith [(hzc i).2]
  have hNc0 : 0 ≤ Nc := by
    have := hH1 zc hzcbox (Pi.single 0 1)
    rw [es_sum_abs_single] at this
    linarith [abs_nonneg (eval zc (clearedRow a b g (Pi.single 0 1)))]
  obtain ⟨ℓ, φ₂, μ, h1, h2, h3, h4, h5, h7, h8, h6⟩ := hmain a b g M P7 zc ξc A η R Nc W K₀ z₀ d x₀ x₁ κ
    tev hb hg hA ha hη hR hW hM hMmass hP7 hdet7 hdisc hrowR hzc hres hu hK₀ hH1 hH2 hbox hlres
    hκ hslope hev hη' haR
  refine ⟨ℓ, φ₂, μ, h1, h2, ?_, ?_, ?_, h7, ?_, ?_⟩
  · have h0 : 0 ≤ K₀ ^ 3 * (|μ| + R) := by positivity
    calc Nc ≤ (Kq * A) ^ N * K₀ ^ 3 * (|μ| + R) := h3
      _ = (Kq * A) ^ N * (K₀ ^ 3 * (|μ| + R)) := by ring
      _ ≤ Cs * A ^ Cs * (K₀ ^ 3 * (|μ| + R)) := mul_le_mul_of_nonneg_right hbig h0
      _ = Cs * A ^ Cs * K₀ ^ 3 * (|μ| + R) := by ring
  · exact h4.trans (mul_le_mul_of_nonneg_right hbig (by linarith))
  · intro z hz
    exact (h5 z hz).trans (mul_le_mul_of_nonneg_right hbig (by linarith))
  · intro Gb hGb0 hGb z hz
    have h37 : (Kq * A) ^ 37 ≤ (Kq * A) ^ N := by
      apply pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hKq1 hA1)
      rw [hN]; omega
    exact (h8 Gb hGb0 hGb z hz).trans
      (mul_le_mul_of_nonneg_right (h37.trans hbig) (by linarith))
  · intro l X F₁ F₂
    have h := h6 l
    have hw : (Kq * A) ^ N * (η + R + W) ≤ Cs * A ^ Cs * (η + R + W) :=
      mul_le_mul_of_nonneg_right hbig (by linarith)
    exact ⟨fun h' t ht => (h.1 h' t ht).trans hw,
      fun h' => ⟨(h.2 h').1, fun t ht => ((h.2 h').2 t ht).trans hw⟩⟩

set_option maxHeartbeats 4000000 in
/-- **Stage IV (tests), with coefficient bounds.** `engine_tests` (copied from
`EngineTests.lean`), which also bounds the coefficient norms of the two tests (the far one
through `|a⁻¹|`) and says that the second test is only used on lines where `|a F₁(tev)|`
exceeds `(2A)⁻¹`. -/
theorem emc_tests (q : ℕ) (_hq : 3 ≤ q) :
    ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ (a : ℝ) (b Q₀ P : MvPolynomial (Fin 3) ℝ)
      (M : Matrix (Fin 3) (Fin 3) ℝ) (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3))
      (zc : Fin 3 → ℝ) (ℓ φ₂ : MvPolynomial (Fin 3) ℝ) (μ A η J E₀ E₁ W Bl : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q →
      ℓ.totalDegree ≤ 1 → φ₂.totalDegree ≤ 2 →
      2 ≤ A → |a| ≤ A → 0 ≤ η → 0 ≤ J → 0 ≤ E₀ → 0 ≤ E₁ → 0 ≤ W →
      M.IsSymm → qmass M = 1 →
      (∀ i, P7 i 0 = 1 ∧ ‖P7 i‖ ≤ 2 * A ∧ qform M (fun k => P7 i k) = 0) →
      (∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
        (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|) →
      (∀ i, A⁻¹ ≤ zc i ∧ zc i + A⁻¹ ≤ 1) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i, |eval z (cubicJet (fun k => P7 i k) P)| ≤ J) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
        |eval z φ₂ - eval z (affTaylor φ₂ zc) - μ / 2 * eval z (qformPoly M zc)| ≤ E₀ + E₁ * |μ|) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      (∀ l,
          let X : ℝ → ℝ := fun t => x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ
          let F₁ : ℝ → ℝ := fun t => X t - eval (fun i => z₀ l i + t * d l i) φ₂
          let F₂ : ℝ → ℝ := fun t => a * (X t + eval (fun i => z₀ l i + t * d l i) φ₂) +
            eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ)
          (|a * F₁ (tev l)| ≤ |F₂ (tev l)| → ∀ t ∈ Icc (0 : ℝ) 1, |F₁ t| ≤ E₀ + E₁ * |μ|) ∧
          (|F₂ (tev l)| < |a * F₁ (tev l)| → a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, |F₂ t / a| ≤ E₀ + E₁ * |μ|)) →
      Ct * A ^ Ct * (η + J + E₀ + E₁ + W) ≤ 1 →
      coeffL1 b ≤ Bl → coeffL1 Q₀ ≤ Bl → coeffL1 ℓ ≤ Bl → coeffL1 φ₂ ≤ Bl →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        coeffL1 T₁ ≤ 2620 * (Ct * A ^ Ct) * (1 + Bl) ^ 2 ∧
        coeffL1 T₂ ≤ 2620 * (Ct * A ^ Ct) * (1 + Bl) ^ 2 * (1 + |a⁻¹|) ^ 2 ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Ct * A ^ Ct * (η + J + E₀ + E₁ + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Ct * A ^ Ct ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Ct * A ^ Ct) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| ∧
            (T ≠ T₁ → (2 * A)⁻¹ < |a * (x₀ l + tev l * x₁ l -
              eval (fun i => z₀ l i + tev l * d l i) ℓ -
              eval (fun i => z₀ l i + tev l * d l i) φ₂)|) := by
  obtain ⟨Cd, N₀, hCd, hdec⟩ := exists_global_conic_decomposition q
  set Cn : ℕ := ⌈145 * Cd * 2 ^ N₀⌉₊ + 2 * N₀ + 2 with hCn
  have hCnc : 145 * Cd * 2 ^ N₀ ≤ (Cn : ℝ) := by
    have h1 : 145 * Cd * 2 ^ N₀ ≤ (⌈145 * Cd * 2 ^ N₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈145 * Cd * 2 ^ N₀⌉₊ : ℝ) ≤ (Cn : ℝ) := by
      exact_mod_cast (show ⌈145 * Cd * 2 ^ N₀⌉₊ ≤ Cn by omega)
    linarith
  have hCne : 2 * N₀ + 2 ≤ Cn := by omega
  have hCn1 : (1 : ℝ) ≤ Cn := by exact_mod_cast (show 1 ≤ Cn by omega)
  refine ⟨(Cn : ℝ), hCn1, ?_⟩
  intro a b Q₀ P M P7 zc ℓ φ₂ μ A η J E₀ E₁ W Bl ι z₀ d x₀ x₁ κ tev hb hQ₀ hPq hℓ hφ₂ hA ha hη
    hJ hE₀ hE₁ hW hMs hMm hP7 hdet hzc hPbox hjet hrel hbox hres hκ hslope htev hsheet hsmall hcb
    hcQ hcℓ hcφ
  have hBl0 : 0 ≤ Bl := (coeffL1_nonneg b).trans hcb
  -- constants
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hrp : A ^ (Cn : ℝ) = A ^ Cn := Real.rpow_natCast A Cn
  rw [hrp] at hsmall
  rw [hrp]
  set St := η + J + E₀ + E₁ + W with hSt
  have hSt0 : 0 ≤ St := by rw [hSt]; linarith
  obtain ⟨hABT, hBT2, hBTG, hG1⟩ := et_scale_facts Cd N₀ A hCd hA
  set BT := Cd * (2 * A / A⁻¹) ^ N₀ * A with hBTdef
  set G := Cd * 2 ^ N₀ * A ^ (2 * N₀ + 2) with hGdef
  set KA := (Cn : ℝ) * A ^ Cn with hKA
  have hKAG : 145 * G ≤ KA := by
    have hpowle : A ^ (2 * N₀ + 2) ≤ A ^ Cn := pow_le_pow_right₀ hA1 hCne
    have h1 : 145 * G = (145 * Cd * 2 ^ N₀) * A ^ (2 * N₀ + 2) := by rw [hGdef]; ring
    rw [h1, hKA]
    exact mul_le_mul hCnc hpowle (by positivity) (by positivity)
  have hKA1 : 1 ≤ KA := by linarith
  have hKAA : 2 * A + 1 ≤ KA := by nlinarith
  have hSt1 : St ≤ 1 := by nlinarith
  set Sstar := 144 * A * BT with hSstar
  have hSstarG : Sstar = 144 * G := by rw [hSstar, ← hABT]; ring
  have hSstar1 : 1 ≤ Sstar := by rw [hSstarG]; linarith
  -- the box and the lines
  have hzc01 : ∀ i, 0 ≤ zc i ∧ zc i ≤ 1 := by
    intro i
    have h1 := (hzc i).1
    have h2 := (hzc i).2
    have h3 : 0 < A⁻¹ := inv_pos.mpr hA0
    constructor <;> linarith
  have hzbox : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      0 ≤ z₀ l i + t * d l i ∧ z₀ l i + t * d l i ≤ 1 :=
    fun l t ht i => et_mem_box (hbox l t ht) i
  have hMline : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (fun i => z₀ l i + t * d l i) (qformPoly M zc)| ≤ 1 := by
    intro l t ht
    have := et_abs_eval_qformPoly_le M hzc01 (hzbox l t ht)
    rwa [hMm] at this
  -- the native test
  have hrdeg := et_totalDegree_quadPoly a b Q₀ hb hQ₀
  have hrval : ∀ l t, eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) :
      Fin 4 → ℝ) (quadPoly a b Q₀) - eval (fun i => z₀ l i + t * d l i) P =
      lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t := by
    intro l t
    rw [et_eval_quadPoly]
    simp only [lineResidual, eval_sub]
    ring
  have hrslope : ∀ l t, eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) :
      Fin 4 → ℝ) (pderiv (Fin.last 3) (quadPoly a b Q₀)) =
      lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t := by
    intro l t
    rw [et_eval_pderiv_quadPoly]
    simp only [lineSlope]
  have hrcurv : ∀ v : Fin 4 → ℝ,
      |eval v (pderiv (Fin.last 3) (pderiv (Fin.last 3) (quadPoly a b Q₀)))| ≤ 2 * A := by
    intro v
    rw [et_eval_pderiv_pderiv_quadPoly, abs_mul, abs_two]
    linarith
  have h2Ainv : (2 * A)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    linarith
  by_cases hreg : E₁ * |μ| ≤ Sstar * St
  · ---------------------------------------------------------------- small curvature
    have hsmallerr : E₀ + E₁ * |μ| ≤ KA * St := by
      have h1 : E₀ ≤ St := by rw [hSt]; linarith
      have h2 : Sstar * St ≤ 144 * G * St := by rw [hSstarG]
      have h3 : St + 144 * G * St ≤ KA * St := by nlinarith
      linarith
    have hcT₁ : coeffL1 (et_graphTest (ℓ + φ₂)) ≤ 2620 * KA * (1 + Bl) ^ 2 := by
      refine emc_num_graph₁ hKA1 hBl0 ((emc_coeffL1_graphTest _).trans ?_)
      have := coeffL1_add_le ℓ φ₂
      linarith
    have hcT₂ : coeffL1 (et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ))) ≤
        2620 * KA * (1 + Bl) ^ 2 * (1 + |a⁻¹|) ^ 2 := by
      refine emc_num_graph₂ hKA1 hBl0 (abs_nonneg _) ((emc_coeffL1_graphTest _).trans ?_)
      have h1 := coeffL1_add_le ℓ (-φ₂ - C a⁻¹ * shearB a b ℓ)
      have h2 := coeffL1_sub_le (-φ₂) (C a⁻¹ * shearB a b ℓ)
      have h3 := coeffL1_neg φ₂
      have h4 := coeffL1_C_mul_le a⁻¹ (shearB a b ℓ)
      have h6 : |a⁻¹| * coeffL1 (shearB a b ℓ) ≤ |a⁻¹| * (coeffL1 b + 2 * |a| * coeffL1 ℓ) :=
        mul_le_mul_of_nonneg_left (emc_coeffL1_shearB a b ℓ) (abs_nonneg _)
      have h7 : |a⁻¹| * coeffL1 b ≤ |a⁻¹| * Bl := mul_le_mul_of_nonneg_left hcb (abs_nonneg _)
      have h8 : |a⁻¹| * |a| * coeffL1 ℓ ≤ 1 * Bl :=
        mul_le_mul (emc_abs_inv_mul_abs a) hcℓ (coeffL1_nonneg _) zero_le_one
      linarith
    refine ⟨et_graphTest (ℓ + φ₂), et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)), ?_, ?_,
      hcT₁, hcT₂, ?_⟩
    · apply et_totalDegree_graphTest
      exact (totalDegree_add _ _).trans (max_le (hℓ.trans (by norm_num)) hφ₂)
    · apply et_totalDegree_graphTest
      have hsB : (shearB a b ℓ).totalDegree ≤ 1 := by
        unfold shearB
        refine (totalDegree_add _ _).trans (max_le hb ?_)
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hℓ)
      have hφ' : (-φ₂ - C a⁻¹ * shearB a b ℓ).totalDegree ≤ 2 := by
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [totalDegree_neg]; exact hφ₂
        · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)
      exact (totalDegree_add _ _).trans (max_le (hℓ.trans (by norm_num)) hφ')
    · intro l
      dsimp only
      set Xl : ℝ → ℝ := fun t => x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ
        with hXl
      set F₁ : ℝ → ℝ := fun t => Xl t - eval (fun i => z₀ l i + t * d l i) φ₂ with hF₁
      set F₂ : ℝ → ℝ := fun t => a * (Xl t + eval (fun i => z₀ l i + t * d l i) φ₂) +
        eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ) with hF₂
      have hs : (|a * F₁ (tev l)| ≤ |F₂ (tev l)| →
            ∀ t ∈ Icc (0 : ℝ) 1, |F₁ t| ≤ E₀ + E₁ * |μ|) ∧
          (|F₂ (tev l)| < |a * F₁ (tev l)| →
            a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, |F₂ t / a| ≤ E₀ + E₁ * |μ|) := hsheet l
      rcases le_or_gt |a * F₁ (tev l)| |F₂ (tev l)| with hcase | hcase
      · have hF := hs.1 hcase
        refine ⟨et_graphTest (ℓ + φ₂), Set.mem_insert _ _, fun t ht => ⟨?_, ?_, ?_⟩, ?_,
          fun h => absurd rfl h⟩
        · rw [et_eval_graphTest]
          have hx : x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) (ℓ + φ₂) = F₁ t := by
            simp only [hF₁, hXl, eval_add]
            ring
          rw [hx]
          exact (hF t ht).trans hsmallerr
        · rw [et_pderiv_graphTest, map_one, abs_one]
          exact hKA1
        · rw [et_pderiv_pderiv_graphTest, map_zero, abs_zero]
          linarith
        · rw [et_pderiv_graphTest, map_one, abs_one]
          exact h2Ainv
      · obtain ⟨ha0, hF⟩ := hs.2 hcase
        have hfar : (2 * A)⁻¹ < |a * (x₀ l + tev l * x₁ l -
            eval (fun i => z₀ l i + tev l * d l i) ℓ -
            eval (fun i => z₀ l i + tev l * d l i) φ₂)| :=
          emc_far_fact (htev l).2
            (by simp only [hF₂, hXl, lineSlope, shearB, eval_add, eval_mul, eval_C]; ring) hcase
        refine ⟨et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)),
          Set.mem_insert_of_mem _ (Set.mem_singleton _), fun t ht => ⟨?_, ?_, ?_⟩, ?_,
          fun _ => hfar⟩
        · rw [et_eval_graphTest]
          have hx : x₀ l + t * x₁ l -
              eval (fun i => z₀ l i + t * d l i) (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)) =
              F₂ t / a := by
            simp only [hF₂, hXl, eval_add, eval_sub, eval_neg, eval_mul, eval_C]
            field_simp
            ring
          rw [hx]
          exact (hF t ht).trans hsmallerr
        · rw [et_pderiv_graphTest, map_one, abs_one]
          exact hKA1
        · rw [et_pderiv_pderiv_graphTest, map_zero, abs_zero]
          linarith
        · rw [et_pderiv_graphTest, map_one, abs_one]
          exact h2Ainv
  · ---------------------------------------------------------------- large curvature
    push Not at hreg
    have hSS0 : 0 ≤ Sstar * St := mul_nonneg (by linarith) hSt0
    have hE₁pos : 0 < E₁ := by
      rcases eq_or_lt_of_le hE₁ with h | h
      · rw [← h, zero_mul] at hreg
        linarith
      · exact h
    have hE₁St : E₁ ≤ St := by rw [hSt]; linarith
    have hStpos : 0 < St := lt_of_lt_of_le hE₁pos hE₁St
    have hμbig : Sstar < |μ| := by
      by_contra hcon
      push Not at hcon
      have h1 : E₁ * |μ| ≤ St * |μ| := mul_le_mul_of_nonneg_right hE₁St (abs_nonneg _)
      have h2 : St * |μ| ≤ St * Sstar := mul_le_mul_of_nonneg_left hcon hSt0
      nlinarith
    have hμ1 : 1 ≤ |μ| := by linarith
    have hμ0 : μ ≠ 0 := by
      intro h
      rw [h, abs_zero] at hμ1
      linarith
    -- the global decomposition of the potential
    set ε := St / A with hεdef
    have hε0 : 0 < ε := div_pos hStpos hA0
    have hε1 : ε ≤ 1 := by
      rw [hεdef, div_le_one hA0]
      linarith
    have hεA : ε * A = St := by rw [hεdef]; field_simp
    have hCdA : 0 < Cd * (2 * A) := by positivity
    set h := ε / (Cd * (2 * A)) ^ N₀ with hhdef
    have hh0 : 0 < h := div_pos hε0 (pow_pos hCdA _)
    have hhε : h * (Cd * (2 * A)) ^ N₀ ≤ ε := by
      rw [hhdef, div_mul_cancel₀]
      exact (pow_pos hCdA _).ne'
    have hqf : ∀ i, |qform M (P7 i)| ≤ h := by
      intro i
      have h0 : qform M (P7 i) = 0 := (hP7 i).2.2
      rw [h0, abs_zero]
      exact hh0.le
    have hjet' : ∀ i, ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
        |eval z (cubicJet (fun k => P7 i k) P)| ≤ ε * A := by
      intro i z hz
      rw [hεA]
      refine (hjet z hz i).trans ?_
      rw [hSt]
      linarith
    obtain ⟨T₂d, Ld, lam, hT₂deg, hLdeg, hT₂c, hLc, hlam, hdecomp⟩ :=
      hdec P M P7 zc (2 * A) A⁻¹ h ε A hPq hMs (by linarith)
        (by rw [hMm, inv_le_one₀ (by positivity)]; linarith) (by rw [hMm]; linarith)
        (fun i => ⟨(hP7 i).1, (hP7 i).2.1⟩) hdet hh0 hqf (inv_pos.mpr hA0)
        (by rw [inv_le_one₀ hA0]; exact hA1) (fun i => ⟨(hzc01 i).1, (hzc i).2⟩) hA0 hPbox
        hε0 hε1 hjet' hhε
    rw [← hBTdef] at hT₂c hLc hlam hdecomp
    have hBT0 : 0 ≤ BT := by linarith
    -- per-line ingredients
    have hLline : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |eval (fun i => z₀ l i + t * d l i) Ld| ≤ 8 * BT :=
      fun l t ht => et_abs_eval_affine_le Ld hLdeg hBT0 hLc (hzbox l t ht)
    have hdecline : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |eval (fun i => z₀ l i + t * d l i) P - eval (fun i => z₀ l i + t * d l i) T₂d -
          eval (fun i => z₀ l i + t * d l i) (qformPoly M zc) *
            eval (fun i => z₀ l i + t * d l i) Ld -
          lam * eval (fun i => z₀ l i + t * d l i) (qformPoly M zc) ^ 2| ≤ BT * ε :=
      fun l t ht => hdecomp _ (hbox l t ht)
    have hρline : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
            (quadPoly a b Q₀) - eval (fun i => z₀ l i + t * d l i) P - κ l| ≤ η := by
      intro l t ht
      rw [hrval l t]
      exact hres l t ht
    -- the scale of the hidden derivative perturbation
    have hS : 0 < Sstar / 2 := by linarith
    have hSμ : Sstar / 2 ≤ |μ / 2| := by
      rw [abs_div, abs_two]
      linarith
    have hSμ' : Sstar / 2 ≤ |-(μ / 2)| := by
      rw [abs_neg]
      exact hSμ
    have hθb : 4 * St ≤ 4 := by linarith
    have hpert : (8 * BT + 2 * BT * (1 + 4 * St)) / (Sstar / 2) ≤ (4 * A)⁻¹ := by
      rw [div_le_iff₀ hS, hSstar]
      have h1 : 2 * BT * (1 + 4 * St) ≤ 2 * BT * 5 := by nlinarith
      have h2 : (4 * A)⁻¹ * (144 * A * BT / 2) = 18 * BT := by field_simp; ring
      rw [h2]
      linarith
    have hcurvpert : 2 * BT / (Sstar / 2) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), hSstar]
      have h1 : 144 * A * BT / 2 = 72 * A * BT := by ring
      rw [h1]
      nlinarith
    have hvalue : η + BT * ε + W + 4 * St * (8 * BT + BT * (2 * 1 + 4 * St)) ≤ KA * St := by
      have h1 : BT * ε ≤ BT * St := by
        apply mul_le_mul_of_nonneg_left _ hBT0
        rw [hεdef, div_le_iff₀ hA0]
        nlinarith
      have h2 : 4 * St * (8 * BT + BT * (2 * 1 + 4 * St)) ≤ 56 * BT * St := by nlinarith
      have h3 : η + W ≤ St := by rw [hSt]; linarith
      have h4 : St + 57 * BT * St ≤ KA * St := by nlinarith
      linarith
    -- the per-line sheet data
    have hsheet' : ∀ l,
        (|a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ -
            eval (fun i => z₀ l i + tev l * d l i) φ₂)| ≤
          |a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ +
            eval (fun i => z₀ l i + tev l * d l i) φ₂) +
            eval (fun i => z₀ l i + tev l * d l i) (shearB a b ℓ)| →
          ∀ t ∈ Icc (0 : ℝ) 1, |x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ -
            eval (fun i => z₀ l i + t * d l i) φ₂| ≤ E₀ + E₁ * |μ|) ∧
        (|a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ +
            eval (fun i => z₀ l i + tev l * d l i) φ₂) +
            eval (fun i => z₀ l i + tev l * d l i) (shearB a b ℓ)| <
          |a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ -
            eval (fun i => z₀ l i + tev l * d l i) φ₂)| →
          a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
            |(a * (x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ +
              eval (fun i => z₀ l i + t * d l i) φ₂) +
              eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ)) / a| ≤ E₀ + E₁ * |μ|) :=
      fun l => hsheet l
    -- the coefficient norms of the two steep-sheet tests
    have hzcbox : zc ∈ Icc (0 : Fin 3 → ℝ) 1 := ⟨fun i => (hzc01 i).1, fun i => (hzc01 i).2⟩
    have hμ2 : |(μ / 2)⁻¹| ≤ 2 := by
      rw [abs_inv, abs_div, abs_two, inv_div, div_le_iff₀ (by linarith)]
      linarith
    have hμ2' : |(-(μ / 2))⁻¹| ≤ 2 := by rw [inv_neg, abs_neg]; exact hμ2
    have hcT2d : coeffL1 T₂d ≤ 27 * BT := by
      have h := coeffL1_le_of_coeff_le T₂d hT₂deg BT hT₂c
      norm_num at h
      exact h
    have hcLd : coeffL1 Ld ≤ 8 * BT := by
      have h := coeffL1_le_of_coeff_le Ld hLdeg BT hLc
      norm_num at h
      exact h
    have hcaff := emc_coeffL1_affTaylor φ₂ hφ₂ hzcbox
    have hcL1 : coeffL1 (affTaylor φ₂ zc + ℓ) ≤ 16 * Bl + 0 * Bl := by
      have := coeffL1_add_le (affTaylor φ₂ zc) ℓ
      linarith
    have hcL2 : coeffL1 (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ) ≤
        16 * Bl + |a⁻¹| * Bl := by
      have h1 := coeffL1_add_le (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ) ℓ
      have h2 := coeffL1_sub_le (-(affTaylor φ₂ zc)) (C a⁻¹ * shearB a b ℓ)
      have h3 := coeffL1_neg (affTaylor φ₂ zc)
      have h4 := coeffL1_C_mul_le a⁻¹ (shearB a b ℓ)
      have h6 : |a⁻¹| * coeffL1 (shearB a b ℓ) ≤ |a⁻¹| * (coeffL1 b + 2 * |a| * coeffL1 ℓ) :=
        mul_le_mul_of_nonneg_left (emc_coeffL1_shearB a b ℓ) (abs_nonneg _)
      have h7 : |a⁻¹| * coeffL1 b ≤ |a⁻¹| * Bl := mul_le_mul_of_nonneg_left hcb (abs_nonneg _)
      have h8 : |a⁻¹| * |a| * coeffL1 ℓ ≤ 1 * Bl :=
        mul_le_mul (emc_abs_inv_mul_abs a) hcℓ (coeffL1_nonneg _) zero_le_one
      linarith
    have hcH1 : coeffL1 (heightPoly (affTaylor φ₂ zc + ℓ) (μ / 2)) ≤
        2 * (1 + 16 * Bl + 0 * Bl) :=
      (emc_coeffL1_heightPoly _ _).trans
        (mul_le_mul hμ2 (by linarith) (by linarith [coeffL1_nonneg (affTaylor φ₂ zc + ℓ)])
          (by norm_num))
    have hcH2 : coeffL1 (heightPoly (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ)
        (-(μ / 2))) ≤ 2 * (1 + 16 * Bl + |a⁻¹| * Bl) :=
      (emc_coeffL1_heightPoly _ _).trans
        (mul_le_mul hμ2' (by linarith)
          (by linarith [coeffL1_nonneg (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ)])
          (by norm_num))
    have hcr : coeffL1 (quadPoly a b Q₀) ≤ A + 2 * Bl := by
      have := emc_coeffL1_quadPoly a b Q₀
      linarith
    have hAK : A + BT ≤ 2 * KA := by linarith
    have hcT₁ : coeffL1 (slopeTest (quadPoly a b Q₀) T₂d Ld (affTaylor φ₂ zc + ℓ) lam (μ / 2) 0) ≤
        2620 * KA * (1 + Bl) ^ 2 := by
      have h := (emc_coeffL1_slopeTest _ _ _ _ _ _ _).trans (emc_num_slope (ai := 0) hA1 hBT0
        hBl0 le_rfl hAK hcr hcT2d hcLd (coeffL1_nonneg _) hlam hcH1 (coeffL1_nonneg _))
      rw [add_zero, one_pow, mul_one] at h
      exact h
    have hcT₂ : coeffL1 (slopeTest (quadPoly a b Q₀) T₂d Ld
        (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ) lam (-(μ / 2)) 0) ≤
        2620 * KA * (1 + Bl) ^ 2 * (1 + |a⁻¹|) ^ 2 :=
      (emc_coeffL1_slopeTest _ _ _ _ _ _ _).trans (emc_num_slope hA1 hBT0 hBl0 (abs_nonneg _) hAK
        hcr hcT2d hcLd (coeffL1_nonneg _) hlam hcH2 (coeffL1_nonneg _))
    -- the two steep-sheet tests
    refine ⟨slopeTest (quadPoly a b Q₀) T₂d Ld (affTaylor φ₂ zc + ℓ) lam (μ / 2) 0,
      slopeTest (quadPoly a b Q₀) T₂d Ld (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ) lam
        (-(μ / 2)) 0, ?_, ?_, hcT₁, hcT₂, ?_⟩
    · exact totalDegree_slopeTest _ _ _ _ _ _ _ hrdeg hT₂deg hLdeg
        ((totalDegree_add _ _).trans (max_le (totalDegree_affTaylor_le φ₂ zc) hℓ))
    · have hsB : (shearB a b ℓ).totalDegree ≤ 1 := by
        unfold shearB
        refine (totalDegree_add _ _).trans (max_le hb ?_)
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hℓ)
      refine totalDegree_slopeTest _ _ _ _ _ _ _ hrdeg hT₂deg hLdeg ?_
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) hℓ)
      · rw [totalDegree_neg]; exact totalDegree_affTaylor_le φ₂ zc
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hsB)
    · intro l
      dsimp only
      obtain ⟨htev01, htevA⟩ := htev l
      -- relative structure along the line
      have herr : ∀ t ∈ Icc (0 : ℝ) 1,
          |eval (fun i => z₀ l i + t * d l i) φ₂ -
            eval (fun i => z₀ l i + t * d l i) (affTaylor φ₂ zc) -
            μ / 2 * eval (fun i => z₀ l i + t * d l i) (qformPoly M zc)| ≤ E₀ + E₁ * |μ| :=
        fun t ht => hrel _ (hbox l t ht)
      have hfinal : ∀ (e₁ e₂ : ℝ), |e₁| ≤ E₀ + E₁ * |μ| → |e₂| ≤ E₀ + E₁ * |μ| →
          |(e₁ + e₂) / (μ / 2)| ≤ 4 * St := by
        intro e₁ e₂ h1 h2
        rw [abs_div, abs_div, abs_two, div_le_iff₀ (by positivity)]
        have h3 : |e₁ + e₂| ≤ 2 * (E₀ + E₁ * |μ|) := by
          calc |e₁ + e₂| ≤ |e₁| + |e₂| := abs_add_le _ _
            _ ≤ 2 * (E₀ + E₁ * |μ|) := by linarith
        have h4 : E₀ ≤ E₀ * |μ| := le_mul_of_one_le_right hE₀ hμ1
        have h5 : E₀ + E₁ ≤ St := by rw [hSt]; linarith
        have h6 : (E₀ + E₁) * |μ| ≤ St * |μ| := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
        nlinarith
      rcases le_or_gt
          |a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ -
            eval (fun i => z₀ l i + tev l * d l i) φ₂)|
          |a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ +
            eval (fun i => z₀ l i + tev l * d l i) φ₂) +
            eval (fun i => z₀ l i + tev l * d l i) (shearB a b ℓ)| with hcase | hcase
      · -- the near sheet
        have hF := (hsheet' l).1 hcase
        have hθ : ∀ t ∈ Icc (0 : ℝ) 1,
            |(x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) (affTaylor φ₂ zc + ℓ)) /
              (μ / 2) - eval (fun i => z₀ l i + t * d l i) (qformPoly M zc)| ≤ 4 * St := by
          intro t ht
          have hkey : (x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) (affTaylor φ₂ zc + ℓ)) /
              (μ / 2) - eval (fun i => z₀ l i + t * d l i) (qformPoly M zc) =
              ((x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ -
                eval (fun i => z₀ l i + t * d l i) φ₂) +
               (eval (fun i => z₀ l i + t * d l i) φ₂ -
                eval (fun i => z₀ l i + t * d l i) (affTaylor φ₂ zc) -
                μ / 2 * eval (fun i => z₀ l i + t * d l i) (qformPoly M zc))) / (μ / 2) := by
            rw [eval_add]
            field_simp
            ring
          rw [hkey]
          exact hfinal _ _ (hF t ht) (herr t ht)
        have hline := et_slope_line (quadPoly a b Q₀) P T₂d Ld (affTaylor φ₂ zc + ℓ) M zc lam
          (μ / 2) (κ l) (z₀ l) (d l) (x₀ l) (x₁ l) hS hSμ (hρline l) (hdecline l) (hκ l) hθ
          (hLline l) hlam (hMline l)
        refine ⟨_, Set.mem_insert _ _, fun t ht => ⟨?_, ?_, ?_⟩, ?_, fun h => absurd rfl h⟩
        · exact (hline t ht).1.trans hvalue
        · have h1 := (hline t ht).2.1
          have h2 := hslope l t ht
          rw [← hrslope l t] at h2
          have h3 : |eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (slopeTest (quadPoly a b Q₀) T₂d Ld
                (affTaylor φ₂ zc + ℓ) lam (μ / 2) 0))| ≤ A + (4 * A)⁻¹ := by
            have := abs_sub_abs_le_abs_sub
              (eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
                (pderiv (Fin.last 3) (slopeTest (quadPoly a b Q₀) T₂d Ld
                  (affTaylor φ₂ zc + ℓ) lam (μ / 2) 0)))
              (eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
                (pderiv (Fin.last 3) (quadPoly a b Q₀)))
            linarith
          have h4 : (4 * A)⁻¹ ≤ 1 := by
            rw [inv_le_one₀ (by positivity)]
            linarith
          linarith
        · have h1 := (hline t ht).2.2
          have h2 := hrcurv (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l))
          have := abs_sub_abs_le_abs_sub
            (eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (pderiv (Fin.last 3) (slopeTest (quadPoly a b Q₀) T₂d Ld
                (affTaylor φ₂ zc + ℓ) lam (μ / 2) 0))))
            (eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (pderiv (Fin.last 3) (quadPoly a b Q₀))))
          linarith
        · have h1 := (hline (tev l) htev01).2.1
          have h2 := htevA
          rw [← hrslope l (tev l)] at h2
          have := abs_sub_abs_le_abs_sub
            (eval (Fin.snoc (fun i => z₀ l i + tev l * d l i) (x₀ l + tev l * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (quadPoly a b Q₀)))
            (eval (Fin.snoc (fun i => z₀ l i + tev l * d l i) (x₀ l + tev l * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (slopeTest (quadPoly a b Q₀) T₂d Ld
                (affTaylor φ₂ zc + ℓ) lam (μ / 2) 0)))
          rw [abs_sub_comm] at this
          have h5 : (2 * A)⁻¹ + (4 * A)⁻¹ ≤ A⁻¹ := by
            rw [show (2 * A)⁻¹ + (4 * A)⁻¹ = (3 / 4) * A⁻¹ by field_simp; ring]
            have : 0 < A⁻¹ := inv_pos.mpr hA0
            linarith
          linarith
      · -- the far sheet
        obtain ⟨ha0, hF⟩ := (hsheet' l).2 hcase
        have hfar : (2 * A)⁻¹ < |a * (x₀ l + tev l * x₁ l -
            eval (fun i => z₀ l i + tev l * d l i) ℓ -
            eval (fun i => z₀ l i + tev l * d l i) φ₂)| :=
          emc_far_fact htevA (by simp only [lineSlope, shearB, eval_add, eval_mul, eval_C]; ring)
            hcase
        have hθ : ∀ t ∈ Icc (0 : ℝ) 1,
            |(x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i)
                (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ)) / (-(μ / 2)) -
              eval (fun i => z₀ l i + t * d l i) (qformPoly M zc)| ≤ 4 * St := by
          intro t ht
          have hkey : (x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i)
                (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ)) / (-(μ / 2)) -
              eval (fun i => z₀ l i + t * d l i) (qformPoly M zc) =
              (-((a * (x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ +
                eval (fun i => z₀ l i + t * d l i) φ₂) +
                eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ)) / a) +
               (eval (fun i => z₀ l i + t * d l i) φ₂ -
                eval (fun i => z₀ l i + t * d l i) (affTaylor φ₂ zc) -
                μ / 2 * eval (fun i => z₀ l i + t * d l i) (qformPoly M zc))) / (μ / 2) := by
            simp only [eval_add, eval_sub, eval_neg, eval_mul, eval_C]
            field_simp
            ring
          rw [hkey]
          refine hfinal _ _ ?_ (herr t ht)
          rw [abs_neg]
          exact hF t ht
        have hline := et_slope_line (quadPoly a b Q₀) P T₂d Ld
          (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ) M zc lam (-(μ / 2)) (κ l) (z₀ l) (d l)
          (x₀ l) (x₁ l) hS hSμ' (hρline l) (hdecline l) (hκ l) hθ (hLline l) hlam (hMline l)
        refine ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), fun t ht => ⟨?_, ?_, ?_⟩, ?_,
          fun _ => hfar⟩
        · exact (hline t ht).1.trans hvalue
        · have h1 := (hline t ht).2.1
          have h2 := hslope l t ht
          rw [← hrslope l t] at h2
          have := abs_sub_abs_le_abs_sub
            (eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (slopeTest (quadPoly a b Q₀) T₂d Ld
                (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ) lam (-(μ / 2)) 0)))
            (eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (quadPoly a b Q₀)))
          have h4 : (4 * A)⁻¹ ≤ 1 := by
            rw [inv_le_one₀ (by positivity)]
            linarith
          linarith
        · have h1 := (hline t ht).2.2
          have h2 := hrcurv (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l))
          have := abs_sub_abs_le_abs_sub
            (eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (pderiv (Fin.last 3) (slopeTest (quadPoly a b Q₀) T₂d Ld
                (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ) lam (-(μ / 2)) 0))))
            (eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (pderiv (Fin.last 3) (quadPoly a b Q₀))))
          linarith
        · have h1 := (hline (tev l) htev01).2.1
          have h2 := htevA
          rw [← hrslope l (tev l)] at h2
          have := abs_sub_abs_le_abs_sub
            (eval (Fin.snoc (fun i => z₀ l i + tev l * d l i) (x₀ l + tev l * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (quadPoly a b Q₀)))
            (eval (Fin.snoc (fun i => z₀ l i + tev l * d l i) (x₀ l + tev l * x₁ l) : Fin 4 → ℝ)
              (pderiv (Fin.last 3) (slopeTest (quadPoly a b Q₀) T₂d Ld
                (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ) lam (-(μ / 2)) 0)))
          rw [abs_sub_comm] at this
          have h5 : (2 * A)⁻¹ + (4 * A)⁻¹ ≤ A⁻¹ := by
            rw [show (2 * A)⁻¹ + (4 * A)⁻¹ = (3 / 4) * A⁻¹ by field_simp; ring]
            have : 0 < A⁻¹ := inv_pos.mpr hA0
            linarith
          linarith

theorem emc_abs_pderiv_le {p : MvPolynomial (Fin 3) ℝ} {D : ℕ} (hp : p.totalDegree ≤ D)
    {z : Fin 3 → ℝ} (hz : z ∈ Icc (0 : Fin 3 → ℝ) 1) (i : Fin 3) :
    |eval z (pderiv i p)| ≤ D * coeffL1 p :=
  (emc_abs_eval_le_coeffL1 _ hz).trans
    ((Submission.Lib.K4QuadraticSheetCore.coeffL1_pderiv_le p i).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (coeffL1_nonneg p)))

theorem emc_abs_pderiv2_le {p : MvPolynomial (Fin 3) ℝ} {D : ℕ} (hp : p.totalDegree ≤ D)
    {z : Fin 3 → ℝ} (hz : z ∈ Icc (0 : Fin 3 → ℝ) 1) (i j : Fin 3) :
    |eval z (pderiv i (pderiv j p))| ≤ D * (D * coeffL1 p) := by
  have hdeg : (pderiv j p).totalDegree ≤ D :=
    (Submission.Lib.K4PolynomialPotential.totalDegree_pderiv_le p j).trans (by omega)
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  refine (emc_abs_eval_le_coeffL1 _ hz).trans
    ((Submission.Lib.K4QuadraticSheetCore.coeffL1_pderiv_le _ i).trans ?_)
  exact mul_le_mul (by exact_mod_cast hdeg)
    ((Submission.Lib.K4QuadraticSheetCore.coeffL1_pderiv_le p j).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (coeffL1_nonneg p)))
    (coeffL1_nonneg _) hD

theorem emc_coeffL1_tangentShear (b g : MvPolynomial (Fin 3) ℝ) {zc : Fin 3 → ℝ}
    (hzc : zc ∈ Icc (0 : Fin 3 → ℝ) 1) (ξc uc : ℝ) :
    coeffL1 (tangentShear b g zc ξc uc) ≤ |ξc| + 2 * ∑ i, |tangentSlope b g zc ξc uc i| := by
  unfold tangentShear
  refine (coeffL1_add_le _ _).trans ?_
  rw [coeffL1_C]
  have hterm : ∀ i, coeffL1 (C (tangentSlope b g zc ξc uc i) * (X i - C (zc i))) ≤
      2 * |tangentSlope b g zc ξc uc i| := by
    intro i
    refine (coeffL1_C_mul_le _ _).trans ?_
    have h1 : coeffL1 (X i - C (zc i) : MvPolynomial (Fin 3) ℝ) ≤ 2 := by
      refine (coeffL1_sub_le _ _).trans ?_
      rw [coeffL1_X, coeffL1_C]
      have h0 := hzc.1 i
      have h1 := hzc.2 i
      simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
      rw [abs_of_nonneg h0]
      linarith
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (tangentSlope b g zc ξc uc i))
    linarith
  have hsum := (coeffL1_sum_le Finset.univ
    (fun i => C (tangentSlope b g zc ξc uc i) * (X i - C (zc i)))).trans
    (Finset.sum_le_sum fun i _ => hterm i)
  rw [← Finset.mul_sum] at hsum
  linarith

theorem emc_abs_tangentSlope {b g : MvPolynomial (Fin 3) ℝ} {q : ℕ} (hb : b.totalDegree ≤ 1)
    (hg : g.totalDegree ≤ q) {zc : Fin 3 → ℝ} (hzc : zc ∈ Icc (0 : Fin 3 → ℝ) 1) (ξc uc A : ℝ)
    (hA : 0 < A) (huc : A⁻¹ ≤ |uc|) (i : Fin 3) :
    |tangentSlope b g zc ξc uc i| ≤ A * (coeffL1 b * |ξc| + q * coeffL1 g) := by
  unfold tangentSlope
  have huc0 : 0 < |uc| := lt_of_lt_of_le (inv_pos.mpr hA) huc
  have hb1 : |eval zc (pderiv i b)| ≤ coeffL1 b := by
    have := emc_abs_pderiv_le hb hzc i
    simpa using this
  have hg1 := emc_abs_pderiv_le hg hzc i
  have hnum : |eval zc (pderiv i b) * ξc + eval zc (pderiv i g)| ≤
      coeffL1 b * |ξc| + q * coeffL1 g := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hb1 (abs_nonneg ξc)
    linarith
  rw [neg_div, abs_neg, abs_div, div_le_iff₀ huc0]
  have hAu : 1 ≤ A * |uc| := by
    have := mul_le_mul_of_nonneg_left huc hA.le
    rwa [mul_inv_cancel₀ hA.ne'] at this
  have h0 : 0 ≤ coeffL1 b * |ξc| + q * coeffL1 g := by
    have := coeffL1_nonneg b
    have := coeffL1_nonneg g
    positivity
  calc |eval zc (pderiv i b) * ξc + eval zc (pderiv i g)|
      ≤ coeffL1 b * |ξc| + q * coeffL1 g := hnum
    _ ≤ (coeffL1 b * |ξc| + q * coeffL1 g) * (A * |uc|) := le_mul_of_one_le_right h0 hAu
    _ = A * (coeffL1 b * |ξc| + q * coeffL1 g) * |uc| := by ring

theorem emc_abs_eval_shearG (a : ℝ) (b g ℓ : MvPolynomial (Fin 3) ℝ) {z : Fin 3 → ℝ}
    (hz : z ∈ Icc (0 : Fin 3 → ℝ) 1) :
    |eval z (shearG a b g ℓ)| ≤ coeffL1 g + coeffL1 b * coeffL1 ℓ + |a| * coeffL1 ℓ ^ 2 := by
  unfold shearG
  simp only [eval_add, eval_mul, eval_C, eval_pow]
  have hg := emc_abs_eval_le_coeffL1 g hz
  have hb := emc_abs_eval_le_coeffL1 b hz
  have hl := emc_abs_eval_le_coeffL1 ℓ hz
  have h1 : |eval z b * eval z ℓ| ≤ coeffL1 b * coeffL1 ℓ := by
    rw [abs_mul]; exact mul_le_mul hb hl (abs_nonneg _) (coeffL1_nonneg _)
  have h2 : |a * eval z ℓ ^ 2| ≤ |a| * coeffL1 ℓ ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hl 2) (abs_nonneg _)
  calc |eval z g + eval z b * eval z ℓ + a * eval z ℓ ^ 2|
      ≤ |eval z g + eval z b * eval z ℓ| + |a * eval z ℓ ^ 2| := abs_add_le _ _
    _ ≤ |eval z g| + |eval z b * eval z ℓ| + |a * eval z ℓ ^ 2| := by
        linarith [abs_add_le (eval z g) (eval z b * eval z ℓ)]
    _ ≤ _ := by linarith

theorem emc_qmass_rowMat_box (a : ℝ) {b g : MvPolynomial (Fin 3) ℝ} {q : ℕ}
    (hb : b.totalDegree ≤ 1) (hg : g.totalDegree ≤ q) {y : Fin 3 → ℝ}
    (hy : y ∈ Icc (0 : Fin 3 → ℝ) 1) :
    qmass (ec_rowMat a b g y) ≤ 9 * (coeffL1 b ^ 2 * (q * (q * coeffL1 g)) +
      2 * coeffL1 g * coeffL1 b ^ 2 + 2 * coeffL1 b ^ 2 * (q * coeffL1 g) +
      2 * |a| * (2 * coeffL1 g * (q * (q * coeffL1 g)) + (q * coeffL1 g) ^ 2)) := by
  set Bb := coeffL1 b with hBb
  set Bg := coeffL1 g with hBg
  have hBb0 : 0 ≤ Bb := coeffL1_nonneg b
  have hBg0 : 0 ≤ Bg := coeffL1_nonneg g
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hB : |eval y b| ≤ Bb := emc_abs_eval_le_coeffL1 b hy
  have hG : |eval y g| ≤ Bg := emc_abs_eval_le_coeffL1 g hy
  have hb1 : ∀ i, |eval y (pderiv i b)| ≤ Bb := fun i => by
    have := emc_abs_pderiv_le hb hy i
    simpa using this
  have hg1 : ∀ i, |eval y (pderiv i g)| ≤ q * Bg := fun i => emc_abs_pderiv_le hg hy i
  have hg2 : ∀ i j, |eval y (pderiv i (pderiv j g))| ≤ q * (q * Bg) := fun i j =>
    emc_abs_pderiv2_le hg hy i j
  have hent : ∀ i j, |ec_rowMat a b g y i j| ≤ Bb ^ 2 * (q * (q * Bg)) + 2 * Bg * Bb ^ 2 +
      2 * Bb ^ 2 * (q * Bg) + 2 * |a| * (2 * Bg * (q * (q * Bg)) + (q * Bg) ^ 2) := by
    intro i j
    simp only [ec_rowMat]
    have e1 : |-(eval y b) ^ 2 * eval y (pderiv i (pderiv j g))| ≤ Bb ^ 2 * (q * (q * Bg)) := by
      rw [abs_mul, abs_neg, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hB 2) (hg2 i j) (abs_nonneg _)
        (by positivity)
    have e2 : |2 * eval y g * eval y (pderiv i b) * eval y (pderiv j b)| ≤ 2 * Bg * Bb ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 2)) (hb1 i)
        (abs_nonneg _) (by positivity)
      have := mul_le_mul this (hb1 j) (abs_nonneg _) (by positivity)
      nlinarith
    have e3 : |eval y b * (eval y (pderiv i b) * eval y (pderiv j g) +
        eval y (pderiv j b) * eval y (pderiv i g))| ≤ 2 * Bb ^ 2 * (q * Bg) := by
      rw [abs_mul]
      have h1 : |eval y (pderiv i b) * eval y (pderiv j g) +
          eval y (pderiv j b) * eval y (pderiv i g)| ≤ 2 * (Bb * (q * Bg)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := mul_le_mul (hb1 i) (hg1 j) (abs_nonneg _) hBb0
        have := mul_le_mul (hb1 j) (hg1 i) (abs_nonneg _) hBb0
        linarith
      have := mul_le_mul hB h1 (abs_nonneg _) hBb0
      nlinarith
    have e4 : |2 * a * (2 * eval y g * eval y (pderiv i (pderiv j g)) -
        eval y (pderiv i g) * eval y (pderiv j g))| ≤
        2 * |a| * (2 * Bg * (q * (q * Bg)) + (q * Bg) ^ 2) := by
      rw [abs_mul, abs_mul, abs_two]
      have h1 : |2 * eval y g * eval y (pderiv i (pderiv j g)) -
          eval y (pderiv i g) * eval y (pderiv j g)| ≤
          2 * Bg * (q * (q * Bg)) + (q * Bg) ^ 2 := by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num)) (hg2 i j)
            (abs_nonneg _) (by positivity)
        · rw [abs_mul, sq]
          exact mul_le_mul (hg1 i) (hg1 j) (abs_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * |a|)
      linarith
    have := abs_add_le (-(eval y b) ^ 2 * eval y (pderiv i (pderiv j g)) -
      2 * eval y g * eval y (pderiv i b) * eval y (pderiv j b) +
      eval y b * (eval y (pderiv i b) * eval y (pderiv j g) +
        eval y (pderiv j b) * eval y (pderiv i g)))
      (2 * a * (2 * eval y g * eval y (pderiv i (pderiv j g)) -
        eval y (pderiv i g) * eval y (pderiv j g)))
    have := abs_add_le (-(eval y b) ^ 2 * eval y (pderiv i (pderiv j g)) -
      2 * eval y g * eval y (pderiv i b) * eval y (pderiv j b))
      (eval y b * (eval y (pderiv i b) * eval y (pderiv j g) +
        eval y (pderiv j b) * eval y (pderiv i g)))
    have := abs_sub (-(eval y b) ^ 2 * eval y (pderiv i (pderiv j g)))
      (2 * eval y g * eval y (pderiv i b) * eval y (pderiv j b))
    linarith
  unfold qmass
  calc ∑ i, ∑ j, |ec_rowMat a b g y i j|
      ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (Bb ^ 2 * (q * (q * Bg)) + 2 * Bg * Bb ^ 2 +
        2 * Bb ^ 2 * (q * Bg) + 2 * |a| * (2 * Bg * (q * (q * Bg)) + (q * Bg) ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Graph tests, with coefficient bounds.** `em_graph_tests`, which also bounds the
coefficient norms of the two tests and says that the second one is only used on lines where
`|a F₁(tev)|` exceeds `(2A)⁻¹`. -/
theorem emc_graph_tests (a : ℝ) (b ℓ φ₂ : MvPolynomial (Fin 3) ℝ) (hb : b.totalDegree ≤ 1)
    (hℓ : ℓ.totalDegree ≤ 1) (hφ : φ₂.totalDegree ≤ 2) (A Er Bl : ℝ) (hA : 2 ≤ A)
    {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ tev : ι → ℝ)
    (hev : ∀ l, A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|)
    (hcb : coeffL1 b ≤ Bl) (hcℓ : coeffL1 ℓ ≤ Bl) (hcφ : coeffL1 φ₂ ≤ Bl)
    (hclose : ∀ l,
      let X : ℝ → ℝ := fun t => x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ
      let F₁ : ℝ → ℝ := fun t => X t - eval (fun i => z₀ l i + t * d l i) φ₂
      let F₂ : ℝ → ℝ := fun t => a * (X t + eval (fun i => z₀ l i + t * d l i) φ₂) +
        eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ)
      (|a * F₁ (tev l)| ≤ |F₂ (tev l)| → ∀ t ∈ Icc (0 : ℝ) 1, |F₁ t| ≤ Er) ∧
      (|F₂ (tev l)| < |a * F₁ (tev l)| → a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, |F₂ t / a| ≤ Er)) :
    ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
      coeffL1 T₁ ≤ 1 + 2 * Bl ∧ coeffL1 T₂ ≤ 1 + 4 * Bl + |a⁻¹| * Bl ∧
      ∀ l,
        let pt : ℝ → Fin 4 → ℝ := fun t =>
          Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
        ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
          (∀ t ∈ Icc (0 : ℝ) 1,
            |eval (pt t) T| ≤ Er ∧
            |eval (pt t) (pderiv (Fin.last 3) T)| ≤ 1 ∧
            |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ 1) ∧
          (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| ∧
          (T ≠ T₁ → (2 * A)⁻¹ < |a * (x₀ l + tev l * x₁ l -
            eval (fun i => z₀ l i + tev l * d l i) ℓ -
            eval (fun i => z₀ l i + tev l * d l i) φ₂)|) := by
  have hsB : (shearB a b ℓ).totalDegree ≤ 1 := by
    unfold shearB
    refine (totalDegree_add _ _).trans (max_le hb ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]; exact hℓ
  have hΦ₁ : (ℓ + φ₂).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (hℓ.trans (by norm_num)) hφ)
  have hΦ₂ : (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le (hℓ.trans (by norm_num)) ?_)
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_neg]; exact hφ
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]; exact hsB.trans (by norm_num)
  have hcT₁ : coeffL1 (et_graphTest (ℓ + φ₂)) ≤ 1 + 2 * Bl := by
    refine (emc_coeffL1_graphTest _).trans ?_
    have := coeffL1_add_le ℓ φ₂
    linarith
  have hcT₂ : coeffL1 (et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ))) ≤
      1 + 4 * Bl + |a⁻¹| * Bl := by
    refine (emc_coeffL1_graphTest _).trans ?_
    have h1 := coeffL1_add_le ℓ (-φ₂ - C a⁻¹ * shearB a b ℓ)
    have h2 := coeffL1_sub_le (-φ₂) (C a⁻¹ * shearB a b ℓ)
    have h3 := coeffL1_neg φ₂
    have h4 := coeffL1_C_mul_le a⁻¹ (shearB a b ℓ)
    have h6 : |a⁻¹| * coeffL1 (shearB a b ℓ) ≤ |a⁻¹| * (coeffL1 b + 2 * |a| * coeffL1 ℓ) :=
      mul_le_mul_of_nonneg_left (emc_coeffL1_shearB a b ℓ) (abs_nonneg _)
    have h7 : |a⁻¹| * coeffL1 b ≤ |a⁻¹| * Bl := mul_le_mul_of_nonneg_left hcb (abs_nonneg _)
    have h8 : |a⁻¹| * |a| * coeffL1 ℓ ≤ 1 * Bl :=
      mul_le_mul (emc_abs_inv_mul_abs a) hcℓ (coeffL1_nonneg _) zero_le_one
    linarith
  refine ⟨et_graphTest (ℓ + φ₂), et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)),
    et_totalDegree_graphTest _ hΦ₁, et_totalDegree_graphTest _ hΦ₂, hcT₁, hcT₂, ?_⟩
  intro l pt
  have hA0 : 0 < 2 * A := by linarith
  have hfloor : (2 * A)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hA0]; linarith
  obtain ⟨hcA, hcB⟩ := hclose l
  by_cases hcase : |a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ -
      eval (fun i => z₀ l i + tev l * d l i) φ₂)| ≤
      |a * (x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ +
        eval (fun i => z₀ l i + tev l * d l i) φ₂) +
        eval (fun i => z₀ l i + tev l * d l i) (shearB a b ℓ)|
  · refine ⟨et_graphTest (ℓ + φ₂), Or.inl rfl, ?_, ?_, fun h => absurd rfl h⟩
    · intro t ht
      refine ⟨?_, ?_, ?_⟩
      · have h := hcA hcase t ht
        simp only [pt, et_eval_graphTest, eval_add]
        convert h using 2
        ring
      · rw [et_pderiv_graphTest]; simp
      · rw [et_pderiv_pderiv_graphTest]; simp
    · rw [et_pderiv_graphTest]; simpa using hfloor
  · obtain ⟨ha0, hB⟩ := hcB (lt_of_not_ge hcase)
    have hfar : (2 * A)⁻¹ < |a * (x₀ l + tev l * x₁ l -
        eval (fun i => z₀ l i + tev l * d l i) ℓ -
        eval (fun i => z₀ l i + tev l * d l i) φ₂)| :=
      emc_far_fact (hev l) (by simp only [lineSlope, shearB, eval_add, eval_mul, eval_C]; ring)
        (lt_of_not_ge hcase)
    refine ⟨et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)), Or.inr rfl, ?_, ?_,
      fun _ => hfar⟩
    · intro t ht
      refine ⟨?_, ?_, ?_⟩
      · have h := hB t ht
        simp only [pt, et_eval_graphTest, eval_add, eval_sub, eval_neg, eval_mul, eval_C]
        convert h using 2
        field_simp
        ring
      · rw [et_pderiv_graphTest]; simp
      · rw [et_pderiv_pderiv_graphTest]; simp
    · rw [et_pderiv_graphTest]; simpa using hfloor

/-! ### Numerics of the coefficient bounds -/

theorem emc_tangent_bound {b g : MvPolynomial (Fin 3) ℝ} {q : ℕ} (hb : b.totalDegree ≤ 1)
    (hg : g.totalDegree ≤ q) {zc : Fin 3 → ℝ} (hzc : zc ∈ Icc (0 : Fin 3 → ℝ) 1)
    {ξc uc A Kc cg : ℝ} (hA : 1 ≤ A) (hKc : 1 ≤ Kc) (huc : A⁻¹ ≤ |uc|) (hξ : |ξc| ≤ Kc)
    (hcb : coeffL1 b ≤ 8 * Kc) (hcg : coeffL1 g ≤ cg * Kc) (hcg0 : 0 ≤ cg) :
    coeffL1 (tangentShear b g zc ξc uc) ≤ (1 + 6 * (8 + q * cg)) * (A * Kc) ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hsl : ∀ i, |tangentSlope b g zc ξc uc i| ≤ A * (Kc * Kc * (8 + q * cg)) := by
    intro i
    refine (emc_abs_tangentSlope hb hg hzc ξc uc A hA0 huc i).trans ?_
    apply mul_le_mul_of_nonneg_left _ hA0.le
    have h1 : coeffL1 b * |ξc| ≤ 8 * Kc * Kc :=
      mul_le_mul hcb hξ (abs_nonneg _) (by linarith)
    have h2 : (q : ℝ) * coeffL1 g ≤ q * (cg * Kc) := mul_le_mul_of_nonneg_left hcg hq0
    have h3 : (q : ℝ) * (cg * Kc) ≤ q * cg * (Kc * Kc) := by
      have : Kc ≤ Kc * Kc := le_mul_of_one_le_left (by linarith) hKc
      have h0 : 0 ≤ (q : ℝ) * cg := mul_nonneg hq0 hcg0
      nlinarith
    nlinarith
  refine (emc_coeffL1_tangentShear b g hzc ξc uc).trans ?_
  rw [Fin.sum_univ_three]
  have h0 := hsl 0
  have h1 := hsl 1
  have h2 := hsl 2
  have hK2 : Kc ≤ (A * Kc) ^ 2 := by
    have h1 : Kc ≤ A * Kc := le_mul_of_one_le_left (by linarith) hA
    have h2 : A * Kc ≤ (A * Kc) ^ 2 :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le hA hKc) (by norm_num)
    linarith
  have hAK : A * (Kc * Kc) ≤ (A * Kc) ^ 2 := by
    have : (A * Kc) ^ 2 = A * (Kc * Kc) * A := by ring
    rw [this]
    exact le_mul_of_one_le_right (by positivity) hA
  have hc : 0 ≤ 8 + (q : ℝ) * cg := by positivity
  have := mul_le_mul_of_nonneg_right hAK hc
  nlinarith

theorem emc_shearG_bound {g b ℓ : MvPolynomial (Fin 3) ℝ} {a A Kc cg cl : ℝ} (hA : 1 ≤ A)
    (hKc : 1 ≤ Kc) (ha : |a| ≤ A) (hcb : coeffL1 b ≤ 8 * Kc) (hcg : coeffL1 g ≤ cg * Kc)
    (hcl : coeffL1 ℓ ≤ cl * (A * Kc) ^ 2) (hcg0 : 0 ≤ cg) (hcl0 : 0 ≤ cl) :
    coeffL1 g + coeffL1 b * coeffL1 ℓ + |a| * coeffL1 ℓ ^ 2 ≤
      (cg + 8 * cl + cl ^ 2) * (A * Kc) ^ 5 := by
  set Θ := A * Kc with hΘ
  have hΘ1 : 1 ≤ Θ := by rw [hΘ]; nlinarith
  have hKΘ : Kc ≤ Θ := by rw [hΘ]; nlinarith
  have hAΘ : A ≤ Θ := by rw [hΘ]; nlinarith
  have hl0 := coeffL1_nonneg ℓ
  have hb0 := coeffL1_nonneg b
  have e1 : coeffL1 g ≤ cg * Θ ^ 5 := by
    have : Kc ≤ Θ ^ 5 := hKΘ.trans (le_self_pow₀ hΘ1 (by norm_num))
    nlinarith
  have e2 : coeffL1 b * coeffL1 ℓ ≤ 8 * cl * Θ ^ 5 := by
    have h1 : coeffL1 b * coeffL1 ℓ ≤ (8 * Kc) * (cl * Θ ^ 2) :=
      mul_le_mul hcb hcl hl0 (by positivity)
    have h2 : Kc * Θ ^ 2 ≤ Θ ^ 5 := by
      have : Kc * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right hKΘ (by positivity)
      have h3 : Θ * Θ ^ 2 ≤ Θ ^ 5 := by
        have : Θ ^ 3 ≤ Θ ^ 5 := pow_le_pow_right₀ hΘ1 (by norm_num)
        nlinarith
      linarith
    nlinarith
  have e3 : |a| * coeffL1 ℓ ^ 2 ≤ cl ^ 2 * Θ ^ 5 := by
    have h1 : coeffL1 ℓ ^ 2 ≤ (cl * Θ ^ 2) ^ 2 := pow_le_pow_left₀ hl0 hcl 2
    have h2 : |a| * coeffL1 ℓ ^ 2 ≤ Θ * (cl * Θ ^ 2) ^ 2 :=
      mul_le_mul (ha.trans hAΘ) h1 (by positivity) (by positivity)
    have h3 : Θ * (cl * Θ ^ 2) ^ 2 = cl ^ 2 * Θ ^ 5 := by ring
    linarith
  nlinarith

theorem emc_rowmass_bound {b g : MvPolynomial (Fin 3) ℝ} {q : ℕ} {a A Kc cg : ℝ} (hA : 1 ≤ A)
    (hKc : 1 ≤ Kc) (ha : |a| ≤ A) (hcb : coeffL1 b ≤ 8 * Kc) (hcg : coeffL1 g ≤ cg * Kc)
    (hcg0 : 0 ≤ cg) :
    9 * (coeffL1 b ^ 2 * (q * (q * coeffL1 g)) + 2 * coeffL1 g * coeffL1 b ^ 2 +
      2 * coeffL1 b ^ 2 * (q * coeffL1 g) +
      2 * |a| * (2 * coeffL1 g * (q * (q * coeffL1 g)) + (q * coeffL1 g) ^ 2)) ≤
      9 * (64 * q ^ 2 * cg + 128 * cg + 128 * q * cg + 6 * q ^ 2 * cg ^ 2) * (A * Kc) ^ 3 := by
  set Bb := coeffL1 b
  set Bg := coeffL1 g
  have hb0 : 0 ≤ Bb := coeffL1_nonneg b
  have hg0 : 0 ≤ Bg := coeffL1_nonneg g
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hBb2 : Bb ^ 2 ≤ 64 * Kc ^ 2 := by nlinarith
  have hK3 : Kc ^ 3 ≤ (A * Kc) ^ 3 := by
    have : Kc ≤ A * Kc := le_mul_of_one_le_left (by linarith) hA
    exact pow_le_pow_left₀ (by linarith) this 3
  have hAK2 : A * Kc ^ 2 ≤ (A * Kc) ^ 3 := by
    have h1 : (A * Kc) ^ 3 = A * Kc ^ 2 * (A ^ 2 * Kc) := by ring
    have h2 : 1 ≤ A ^ 2 * Kc := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hKc
    rw [h1]
    exact le_mul_of_one_le_right (by positivity) h2
  have t1 : Bb ^ 2 * (q * (q * Bg)) ≤ 64 * q ^ 2 * cg * Kc ^ 3 := by
    have h1 : (q : ℝ) * (q * Bg) ≤ q * (q * (cg * Kc)) := by
      have := mul_le_mul_of_nonneg_left hcg hq0
      exact mul_le_mul_of_nonneg_left this hq0
    have := mul_le_mul hBb2 h1 (by positivity) (by positivity)
    nlinarith
  have t2 : 2 * Bg * Bb ^ 2 ≤ 128 * cg * Kc ^ 3 := by
    have := mul_le_mul hcg hBb2 (by positivity) (by positivity)
    nlinarith
  have t3 : 2 * Bb ^ 2 * (q * Bg) ≤ 128 * q * cg * Kc ^ 3 := by
    have h1 : (q : ℝ) * Bg ≤ q * (cg * Kc) := mul_le_mul_of_nonneg_left hcg hq0
    have := mul_le_mul hBb2 h1 (by positivity) (by positivity)
    nlinarith
  have t4 : 2 * |a| * (2 * Bg * (q * (q * Bg)) + (q * Bg) ^ 2) ≤
      6 * q ^ 2 * cg ^ 2 * (A * Kc ^ 2) := by
    have hBg2 : Bg ^ 2 ≤ (cg * Kc) ^ 2 := pow_le_pow_left₀ hg0 hcg 2
    have h1 : 2 * Bg * (q * (q * Bg)) + (q * Bg) ^ 2 = 3 * q ^ 2 * Bg ^ 2 := by ring
    rw [h1]
    have h2 : 3 * (q : ℝ) ^ 2 * Bg ^ 2 ≤ 3 * q ^ 2 * (cg * Kc) ^ 2 :=
      mul_le_mul_of_nonneg_left hBg2 (by positivity)
    have h3 := mul_le_mul ha h2 (by positivity) (by linarith)
    nlinarith
  have t4' : 6 * (q : ℝ) ^ 2 * cg ^ 2 * (A * Kc ^ 2) ≤ 6 * q ^ 2 * cg ^ 2 * (A * Kc) ^ 3 :=
    mul_le_mul_of_nonneg_left hAK2 (by positivity)
  have t5 : (64 * (q : ℝ) ^ 2 * cg + 128 * cg + 128 * q * cg) * Kc ^ 3 ≤
      (64 * q ^ 2 * cg + 128 * cg + 128 * q * cg) * (A * Kc) ^ 3 :=
    mul_le_mul_of_nonneg_left hK3 (by positivity)
  nlinarith

theorem emc_le_Xi {X c Kx Θ k Ex : ℝ} (hΘ : 1 ≤ Θ) (hc0 : 0 ≤ c) (hcK : c ≤ Kx) (hk : k ≤ Ex)
    (hX : X ≤ c * Θ ^ k) : X ≤ Kx * Θ ^ Ex :=
  hX.trans (mul_le_mul hcK (Real.rpow_le_rpow_of_exponent_le hΘ hk)
    (Real.rpow_nonneg (by linarith) _) (hc0.trans hcK))

theorem emc_phi_chain {ℓ φ₂ : MvPolynomial (Fin 3) ℝ} (hℓ : ℓ.totalDegree ≤ 1)
    (hφ₂ : φ₂.totalDegree ≤ 2) {C₃ Ξ : ℝ}
    (hcoef : ∀ Q : MvPolynomial (Fin 3) ℝ, Q.totalDegree ≤ 2 → ∀ E : ℝ, 0 ≤ E →
      (∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, |eval x Q| ≤ E) → coeffL1 Q ≤ C₃ * E)
    (hC₃ : C₃ ≤ Ξ) (hΞ : 1 ≤ Ξ) (hcℓ : coeffL1 ℓ ≤ Ξ)
    (hφ : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z φ₂| ≤ 2 * Ξ ^ 2) :
    (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (ℓ + φ₂)| ≤ 3 * Ξ ^ 2) ∧ coeffL1 φ₂ ≤ 4 * Ξ ^ 3 := by
  have hΞ2 : Ξ ≤ Ξ ^ 2 := le_self_pow₀ hΞ (by norm_num)
  have hbox : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (ℓ + φ₂)| ≤ 3 * Ξ ^ 2 := by
    intro z hz
    rw [eval_add]
    have h1 := emc_abs_eval_le_coeffL1 ℓ hz
    have h2 := hφ z hz
    have := abs_add_le (eval z ℓ) (eval z φ₂)
    linarith
  refine ⟨hbox, ?_⟩
  have hdeg : (ℓ + φ₂).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (hℓ.trans (by norm_num)) hφ₂)
  have hc := hcoef _ hdeg _ (by positivity) hbox
  have hC₃0 : 0 ≤ C₃ := by
    have := hcoef 0 (by simp) 0 le_rfl (fun x _ => by simp)
    have h0 := coeffL1_nonneg (0 : MvPolynomial (Fin 3) ℝ)
    by_contra h
    push Not at h
    have hpos := hcoef 1 (by simp) 1 zero_le_one (fun x _ => by simp)
    rw [Submission.Lib.K4ChartLifting.coeffL1_one] at hpos
    linarith
  have h1 : C₃ * (3 * Ξ ^ 2) ≤ 3 * Ξ ^ 3 := by
    have := mul_le_mul_of_nonneg_right hC₃ (by positivity : (0:ℝ) ≤ 3 * Ξ ^ 2)
    nlinarith
  have h2 : φ₂ = (ℓ + φ₂) - ℓ := by ring
  rw [h2]
  have h3 := coeffL1_sub_le (ℓ + φ₂) ℓ
  have hΞ3 : Ξ ≤ Ξ ^ 3 := le_self_pow₀ hΞ (by norm_num)
  linarith

theorem emc_far_threshold {a A F Bf M : ℝ} (hA : 0 < A) (hF : |F| ≤ Bf) (hM : 2 * A * Bf ≤ M)
    (h : (2 * A)⁻¹ < |a * F|) : 1 < |a| * M := by
  rw [abs_mul] at h
  have h1 : |a| * |F| ≤ |a| * Bf := mul_le_mul_of_nonneg_left hF (abs_nonneg a)
  have h2 : (2 * A)⁻¹ < |a| * Bf := lt_of_lt_of_le h h1
  have h3 : 1 < 2 * A * (|a| * Bf) := by
    have := mul_lt_mul_of_pos_left h2 (by positivity : (0:ℝ) < 2 * A)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  have h4 : 2 * A * (|a| * Bf) ≤ |a| * M := by
    have := mul_le_mul_of_nonneg_left hM (abs_nonneg a)
    nlinarith
  linarith

theorem emc_T_bound₁ {X Ct' Ξ : ℝ} (hΞ : 5184 ≤ Ξ) (hCt : 0 ≤ Ct') (hCtΞ : Ct' ≤ Ξ)
    (hX : X ≤ 2620 * Ct' * (1 + 4 * Ξ ^ 3) ^ 2) : X ≤ Ξ ^ 9 := by
  have hΞ1 : 1 ≤ Ξ := by linarith
  have h1 : 1 + 4 * Ξ ^ 3 ≤ 5 * Ξ ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hΞ1]
  have h2 : (1 + 4 * Ξ ^ 3) ^ 2 ≤ (5 * Ξ ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 2620 * Ct' * (1 + 4 * Ξ ^ 3) ^ 2 ≤ Ξ * Ξ * (25 * Ξ ^ 6) := by
    have h4 : 2620 * Ct' ≤ Ξ * Ξ := mul_le_mul (by linarith) hCtΞ hCt (by linarith)
    have h5 : (5 * Ξ ^ 3) ^ 2 = 25 * Ξ ^ 6 := by ring
    rw [h5] at h2
    exact mul_le_mul h4 h2 (by positivity) (by positivity)
  have h6 : Ξ * Ξ * (25 * Ξ ^ 6) ≤ Ξ ^ 9 := by
    have : Ξ * Ξ * (25 * Ξ ^ 6) = 25 * Ξ ^ 8 := by ring
    rw [this]
    have h7 : Ξ ^ 9 = Ξ * Ξ ^ 8 := by ring
    rw [h7]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

theorem emc_T_bound₂ {X Ct' Ξ ai : ℝ} (hΞ : 5184 ≤ Ξ) (hCt : 0 ≤ Ct') (hCtΞ : Ct' ≤ Ξ)
    (hai : 0 ≤ ai) (hX : X ≤ 2620 * Ct' * (1 + 4 * Ξ ^ 3) ^ 2 * (1 + ai) ^ 2) :
    X ≤ Ξ ^ 9 * (1 + ai) ^ 2 := by
  have h := emc_T_bound₁ (X := 2620 * Ct' * (1 + 4 * Ξ ^ 3) ^ 2) hΞ hCt hCtΞ le_rfl
  exact hX.trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem emc_T_flat₁ {X Ξ : ℝ} (hΞ : 5184 ≤ Ξ) (hX : X ≤ 1 + 2 * (4 * Ξ ^ 3)) : X ≤ Ξ ^ 9 := by
  have hΞ1 : 1 ≤ Ξ := by linarith
  exact emc_T_bound₁ hΞ zero_le_one hΞ1 (hX.trans (by nlinarith [one_le_pow₀ (n := 3) hΞ1]))

theorem emc_T_flat₂ {X Ξ ai : ℝ} (hΞ : 5184 ≤ Ξ) (hai : 0 ≤ ai)
    (hX : X ≤ 1 + 4 * (4 * Ξ ^ 3) + ai * (4 * Ξ ^ 3)) : X ≤ Ξ ^ 9 * (1 + ai) ^ 2 := by
  have hΞ1 : 1 ≤ Ξ := by linarith
  refine emc_T_bound₂ hΞ zero_le_one hΞ1 hai (hX.trans ?_)
  have h3 : 1 ≤ Ξ ^ 3 := one_le_pow₀ hΞ1
  have h1 : 1 + 4 * (4 * Ξ ^ 3) + ai * (4 * Ξ ^ 3) ≤ 4 * (1 + 4 * Ξ ^ 3) * (1 + ai) := by
    nlinarith
  have h2 : 4 * (1 + 4 * Ξ ^ 3) * (1 + ai) ≤ 2620 * 1 * (1 + 4 * Ξ ^ 3) ^ 2 * (1 + ai) ^ 2 := by
    have hu : 1 ≤ (1 + 4 * Ξ ^ 3) * (1 + ai) := by nlinarith
    nlinarith
  linarith

theorem emc_final_coeff {Ξ Kx Θ Ex Cm : ℝ} (hΞ : Ξ = Kx * Θ ^ Ex) (hΘ : 1 ≤ Θ)
    (hCm1 : Kx ^ 16 ≤ Cm) (hCm2 : 16 * Ex ≤ Cm) : Ξ ^ 16 ≤ Cm * Θ ^ Cm := by
  rw [hΞ, mul_pow, ← Real.rpow_natCast (Θ ^ Ex), ← Real.rpow_mul (by linarith)]
  apply mul_le_mul hCm1 (Real.rpow_le_rpow_of_exponent_le hΘ (by push_cast; linarith))
    (Real.rpow_nonneg (by linarith) _) (le_trans (by positivity) hCm1)

theorem emc_F₁_bound {ℓ φ₂ : MvPolynomial (Fin 3) ℝ} {z : Fin 3 → ℝ} {x Kc B : ℝ}
    (hx : |x| ≤ Kc) (hz : |eval z (ℓ + φ₂)| ≤ B) : |x - eval z ℓ - eval z φ₂| ≤ Kc + B := by
  rw [eval_add] at hz
  have h : x - eval z ℓ - eval z φ₂ = x - (eval z ℓ + eval z φ₂) := by ring
  rw [h]
  exact (abs_sub _ _).trans (add_le_add hx hz)

theorem emc_thr {A Kc Ξ : ℝ} (hA : 0 ≤ A) (hK0 : 0 ≤ Kc) (hAΞ : A ≤ Ξ) (hKΞ : Kc ≤ Ξ)
    (hΞ : 1 ≤ Ξ) : 2 * A * (Kc + 3 * Ξ ^ 2) ≤ 8 * Ξ ^ 3 := by
  have h1 : Kc + 3 * Ξ ^ 2 ≤ 4 * Ξ ^ 2 := by nlinarith
  have h2 : 2 * A * (Kc + 3 * Ξ ^ 2) ≤ 2 * Ξ * (4 * Ξ ^ 2) :=
    mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  nlinarith

theorem emc_T_restr {Ξ a : ℝ} (hΞ : 5184 ≤ Ξ) (hsm : 1 < |a| * (8 * Ξ ^ 3)) :
    Ξ ^ 9 * (1 + |a⁻¹|) ^ 2 ≤ Ξ ^ 16 := by
  have hΞ1 : 1 ≤ Ξ := by linarith
  have hΞ3 : 0 < Ξ ^ 3 := by positivity
  have ha0 : 0 < |a| := by
    by_contra h
    push Not at h
    have : |a| = 0 := le_antisymm h (abs_nonneg a)
    rw [this, zero_mul] at hsm
    linarith
  have hinv : |a⁻¹| ≤ 8 * Ξ ^ 3 := by
    rw [abs_inv]
    have h1 := mul_le_mul_of_nonneg_left hsm.le (inv_nonneg.mpr (abs_nonneg a))
    rw [mul_one, inv_mul_cancel_left₀ ha0.ne'] at h1
    exact h1
  have h1 : 1 + |a⁻¹| ≤ 9 * Ξ ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hΞ1]
  have h2 : (1 + |a⁻¹|) ^ 2 ≤ (9 * Ξ ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (9 * Ξ ^ 3) ^ 2 ≤ Ξ ^ 7 := by
    have : (9 * Ξ ^ 3) ^ 2 = 81 * Ξ ^ 6 := by ring
    rw [this]
    have h7 : Ξ ^ 7 = Ξ * Ξ ^ 6 := by ring
    rw [h7]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc Ξ ^ 9 * (1 + |a⁻¹|) ^ 2 ≤ Ξ ^ 9 * Ξ ^ 7 :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = Ξ ^ 16 := by ring

set_option maxHeartbeats 4000000 in
/-- **The steep broad engine with coefficient bounds** (`em_engine_main_steep_Na` with the
coefficient bound `Kc` of `b`, `Q₀`, `P` and of the hidden coordinates): the two tests have
coefficients at most `Cm (A Kc)^Cm`. The far-sheet test is replaced by the near one when `|a|` is
so small that no line needs it. -/
theorem emc_main_Na (q : ℕ) (hq : 3 ≤ q) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η W Na Kc : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 < η → 0 ≤ W → 0 ≤ Na →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, ∀ i, A⁻¹ ≤ Z ω i ∧ Z ω i + A⁻¹ ≤ 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b (Q₀ - P) (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        |a * ξ ω ^ 2 + eval (Z ω) b * ξ ω + eval (Z ω) (Q₀ - P)| ≤ η ∧
        A⁻¹ ≤ |2 * a * ξ ω + eval (Z ω) b|) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |a| * |eval z (clearedRow a b (Q₀ - P) e)| ≤ Na * (∑ i, |e i|) ^ 2) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      1 ≤ Kc → (∀ m, |b.coeff m| ≤ Kc) → (∀ m, |Q₀.coeff m| ≤ Kc) → (∀ m, |P.coeff m| ≤ Kc) →
      (∀ ω ∈ S, |ξ ω| ≤ Kc) → (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |x₀ l + t * x₁ l| ≤ Kc) →
      Cm * A ^ Cm * (η ^ (1 / Cm) * (1 + Na) + W) ≤ 1 →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        (∀ e, |T₁.coeff e| ≤ Cm * (A * Kc) ^ Cm) ∧ (∀ e, |T₂.coeff e| ≤ Cm * (A * Kc) ^ Cm) ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Cm * A ^ Cm * (η ^ (1 / Cm) + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  obtain ⟨Ce, hCe, hdich⟩ := engine_classes_dichotomy q hq
  obtain ⟨Cs, hCs, hsheets⟩ := emc_sheets q hq
  obtain ⟨Ct, hCt, htests⟩ := emc_tests q hq
  obtain ⟨KR, hKR⟩ : ∃ KR : ℝ,
      KR = (64 * (((2 * q + 2 : ℕ) : ℝ) + 1)) ^ (3 * (2 * q + 2)) := ⟨_, rfl⟩
  have hKR1 : 1 ≤ KR := by
    rw [hKR]
    apply one_le_pow₀
    have : (0 : ℝ) ≤ ((2 * q + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = Ce + Cs + Ct + ((9 * (2 * q + 2) : ℕ) : ℝ) + 2 := ⟨_, rfl⟩
  have h9D : (0 : ℝ) ≤ ((9 * (2 * q + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hEt1 : 1 ≤ Et := by rw [hEt]; linarith
  obtain ⟨c4, hc4def⟩ : ∃ c4 : ℝ, c4 = 2 * Ce * (2 * Ce + 1) * Cs * (4608 * KR) ^ 3 :=
    ⟨_, rfl⟩
  have hc4 : 0 ≤ c4 := by rw [hc4def]; positivity
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = 1 + 42 * Ce + 2 * Ce + Cs * (1 + 21 * Ce * (2 * Ce + 1)) +
      c4 + Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) + Cs * 16 ^ Cs * (1 + 432 * KR) :=
    ⟨_, rfl⟩
  have hKb1 : 1 ≤ Kb := by
    have h0 : 0 ≤ 42 * Ce + 2 * Ce + Cs * (1 + 21 * Ce * (2 * Ce + 1)) + c4 +
        Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) + Cs * 16 ^ Cs * (1 + 432 * KR) := by
      positivity
    rw [hKb]; linarith
  -- the constants of the coefficient bounds
  obtain ⟨C₃, hC₃, hcoefC⟩ :=
    Submission.Lib.K4QuadraticSheetCore.exists_coeffL1_bound_on_unit_cube (n := 3) 2
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨cg, hcgdef⟩ : ∃ cg : ℝ, cg = 27 + (((q + 1) ^ 3 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hcg0 : 0 ≤ cg := by rw [hcgdef]; positivity
  obtain ⟨cl, hcldef⟩ : ∃ cl : ℝ, cl = 1 + 6 * (8 + q * cg) := ⟨_, rfl⟩
  have hcl0 : 0 ≤ cl := by rw [hcldef]; positivity
  obtain ⟨cG, hcGdef⟩ : ∃ cG : ℝ, cG = cg + 8 * cl + cl ^ 2 := ⟨_, rfl⟩
  have hcG0 : 0 ≤ cG := by rw [hcGdef]; positivity
  obtain ⟨cr, hcrdef⟩ : ∃ cr : ℝ,
      cr = 9 * (64 * q ^ 2 * cg + 128 * cg + 128 * q * cg + 6 * q ^ 2 * cg ^ 2) := ⟨_, rfl⟩
  have hcr0 : 0 ≤ cr := by rw [hcrdef]; positivity
  have hCs16 : 0 ≤ Cs * 16 ^ Cs := by positivity
  obtain ⟨Kx, hKxdef⟩ : ∃ Kx : ℝ, Kx = 5184 + C₃ + Cs + Ct + 27 + cg + cl + cG + cr +
      432 * KR + Cs * 16 ^ Cs + 8 := ⟨_, rfl⟩
  have hKx5184 : 5184 ≤ Kx := by rw [hKxdef]; linarith
  have hC₃K : C₃ ≤ Kx := by rw [hKxdef]; linarith
  have hCsK : Cs ≤ Kx := by rw [hKxdef]; linarith
  have hCtK : Ct ≤ Kx := by rw [hKxdef]; linarith
  have h27K : 27 ≤ Kx := by rw [hKxdef]; linarith
  have hclK : cl ≤ Kx := by rw [hKxdef]; linarith
  have hcGK : cG ≤ Kx := by rw [hKxdef]; linarith
  have hcrK : cr ≤ Kx := by rw [hKxdef]; linarith
  have h432K : 432 * KR ≤ Kx := by rw [hKxdef]; linarith
  have hCs16K : Cs * 16 ^ Cs ≤ Kx := by rw [hKxdef]; linarith
  have h8K : 8 ≤ Kx := by rw [hKxdef]; linarith
  have hKx0 : 0 ≤ Kx := by linarith
  obtain ⟨Ex, hExdef⟩ : ∃ Ex : ℝ, Ex = Cs + Ct + Et + 5 := ⟨_, rfl⟩
  have hExCs : Cs ≤ Ex := by rw [hExdef]; linarith
  have hExCt : Ct ≤ Ex := by rw [hExdef]; linarith
  have hExEt : Et ≤ Ex := by rw [hExdef]; linarith
  have hEx5 : (5 : ℝ) ≤ Ex := by rw [hExdef]; linarith
  have hKx16 : 0 ≤ Kx ^ 16 := by positivity
  obtain ⟨Cm, hCmdef⟩ : ∃ Cm : ℝ, Cm = Kb + 8 * Et + 4 + 2 * Ce + Kx ^ 16 + 16 * Ex :=
    ⟨_, rfl⟩
  have hCm1 : 1 ≤ Cm := by rw [hCmdef]; linarith
  refine ⟨Cm, hCm1, ?_⟩
  intro a b Q₀ P Pk Ω _ μ _ S Z ξ wit A η W Na Kc ι z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη
    hW hNa hPA hdisc hPkc hPk1 hpos hcap hZ hwit hrowa hbox hdl hlres hκ hslope hev hKc hbc hQc
    hPc hξc hxlc hsmall

  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hCm0 : 0 < Cm := by linarith
  have hCe0 : 0 < Ce := by linarith
  -- the powers of `A`
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : ℝ, Λ₀ = A ^ Et := ⟨_, rfl⟩
  have hpow : ∀ x : ℝ, x ≤ Et → A ^ x ≤ Λ₀ := fun x hx => by
    rw [hΛ₀]; exact Real.rpow_le_rpow_of_exponent_le hA1 hx
  have hΛ₀1 : 1 ≤ Λ₀ := by rw [hΛ₀]; exact Real.one_le_rpow hA1 (by linarith)
  have hΛ₀0 : 0 < Λ₀ := by linarith
  have hACe : A ^ Ce ≤ Λ₀ := hpow Ce (by rw [hEt]; linarith)
  have hACs : A ^ Cs ≤ Λ₀ := hpow Cs (by rw [hEt]; linarith)
  have hACt : A ^ Ct ≤ Λ₀ := hpow Ct (by rw [hEt]; linarith)
  have hAA : A ≤ Λ₀ := by
    have h := hpow 1 (by linarith)
    rwa [Real.rpow_one] at h
  have hA3 : A ^ (3 * (2 * q + 2)) ≤ Λ₀ := by
    rw [← Real.rpow_natCast]
    apply hpow
    rw [hEt]
    have : ((3 * (2 * q + 2) : ℕ) : ℝ) ≤ ((9 * (2 * q + 2) : ℕ) : ℝ) := by
      exact_mod_cast (show 3 * (2 * q + 2) ≤ 9 * (2 * q + 2) by omega)
    linarith
  have hrmz : em_rmz q A ≤ KR * Λ₀ := by
    rw [hKR]
    exact (em_rmz_le q hA1).trans (mul_le_mul_of_nonneg_left hA3 (by positivity))
  have hrmz1 : 1 ≤ em_rmz q A := em_rmz_one_le q hA0.le
  have hACm : Λ₀ ^ 8 ≤ A ^ Cm := by
    rw [hΛ₀, ← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    apply Real.rpow_le_rpow_of_exponent_le hA1
    rw [hCmdef]; push_cast; linarith
  have hKbCm : Kb ≤ Cm := by rw [hCmdef]; linarith
  have hCmA : Kb * Λ₀ ^ 8 ≤ Cm * A ^ Cm :=
    mul_le_mul hKbCm hACm (by positivity) (by linarith)
  have hL1 : 1 ≤ Kb * Λ₀ ^ 8 := one_le_mul_of_one_le_of_one_le hKb1 (one_le_pow₀ hΛ₀1)
  have hcK : ∀ c : ℝ, 0 ≤ c → c ≤ Kb → ∀ k : ℕ, k ≤ 8 → c * Λ₀ ^ k ≤ Kb * Λ₀ ^ 8 :=
    fun c hc0 hcKb k hk => mul_le_mul hcKb (pow_le_pow_right₀ hΛ₀1 hk) (by positivity)
      (by linarith)
  -- the precision `ε = η^(1/Cm)`
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = η ^ (1 / Cm) := ⟨_, rfl⟩
  rw [← hεdef] at hsmall
  simp only [← hεdef]
  have hε0 : 0 < ε := by rw [hεdef]; exact Real.rpow_pos_of_pos hη _
  have hmaster : Kb * Λ₀ ^ 8 * (ε * (1 + Na) + W) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hCmA (by positivity)).trans hsmall
  have hmε : Kb * Λ₀ ^ 8 * ε ≤ 1 := by
    have : ε ≤ ε * (1 + Na) + W := by nlinarith
    calc Kb * Λ₀ ^ 8 * ε ≤ Kb * Λ₀ ^ 8 * (ε * (1 + Na) + W) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 := hmaster
  have hε1 : ε ≤ 1 := by nlinarith
  have hη1 : η ≤ 1 := em_eta_le_one hη hCm1 (by rw [← hεdef]; exact hε1)
  have hηε : η ≤ ε := by rw [hεdef]; exact em_eta_le_root hη hη1 hCm1
  have hη4 : η ^ (1 / 4 : ℝ) ≤ ε := by
    rw [hεdef]
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1
      (one_div_le_one_div_of_le (by norm_num) (by rw [hCmdef]; linarith))
  have hηCe : η ^ (1 / (2 * Ce)) ≤ ε := by
    rw [hεdef]
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1
      (one_div_le_one_div_of_le (by linarith) (by rw [hCmdef]; linarith))
  -- the source rows
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hpos
  have hZbox : ∀ ω ∈ S, Z ω ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    intro ω hω
    have hAi : 0 < A⁻¹ := by positivity
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (hZ ω hω i).1; simp only [Pi.zero_apply]; linarith
    · have := (hZ ω hω i).2; simp only [Pi.one_apply]; linarith
  have hg : (Q₀ - P).totalDegree ≤ q :=
    (totalDegree_sub _ _).trans (max_le (hQ₀.trans (by omega)) hP)
  have hqm0 : ∀ y, 0 ≤ qmass (ec_rowMat a b (Q₀ - P) y) := fun y => by
    unfold qmass; positivity
  obtain ⟨Kf, hKf⟩ : ∃ K : ℝ, ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1,
      qmass (ec_rowMat a b (Q₀ - P) y) ≤ K := by
    refine ⟨12 * ∑ i, Submission.Lib.K4ChartLifting.coeffL1
      (clearedRow a b (Q₀ - P) (ec_sixDir i)),
      fun y hy => ec_qmass_le_of_six _ (ec_rowMat_isSymm a b _ y) _ fun i => ?_⟩
    have hy1 : ∀ k, |y k| ≤ 1 := fun k => abs_le.mpr
      ⟨by have := hy.1 k; simp only [Pi.zero_apply] at this; linarith,
        by have := hy.2 k; simpa using this⟩
    rw [← ec_eval_clearedRow]
    exact (Submission.Lib.K4QuadraticSheetCore.abs_eval_le_coeffL1 _ y hy1).trans
      (Finset.single_le_sum (f := fun j => Submission.Lib.K4ChartLifting.coeffL1
        (clearedRow a b (Q₀ - P) (ec_sixDir j)))
        (fun j _ => Submission.Lib.K4ChartLifting.coeffL1_nonneg _) (Finset.mem_univ i))
  have hfNa : ∀ ω ∈ S, |a| * qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ 21 * Na := by
    intro ω hω
    rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | ha0
    · rw [← ha0, zero_mul]; positivity
    · have ha0' : |a| ≠ 0 := ha0.ne'
      have h := ec_qmass_le_of_qform _ (ec_rowMat_isSymm a b _ (Z ω)) (Na / |a|) (fun e => by
        rw [← ec_eval_clearedRow, div_mul_eq_mul_div, le_div_iff₀ ha0]
        have := hrowa (Z ω) (hZbox ω hω) e
        linarith)
      calc |a| * qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ |a| * (21 * (Na / |a|)) :=
            mul_le_mul_of_nonneg_left h ha0.le
        _ = 21 * Na := by field_simp
  obtain ⟨F, hFdef⟩ : ∃ F : Set ℝ, F = (fun ω => qmass (ec_rowMat a b (Q₀ - P) (Z ω))) '' S :=
    ⟨_, rfl⟩
  have hFbdd : BddAbove F :=
    ⟨Kf, by rw [hFdef]; rintro _ ⟨ω, hω, rfl⟩; exact hKf _ (hZbox ω hω)⟩
  have hFne : F.Nonempty := ⟨_, by rw [hFdef]; exact ⟨ω₀, hω₀, rfl⟩⟩
  obtain ⟨Nsup, hNsupdef⟩ : ∃ N : ℝ, N = sSup F := ⟨_, rfl⟩
  have hfle : ∀ ω ∈ S, qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ Nsup := fun ω hω => by
    rw [hNsupdef]; exact le_csSup hFbdd (by rw [hFdef]; exact ⟨ω, hω, rfl⟩)
  have hN0 : 0 ≤ Nsup := (hqm0 _).trans (hfle ω₀ hω₀)
  have haN : |a| * Nsup ≤ 21 * Na := by
    rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | ha0
    · rw [← ha0, zero_mul]; positivity
    · have ha0' : |a| ≠ 0 := ha0.ne'
      have h : Nsup ≤ 21 * Na / |a| := by
        rw [hNsupdef]
        refine csSup_le hFne ?_
        rw [hFdef]
        rintro _ ⟨ω, hω, rfl⟩
        show qmass (ec_rowMat a b (Q₀ - P) (Z ω)) ≤ 21 * Na / |a|
        rw [le_div_iff₀ ha0]
        have := hfNa ω hω
        linarith
      calc |a| * Nsup ≤ |a| * (21 * Na / |a|) := mul_le_mul_of_nonneg_left h ha0.le
        _ = 21 * Na := by field_simp
  have hsrc : ∀ ω ∈ S, ∀ e : Fin 3 → ℝ,
      |eval (Z ω) (clearedRow a b (Q₀ - P) e)| ≤ Nsup * (∑ i, |e i|) ^ 2 := by
    intro ω hω e
    rw [ec_eval_clearedRow]
    exact (ec_abs_qform_le _ _).trans (mul_le_mul_of_nonneg_right (hfle ω hω) (sq_nonneg _))
  have hboxrows := em_box_rows q a b (Q₀ - P) hb hg μ S Z A Nsup hA hpos hcap hZbox hN0 hsrc
  -- the coefficient scale `Ξ = Kx (A Kc)^Ex`
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : ℝ, Θ = A * Kc := ⟨_, rfl⟩
  have hΘ1 : 1 ≤ Θ := by rw [hΘdef]; exact one_le_mul_of_one_le_of_one_le hA1 hKc
  have hAΘ : A ≤ Θ := by rw [hΘdef]; exact le_mul_of_one_le_right hA0.le hKc
  have hKcΘ : Kc ≤ Θ := by rw [hΘdef]; exact le_mul_of_one_le_left (by linarith) hA1
  obtain ⟨Ξ, hΞdef⟩ : ∃ Ξ : ℝ, Ξ = Kx * Θ ^ Ex := ⟨_, rfl⟩
  have hΞK : ∀ X c k : ℝ, 0 ≤ c → c ≤ Kx → k ≤ Ex → X ≤ c * Θ ^ k → X ≤ Ξ :=
    fun X c k hc0 hcK hk hX => by rw [hΞdef]; exact emc_le_Xi hΘ1 hc0 hcK hk hX
  have hΞn : ∀ (X c : ℝ) (k : ℕ), 0 ≤ c → c ≤ Kx → (k : ℝ) ≤ Ex → X ≤ c * Θ ^ k → X ≤ Ξ :=
    fun X c k hc0 hcK hk hX => hΞK X c k hc0 hcK hk (by rw [Real.rpow_natCast]; exact hX)
  have hΞ5184 : 5184 ≤ Ξ := hΞn 5184 5184 0 (by norm_num) hKx5184 (by push_cast; linarith)
    (by rw [pow_zero, mul_one])
  have hΞ1 : 1 ≤ Ξ := by linarith
  have hΞ4 : Ξ ≤ 4 * Ξ ^ 3 := by
    have : Ξ ≤ Ξ ^ 3 := le_self_pow₀ hΞ1 (by norm_num)
    linarith
  have hcb : coeffL1 b ≤ 8 * Kc := by
    have h := coeffL1_le_of_coeff_le b hb Kc hbc
    norm_num at h
    exact h
  have hcQ : coeffL1 Q₀ ≤ 27 * Kc := by
    have h := coeffL1_le_of_coeff_le Q₀ hQ₀ Kc hQc
    norm_num at h
    exact h
  have hcg : coeffL1 (Q₀ - P) ≤ cg * Kc := by
    have h1 := coeffL1_sub_le Q₀ P
    have h2 := coeffL1_le_of_coeff_le P hP Kc hPc
    rw [hcgdef]
    linarith
  have hcbΞ : coeffL1 b ≤ Ξ := hΞn _ 8 1 (by norm_num) h8K (by push_cast; linarith)
    (by rw [pow_one]; linarith)
  have hcQΞ : coeffL1 Q₀ ≤ Ξ := hΞn _ 27 1 (by norm_num) h27K (by push_cast; linarith)
    (by rw [pow_one]; linarith)
  have hAΞ : A ≤ Ξ := hΞn _ 1 1 (by norm_num) (by linarith) (by push_cast; linarith)
    (by rw [pow_one, one_mul]; exact hAΘ)
  have hKcΞ : Kc ≤ Ξ := hΞn _ 1 1 (by norm_num) (by linarith) (by push_cast; linarith)
    (by rw [pow_one, one_mul]; exact hKcΘ)
  have hC₃Ξ : C₃ ≤ Ξ := hΞn _ C₃ 0 hC₃.le hC₃K (by push_cast; linarith)
    (by rw [pow_zero, mul_one])
  have hCsΞ : Cs * A ^ Cs ≤ Ξ := hΞK _ Cs Cs (by linarith) hCsK hExCs
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA0.le hAΘ (by linarith)) (by linarith))
  have hCtΞ : Ct * A ^ Ct ≤ Ξ := hΞK _ Ct Ct (by linarith) hCtK hExCt
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA0.le hAΘ (by linarith)) (by linarith))
  have hCtA0 : 0 ≤ Ct * A ^ Ct := by positivity
  have hNsupK : Nsup ≤ 9 * (coeffL1 b ^ 2 * (q * (q * coeffL1 (Q₀ - P))) +
      2 * coeffL1 (Q₀ - P) * coeffL1 b ^ 2 + 2 * coeffL1 b ^ 2 * (q * coeffL1 (Q₀ - P)) +
      2 * |a| * (2 * coeffL1 (Q₀ - P) * (q * (q * coeffL1 (Q₀ - P))) +
        (q * coeffL1 (Q₀ - P)) ^ 2)) := by
    rw [hNsupdef]
    exact csSup_le hFne (by
      rw [hFdef]
      rintro _ ⟨ω, hω, rfl⟩
      exact emc_qmass_rowMat_box a hb hg (hZbox ω hω))
  have hNsupΞ : Nsup ≤ Ξ := hNsupK.trans (hΞn _ cr 3 hcr0 hcrK (by push_cast; linarith)
    (by rw [hcrdef, hΘdef]; exact emc_rowmass_bound hA1 hKc ha hcb hcg hcg0))
  have hthr : 2 * A * (Kc + 3 * Ξ ^ 2) ≤ 8 * Ξ ^ 3 :=
    emc_thr hA0.le (by linarith) hAΞ hKcΞ hΞ1
  have hKbc : ∀ c : ℝ, c = 42 * Ce ∨ c = 2 * Ce ∨ c = Cs * (1 + 21 * Ce * (2 * Ce + 1)) ∨
      c = c4 ∨ c = Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) ∨
      c = Cs * 16 ^ Cs * (1 + 432 * KR) → c ≤ Kb := by
    intro c hc
    have h1 : 0 ≤ 42 * Ce := by positivity
    have h2 : 0 ≤ 2 * Ce := by positivity
    have h3 : 0 ≤ Cs * (1 + 21 * Ce * (2 * Ce + 1)) := by positivity
    have h5 : 0 ≤ Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) := by positivity
    have h6 : 0 ≤ Cs * 16 ^ Cs * (1 + 432 * KR) := by positivity
    rw [hKb]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hCtA : Ct * A ^ Ct ≤ Cm * A ^ Cm := by
    have h1 : Ct ≤ Kb := by
      have h0 : (1 : ℝ) ≤ 2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4 := by
        have : 0 ≤ Ce * (1 + 2 * Ce) + Cs + Cs * c4 := by positivity
        linarith
      exact (le_mul_of_one_le_right (by positivity) h0).trans
        (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have h3 := hcK Ct (by positivity) h1 1 (by norm_num)
    rw [pow_one] at h3
    have h4 : Ct * A ^ Ct ≤ Ct * Λ₀ := mul_le_mul_of_nonneg_left hACt (by positivity)
    linarith [hCmA]
  have h1C : (1 : ℝ) ≤ Cm * A ^ Cm := hL1.trans hCmA
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = ε * (1 + Na) + W := ⟨_, rfl⟩
  rw [← hYdef] at hmaster
  have hεNa0 : 0 ≤ ε * Na := mul_nonneg hε0.le hNa
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  have hεWY : ε + W ≤ Y := by rw [hYdef]; linarith
  have hεNaY : ε * Na ≤ Y := by rw [hYdef]; linarith
  have hεW0 : 0 ≤ ε + W := by positivity
  have hACs0 : 0 < A ^ Cs := Real.rpow_pos_of_pos hA0 _
  have hACe0 : 0 < A ^ Ce := Real.rpow_pos_of_pos hA0 _
  have hACt0 : 0 < A ^ Ct := Real.rpow_pos_of_pos hA0 _
  have hΛε : Ce * Λ₀ * ε ≤ Ce * Λ₀ ^ 2 * ε := by
    have h3 : Λ₀ ≤ Λ₀ ^ 2 := le_self_pow₀ hΛ₀1 (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCe0.le) hε0.le
  have hfinal : Kb * Λ₀ ^ 8 * (ε + W) ≤ Cm * A ^ Cm * (ε + W) :=
    mul_le_mul_of_nonneg_right hCmA hεW0
  have hfinal1 : Kb * Λ₀ ^ 8 * (ε + W) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hεWY (by positivity)).trans hmaster
  have key : ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
      coeffL1 T₁ ≤ Ξ ^ 9 ∧ coeffL1 T₂ ≤ Ξ ^ 9 * (1 + |a⁻¹|) ^ 2 ∧
      ∀ l, ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
        ((∀ t ∈ Icc (0 : ℝ) 1,
          |eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ) T| ≤
            Cm * A ^ Cm * (ε + W) ∧
          |eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
            (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
          |eval (Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l) : Fin 4 → ℝ)
            (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
          (2 * A)⁻¹ ≤ |eval (Fin.snoc (fun i => z₀ l i + tev l * d l i)
            (x₀ l + tev l * x₁ l) : Fin 4 → ℝ) (pderiv (Fin.last 3) T)|) ∧
        (T ≠ T₁ → 1 < |a| * (8 * Ξ ^ 3)) := by
    by_cases hcurv : η ^ (1 / 4 : ℝ) < Nsup
    · -- the curved case: a near-maximal source point
      have h4pos : 0 < η ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hη _
      have hNpos : 0 < Nsup := h4pos.trans hcurv
      obtain ⟨x, hxF, hxlt⟩ := exists_lt_of_lt_csSup hFne
        (show Nsup / 2 < sSup F by rw [← hNsupdef]; linarith)
      rw [hFdef] at hxF
      obtain ⟨ωs, hωs, rfl⟩ := hxF
      have hxs : Nsup / 2 < qmass (ec_rowMat a b (Q₀ - P) (Z ωs)) := hxlt
      obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = η ^ (1 / 4 : ℝ) * Nsup := ⟨_, rfl⟩
      obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 2 * Ce * A * η ^ (1 / (2 * Ce)) := ⟨_, rfl⟩
      have hηCe0 : 0 < η ^ (1 / (2 * Ce)) := Real.rpow_pos_of_pos hη _
      have hθ0 : 0 < θ := by rw [hθdef]; exact mul_pos h4pos hNpos
      have hs0 : 0 < s := by rw [hsdef]; positivity
      have hsε : s ≤ 2 * Ce * Λ₀ * ε := by
        rw [hsdef]
        have h1 : 2 * Ce * A ≤ 2 * Ce * Λ₀ := mul_le_mul_of_nonneg_left hAA (by positivity)
        calc 2 * Ce * A * η ^ (1 / (2 * Ce)) ≤ 2 * Ce * Λ₀ * η ^ (1 / (2 * Ce)) :=
              mul_le_mul_of_nonneg_right h1 hηCe0.le
          _ ≤ 2 * Ce * Λ₀ * ε := mul_le_mul_of_nonneg_left hηCe (by positivity)
      have hs1 : s ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right
          (hcK (2 * Ce) (by positivity) (hKbc _ (Or.inr (Or.inl rfl))) 1 (by norm_num)) hε0.le
        rw [pow_one] at h
        linarith
      have hdsmall : Ce * (A / s) ^ Ce * (η / θ + η) ≤ 1 := by
        rw [hsdef, hθdef]; exact em_dich_small hCe hA0 hη hη1 hcurv
      rcases hdich a b (Q₀ - P) P Pk μ S Z wit A η θ s Nsup hb hg hP hPk hA ha hη.le hθ0 hs0 hs1
        hN0 hPA hPkc hPk1 hpos hcap hZbox
        (fun ω hω => ⟨(hwit ω hω).1, (hwit ω hω).2.1, (hwit ω hω).2.2.1, (hwit ω hω).2.2.2.1,
          (hwit ω hω).2.2.2.2.1, hsrc ω hω⟩) hdsmall with
        ⟨M, P7, hMs, hMq, hMd, hP7, hP7s, hcls⟩ | hflat
      swap
      · -- the flat branch contradicts the near-maximal source point
        exfalso
        have hq := ec_qmass_le_of_qform _ (ec_rowMat_isSymm a b (Q₀ - P) (Z ωs))
          (Ce * A ^ Ce * θ) (fun e => by
            rw [← ec_eval_clearedRow]; exact hflat _ (hZbox ωs hωs) e)
        have h42 := mul_le_mul_of_nonneg_right
          (hcK (42 * Ce) (by positivity) (hKbc _ (Or.inl rfl)) 1 (by norm_num)) hε0.le
        rw [pow_one] at h42
        have h42' : 42 * Ce * A ^ Ce * η ^ (1 / 4 : ℝ) ≤ 1 := by
          have h1 : 42 * Ce * A ^ Ce ≤ 42 * Ce * Λ₀ :=
            mul_le_mul_of_nonneg_left hACe (by positivity)
          have h2 := mul_le_mul h1 hη4 h4pos.le (by positivity)
          linarith
        have h3 := mul_le_mul_of_nonneg_right h42' hNpos.le
        rw [hθdef] at hq
        linarith
      -- the curved branch: one conic class
      obtain ⟨ρ₀, hρ₀def⟩ : ∃ ρ₀ : ℝ, ρ₀ = Ce * A ^ Ce * (s + η ^ (1 / 4 : ℝ)) := ⟨_, rfl⟩
      have hρ₀0 : 0 ≤ ρ₀ := by rw [hρ₀def]; positivity
      have hR₀ : Ce * A ^ Ce * (s * Nsup + θ) = ρ₀ * Nsup := by rw [hρ₀def, hθdef]; ring
      have hR₀0 : 0 ≤ ρ₀ * Nsup := mul_nonneg hρ₀0 hN0
      have hρε : ρ₀ ≤ Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε := by
        have h1 : ρ₀ ≤ Ce * Λ₀ * (2 * Ce * Λ₀ * ε + ε) := by
          rw [hρ₀def]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hACe hCe0.le) (add_le_add hsε hη4)
            (by positivity) (by positivity)
        linarith
      -- a direction where the cleared row at the source point is large
      obtain ⟨k, hk⟩ : ∃ k, Nsup / 24 < |qform (ec_rowMat a b (Q₀ - P) (Z ωs)) (ec_sixDir k)| := by
        by_contra hcon
        have := ec_qmass_le_of_six _ (ec_rowMat_isSymm a b (Q₀ - P) (Z ωs)) (Nsup / 24)
          (fun k => le_of_not_gt fun h => hcon ⟨k, h⟩)
        linarith
      obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = ∑ i, |ec_sixDir k i| := ⟨_, rfl⟩
      have hσ1 : 1 ≤ σ := by rw [hσdef]; exact em_sixDir_l1_ge k
      have hσ2 : σ ≤ 2 := by rw [hσdef]; exact ec_sixDir_l1 k
      have hσ0 : 0 < σ := by linarith
      have he1 : ∑ i, |σ⁻¹ * ec_sixDir k i| = 1 := by
        simp only [abs_mul, abs_inv, abs_of_pos hσ0]
        rw [← Finset.mul_sum, ← hσdef, inv_mul_cancel₀ hσ0.ne']
      have hrowe : Nsup / 96 ≤
          |eval (Z ωs) (clearedRow a b (Q₀ - P) (fun i => σ⁻¹ * ec_sixDir k i))| := by
        rw [ec_eval_clearedRow, em_qform_smul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hσi : 1 / 4 ≤ σ⁻¹ ^ 2 := by
          rw [inv_pow, one_div]
          have h := pow_le_pow_left₀ hσ0.le hσ2 2
          exact inv_anti₀ (by positivity) (by linarith [show (2 : ℝ) ^ 2 = 4 by norm_num])
        have := mul_le_mul hσi hk.le (by positivity) (by positivity)
        linarith
      -- stage III
      obtain ⟨K₀, hK₀def⟩ : ∃ K₀ : ℝ, K₀ = 4608 * em_rmz q A := ⟨_, rfl⟩
      obtain ⟨Nc, hNcdef⟩ : ∃ Nc : ℝ, Nc = 48 * em_rmz q A * Nsup := ⟨_, rfl⟩
      have hK₀1 : 1 ≤ K₀ := by rw [hK₀def]; linarith
      have hK₀0 : 0 ≤ K₀ := by linarith
      have hNsNc : Nsup ≤ Nc := by
        rw [hNcdef]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 48 * em_rmz q A by linarith) hN0
        linarith
      have hNcbox : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
          |eval z (clearedRow a b (Q₀ - P) e)| ≤ Nc * (∑ i, |e i|) ^ 2 := by
        rw [hNcdef]; exact hboxrows
      have hNcatt : Nc ≤ K₀ * (|eval (Z ωs) (clearedRow a b (Q₀ - P)
          (fun i => σ⁻¹ * ec_sixDir k i))| + ρ₀ * Nsup) := by
        rw [hNcdef, hK₀def]
        have h1 : 0 ≤ em_rmz q A := by linarith
        have h2 := mul_le_mul_of_nonneg_left hrowe h1
        have h3 := mul_nonneg h1 hR₀0
        linarith
      have hsm3 : Cs * A ^ Cs * (η + |a| * (ρ₀ * Nsup)) ≤ 1 := by
        have h1 : |a| * (ρ₀ * Nsup) ≤ Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε * (21 * Na) := by
          calc |a| * (ρ₀ * Nsup) = ρ₀ * (|a| * Nsup) := by ring
            _ ≤ Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε * (21 * Na) :=
              mul_le_mul hρε haN (by positivity) (by positivity)
        have hΛ2 : 1 ≤ Λ₀ ^ 2 := one_le_pow₀ hΛ₀1
        have h2 : ε ≤ Λ₀ ^ 2 * Y := by
          have := mul_le_mul_of_nonneg_right hΛ2 hY0; linarith
        have h3 : Λ₀ ^ 2 * (ε * Na) ≤ Λ₀ ^ 2 * Y :=
          mul_le_mul_of_nonneg_left hεNaY (by positivity)
        have h4 : Ce * (2 * Ce + 1) * (Λ₀ ^ 2 * (ε * Na)) ≤ Ce * (2 * Ce + 1) * (Λ₀ ^ 2 * Y) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h5 : η + |a| * (ρ₀ * Nsup) ≤ (1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 2 * Y := by
          linarith
        have h6 : Cs * A ^ Cs * (η + |a| * (ρ₀ * Nsup)) ≤
            Cs * (1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 3 * Y := by
          calc Cs * A ^ Cs * (η + |a| * (ρ₀ * Nsup))
              ≤ Cs * Λ₀ * ((1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 2 * Y) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity)) h5 (by positivity)
                  (by positivity)
            _ = Cs * (1 + 21 * Ce * (2 * Ce + 1)) * Λ₀ ^ 3 * Y := by ring
        have h7 := mul_le_mul_of_nonneg_right
          (hcK _ (by positivity) (hKbc _ (Or.inr (Or.inr (Or.inl rfl)))) 3 (by norm_num)) hY0
        linarith
      obtain ⟨ℓ, φ₂, μs, hℓ, hφ₂, hNcμ, -, htay, hℓeq, hφbox, hcl⟩ := hsheets a b (Q₀ - P) M P7
        (Z ωs)
        (ξ ωs) A η (ρ₀ * Nsup) Nc W K₀ z₀ d x₀ x₁ κ tev hb hg hA ha hη.le hR₀0 hW hMs hMq hMd
        hP7 hP7s hdisc (fun z hz i => (hcls z hz i).1.trans hR₀.le) (hZ ωs hωs)
        (hwit ωs hωs).2.2.2.2.2.1 (hwit ωs hωs).2.2.2.2.2.2 hK₀1 hNcbox
        ⟨fun i => σ⁻¹ * ec_sixDir k i, he1, hNcatt⟩ hbox hdl hlres hκ hslope hev hsm3
      -- absorbing the row error into the curvature
      obtain ⟨Xs, hXsdef⟩ : ∃ Xs : ℝ, Xs = Cs * A ^ Cs * K₀ ^ 3 := ⟨_, rfl⟩
      have hXs0 : 0 ≤ Xs := by rw [hXsdef]; positivity
      have hXsΛ : Xs ≤ Cs * (4608 * KR) ^ 3 * Λ₀ ^ 4 := by
        have hK₀Λ : K₀ ≤ 4608 * KR * Λ₀ := by rw [hK₀def]; linarith
        rw [hXsdef]
        calc Cs * A ^ Cs * K₀ ^ 3 ≤ Cs * Λ₀ * (4608 * KR * Λ₀) ^ 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity))
                (pow_le_pow_left₀ hK₀0 hK₀Λ 3) (by positivity) (by positivity)
          _ = Cs * (4608 * KR) ^ 3 * Λ₀ ^ 4 := by ring
      have hρXc : ρ₀ * Xs ≤ c4 / 2 * Λ₀ ^ 6 * ε := by
        calc ρ₀ * Xs ≤ (Ce * (2 * Ce + 1) * Λ₀ ^ 2 * ε) * (Cs * (4608 * KR) ^ 3 * Λ₀ ^ 4) :=
              mul_le_mul hρε hXsΛ hXs0 (by positivity)
          _ = c4 / 2 * Λ₀ ^ 6 * ε := by rw [hc4def]; ring
      have hc4ε : c4 * Λ₀ ^ 6 * ε ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right
          (hcK c4 hc4 (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) 6 (by norm_num)) hε0.le
        linarith
      have hρX : ρ₀ * Xs ≤ 1 / 2 := by linarith
      have hR₀μ : ρ₀ * Nsup ≤ 2 * ρ₀ * Xs * |μs| := by
        have h1 : ρ₀ * Nsup ≤ ρ₀ * Nc := mul_le_mul_of_nonneg_left hNsNc hρ₀0
        have h2 : ρ₀ * Nc ≤ ρ₀ * (Xs * (|μs| + ρ₀ * Nsup)) :=
          mul_le_mul_of_nonneg_left (by rw [hXsdef]; exact hNcμ) hρ₀0
        have h3 : ρ₀ * Xs * (ρ₀ * Nsup) ≤ 1 / 2 * (ρ₀ * Nsup) :=
          mul_le_mul_of_nonneg_right hρX hR₀0
        linarith
      obtain ⟨E₀, hE₀def⟩ : ∃ E₀ : ℝ, E₀ = Cs * A ^ Cs * (η + W) := ⟨_, rfl⟩
      obtain ⟨E₁, hE₁def⟩ : ∃ E₁ : ℝ, E₁ = Cs * A ^ Cs * (2 * ρ₀ * Xs) := ⟨_, rfl⟩
      have hE₀0 : 0 ≤ E₀ := by rw [hE₀def]; positivity
      have hE₁0 : 0 ≤ E₁ := by rw [hE₁def]; positivity
      have hErr : Cs * A ^ Cs * (η + ρ₀ * Nsup + W) ≤ E₀ + E₁ * |μs| := by
        rw [hE₀def, hE₁def]
        have := mul_le_mul_of_nonneg_left hR₀μ (by positivity : (0 : ℝ) ≤ Cs * A ^ Cs)
        linarith
      have hErr' : Cs * A ^ Cs * (η + ρ₀ * Nsup) ≤ E₀ + E₁ * |μs| := by
        have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Cs * A ^ Cs)
        linarith
      -- stage IV
      obtain ⟨U, hUdef⟩ : ∃ U : ℝ, U = Λ₀ ^ 7 * (ε + W) := ⟨_, rfl⟩
      have hUk : ∀ k : ℕ, k ≤ 7 → Λ₀ ^ k * (ε + W) ≤ U := fun k hk => by
        rw [hUdef]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ₀1 hk) hεW0
      have hU0 := hUk 0 (by norm_num)
      have hU1 := hUk 1 (by norm_num)
      have hU2 := hUk 2 (by norm_num)
      have hU7 := hUk 7 le_rfl
      rw [pow_zero, one_mul] at hU0
      rw [pow_one] at hU1
      have hεU : ε ≤ U := by linarith
      have hWU : W ≤ U := by linarith
      have hΛ2U : Λ₀ ^ 2 * ε ≤ U := by
        have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Λ₀ ^ 2); linarith
      have hΛ7U : Λ₀ ^ 7 * ε ≤ U := by
        have := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ Λ₀ ^ 7); linarith
      have hJ' : Ce * A ^ Ce * (η + s) ≤ Ce * (1 + 2 * Ce) * U := by
        have h1 : Ce * A ^ Ce * (η + s) ≤ Ce * Λ₀ * (ε + 2 * Ce * Λ₀ * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hACe hCe0.le) (add_le_add hηε hsε)
            (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hΛ2U (by positivity : (0 : ℝ) ≤ Ce * (1 + 2 * Ce))
        linarith
      have hE₀U : E₀ ≤ Cs * U := by
        rw [hE₀def]
        have h1 : Cs * A ^ Cs * (η + W) ≤ Cs * Λ₀ * (ε + W) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity)) (by linarith)
            (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hU1 (by positivity : (0 : ℝ) ≤ Cs)
        linarith
      have hE₁U : E₁ ≤ Cs * c4 * U := by
        rw [hE₁def]
        have h1 : Cs * A ^ Cs * (2 * ρ₀ * Xs) ≤ Cs * Λ₀ * (c4 * Λ₀ ^ 6 * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hACs (by positivity)) (by linarith)
            (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hΛ7U (by positivity : (0 : ℝ) ≤ Cs * c4)
        have h3 : Cs * Λ₀ * (c4 * Λ₀ ^ 6 * ε) = Cs * c4 * (Λ₀ ^ 7 * ε) := by ring
        linarith
      have hTst : Ct * A ^ Ct * (η + Ce * A ^ Ce * (η + s) + E₀ + E₁ + W) ≤
          Kb * Λ₀ ^ 8 * (ε + W) := by
        have h1 : η + Ce * A ^ Ce * (η + s) + E₀ + E₁ + W ≤
            (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * U := by
          linarith
        have h2 : Ct * A ^ Ct * (η + Ce * A ^ Ce * (η + s) + E₀ + E₁ + W) ≤
            Ct * Λ₀ * ((2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * U) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hACt (by positivity)) h1 (by positivity)
            (by positivity)
        have h3 : Ct * Λ₀ * ((2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * U) =
            Ct * (2 + Ce * (1 + 2 * Ce) + Cs + Cs * c4) * Λ₀ ^ 8 * (ε + W) := by
          rw [hUdef]; ring
        have h4 := mul_le_mul_of_nonneg_right (hcK _ (by positivity)
          (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) 8 le_rfl) hεW0
        linarith
      -- the size of the sheet and the coefficient norms
      have hzs : Z ωs ∈ Icc (0 : Fin 3 → ℝ) 1 := hZbox ωs hωs
      have hcℓ0 : coeffL1 ℓ ≤ cl * (A * Kc) ^ 2 := by
        rw [hℓeq, hcldef]
        exact emc_tangent_bound hb hg hzs hA1 hKc (hwit ωs hωs).2.2.2.2.2.2 (hξc ωs hωs) hcb hcg
          hcg0
      have hcℓ : coeffL1 ℓ ≤ Ξ := hΞn _ cl 2 hcl0 hclK (by push_cast; linarith)
        (by rw [hΘdef]; exact hcℓ0)
      have hGbΞ : coeffL1 (Q₀ - P) + coeffL1 b * coeffL1 ℓ + |a| * coeffL1 ℓ ^ 2 ≤ Ξ :=
        hΞn _ cG 5 hcG0 hcGK (by push_cast; linarith)
          (by rw [hcGdef, hΘdef]; exact emc_shearG_bound hA1 hKc ha hcb hcg hcℓ0 hcg0 hcl0)
      have hGb0 : 0 ≤ coeffL1 (Q₀ - P) + coeffL1 b * coeffL1 ℓ + |a| * coeffL1 ℓ ^ 2 := by
        have := coeffL1_nonneg (Q₀ - P)
        have := coeffL1_nonneg b
        have := coeffL1_nonneg ℓ
        positivity
      have hXs1 : 1 ≤ Xs := by
        rw [hXsdef]
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCs
          (Real.one_le_rpow hA1 (by linarith))) (one_le_pow₀ hK₀1)
      have hρ₀1 : ρ₀ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hXs1 hρ₀0
        linarith
      have hRΞ : ρ₀ * Nsup ≤ Ξ := by
        have := mul_le_mul_of_nonneg_right hρ₀1 hN0
        linarith
      have hφ2 : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z φ₂| ≤ 2 * Ξ ^ 2 := by
        intro z hz
        refine (hφbox _ hGb0 (fun z hz => emc_abs_eval_shearG a b (Q₀ - P) ℓ hz) z hz).trans ?_
        have h1 := mul_le_mul hCsΞ (add_le_add hGbΞ hRΞ) (by positivity) (by positivity)
        have h2 : Ξ * (Ξ + Ξ) = 2 * Ξ ^ 2 := by ring
        linarith
      obtain ⟨hΦbox, hcφ⟩ := emc_phi_chain hℓ hφ₂ hcoefC hC₃Ξ hΞ1 hcℓ hφ2
      have hF₁b : ∀ l, |x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ -
          eval (fun i => z₀ l i + tev l * d l i) φ₂| ≤ Kc + 3 * Ξ ^ 2 := fun l =>
        emc_F₁_bound (hxlc l (tev l) (hev l).1) (hΦbox _ (hbox l (tev l) (hev l).1))
      obtain ⟨T₁, T₂, hT₁, hT₂, hcT₁, hcT₂, hT⟩ := htests a b Q₀ P M P7 (Z ωs) ℓ φ₂ μs A η
        (Ce * A ^ Ce * (η + s)) E₀ E₁ W (4 * Ξ ^ 3) z₀ d x₀ x₁ κ tev hb hQ₀ hP hℓ hφ₂ hA ha
        hη.le
        (by positivity) hE₀0 hE₁0 hW hMs hMq hP7 hP7s (hZ ωs hωs) hPA
        (fun z hz i => (hcls z hz i).2) (fun z hz => (htay z hz).trans hErr')
        hbox hlres hκ hslope hev
        (fun l => by
          obtain ⟨h1, h2⟩ := hcl l
          exact ⟨fun h t ht => (h1 h t ht).trans hErr,
            fun h => ⟨(h2 h).1, fun t ht => ((h2 h).2 t ht).trans hErr⟩⟩)
        (hTst.trans hfinal1) (hcbΞ.trans hΞ4) (hcQΞ.trans hΞ4) (hcℓ.trans hΞ4) hcφ
      refine ⟨T₁, T₂, hT₁, hT₂, emc_T_bound₁ hΞ5184 hCtA0 hCtΞ hcT₁,
        emc_T_bound₂ hΞ5184 hCtA0 hCtΞ (abs_nonneg _) hcT₂, fun l => ?_⟩
      obtain ⟨T, hTmem, hTb, hTf, hTfar⟩ := hT l
      exact ⟨T, hTmem, ⟨fun t ht => ⟨(hTb t ht).1.trans (hTst.trans hfinal),
        (hTb t ht).2.1.trans hCtA, (hTb t ht).2.2.trans hCtA⟩, hTf⟩,
        fun hne => emc_far_threshold hA0 (hF₁b l) hthr (hTfar hne)⟩
    · -- the flat case: the cleared-row form is small on the whole box
      have hN4 : Nsup ≤ η ^ (1 / 4 : ℝ) := le_of_not_gt hcurv
      have hNε : Nsup ≤ ε := hN4.trans hη4
      obtain ⟨Nc, hNcdef⟩ : ∃ Nc : ℝ, Nc = 48 * em_rmz q A * Nsup := ⟨_, rfl⟩
      have hrmz0 : 0 ≤ em_rmz q A := by linarith
      have hNc0 : 0 ≤ Nc := by rw [hNcdef]; positivity
      have hNcbox : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
          |eval z (clearedRow a b (Q₀ - P) e)| ≤ Nc * (∑ i, |e i|) ^ 2 := by
        rw [hNcdef]; exact hboxrows
      have hNcε : Nc ≤ 48 * KR * Λ₀ * ε := by
        rw [hNcdef]
        calc 48 * em_rmz q A * Nsup ≤ 48 * (KR * Λ₀) * ε :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrmz (by norm_num)) hNε hN0 (by positivity)
          _ = 48 * KR * Λ₀ * ε := by ring
      have hA16 : 2 ≤ 16 * A := by linarith
      have hinv : (16 * A)⁻¹ ≤ A⁻¹ := inv_anti₀ hA0 (by linarith)
      have hP7 : ∀ i, em_stdP i 0 = 1 ∧ ‖em_stdP i‖ ≤ 2 * (16 * A) ∧
          qform em_stdM (fun k => em_stdP i k) = 0 := fun i =>
        ⟨em_stdP_zero i, (em_stdP_norm i).trans (by linarith), em_stdP_qform i⟩
      have hP7s : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
          (2 * (16 * A))⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 =>
            (![em_stdP i, em_stdP j, em_stdP k] r) t)| := fun i j k hij hik hjk => by
        refine le_trans ?_ (em_stdP_det_abs i j k hij hik hjk)
        rw [one_div]
        exact inv_anti₀ (by norm_num) (by linarith)
      have hMd : ((16 * A) ^ 760)⁻¹ ≤ |em_stdM.det| := by
        rw [em_stdM_det, abs_of_pos (by norm_num), one_div]
        refine inv_anti₀ (by norm_num) ?_
        exact (show (32 : ℝ) ≤ 16 * A by linarith).trans
          (le_self_pow₀ (by linarith) (by norm_num))
      have hrows9 : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i,
          |eval z (clearedRow a b (Q₀ - P) (fun k => em_stdP i k))| ≤ 9 * Nc := by
        intro z hz i
        have h1 : |eval z (clearedRow a b (Q₀ - P) (fun k => em_stdP i k))| ≤
            Nc * (∑ k, |em_stdP i k|) ^ 2 := hNcbox z hz _
        have h2 := em_stdP_l1 i
        have h3 : 0 ≤ ∑ k, |em_stdP i k| := Finset.sum_nonneg fun k _ => abs_nonneg _
        have h4 : (∑ k, |em_stdP i k|) ^ 2 ≤ 9 := by
          have := pow_le_pow_left₀ h3 h2 2; linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
        have h5 := mul_le_mul_of_nonneg_left h4 hNc0
        linarith
      have hZ' : ∀ i, (16 * A)⁻¹ ≤ Z ω₀ i ∧ Z ω₀ i + (16 * A)⁻¹ ≤ 1 := fun i => by
        have h1 := hZ ω₀ hω₀ i
        exact ⟨hinv.trans h1.1, by linarith [h1.2]⟩
      have h16 : (16 * A) ^ Cs = 16 ^ Cs * A ^ Cs := Real.mul_rpow (by norm_num) hA0.le
      have h16Cs : 0 < (16 : ℝ) ^ Cs := Real.rpow_pos_of_pos (by norm_num) _
      have hErF : Cs * (16 * A) ^ Cs * (η + 9 * Nc + W) ≤ Kb * Λ₀ ^ 8 * (ε + W) := by
        have h1 : η + 9 * Nc + W ≤ (1 + 432 * KR) * Λ₀ * (ε + W) := by
          have h2 : ε + W ≤ Λ₀ * (ε + W) := by
            have := mul_le_mul_of_nonneg_right hΛ₀1 hεW0; linarith
          have h3 : 432 * KR * (Λ₀ * ε) ≤ 432 * KR * (Λ₀ * (ε + W)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hΛ₀0.le)
              (by positivity)
          linarith
        have h4 : Cs * (16 * A) ^ Cs * (η + 9 * Nc + W) ≤
            Cs * 16 ^ Cs * Λ₀ * ((1 + 432 * KR) * Λ₀ * (ε + W)) := by
          rw [h16]
          have h5 : Cs * (16 ^ Cs * A ^ Cs) ≤ Cs * (16 ^ Cs * Λ₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hACs h16Cs.le) (by positivity)
          calc Cs * (16 ^ Cs * A ^ Cs) * (η + 9 * Nc + W)
              ≤ Cs * (16 ^ Cs * Λ₀) * ((1 + 432 * KR) * Λ₀ * (ε + W)) :=
                mul_le_mul h5 h1 (by positivity) (by positivity)
            _ = Cs * 16 ^ Cs * Λ₀ * ((1 + 432 * KR) * Λ₀ * (ε + W)) := by ring
        have h6 := mul_le_mul_of_nonneg_right (hcK _ (by positivity)
          (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) 2 (by norm_num)) hεW0
        have h7 : Cs * 16 ^ Cs * Λ₀ * ((1 + 432 * KR) * Λ₀ * (ε + W)) =
            Cs * 16 ^ Cs * (1 + 432 * KR) * Λ₀ ^ 2 * (ε + W) := by ring
        linarith
      have hsmF : Cs * (16 * A) ^ Cs * (η + |a| * (9 * Nc)) ≤ 1 := by
        have h2 : |a| * (9 * Nc) ≤ Λ₀ * (432 * KR * Λ₀ * ε) :=
          mul_le_mul (ha.trans hAA) (by linarith) (by positivity) hΛ₀0.le
        have h3 : ε ≤ Λ₀ ^ 2 * ε := le_mul_of_one_le_left hε0.le (one_le_pow₀ hΛ₀1)
        have h1 : η + |a| * (9 * Nc) ≤ (1 + 432 * KR) * Λ₀ ^ 2 * ε := by linarith
        have h5 : Cs * (16 ^ Cs * A ^ Cs) ≤ Cs * (16 ^ Cs * Λ₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hACs h16Cs.le) (by positivity)
        have h4 : Cs * (16 * A) ^ Cs * (η + |a| * (9 * Nc)) ≤
            Cs * 16 ^ Cs * (1 + 432 * KR) * Λ₀ ^ 3 * ε := by
          rw [h16]
          calc Cs * (16 ^ Cs * A ^ Cs) * (η + |a| * (9 * Nc))
              ≤ Cs * (16 ^ Cs * Λ₀) * ((1 + 432 * KR) * Λ₀ ^ 2 * ε) :=
                mul_le_mul h5 h1 (by positivity) (by positivity)
            _ = Cs * 16 ^ Cs * (1 + 432 * KR) * Λ₀ ^ 3 * ε := by ring
        have h6 := mul_le_mul_of_nonneg_right (hcK _ (by positivity)
          (hKbc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) 3 (by norm_num)) hε0.le
        linarith
      obtain ⟨ℓ, φ₂, μs, hℓ, hφ₂, -, -, -, hℓeq, hφbox, hcl⟩ := hsheets a b (Q₀ - P) em_stdM em_stdP
        (Z ω₀)
        (ξ ω₀) (16 * A) η (9 * Nc) Nc W 1 z₀ d x₀ x₁ κ tev hb hg hA16 (by linarith) hη.le
        (by positivity) hW em_stdM_symm em_stdM_qmass hMd hP7 hP7s
        (fun z hz => (hdisc z hz).trans (by linarith)) hrows9 hZ' (hwit ω₀ hω₀).2.2.2.2.2.1
        (hinv.trans (hwit ω₀ hω₀).2.2.2.2.2.2) le_rfl hNcbox
        ⟨![1, 0, 0], by simp [Fin.sum_univ_three], by
          rw [one_mul]
          linarith [abs_nonneg (eval (Z ω₀) (clearedRow a b (Q₀ - P) ![1, 0, 0]))]⟩
        hbox (fun l i => (hdl l i).trans (by linarith)) hlres hκ
        (fun l t ht => (hslope l t ht).trans (by linarith))
        (fun l => ⟨(hev l).1, hinv.trans (hev l).2⟩) hsmF
      -- the size of the sheet and the coefficient norms
      have hzs : Z ω₀ ∈ Icc (0 : Fin 3 → ℝ) 1 := hZbox ω₀ hω₀
      have hcℓ0 : coeffL1 ℓ ≤ cl * (A * Kc) ^ 2 := by
        rw [hℓeq, hcldef]
        exact emc_tangent_bound hb hg hzs hA1 hKc (hwit ω₀ hω₀).2.2.2.2.2.2 (hξc ω₀ hω₀) hcb hcg
          hcg0
      have hcℓ : coeffL1 ℓ ≤ Ξ := hΞn _ cl 2 hcl0 hclK (by push_cast; linarith)
        (by rw [hΘdef]; exact hcℓ0)
      have hGbΞ : coeffL1 (Q₀ - P) + coeffL1 b * coeffL1 ℓ + |a| * coeffL1 ℓ ^ 2 ≤ Ξ :=
        hΞn _ cG 5 hcG0 hcGK (by push_cast; linarith)
          (by rw [hcGdef, hΘdef]; exact emc_shearG_bound hA1 hKc ha hcb hcg hcℓ0 hcg0 hcl0)
      have hGb0 : 0 ≤ coeffL1 (Q₀ - P) + coeffL1 b * coeffL1 ℓ + |a| * coeffL1 ℓ ^ 2 := by
        have := coeffL1_nonneg (Q₀ - P)
        have := coeffL1_nonneg b
        have := coeffL1_nonneg ℓ
        positivity
      have hΛΘ : Λ₀ ≤ Θ ^ Et := by
        rw [hΛ₀]; exact Real.rpow_le_rpow hA0.le hAΘ (by linarith)
      have hRΞ : 9 * Nc ≤ Ξ := by
        refine hΞK _ (432 * KR) Et (by positivity) h432K hExEt ?_
        have h1 : 9 * Nc ≤ 432 * KR * Λ₀ := by
          have := mul_le_mul_of_nonneg_left hε1 (by positivity : (0 : ℝ) ≤ 48 * KR * Λ₀)
          linarith
        have h2 := mul_le_mul_of_nonneg_left hΛΘ (by positivity : (0 : ℝ) ≤ 432 * KR)
        linarith
      have hC16Ξ : Cs * (16 * A) ^ Cs ≤ Ξ := by
        refine hΞK _ (Cs * 16 ^ Cs) Cs hCs16 hCs16K hExCs ?_
        rw [h16, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA0.le hAΘ (by linarith)) hCs16
      have hφ2 : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z φ₂| ≤ 2 * Ξ ^ 2 := by
        intro z hz
        refine (hφbox _ hGb0 (fun z hz => emc_abs_eval_shearG a b (Q₀ - P) ℓ hz) z hz).trans ?_
        have h1 := mul_le_mul hC16Ξ (add_le_add hGbΞ hRΞ) (by positivity) (by positivity)
        have h2 : Ξ * (Ξ + Ξ) = 2 * Ξ ^ 2 := by ring
        linarith
      obtain ⟨hΦbox, hcφ⟩ := emc_phi_chain hℓ hφ₂ hcoefC hC₃Ξ hΞ1 hcℓ hφ2
      have hF₁b : ∀ l, |x₀ l + tev l * x₁ l - eval (fun i => z₀ l i + tev l * d l i) ℓ -
          eval (fun i => z₀ l i + tev l * d l i) φ₂| ≤ Kc + 3 * Ξ ^ 2 := fun l =>
        emc_F₁_bound (hxlc l (tev l) (hev l).1) (hΦbox _ (hbox l (tev l) (hev l).1))
      obtain ⟨T₁, T₂, hT₁, hT₂, hcT₁, hcT₂, hT⟩ := emc_graph_tests a b ℓ φ₂ hb hℓ hφ₂ A
        (Cs * (16 * A) ^ Cs * (η + 9 * Nc + W)) (4 * Ξ ^ 3) hA z₀ d x₀ x₁ tev
        (fun l => (hev l).2) (hcbΞ.trans hΞ4) (hcℓ.trans hΞ4) hcφ hcl
      have hErC := hErF.trans hfinal
      refine ⟨T₁, T₂, hT₁, hT₂, emc_T_flat₁ hΞ5184 hcT₁,
        emc_T_flat₂ hΞ5184 (abs_nonneg _) hcT₂, fun l => ?_⟩
      obtain ⟨T, hTmem, hTb, hTf, hTfar⟩ := hT l
      exact ⟨T, hTmem, ⟨fun t ht => ⟨(hTb t ht).1.trans hErC, (hTb t ht).2.1.trans h1C,
        (hTb t ht).2.2.trans h1C⟩, hTf⟩,
        fun hne => emc_far_threshold hA0 (hF₁b l) hthr (hTfar hne)⟩
  -- the far test only when `|a|` is not too small
  obtain ⟨T₁, T₂, hT₁, hT₂, hc₁, hc₂, hTl⟩ := key
  have hfinΞ : Ξ ^ 16 ≤ Cm * (A * Kc) ^ Cm := by
    rw [← hΘdef]
    exact emc_final_coeff hΞdef hΘ1 (by rw [hCmdef]; linarith) (by rw [hCmdef]; linarith)
  have hΞ916 : Ξ ^ 9 ≤ Ξ ^ 16 := pow_le_pow_right₀ hΞ1 (by norm_num)
  have hc₁' : ∀ e, |T₁.coeff e| ≤ Cm * (A * Kc) ^ Cm := fun e =>
    (abs_coeff_le_coeffL1 T₁ e).trans (hc₁.trans (hΞ916.trans hfinΞ))
  by_cases hsm : |a| * (8 * Ξ ^ 3) ≤ 1
  · refine ⟨T₁, T₁, hT₁, hT₁, hc₁', hc₁', fun l => ?_⟩
    obtain ⟨T, hTmem, hP, hfar⟩ := hTl l
    by_cases hTT : T = T₁
    · rw [hTT] at hP
      exact ⟨T₁, Set.mem_insert _ _, hP⟩
    · exact absurd (hfar hTT) (not_lt.mpr hsm)
  · push Not at hsm
    have hc₂' : ∀ e, |T₂.coeff e| ≤ Cm * (A * Kc) ^ Cm := fun e =>
      (abs_coeff_le_coeffL1 T₂ e).trans ((hc₂.trans (emc_T_restr hΞ5184 hsm)).trans hfinΞ)
    refine ⟨T₁, T₂, hT₁, hT₂, hc₁', hc₂', fun l => ?_⟩
    obtain ⟨T, hTmem, hP, -⟩ := hTl l
    exact ⟨T, hTmem, hP⟩

/-- The coefficient-bounded steep engine with the `|a|`-weighted rows bounded by `K A²`. -/
theorem emc_main_K (q : ℕ) (hq : 3 ≤ q) (K : ℝ) (hK : 0 ≤ K) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η W Kc : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 < η → 0 ≤ W →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, ∀ i, A⁻¹ ≤ Z ω i ∧ Z ω i + A⁻¹ ≤ 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b (Q₀ - P) (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        |a * ξ ω ^ 2 + eval (Z ω) b * ξ ω + eval (Z ω) (Q₀ - P)| ≤ η ∧
        A⁻¹ ≤ |2 * a * ξ ω + eval (Z ω) b|) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ e : Fin 3 → ℝ,
        |a| * |eval z (clearedRow a b (Q₀ - P) e)| ≤ K * A ^ 2 * (∑ i, |e i|) ^ 2) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      1 ≤ Kc → (∀ m, |b.coeff m| ≤ Kc) → (∀ m, |Q₀.coeff m| ≤ Kc) → (∀ m, |P.coeff m| ≤ Kc) →
      (∀ ω ∈ S, |ξ ω| ≤ Kc) → (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |x₀ l + t * x₁ l| ≤ Kc) →
      Cm * A ^ Cm * (η ^ (1 / Cm) + W) ≤ 1 →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        (∀ e, |T₁.coeff e| ≤ Cm * (A * Kc) ^ Cm) ∧ (∀ e, |T₂.coeff e| ≤ Cm * (A * Kc) ^ Cm) ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Cm * A ^ Cm * (η ^ (1 / Cm) + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  obtain ⟨Cm, hCm1, hmain⟩ := emc_main_Na q hq
  obtain ⟨Cm', hCm'⟩ : ∃ x : ℝ, x = (1 + K) * Cm + 2 := ⟨_, rfl⟩
  have hKCm : 0 ≤ K * Cm := mul_nonneg hK (by linarith)
  have hCm'1 : 1 ≤ Cm' := by rw [hCm']; nlinarith
  refine ⟨Cm', hCm'1, ?_⟩
  intro a b Q₀ P Pk Ω _ μ _ S Z ξ wit A η W Kc ι z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW
    hPA hdisc hPkc hPk1 hpos hcap hZ hwit hrowa hbox hdl hlres hκ hslope hev hKc hbc hQc hPc
    hξc hxlc hsmall
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
  have hu' : 1 ≤ A ^ Cm' := Real.one_le_rpow hA1 (by linarith)
  have hε'0 : 0 < η ^ (1 / Cm') := Real.rpow_pos_of_pos hη _
  have hε0 : 0 < η ^ (1 / Cm) := Real.rpow_pos_of_pos hη _
  have hε'1 : η ^ (1 / Cm') ≤ 1 := by
    have h1 : η ^ (1 / Cm') ≤ Cm' * A ^ Cm' * η ^ (1 / Cm') :=
      le_mul_of_one_le_left hε'0.le (one_le_mul_of_one_le_of_one_le hCm'1 hu')
    have h2 : Cm' * A ^ Cm' * η ^ (1 / Cm') ≤ Cm' * A ^ Cm' * (η ^ (1 / Cm') + W) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hη1 : η ≤ 1 := em_eta_le_one hη hCm'1 hε'1
  have hεε' : η ^ (1 / Cm) ≤ η ^ (1 / Cm') :=
    Real.rpow_le_rpow_of_exponent_ge hη hη1
      (one_div_le_one_div_of_le (by linarith) (by rw [hCm']; nlinarith))
  have hAA : A ^ Cm * A ^ 2 ≤ A ^ Cm' := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA0]
    exact Real.rpow_le_rpow_of_exponent_le hA1 (by rw [hCm']; push_cast; nlinarith)
  have hAA' : A ^ Cm ≤ A ^ Cm' := (le_mul_of_one_le_right (by positivity) hA2).trans hAA
  have hsmallNa : Cm * A ^ Cm * (η ^ (1 / Cm) * (1 + K * A ^ 2) + W) ≤ 1 := by
    have h1 : η ^ (1 / Cm) * (1 + K * A ^ 2) ≤ η ^ (1 / Cm') * ((1 + K) * A ^ 2) :=
      mul_le_mul hεε' (by nlinarith) (by positivity) hε'0.le
    have h2 : Cm * A ^ Cm * (η ^ (1 / Cm) * (1 + K * A ^ 2)) ≤
        Cm * A ^ Cm * (η ^ (1 / Cm') * ((1 + K) * A ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 + K) * Cm * (A ^ Cm * A ^ 2) * η ^ (1 / Cm') ≤
        (1 + K) * Cm * A ^ Cm' * η ^ (1 / Cm') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAA (by positivity)) hε'0.le
    have h4 : Cm * A ^ Cm * W ≤ Cm * A ^ Cm' * W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAA' (by linarith)) hW
    have h5 : 0 ≤ A ^ Cm' * η ^ (1 / Cm') := by positivity
    have h6 : 0 ≤ A ^ Cm' * W := by positivity
    have h7 : 0 ≤ K * Cm * (A ^ Cm' * W) := mul_nonneg hKCm h6
    have hexp : Cm' * A ^ Cm' * (η ^ (1 / Cm') + W) =
        (1 + K) * Cm * A ^ Cm' * η ^ (1 / Cm') + 2 * (A ^ Cm' * η ^ (1 / Cm')) +
          Cm * (A ^ Cm' * W) + K * Cm * (A ^ Cm' * W) + 2 * (A ^ Cm' * W) := by
      rw [hCm']; ring
    nlinarith
  have hb2 : Cm * A ^ Cm ≤ Cm' * A ^ Cm' :=
    mul_le_mul (by rw [hCm']; nlinarith) hAA' (by positivity) (by linarith)
  have hb1 : Cm * A ^ Cm * (η ^ (1 / Cm) + W) ≤ Cm' * A ^ Cm' * (η ^ (1 / Cm') + W) :=
    mul_le_mul hb2 (by linarith) (by positivity) (by positivity)
  obtain ⟨T₁, T₂, h1, h2, hc1, hc2, hT⟩ := hmain a b Q₀ P Pk μ S Z ξ wit A η W (K * A ^ 2) Kc z₀
    d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW (by positivity) hPA hdisc hPkc hPk1 hpos hcap hZ hwit
    hrowa hbox hdl hlres hκ hslope hev hKc hbc hQc hPc hξc hxlc hsmallNa
  have hΘ1 : 1 ≤ A * Kc := one_le_mul_of_one_le_of_one_le hA1 hKc
  have hb3 : Cm * (A * Kc) ^ Cm ≤ Cm' * (A * Kc) ^ Cm' :=
    mul_le_mul (by rw [hCm']; nlinarith)
      (Real.rpow_le_rpow_of_exponent_le hΘ1 (by rw [hCm']; nlinarith))
      (by positivity) (by linarith)
  refine ⟨T₁, T₂, h1, h2, fun e => (hc1 e).trans hb3, fun e => (hc2 e).trans hb3, fun l => ?_⟩
  obtain ⟨T, hTm, hTb, hTf⟩ := hT l
  exact ⟨T, hTm, fun t ht => ⟨(hTb t ht).1.trans hb1, (hTb t ht).2.1.trans hb2,
    (hTb t ht).2.2.trans hb2⟩, hTf⟩

/-- **The broad engine with coefficient bounds.** `engine_main_disc` with a coefficient bound
`Kc` of `b`, `Q₀`, `P` and of the hidden coordinates of the discovery events and of the window
lines: the two tests then have coefficients at most `Cm (A Kc)^Cm`. -/
theorem engine_main_coeff (q : ℕ) (hq : 3 ≤ q) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (a : ℝ) (b Q₀ P Pk : MvPolynomial (Fin 3) ℝ)
      {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω)
      (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ) (wit : Ω → Fin (2 * q + 2) → EuclideanSpace ℝ (Fin 3))
      (A η W Kc : ℝ)
      {ι : Type*} (z₀ d : ι → Fin 3 → ℝ) (x₀ x₁ κ tev : ι → ℝ),
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q → Pk.totalDegree ≤ q →
      2 ≤ A → |a| ≤ A → 0 < η → 0 ≤ W →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b (Q₀ - P))| ≤ A) →
      (∀ m, |Pk.coeff m| ≤ A) →
      (∃ ω : Fin 3 → ℝ, ω 0 = 1 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1 ∧ 1 ≤ |eval ω Pk|) →
      μ S ≠ 0 →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A * μ S * volume E) →
      (∀ ω ∈ S, ∀ i, A⁻¹ ≤ Z ω i ∧ Z ω i + A⁻¹ ≤ 1) →
      (∀ ω ∈ S, (∀ j, wit ω j 0 = 1 ∧ ‖wit ω j‖ ≤ A) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          A⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![wit ω i, wit ω j, wit ω k] r) t)|) ∧
        (∀ j, |eval (Z ω) (clearedRow a b (Q₀ - P) (fun k => wit ω j k))| ≤ η) ∧
        (∀ j, |eval (Z ω) (cubicJet (fun k => wit ω j k) P)| ≤ η) ∧
        (∀ j, |eval (fun k => wit ω j k) Pk| ≤ η) ∧
        |a * ξ ω ^ 2 + eval (Z ω) b * ξ ω + eval (Z ω) (Q₀ - P)| ≤ η ∧
        A⁻¹ ≤ |2 * a * ξ ω + eval (Z ω) b|) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ l i + t * d l i) ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ l, ∀ i, |d l i| ≤ A) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1,
        |lineResidual a b (Q₀ - P) (z₀ l) (d l) (x₀ l) (x₁ l) t - κ l| ≤ η) →
      (∀ l, |κ l| ≤ W) →
      (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) t| ≤ A) →
      (∀ l, tev l ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b (z₀ l) (d l) (x₀ l) (x₁ l) (tev l)|) →
      1 ≤ Kc → (∀ m, |b.coeff m| ≤ Kc) → (∀ m, |Q₀.coeff m| ≤ Kc) → (∀ m, |P.coeff m| ≤ Kc) →
      (∀ ω ∈ S, |ξ ω| ≤ Kc) → (∀ l, ∀ t ∈ Icc (0 : ℝ) 1, |x₀ l + t * x₁ l| ≤ Kc) →
      Cm * A ^ Cm * (η ^ (1 / Cm) + W) ≤ 1 →
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        (∀ e, |T₁.coeff e| ≤ Cm * (A * Kc) ^ Cm) ∧ (∀ e, |T₂.coeff e| ≤ Cm * (A * Kc) ^ Cm) ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Cm * A ^ Cm * (η ^ (1 / Cm) + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Cm * A ^ Cm ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Cm * A ^ Cm) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
  obtain ⟨Kd, hKd, hrows⟩ := em_rows_of_disc q
  obtain ⟨Cm, hCm1, hmain⟩ := emc_main_K q hq Kd hKd
  refine ⟨Cm, hCm1, ?_⟩
  intro a b Q₀ P Pk Ω _ μ _ S Z ξ wit A η W Kc ι z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW
    hPA hdisc hPkc hPk1 hpos hcap hZ hwit hbox hdl hlres hκ hslope hev hKc hbc hQc hPc hξc hxlc
    hsmall
  have hg : (Q₀ - P).totalDegree ≤ q :=
    (totalDegree_sub _ _).trans (max_le (hQ₀.trans (by omega)) hP)
  exact hmain a b Q₀ P Pk μ S Z ξ wit A η W Kc z₀ d x₀ x₁ κ tev hb hQ₀ hP hPk hA ha hη hW hPA
    hdisc hPkc hPk1 hpos hcap hZ hwit
    (hrows a b (Q₀ - P) A hb (es_disc_degree a (by omega) hb hg) (by linarith) hdisc)
    hbox hdl hlres hκ hslope hev hKc hbc hQc hPc hξc hxlc hsmall

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
