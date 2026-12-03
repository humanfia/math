import Submission.Obl.k4_profile_adapted_degree_reduction.EngineDefs
import Submission.Obl.k4_profile_adapted_degree_reduction.SlopeTestLines
import Submission.Obl.k4_profile_adapted_degree_reduction.PotentialDecomposition
import Submission.Obl.k4_profile_adapted_degree_reduction.RelativeConic

/-!
# Stage IV of the broad engine: the two quadratic tests

From the potential's box-wide cubic tests at the seven class directions and the sheet data of
stage III (a sheared quadratic sheet `φ₂` with relative conic structure, and the two-sheet
closeness on every window line), `engine_tests` builds two quadratic tests in ORIGINAL native
coordinates, one per sheet, valid on every window line.

* Small curvature (`E₁ |μ| ≤ S* (η + J + E₀ + E₁ + W)`): the tests are the hidden-linear
  graphs `w - ℓ - φ₂` and `w - ℓ - φ₂'`, with `φ₂' = -φ₂ - a⁻¹ (b + 2aℓ)` the other sheet.
* Large curvature: the steep-sheet tests `slopeTest` built from the global conic decomposition
  of the potential (`exists_global_conic_decomposition`), with normalized heights relative to
  `±μ/2`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set

noncomputable section

/-! ### The native quadratic test `r = a w² + b w + Q₀` -/

theorem et_eval_quadPoly (a : ℝ) (b Q₀ : MvPolynomial (Fin 3) ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ) (quadPoly a b Q₀) = a * w ^ 2 + eval z b * w + eval z Q₀ := by
  simp only [quadPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X, Fin.snoc_last,
    eval_hiddenLift]

theorem et_pderiv_quadPoly (a : ℝ) (b Q₀ : MvPolynomial (Fin 3) ℝ) :
    pderiv (Fin.last 3) (quadPoly a b Q₀) = C (2 * a) * X (Fin.last 3) + hiddenLift b := by
  have hX2 : pderiv (Fin.last 3) (X (Fin.last 3) ^ 2 : MvPolynomial (Fin 4) ℝ) =
      2 * X (Fin.last 3) := by
    rw [pow_two, Derivation.leibniz, pderiv_X_self]
    simp only [smul_eq_mul]
    ring
  rw [quadPoly, map_add, map_add, pderiv_C_mul, hX2, Derivation.leibniz, pderiv_X_self,
    pderiv_last_hiddenLift, pderiv_last_hiddenLift]
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, C_mul, map_ofNat]
  ring

theorem et_eval_pderiv_quadPoly (a : ℝ) (b Q₀ : MvPolynomial (Fin 3) ℝ) (z : Fin 3 → ℝ)
    (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ) (pderiv (Fin.last 3) (quadPoly a b Q₀)) =
      2 * a * w + eval z b := by
  rw [et_pderiv_quadPoly]
  simp only [eval_add, eval_mul, eval_C, eval_X, Fin.snoc_last, eval_hiddenLift]

theorem et_eval_pderiv_pderiv_quadPoly (a : ℝ) (b Q₀ : MvPolynomial (Fin 3) ℝ)
    (v : Fin 4 → ℝ) :
    eval v (pderiv (Fin.last 3) (pderiv (Fin.last 3) (quadPoly a b Q₀))) = 2 * a := by
  rw [et_pderiv_quadPoly, map_add, pderiv_C_mul, pderiv_X_self, pderiv_last_hiddenLift,
    mul_one, add_zero, eval_C]

theorem et_totalDegree_quadPoly (a : ℝ) (b Q₀ : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) (hQ₀ : Q₀.totalDegree ≤ 2) :
    (quadPoly a b Q₀).totalDegree ≤ 2 := by
  unfold quadPoly
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    have := (totalDegree_hiddenLift b).trans hb
    rw [totalDegree_X]
    omega
  · exact (totalDegree_hiddenLift Q₀).trans hQ₀

/-! ### The hidden-linear graph test `w - Φ(z)` -/

/-- The hidden-linear graph test `w - Φ(z)`. -/
def et_graphTest (Φ : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 4) ℝ :=
  X (Fin.last 3) - hiddenLift Φ

theorem et_eval_graphTest (Φ : MvPolynomial (Fin 3) ℝ) (z : Fin 3 → ℝ) (w : ℝ) :
    eval (Fin.snoc z w : Fin 4 → ℝ) (et_graphTest Φ) = w - eval z Φ := by
  simp only [et_graphTest, eval_sub, eval_X, Fin.snoc_last, eval_hiddenLift]

theorem et_pderiv_graphTest (Φ : MvPolynomial (Fin 3) ℝ) :
    pderiv (Fin.last 3) (et_graphTest Φ) = 1 := by
  rw [et_graphTest, map_sub, pderiv_X_self, pderiv_last_hiddenLift, sub_zero]

theorem et_pderiv_pderiv_graphTest (Φ : MvPolynomial (Fin 3) ℝ) :
    pderiv (Fin.last 3) (pderiv (Fin.last 3) (et_graphTest Φ)) = 0 := by
  rw [et_pderiv_graphTest, ← C_1, pderiv_C]

theorem et_totalDegree_graphTest (Φ : MvPolynomial (Fin 3) ℝ) (hΦ : Φ.totalDegree ≤ 2) :
    (et_graphTest Φ).totalDegree ≤ 2 := by
  unfold et_graphTest
  refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_hiddenLift Φ).trans hΦ))
  rw [totalDegree_X]
  norm_num

/-! ### Box bounds -/

theorem et_mem_box {z : Fin 3 → ℝ} (hz : z ∈ Icc (0 : Fin 3 → ℝ) 1) (i : Fin 3) :
    0 ≤ z i ∧ z i ≤ 1 :=
  ⟨hz.1 i, hz.2 i⟩

theorem et_abs_eval_qformPoly_le (M : Matrix (Fin 3) (Fin 3) ℝ) {zc z : Fin 3 → ℝ}
    (hzc : ∀ i, 0 ≤ zc i ∧ zc i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    |eval z (qformPoly M zc)| ≤ qmass M := by
  rw [eval_qformPoly]
  have hd : ∀ i, |z i - zc i| ≤ 1 := by
    intro i
    rw [abs_le]
    constructor <;> linarith [(hz i).1, (hz i).2, (hzc i).1, (hzc i).2]
  unfold qmass
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := hd a
  have h2 := hd b
  have h0 : 0 ≤ |M a b| := abs_nonneg _
  calc |M a b| * |z a - zc a| * |z b - zc b| ≤ |M a b| * 1 * 1 := by
        gcongr
    _ = |M a b| := by ring

theorem et_abs_eval_affine_le (L : MvPolynomial (Fin 3) ℝ) (hL : L.totalDegree ≤ 1) {B : ℝ}
    (hB : 0 ≤ B) (hcoeff : ∀ e, |L.coeff e| ≤ B) {z : Fin 3 → ℝ}
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    |eval z L| ≤ 8 * B := by
  have h := abs_eval_le_of_coeff_bound_real 1 L hL hB le_rfl hcoeff z
    (fun i => by rw [abs_le]; constructor <;> linarith [(hz i).1, (hz i).2])
  norm_num at h
  linarith

/-! ### The steep-sheet test along one line -/

/-- Value, hidden derivative and hidden curvature of the steep-sheet test along one line. -/
theorem et_slope_line (r : MvPolynomial (Fin 4) ℝ) (P T₂ L L'' : MvPolynomial (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (zc : Fin 3 → ℝ) (lam S₀ κ : ℝ) (z₀ d : Fin 3 → ℝ)
    (x₀ x₁ : ℝ) {η εb W θb BL BT S : ℝ} (hS : 0 < S) (hS₀ : S ≤ |S₀|)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (Fin.snoc (fun i => z₀ i + t * d i) (x₀ + t * x₁) : Fin 4 → ℝ) r -
        eval (fun i => z₀ i + t * d i) P - κ| ≤ η)
    (hε : ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (fun i => z₀ i + t * d i) P - eval (fun i => z₀ i + t * d i) T₂ -
        eval (fun i => z₀ i + t * d i) (qformPoly M zc) * eval (fun i => z₀ i + t * d i) L -
        lam * eval (fun i => z₀ i + t * d i) (qformPoly M zc) ^ 2| ≤ εb)
    (hκ : |κ| ≤ W)
    (hθ : ∀ t ∈ Icc (0 : ℝ) 1,
      |(x₀ + t * x₁ - eval (fun i => z₀ i + t * d i) L'') / S₀ -
        eval (fun i => z₀ i + t * d i) (qformPoly M zc)| ≤ θb)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, |eval (fun i => z₀ i + t * d i) L| ≤ BL)
    (hlam : |lam| ≤ BT)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |eval (fun i => z₀ i + t * d i) (qformPoly M zc)| ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (Fin.snoc (fun i => z₀ i + t * d i) (x₀ + t * x₁) : Fin 4 → ℝ)
          (slopeTest r T₂ L L'' lam S₀ 0)| ≤ η + εb + W + θb * (BL + BT * (2 * 1 + θb)) ∧
      |eval (Fin.snoc (fun i => z₀ i + t * d i) (x₀ + t * x₁) : Fin 4 → ℝ)
          (pderiv (Fin.last 3) (slopeTest r T₂ L L'' lam S₀ 0)) -
        eval (Fin.snoc (fun i => z₀ i + t * d i) (x₀ + t * x₁) : Fin 4 → ℝ)
          (pderiv (Fin.last 3) r)| ≤ (BL + 2 * BT * (1 + θb)) / S ∧
      |eval (Fin.snoc (fun i => z₀ i + t * d i) (x₀ + t * x₁) : Fin 4 → ℝ)
          (pderiv (Fin.last 3) (pderiv (Fin.last 3) (slopeTest r T₂ L L'' lam S₀ 0))) -
        eval (Fin.snoc (fun i => z₀ i + t * d i) (x₀ + t * x₁) : Fin 4 → ℝ)
          (pderiv (Fin.last 3) (pderiv (Fin.last 3) r))| ≤ 2 * BT / S ^ 2 := by
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · exact abs_slopeTest_le_of_bounds r P T₂ L L'' M zc lam S₀ 0 κ _ _ (hρ t ht) (hε t ht)
      (by simpa using hκ) (hθ t ht) (hL t ht) hlam (hM t ht)
  · have hH : |(x₀ + t * x₁ - eval (fun i => z₀ i + t * d i) L'') / S₀| ≤ 1 + θb := by
      have h1 := hθ t ht
      have h2 := hM t ht
      calc |(x₀ + t * x₁ - eval (fun i => z₀ i + t * d i) L'') / S₀|
          = |((x₀ + t * x₁ - eval (fun i => z₀ i + t * d i) L'') / S₀ -
              eval (fun i => z₀ i + t * d i) (qformPoly M zc)) +
              eval (fun i => z₀ i + t * d i) (qformPoly M zc)| := by ring_nf
        _ ≤ |(x₀ + t * x₁ - eval (fun i => z₀ i + t * d i) L'') / S₀ -
              eval (fun i => z₀ i + t * d i) (qformPoly M zc)| +
              |eval (fun i => z₀ i + t * d i) (qformPoly M zc)| := abs_add_le _ _
        _ ≤ θb + 1 := add_le_add h1 h2
        _ = 1 + θb := by ring
    exact abs_hidden_slope_sub_le r T₂ L L'' lam S₀ 0 _ _ hS hS₀ (hL t ht) hlam hH
  · exact abs_hidden_curvature_sub_le r T₂ L L'' lam S₀ 0 _ _ hS hS₀ hlam

/-! ### Numeric bookkeeping -/

/-- The constants of the engine: with `G = Cd 2^N₀ A^(2N₀+2)`, the decomposition scale `BT`
is at most `G` and at least `2`, and `A BT = G`. -/
theorem et_scale_facts (Cd : ℝ) (N₀ : ℕ) (A : ℝ) (hCd : 1 ≤ Cd) (hA : 2 ≤ A) :
    let BT := Cd * (2 * A / A⁻¹) ^ N₀ * A
    let G := Cd * 2 ^ N₀ * A ^ (2 * N₀ + 2)
    A * BT = G ∧ 2 ≤ BT ∧ BT ≤ G ∧ 1 ≤ G := by
  intro BT G
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have h2A : 2 * A / A⁻¹ = 2 * A ^ 2 := by field_simp
  have hBT : BT = Cd * 2 ^ N₀ * A ^ (2 * N₀ + 1) := by
    show Cd * (2 * A / A⁻¹) ^ N₀ * A = _
    rw [h2A, mul_pow, ← pow_mul]
    ring
  have hc : 1 ≤ Cd * 2 ^ N₀ := one_le_mul_of_one_le_of_one_le hCd (one_le_pow₀ (by norm_num))
  have hp1 : A ≤ A ^ (2 * N₀ + 1) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (2 * N₀ + 1) := pow_le_pow_right₀ hA1 (by omega)
  have hp2 : A ^ (2 * N₀ + 1) ≤ A ^ (2 * N₀ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hp0 : 1 ≤ A ^ (2 * N₀ + 1) := one_le_pow₀ hA1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hBT]
    show A * (Cd * 2 ^ N₀ * A ^ (2 * N₀ + 1)) = Cd * 2 ^ N₀ * A ^ (2 * N₀ + 2)
    ring
  · rw [hBT]
    nlinarith
  · rw [hBT]
    exact mul_le_mul_of_nonneg_left hp2 (by linarith)
  · show 1 ≤ Cd * 2 ^ N₀ * A ^ (2 * N₀ + 2)
    nlinarith [one_le_pow₀ (n := 2 * N₀ + 2) hA1]

/-! ### Stage IV -/

set_option maxHeartbeats 4000000 in
/-- **Stage IV (tests).** From the potential's box-wide cubic tests at the class directions and
the sheet data of stage III, two quadratic tests in ORIGINAL native coordinates, one per sheet,
valid on every window line. -/
theorem engine_tests (q : ℕ) (hq : 3 ≤ q) :
    ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ (a : ℝ) (b Q₀ P : MvPolynomial (Fin 3) ℝ)
      (M : Matrix (Fin 3) (Fin 3) ℝ) (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3))
      (zc : Fin 3 → ℝ) (ℓ φ₂ : MvPolynomial (Fin 3) ℝ) (μ A η J E₀ E₁ W : ℝ)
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
      ∃ T₁ T₂ : MvPolynomial (Fin 4) ℝ, T₁.totalDegree ≤ 2 ∧ T₂.totalDegree ≤ 2 ∧
        ∀ l,
          let pt : ℝ → Fin 4 → ℝ := fun t =>
            Fin.snoc (fun i => z₀ l i + t * d l i) (x₀ l + t * x₁ l)
          ∃ T ∈ ({T₁, T₂} : Set (MvPolynomial (Fin 4) ℝ)),
            (∀ t ∈ Icc (0 : ℝ) 1,
              |eval (pt t) T| ≤ Ct * A ^ Ct * (η + J + E₀ + E₁ + W) ∧
              |eval (pt t) (pderiv (Fin.last 3) T)| ≤ Ct * A ^ Ct ∧
              |eval (pt t) (pderiv (Fin.last 3) (pderiv (Fin.last 3) T))| ≤ Ct * A ^ Ct) ∧
            (2 * A)⁻¹ ≤ |eval (pt (tev l)) (pderiv (Fin.last 3) T)| := by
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
  intro a b Q₀ P M P7 zc ℓ φ₂ μ A η J E₀ E₁ W ι z₀ d x₀ x₁ κ tev hb hQ₀ hPq hℓ hφ₂ hA ha hη hJ
    hE₀ hE₁ hW hMs hMm hP7 hdet hzc hPbox hjet hrel hbox hres hκ hslope htev hsheet hsmall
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
    refine ⟨et_graphTest (ℓ + φ₂), et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)), ?_, ?_, ?_⟩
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
        refine ⟨et_graphTest (ℓ + φ₂), Set.mem_insert _ _, fun t ht => ⟨?_, ?_, ?_⟩, ?_⟩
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
        refine ⟨et_graphTest (ℓ + (-φ₂ - C a⁻¹ * shearB a b ℓ)),
          Set.mem_insert_of_mem _ (Set.mem_singleton _), fun t ht => ⟨?_, ?_, ?_⟩, ?_⟩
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
    obtain ⟨T₂d, Ld, lam, hT₂deg, hLdeg, -, hLc, hlam, hdecomp⟩ :=
      hdec P M P7 zc (2 * A) A⁻¹ h ε A hPq hMs (by linarith)
        (by rw [hMm, inv_le_one₀ (by positivity)]; linarith) (by rw [hMm]; linarith)
        (fun i => ⟨(hP7 i).1, (hP7 i).2.1⟩) hdet hh0 hqf (inv_pos.mpr hA0)
        (by rw [inv_le_one₀ hA0]; exact hA1) (fun i => ⟨(hzc01 i).1, (hzc i).2⟩) hA0 hPbox
        hε0 hε1 hjet' hhε
    rw [← hBTdef] at hLc hlam hdecomp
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
    -- the two steep-sheet tests
    refine ⟨slopeTest (quadPoly a b Q₀) T₂d Ld (affTaylor φ₂ zc + ℓ) lam (μ / 2) 0,
      slopeTest (quadPoly a b Q₀) T₂d Ld (-(affTaylor φ₂ zc) - C a⁻¹ * shearB a b ℓ + ℓ) lam
        (-(μ / 2)) 0, ?_, ?_, ?_⟩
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
        refine ⟨_, Set.mem_insert _ _, fun t ht => ⟨?_, ?_, ?_⟩, ?_⟩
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
        refine ⟨_, Set.mem_insert_of_mem _ (Set.mem_singleton _), fun t ht => ⟨?_, ?_, ?_⟩, ?_⟩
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

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
