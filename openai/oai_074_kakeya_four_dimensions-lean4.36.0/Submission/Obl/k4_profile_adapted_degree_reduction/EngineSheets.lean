import Submission.Obl.k4_profile_adapted_degree_reduction.EngineDefs
import Submission.Obl.k4_profile_adapted_degree_reduction.ShearRegular
import Submission.Obl.k4_profile_adapted_degree_reduction.RelativeConic
import Submission.Obl.k4_profile_adapted_degree_reduction.GlobalIdentity
import Submission.Obl.k4_profile_adapted_degree_reduction.SheetTests
import Submission.Lib.K4QuadraticSheetCore.PolyBounds
import Submission.Lib.K4ScalarCoreTools.Simulation.PolynomialVariation

/-!
# Stage III of the conic engine: the steep sheets

At a regular event `(zc, ξc)` of the hidden equation `a w² + b w + g = 0`, shear by the tangent
plane `ℓ` of the branch, frame the event by the parallelepiped spanned by three exact conic
directions, and take the global quadratic `φ₂` of the branch there (`exists_global_identity`).
Pulled back to native coordinates, `φ₂` has Hessian tests `O(R)` at the seven conic directions,
so it splits as its affine Taylor part plus `(μ/2) qformPoly M zc` (`quadratic_conic_split`),
and its identity defect `a φ₂² + B φ₂ + G` is small on the whole box. The curvature scale `Nc`
of the branch at `zc` is comparable to `μ`, and on every window line one of the two sheets is
small (`sheet_test_along_line`).

The main result is `engine_sheets`; `es_main` is the same statement with explicit constants.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction
namespace ConicEngine

open MvPolynomial Set
open Submission.Lib.K4CubicTests

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

theorem es_box_abs_le {z : Fin 3 → ℝ} (hz : z ∈ Icc (0 : Fin 3 → ℝ) 1) (i : Fin 3) :
    |z i| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ z i := hz.1 i
  have h1 : z i ≤ 1 := hz.2 i
  rw [abs_le]; constructor <;> linarith

theorem es_box_sub_le {z w : Fin 3 → ℝ} (hz : z ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hw : w ∈ Icc (0 : Fin 3 → ℝ) 1) (i : Fin 3) : |z i - w i| ≤ 1 := by
  have h0 : (0 : ℝ) ≤ z i := hz.1 i
  have h1 : z i ≤ 1 := hz.2 i
  have h2 : (0 : ℝ) ≤ w i := hw.1 i
  have h3 : w i ≤ 1 := hw.2 i
  rw [abs_le]; constructor <;> linarith

theorem es_totalDegree_C_mul_le (c : ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    (C c * p).totalDegree ≤ p.totalDegree :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add])

theorem es_disc_degree (a : ℝ) {b g : MvPolynomial (Fin 3) ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hb : b.totalDegree ≤ 1) (hg : g.totalDegree ≤ q) : (disc a b g).totalDegree ≤ q := by
  unfold disc
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by nlinarith)
  · exact (es_totalDegree_C_mul_le _ _).trans hg

theorem es_shearB_degree (a : ℝ) {b ℓ : MvPolynomial (Fin 3) ℝ}
    (hb : b.totalDegree ≤ 1) (hℓ : ℓ.totalDegree ≤ 1) : (shearB a b ℓ).totalDegree ≤ 1 := by
  unfold shearB
  exact (totalDegree_add _ _).trans (max_le hb ((es_totalDegree_C_mul_le _ _).trans hℓ))

theorem es_shearG_degree (a : ℝ) {b g ℓ : MvPolynomial (Fin 3) ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hb : b.totalDegree ≤ 1) (hg : g.totalDegree ≤ q) (hℓ : ℓ.totalDegree ≤ 1) :
    (shearG a b g ℓ).totalDegree ≤ q := by
  unfold shearG
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hg ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (es_totalDegree_C_mul_le _ _).trans ((totalDegree_pow _ _).trans (by nlinarith))

theorem es_row_degree (a : ℝ) {b g : MvPolynomial (Fin 3) ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hb : b.totalDegree ≤ 1) (hg : g.totalDegree ≤ q) (d : Fin 3 → ℝ) :
    (clearedRow a b g d).totalDegree ≤ 2 * q := by
  have hDb : (Dd d b).totalDegree ≤ 0 := (totalDegree_dirDeriv_le d b).trans (by omega)
  have hDg : (Dd d g).totalDegree ≤ q - 1 := (totalDegree_dirDeriv_le d g).trans (by omega)
  have hDDg : (Dd d (Dd d g)).totalDegree ≤ q - 2 :=
    (totalDegree_dirDeriv_le d _).trans (by omega)
  unfold clearedRow
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [totalDegree_neg]
        refine (totalDegree_mul _ _).trans ?_
        have := (totalDegree_pow b 2).trans (show 2 * b.totalDegree ≤ 2 by omega)
        omega
      · refine (totalDegree_mul _ _).trans ?_
        have h1 : (2 * g : MvPolynomial (Fin 3) ℝ).totalDegree ≤ q :=
          (totalDegree_mul _ _).trans (by
            have : (2 : MvPolynomial (Fin 3) ℝ).totalDegree = 0 := by
              rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat C 2).symm, totalDegree_C]
            omega)
        have h2 := (totalDegree_pow (Dd d b) 2).trans (show 2 * (Dd d b).totalDegree ≤ 0 by omega)
        omega
    · refine (totalDegree_mul _ _).trans ?_
      have h1 : (2 * b * Dd d b : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
        refine (totalDegree_mul _ _).trans ?_
        have : (2 * b : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
          (totalDegree_mul _ _).trans (by
            have : (2 : MvPolynomial (Fin 3) ℝ).totalDegree = 0 := by
              rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat C 2).symm, totalDegree_C]
            omega)
        omega
      omega
  · refine (es_totalDegree_C_mul_le _ _).trans ((totalDegree_sub _ _).trans (max_le ?_ ?_))
    · refine (totalDegree_mul _ _).trans ?_
      have h1 : (2 * g : MvPolynomial (Fin 3) ℝ).totalDegree ≤ q :=
        (totalDegree_mul _ _).trans (by
          have : (2 : MvPolynomial (Fin 3) ℝ).totalDegree = 0 := by
            rw [show (2 : MvPolynomial (Fin 3) ℝ) = C 2 from (map_ofNat C 2).symm, totalDegree_C]
          omega)
      omega
    · have := (totalDegree_pow (Dd d g) 2)
      omega

/-! ### Value, Lipschitz and gradient bounds from a box bound -/

theorem es_poly_bounds (D : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 3) ℝ),
    P.totalDegree ≤ D → ∀ E : ℝ, 0 ≤ E → (∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, |eval x P| ≤ E) →
      (∀ x y : Fin 3 → ℝ, x ∈ Icc (0 : Fin 3 → ℝ) 1 → y ∈ Icc (0 : Fin 3 → ℝ) 1 →
        |eval x P - eval y P| ≤ C * E * ∑ i, |x i - y i|) ∧
      (∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i, |eval x (pderiv i P)| ≤ C * E) := by
  obtain ⟨C₀, hC₀, hcoef⟩ := Submission.Lib.K4QuadraticSheetCore.exists_coeffL1_bound_on_unit_cube
    (n := 3) D
  refine ⟨(D + 1) * C₀, by positivity, ?_⟩
  intro P hP E hE hbox
  have hL1 := hcoef P hP E hE hbox
  have hL1nn : 0 ≤ Submission.Lib.K4ChartLifting.coeffL1 P := by
    unfold Submission.Lib.K4ChartLifting.coeffL1
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdeg : (P.totalDegree : ℝ) ≤ D + 1 := by
    have : (P.totalDegree : ℝ) ≤ D := by exact_mod_cast hP
    linarith
  constructor
  · intro x y hx hy
    have h := Submission.Lib.K4QuadraticSheetCore.abs_eval_sub_eval_le P x y
      (es_box_abs_le hx) (es_box_abs_le hy)
    have hs : 0 ≤ ∑ i, |x i - y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc _ ≤ P.totalDegree * Submission.Lib.K4ChartLifting.coeffL1 P * ∑ i, |x i - y i| := h
      _ ≤ (D + 1) * (C₀ * E) * ∑ i, |x i - y i| := by
          apply mul_le_mul_of_nonneg_right _ hs
          exact mul_le_mul hdeg hL1 hL1nn (by positivity)
      _ = _ := by ring
  · intro x hx i
    have h1 := Submission.Lib.K4QuadraticSheetCore.abs_eval_le_coeffL1 (pderiv i P) x
      (es_box_abs_le hx)
    have h2 := Submission.Lib.K4QuadraticSheetCore.coeffL1_pderiv_le P i
    calc _ ≤ Submission.Lib.K4ChartLifting.coeffL1 (pderiv i P) := h1
      _ ≤ P.totalDegree * Submission.Lib.K4ChartLifting.coeffL1 P := h2
      _ ≤ (D + 1) * (C₀ * E) := mul_le_mul hdeg hL1 hL1nn (by positivity)
      _ = _ := by ring

/-! ### Three by three matrices -/

theorem es_det_bound (P : Matrix (Fin 3) (Fin 3) ℝ) {B : ℝ} (hB : ∀ i j, |P i j| ≤ B) :
    |P.det| ≤ 6 * B ^ 3 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  rw [Matrix.det_fin_three]
  have h3 (i j k l m n : Fin 3) : |P i j * P k l * P m n| ≤ B ^ 3 := by
    rw [abs_mul, abs_mul]
    calc |P i j| * |P k l| * |P m n| ≤ B * B * B := by
          gcongr
          · exact hB _ _
          · exact hB _ _
          · exact hB _ _
      _ = B ^ 3 := by ring
  have := h3 0 0 1 1 2 2; have := h3 0 1 1 2 2 0; have := h3 0 2 1 0 2 1
  have := h3 0 0 1 2 2 1; have := h3 0 1 1 0 2 2; have := h3 0 2 1 1 2 0
  calc _ ≤ |P 0 0 * P 1 1 * P 2 2| + |P 0 0 * P 1 2 * P 2 1| + |P 0 1 * P 1 0 * P 2 2| +
        |P 0 1 * P 1 2 * P 2 0| + |P 0 2 * P 1 0 * P 2 1| + |P 0 2 * P 1 1 * P 2 0| := by
        have e1 := abs_sub (P 0 0 * P 1 1 * P 2 2) (P 0 0 * P 1 2 * P 2 1)
        have e2 := abs_sub (P 0 0 * P 1 1 * P 2 2 - P 0 0 * P 1 2 * P 2 1) (P 0 1 * P 1 0 * P 2 2)
        have e3 := abs_add_le (P 0 0 * P 1 1 * P 2 2 - P 0 0 * P 1 2 * P 2 1 -
          P 0 1 * P 1 0 * P 2 2) (P 0 1 * P 1 2 * P 2 0)
        have e4 := abs_add_le (P 0 0 * P 1 1 * P 2 2 - P 0 0 * P 1 2 * P 2 1 -
          P 0 1 * P 1 0 * P 2 2 + P 0 1 * P 1 2 * P 2 0) (P 0 2 * P 1 0 * P 2 1)
        have e5 := abs_sub (P 0 0 * P 1 1 * P 2 2 - P 0 0 * P 1 2 * P 2 1 -
          P 0 1 * P 1 0 * P 2 2 + P 0 1 * P 1 2 * P 2 0 + P 0 2 * P 1 0 * P 2 1)
          (P 0 2 * P 1 1 * P 2 0)
        linarith
    _ ≤ 6 * B ^ 3 := by
        have a1 := h3 0 0 1 1 2 2; have a2 := h3 0 0 1 2 2 1; have a3 := h3 0 1 1 0 2 2
        have a4 := h3 0 1 1 2 2 0; have a5 := h3 0 2 1 0 2 1; have a6 := h3 0 2 1 1 2 0
        linarith

theorem es_abs_sub2 {u v c : ℝ} (hu : |u| ≤ c) (hv : |v| ≤ c) : |u - v| ≤ 2 * c := by
  have := abs_sub u v; linarith

theorem es_abs_negadd2 {u v c : ℝ} (hu : |u| ≤ c) (hv : |v| ≤ c) : |-u + v| ≤ 2 * c := by
  have := abs_add_le (-u) v; rw [abs_neg] at this; linarith

theorem es_inv_entry_bound (P : Matrix (Fin 3) (Fin 3) ℝ) {B δ : ℝ}
    (hB : ∀ i j, |P i j| ≤ B) (hδ : 0 < δ) (hdet : δ ≤ |P.det|) (i j : Fin 3) :
    |P⁻¹ i j| ≤ 2 * B ^ 2 / δ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hdet0 : P.det ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet; linarith
  have hadj : ∀ i j, |P.adjugate i j| ≤ 2 * B ^ 2 := by
    have h2 (i j k l : Fin 3) : |P i j * P k l| ≤ B ^ 2 := by
      rw [abs_mul]
      calc |P i j| * |P k l| ≤ B * B := mul_le_mul (hB _ _) (hB _ _) (abs_nonneg _) hB0
        _ = B ^ 2 := by ring
    intro i j
    rw [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
        Matrix.cons_val_fin_one] <;>
      first
      | exact es_abs_sub2 (h2 _ _ _ _) (h2 _ _ _ _)
      | exact es_abs_negadd2 (h2 _ _ _ _) (h2 _ _ _ _)
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', abs_mul, abs_inv]
  rw [div_eq_mul_inv, mul_comm]
  have hdinv : |P.det|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hdet
  exact mul_le_mul (hadj i j) hdinv (inv_nonneg.mpr (abs_nonneg _)) (by positivity)

/-! ### Window lines -/

open Submission.Lib.K4PotentialPlaneMenus in
/-- **Two-sheet closeness along one window line**, from a box-wide identity bound. -/
theorem es_window_line (a : ℝ) (b g ℓ φz : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) (hφ : φz.totalDegree ≤ 2) (hℓ : ℓ.totalDegree ≤ 1)
    {A η W Eb Ba Bb C₂ : ℝ} (hA : 2 ≤ A) (hη : 0 ≤ η) (hW : 0 ≤ W) (hEb : 0 ≤ Eb)
    (hBa : 0 ≤ Ba) (hBb : 0 ≤ Bb) (hC₂ : 0 < C₂)
    (hmarkov : ∀ (p : Polynomial ℝ), p.natDegree ≤ 2 → ∀ E : ℝ, 0 ≤ E →
      (∀ t ∈ Icc (0 : ℝ) 1, |p.eval t| ≤ E) →
        ∀ x ∈ Icc (0 : ℝ) 1, |p.derivative.eval x| ≤ C₂ * E)
    (hE : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
      |a * eval z φz ^ 2 + eval z (shearB a b ℓ) * eval z φz + eval z (shearG a b g ℓ)| ≤ Eb)
    (haφ : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |a * eval z φz| ≤ Ba)
    (hbB : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (shearB a b ℓ)| ≤ Bb)
    (z₀ d : Fin 3 → ℝ) (x₀ x₁ κ tev : ℝ)
    (hbox : ∀ t ∈ Icc (0 : ℝ) 1, (fun i => z₀ i + t * d i) ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1, |lineResidual a b g z₀ d x₀ x₁ t - κ| ≤ η)
    (hκ : |κ| ≤ W)
    (hslope : ∀ t ∈ Icc (0 : ℝ) 1, |lineSlope a b z₀ d x₀ x₁ t| ≤ A)
    (hev : tev ∈ Icc (0 : ℝ) 1 ∧ A⁻¹ ≤ |lineSlope a b z₀ d x₀ x₁ tev|) :
    let X : ℝ → ℝ := fun t => x₀ + t * x₁ - eval (fun i => z₀ i + t * d i) ℓ
    let F₁ : ℝ → ℝ := fun t => X t - eval (fun i => z₀ i + t * d i) φz
    let F₂ : ℝ → ℝ := fun t => a * (X t + eval (fun i => z₀ i + t * d i) φz) +
      eval (fun i => z₀ i + t * d i) (shearB a b ℓ)
    (|a * F₁ tev| ≤ |F₂ tev| → ∀ t ∈ Icc (0 : ℝ) 1,
      |F₁ t| ≤ 147456 * (1 + A * (C₂ * (A + 2 * Bb + Ba))) ^ 2 * A * (η + W + Eb)) ∧
    (|F₂ tev| < |a * F₁ tev| → a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      |F₂ t / a| ≤ 147456 * (1 + A * (C₂ * (A + 2 * Bb + Ba))) ^ 2 * A * (η + W + Eb)) := by
  intro X F₁ F₂
  have hA0 : 0 < A := by linarith
  -- the line polynomials
  let xP : Polynomial ℝ := Polynomial.C x₀ + Polynomial.X * Polynomial.C x₁
  have hxP (t : ℝ) : xP.eval t = x₀ + t * x₁ := by
    simp only [xP, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  let F₁P : Polynomial ℝ := xP - lineRestrR ℓ z₀ d - lineRestrR φz z₀ d
  let F₂P : Polynomial ℝ := Polynomial.C a * (xP - lineRestrR ℓ z₀ d + lineRestrR φz z₀ d) +
    lineRestrR (shearB a b ℓ) z₀ d
  have hF₁ (t : ℝ) : F₁P.eval t = F₁ t := by
    simp only [F₁P, F₁, X, Polynomial.eval_sub, hxP, eval_lineRestrR]
  have hF₂ (t : ℝ) : F₂P.eval t = F₂ t := by
    simp only [F₂P, F₂, X, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, hxP, eval_lineRestrR]
  have hxdeg : xP.natDegree ≤ 1 := by
    simp only [xP]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hℓdeg : (lineRestrR ℓ z₀ d).natDegree ≤ 1 := (natDegree_lineRestrR_le _ _ _).trans hℓ
  have hφdeg : (lineRestrR φz z₀ d).natDegree ≤ 2 := (natDegree_lineRestrR_le _ _ _).trans hφ
  have hbdeg : (lineRestrR (shearB a b ℓ) z₀ d).natDegree ≤ 2 :=
    (natDegree_lineRestrR_le _ _ _).trans ((es_shearB_degree a hb hℓ).trans (by norm_num))
  have hF1deg : F₁P.natDegree ≤ 2 := by
    simp only [F₁P]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hφdeg)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  have hF2deg : F₂P.natDegree ≤ 2 := by
    simp only [F₂P]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hbdeg)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hφdeg)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  -- the hidden identities along the line
  have hsum (t : ℝ) : F₂ t + a * F₁ t = lineSlope a b z₀ d x₀ x₁ t := by
    simp only [F₂, F₁, X, lineSlope, shearB, eval_add, eval_mul, eval_C]
    ring
  have hprodeq (t : ℝ) : F₁ t * F₂ t = lineResidual a b g z₀ d x₀ x₁ t -
      (a * eval (fun i => z₀ i + t * d i) φz ^ 2 +
        eval (fun i => z₀ i + t * d i) (shearB a b ℓ) * eval (fun i => z₀ i + t * d i) φz +
        eval (fun i => z₀ i + t * d i) (shearG a b g ℓ)) := by
    simp only [F₂, F₁, X, lineResidual, shearB, shearG, eval_add, eval_mul, eval_C, eval_pow]
    ring
  have haX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |a * X t| ≤ (A + Bb) / 2 := by
    have h2 : 2 * (a * X t) = lineSlope a b z₀ d x₀ x₁ t -
        eval (fun i => z₀ i + t * d i) (shearB a b ℓ) := by
      simp only [X, lineSlope, shearB, eval_add, eval_mul, eval_C]
      ring
    have h3 := abs_sub (lineSlope a b z₀ d x₀ x₁ t) (eval (fun i => z₀ i + t * d i) (shearB a b ℓ))
    have h4 := hslope t ht
    have h5 := hbB _ (hbox t ht)
    have h6 : |2 * (a * X t)| = 2 * |a * X t| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2] at h6
    linarith
  set Bf : ℝ := A + 2 * Bb + Ba with hBf
  have hBf0 : 0 ≤ Bf := by rw [hBf]; linarith
  have hF1v (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |(Polynomial.C a * F₁P).eval t| ≤ Bf := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, hF₁]
    have e1 : a * F₁ t = a * X t - a * eval (fun i => z₀ i + t * d i) φz := by
      simp only [F₁]; ring
    rw [e1]
    have := abs_sub (a * X t) (a * eval (fun i => z₀ i + t * d i) φz)
    have := haX t ht
    have := haφ _ (hbox t ht)
    rw [hBf]; linarith
  have hF2v (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |F₂P.eval t| ≤ Bf := by
    rw [hF₂]
    have e1 : F₂ t = a * X t + a * eval (fun i => z₀ i + t * d i) φz +
        eval (fun i => z₀ i + t * d i) (shearB a b ℓ) := by
      simp only [F₂]; ring
    rw [e1]
    have h1 := abs_add_le (a * X t + a * eval (fun i => z₀ i + t * d i) φz)
      (eval (fun i => z₀ i + t * d i) (shearB a b ℓ))
    have h2 := abs_add_le (a * X t) (a * eval (fun i => z₀ i + t * d i) φz)
    have := haX t ht
    have := haφ _ (hbox t ht)
    have := hbB _ (hbox t ht)
    rw [hBf]; linarith
  have hCa1 : (Polynomial.C a * F₁P).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans hF1deg
  have hder : ∀ t ∈ Icc (0 : ℝ) 1,
      |F₂P.derivative.eval t| ≤ C₂ * Bf ∧ |a * F₁P.derivative.eval t| ≤ C₂ * Bf := by
    intro t ht
    refine ⟨hmarkov F₂P hF2deg Bf hBf0 hF2v t ht, ?_⟩
    have h := hmarkov (Polynomial.C a * F₁P) hCa1 Bf hBf0 hF1v t ht
    rwa [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C] at h
  have hprod : ∀ t ∈ Icc (0 : ℝ) 1, |F₁P.eval t * F₂P.eval t| ≤ η + W + Eb := by
    intro t ht
    rw [hF₁, hF₂, hprodeq]
    have h1 := hres t ht
    have h2 := hE _ (hbox t ht)
    have h3 := abs_sub (lineResidual a b g z₀ d x₀ x₁ t)
      (a * eval (fun i => z₀ i + t * d i) φz ^ 2 +
        eval (fun i => z₀ i + t * d i) (shearB a b ℓ) * eval (fun i => z₀ i + t * d i) φz +
        eval (fun i => z₀ i + t * d i) (shearG a b g ℓ))
    have h4 : |lineResidual a b g z₀ d x₀ x₁ t| ≤ η + W := by
      have := abs_add_le (lineResidual a b g z₀ d x₀ x₁ t - κ) κ
      simp only [sub_add_cancel] at this
      linarith
    linarith
  have hu : A⁻¹ ≤ |F₂P.eval tev + a * F₁P.eval tev| := by
    rw [hF₁, hF₂, hsum]; exact hev.2
  have hmain := sheet_test_along_line a F₁P F₂P hF1deg hF2deg A (η + W + Eb) (C₂ * Bf) hA0
    (by positivity) (by positivity) hprod tev hev.1 hu hder
  rw [hF₁, hF₂] at hmain
  refine ⟨fun hcase t ht => ?_, fun hcase => ?_⟩
  · have := hmain.1 hcase t ht
    rwa [hF₁] at this
  · obtain ⟨ha, hb'⟩ := hmain.2 hcase
    refine ⟨ha, fun t ht => ?_⟩
    have := hb' t ht
    rwa [hF₂] at this

/-! ### The column matrix of three conic directions -/

def es_colMat (c : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j => c j k

theorem es_colMat_det (c : Fin 3 → Fin 3 → ℝ) : (es_colMat c).det = det3 (c 0) (c 1) (c 2) := by
  have h : es_colMat c = (Matrix.of ![c 0, c 1, c 2]).transpose := by
    ext k j; fin_cases j <;> rfl
  rw [h, Matrix.det_transpose]; rfl

theorem es_colMat_updateCol (c : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) (j : Fin 3) :
    (es_colMat c).updateCol j v = es_colMat (Function.update c j v) := by
  ext k l
  simp only [es_colMat, Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
  split_ifs <;> rfl

theorem es_inv_mulVec_apply (P : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (j : Fin 3) :
    (P⁻¹.mulVec v) j = (P.updateCol j v).det / P.det := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
    Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Ring.inverse_eq_inv', div_eq_inv_mul]

theorem es_det3_of (x y z : EuclideanSpace ℝ (Fin 3)) :
    Matrix.det (Matrix.of fun r t : Fin 3 => (![x, y, z] r) t) =
      det3 (fun k => x k) (fun k => y k) (fun k => z k) := by
  unfold det3
  congr 1
  ext r t
  fin_cases r <;> rfl

theorem es_coord_le (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x k
  rwa [Real.norm_eq_abs] at this

/-- The frame matrix of the first three conic directions. -/
def es_frameMat (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  es_colMat ![fun k => P7 0 k, fun k => P7 1 k, fun k => P7 2 k]

theorem es_frameMat_col (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (fun k => es_frameMat P7 k i) = fun k => P7 (Fin.castLE (by norm_num) i) k := by
  funext k
  fin_cases i <;> rfl

theorem es_frame {A : ℝ} (hA : 2 ≤ A) (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3))
    (hP7 : ∀ i, ‖P7 i‖ ≤ 2 * A)
    (hdet7 : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
      (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|) :
    (∀ k j, |es_frameMat P7 k j| ≤ 2 * A) ∧ (es_frameMat P7).det ≠ 0 ∧
      es_frameMat P7 * (es_frameMat P7)⁻¹ = 1 ∧ (es_frameMat P7)⁻¹ * es_frameMat P7 = 1 ∧
      (∀ j k, |(es_frameMat P7)⁻¹ j k| ≤ 16 * A ^ 3) ∧
      ∃ α : Fin 3 → ℝ, (∀ i, ((96 * A ^ 4) ^ 2)⁻¹ ≤ |α i| ∧ |α i| ≤ 1) ∧
        (es_frameMat P7).mulVec α = fun k => (96 * A ^ 4)⁻¹ * P7 3 k := by
  set P := es_frameMat P7 with hPdef
  have hA0 : 0 < A := by linarith
  have hent : ∀ k j, |P k j| ≤ 2 * A := by
    intro k j
    fin_cases j <;>
      simp only [hPdef, es_frameMat, es_colMat, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      exact (es_coord_le _ k).trans (hP7 _)
  have hdetP : P.det = det3 (fun k => P7 0 k) (fun k => P7 1 k) (fun k => P7 2 k) := by
    rw [hPdef, es_frameMat, es_colMat_det]; rfl
  have hdet_lo : (2 * A)⁻¹ ≤ |P.det| := by
    rw [hdetP, ← es_det3_of]; exact hdet7 0 1 2 (by decide) (by decide) (by decide)
  have hdpos : 0 < (2 * A)⁻¹ := by positivity
  have hdet0 : P.det ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet_lo; linarith
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hdet0
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hunit
  have hinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hunit
  have hinv : ∀ j k, |P⁻¹ j k| ≤ 16 * A ^ 3 := by
    intro j k
    have h := es_inv_entry_bound P hent hdpos hdet_lo j k
    have e : 2 * (2 * A) ^ 2 / (2 * A)⁻¹ = 16 * A ^ 3 := by field_simp; ring
    rwa [e] at h
  have hdet_up : |P.det| ≤ 48 * A ^ 3 := by
    have := es_det_bound P hent
    have e : 6 * (2 * A) ^ 3 = 48 * A ^ 3 := by ring
    linarith
  -- the coordinates of the fourth direction
  set v : Fin 3 → ℝ := fun k => P7 3 k with hv
  set α₃ : Fin 3 → ℝ := P⁻¹.mulVec v with hα₃
  have hα₃up : ∀ j, |α₃ j| ≤ 96 * A ^ 4 := by
    intro j
    simp only [hα₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hvk : ∀ k, |v k| ≤ 2 * A := fun k => (es_coord_le _ k).trans (hP7 3)
    have t1 := abs_add_le (P⁻¹ j 0 * v 0 + P⁻¹ j 1 * v 1) (P⁻¹ j 2 * v 2)
    have t2 := abs_add_le (P⁻¹ j 0 * v 0) (P⁻¹ j 1 * v 1)
    have b0 : |P⁻¹ j 0 * v 0| ≤ 16 * A ^ 3 * (2 * A) := by
      rw [abs_mul]; exact mul_le_mul (hinv j 0) (hvk 0) (abs_nonneg _) (by positivity)
    have b1 : |P⁻¹ j 1 * v 1| ≤ 16 * A ^ 3 * (2 * A) := by
      rw [abs_mul]; exact mul_le_mul (hinv j 1) (hvk 1) (abs_nonneg _) (by positivity)
    have b2 : |P⁻¹ j 2 * v 2| ≤ 16 * A ^ 3 * (2 * A) := by
      rw [abs_mul]; exact mul_le_mul (hinv j 2) (hvk 2) (abs_nonneg _) (by positivity)
    nlinarith
  have hα₃lo : ∀ j, (96 * A ^ 4)⁻¹ ≤ |α₃ j| := by
    intro j
    rw [hα₃, es_inv_mulVec_apply P v j, abs_div]
    have hnum : (2 * A)⁻¹ ≤ |(P.updateCol j v).det| := by
      rw [hPdef, es_frameMat, es_colMat_updateCol, es_colMat_det]
      fin_cases j
      · show (2 * A)⁻¹ ≤ |det3 (fun k => P7 3 k) (fun k => P7 1 k) (fun k => P7 2 k)|
        rw [← es_det3_of]; exact hdet7 3 1 2 (by decide) (by decide) (by decide)
      · show (2 * A)⁻¹ ≤ |det3 (fun k => P7 0 k) (fun k => P7 3 k) (fun k => P7 2 k)|
        rw [← es_det3_of]; exact hdet7 0 3 2 (by decide) (by decide) (by decide)
      · show (2 * A)⁻¹ ≤ |det3 (fun k => P7 0 k) (fun k => P7 1 k) (fun k => P7 3 k)|
        rw [← es_det3_of]; exact hdet7 0 1 3 (by decide) (by decide) (by decide)
    have hdp : 0 < |P.det| := abs_pos.mpr hdet0
    rw [le_div_iff₀ hdp]
    calc (96 * A ^ 4)⁻¹ * |P.det| ≤ (96 * A ^ 4)⁻¹ * (48 * A ^ 3) := by gcongr
      _ = (2 * A)⁻¹ := by field_simp; ring
      _ ≤ _ := hnum
  refine ⟨hent, hdet0, hPinv, hinvP, hinv, (96 * A ^ 4)⁻¹ • α₃, ?_, ?_⟩
  · intro i
    have hc : 0 < 96 * A ^ 4 := by positivity
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc]
    constructor
    · calc ((96 * A ^ 4) ^ 2)⁻¹ = (96 * A ^ 4)⁻¹ * (96 * A ^ 4)⁻¹ := by rw [sq, mul_inv]
        _ ≤ (96 * A ^ 4)⁻¹ * |α₃ i| := by gcongr; exact hα₃lo i
    · rw [inv_mul_le_iff₀ hc]; linarith [hα₃up i]
  · rw [Matrix.mulVec_smul, hα₃, Matrix.mulVec_mulVec, hPinv, Matrix.one_mulVec]
    funext k; simp [hv]

/-! ### Frame coordinates -/

def es_sOf (zc : Fin 3 → ℝ) (ρ : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fun j => ρ⁻¹ * ∑ k, Q j k * (z k - zc k)

def es_sPoly (zc : Fin 3 → ℝ) (ρ : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun j => ∑ k, C (ρ⁻¹ * Q j k) * (X k - C (zc k))

theorem es_eval_sPoly (zc : Fin 3 → ℝ) (ρ : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 3 → ℝ) :
    (fun j => eval z (es_sPoly zc ρ Q j)) = es_sOf zc ρ Q z := by
  funext j
  simp only [es_sPoly, es_sOf, map_sum, eval_mul, eval_C, eval_sub, eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

theorem es_sPoly_degree (zc : Fin 3 → ℝ) (ρ : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    (es_sPoly zc ρ Q j).totalDegree ≤ 1 := by
  unfold es_sPoly
  apply totalDegree_finsetSum_le
  intro k _
  exact Submission.Lib.K4ChartLifting.deg1_C_mul _
    (Submission.Lib.K4ChartLifting.deg1_sub (Submission.Lib.K4ChartLifting.deg1_X _)
      (Submission.Lib.K4ChartLifting.deg1_C _))

/-- A quadratic in frame coordinates, pulled back to native coordinates. -/
def es_pullZ (zc : Fin 3 → ℝ) (ρ : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (φ : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  bind₁ (es_sPoly zc ρ Q) φ

theorem es_eval_pullZ (zc : Fin 3 → ℝ) (ρ : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (φ : MvPolynomial (Fin 3) ℝ) (z : Fin 3 → ℝ) :
    eval z (es_pullZ zc ρ Q φ) = eval (es_sOf zc ρ Q z) φ := by
  rw [es_pullZ, eval_bind₁_fun, es_eval_sPoly]

theorem es_pullZ_degree (zc : Fin 3 → ℝ) (ρ : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (φ : MvPolynomial (Fin 3) ℝ) : (es_pullZ zc ρ Q φ).totalDegree ≤ φ.totalDegree :=
  Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine _ (es_sPoly_degree zc ρ Q) φ

theorem es_zmap_sOf {zc : Fin 3 → ℝ} {ρ : ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hPQ : P * Q = 1) (hρ : ρ ≠ 0) (z : Fin 3 → ℝ) :
    zmap zc ρ P (es_sOf zc ρ Q z) = z := by
  funext k
  have hk : ∑ j, P k j * ∑ l, Q j l * (z l - zc l) = z k - zc k := by
    have e : ∑ j, P k j * ∑ l, Q j l * (z l - zc l) = ∑ l, (P * Q) k l * (z l - zc l) := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [e, hPQ]
    simp [Matrix.one_apply]
  simp only [zmap, es_sOf, Matrix.mulVec, dotProduct]
  have e2 : ∑ j, P k j * (ρ⁻¹ * ∑ l, Q j l * (z l - zc l)) =
      ρ⁻¹ * ∑ j, P k j * ∑ l, Q j l * (z l - zc l) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [e2, hk]
  field_simp
  ring

theorem es_sOf_zmap {zc : Fin 3 → ℝ} {ρ : ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQP : Q * P = 1) (hρ : ρ ≠ 0) (s : Fin 3 → ℝ) :
    es_sOf zc ρ Q (zmap zc ρ P s) = s := by
  funext j
  simp only [es_sOf, zmap, add_sub_cancel_left, Matrix.mulVec, dotProduct]
  have e : ∑ k, Q j k * (ρ * ∑ l, P k l * s l) = ρ * ∑ l, (Q * P) j l * s l := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [e, hQP]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  field_simp

theorem es_sOf_abs_le {zc : Fin 3 → ℝ} {ρ Bq : ℝ} {Q : Matrix (Fin 3) (Fin 3) ℝ} (hρ : 0 < ρ)
    (hQ : ∀ j k, |Q j k| ≤ Bq) (z : Fin 3 → ℝ) (j : Fin 3) :
    |es_sOf zc ρ Q z j| ≤ ρ⁻¹ * (Bq * ∑ k, |z k - zc k|) := by
  simp only [es_sOf, abs_mul, abs_inv, abs_of_pos hρ]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hρ.le)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hQ j k) (abs_nonneg _)

theorem es_line_mem_unitCube {zc : Fin 3 → ℝ} {ρ Bq : ℝ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hρ : 0 < ρ) (hQ : ∀ j k, |Q j k| ≤ Bq) (v : Fin 3 → ℝ) (t : ℝ)
    (ht : |t| * (Bq * ∑ k, |v k|) ≤ ρ) :
    es_sOf zc ρ Q (fun i => zc i + t * v i) ∈ unitCube := by
  intro j
  have h := es_sOf_abs_le (zc := zc) hρ hQ (fun i => zc i + t * v i) j
  have e : ∑ k, |(fun i => zc i + t * v i) k - zc k| = |t| * ∑ k, |v k| := by
    simp only [add_sub_cancel_left, abs_mul, Finset.mul_sum]
  rw [e] at h
  have hb : ρ⁻¹ * (Bq * (|t| * ∑ k, |v k|)) ≤ 1 := by
    rw [inv_mul_le_iff₀ hρ]; nlinarith
  have := h.trans hb
  rw [abs_le] at this
  exact ⟨this.1, this.2⟩

/-! ### Second-difference tests of the pulled-back quadratic -/

/-- The local data of a regular branch on the frame parallelepiped. -/
def es_LocalOK (a : ℝ) (B G : MvPolynomial (Fin 3) ℝ) (σ : ℝ) (zc : Fin 3 → ℝ) (ρ : ℝ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (φ₂ : MvPolynomial (Fin 3) ℝ) (m₀ δ : ℝ) : Prop :=
  ∀ s ∈ unitCube, m₀ ^ 2 ≤ eval (zmap zc ρ P s) (disc a B G) ∧
    eval (zmap zc ρ P s) B + σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G)) ≠ 0 ∧
    |branch a B G σ (zmap zc ρ P s) - eval s φ₂| ≤ δ

theorem es_line_local {a : ℝ} {B G : MvPolynomial (Fin 3) ℝ} {σ : ℝ} {zc : Fin 3 → ℝ}
    {ρ Bq m₀ δ : ℝ} {P Q : Matrix (Fin 3) (Fin 3) ℝ} {φ₂ : MvPolynomial (Fin 3) ℝ}
    (hloc : es_LocalOK a B G σ zc ρ P φ₂ m₀ δ) (hρ : 0 < ρ) (hPQ : P * Q = 1)
    (hQ : ∀ j k, |Q j k| ≤ Bq) (v : Fin 3 → ℝ) (t : ℝ)
    (ht : |t| * (Bq * ∑ k, |v k|) ≤ ρ) :
    let z : Fin 3 → ℝ := fun i => zc i + t * v i
    m₀ ^ 2 ≤ eval z (disc a B G) ∧
      eval z B + σ * Real.sqrt (eval z (disc a B G)) ≠ 0 ∧
      |branch a B G σ z - eval z (es_pullZ zc ρ Q φ₂)| ≤ δ := by
  intro z
  have hs := es_line_mem_unitCube (zc := zc) hρ hQ v t ht
  have hz : zmap zc ρ P (es_sOf zc ρ Q z) = z := es_zmap_sOf hPQ hρ.ne' z
  obtain ⟨h1, h2, h3⟩ := hloc _ hs
  rw [hz] at h1 h2 h3
  rw [es_eval_pullZ]
  exact ⟨h1, h2, h3⟩

theorem es_hess_test {a : ℝ} {B G : MvPolynomial (Fin 3) ℝ} (hB : B.totalDegree ≤ 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {zc : Fin 3 → ℝ} {ρ Bq m₀ δ : ℝ}
    {P Q : Matrix (Fin 3) (Fin 3) ℝ} {φ₂ : MvPolynomial (Fin 3) ℝ} (hφ₂ : φ₂.totalDegree ≤ 2)
    (hloc : es_LocalOK a B G σ zc ρ P φ₂ m₀ δ) (hρ : 0 < ρ) (hm₀ : 0 < m₀) (hPQ : P * Q = 1)
    (hQ : ∀ j k, |Q j k| ≤ Bq) (v : Fin 3 → ℝ) {h Rv : ℝ} (hh : 0 < h)
    (hhv : h * (Bq * ∑ k, |v k|) ≤ ρ)
    (hrow : ∀ t ∈ Icc (-h) h, |eval (fun i => zc i + t * v i) (clearedRow a B G v)| ≤ Rv) :
    |qform (hessMat (es_pullZ zc ρ Q φ₂)) v| ≤ (4 * δ + Rv / m₀ ^ 3 * h ^ 2) / h ^ 2 := by
  have hφz : (es_pullZ zc ρ Q φ₂).totalDegree ≤ 2 := (es_pullZ_degree zc ρ Q φ₂).trans hφ₂
  have hBq : 0 ≤ Bq := (abs_nonneg _).trans (hQ 0 0)
  have hS : 0 ≤ Bq * ∑ k, |v k| := mul_nonneg hBq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hloc' (t : ℝ) (ht : t ∈ Icc (-h) h) := es_line_local hloc hρ hPQ hQ v t
    ((mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hS).trans hhv)
  set f : (Fin 3 → ℝ) → ℝ := fun z => branch a B G σ z with hf
  -- the three points
  have hm : (fun i => zc i + (-h) * v i) = fun i => zc i - h * v i := by
    funext i; ring
  have h0 : (fun i => zc i + (0 : ℝ) * v i) = zc := by funext i; ring
  have hpt := hloc' h ⟨by linarith, le_rfl⟩
  have hmt := hloc' (-h) ⟨le_rfl, by linarith⟩
  have h0t := hloc' 0 ⟨by linarith, by linarith⟩
  simp only [] at hpt hmt h0t
  rw [hm] at hmt
  rw [h0] at h0t
  -- the chord along the segment
  have hchord0 := branch_chord_bound a B G hB σ hσ (fun i => zc i - h * v i)
    (fun i => 2 * h * v i) (R₀ := 4 * h ^ 2 * Rv) hm₀
    (fun τ hτ => by
      have e : (fun i => zc i - h * v i + τ * (2 * h * v i)) =
          fun i => zc i + ((2 * τ - 1) * h) * v i := by funext i; ring
      rw [e]
      exact (hloc' ((2 * τ - 1) * h) ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩).1)
    (fun τ hτ => by
      have e : (fun i => zc i - h * v i + τ * (2 * h * v i)) =
          fun i => zc i + ((2 * τ - 1) * h) * v i := by funext i; ring
      rw [e]
      exact (hloc' ((2 * τ - 1) * h) ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩).2.1)
    (fun τ hτ => by
      have e : (fun i => zc i - h * v i + τ * (2 * h * v i)) =
          fun i => zc i + ((2 * τ - 1) * h) * v i := by funext i; ring
      rw [e, show (fun i => 2 * h * v i) = fun i => (2 * h) * v i from rfl,
        eval_clearedRow_smul_dir, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * h)]
      have := hrow ((2 * τ - 1) * h) ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
      nlinarith [abs_nonneg (eval (fun i => zc i + (2 * τ - 1) * h * v i)
        (clearedRow a B G v))])
    (1 / 2) ⟨by norm_num, by norm_num⟩
  have e1 : (fun i => zc i - h * v i + 1 / 2 * (2 * h * v i)) = zc := by funext i; ring
  have e2 : (fun i => zc i - h * v i + 2 * h * v i) = fun i => zc i + h * v i := by
    funext i; ring
  rw [e1, e2] at hchord0
  have hchord : |f zc - (f (fun i => zc i + h * v i) + f (fun i => zc i - h * v i)) / 2| ≤
      Rv / m₀ ^ 3 * h ^ 2 / 2 := by
    have e3 : f zc - (f (fun i => zc i + h * v i) + f (fun i => zc i - h * v i)) / 2 =
        branch a B G σ zc - ((1 - 1 / 2) * branch a B G σ (fun i => zc i - h * v i) +
          1 / 2 * branch a B G σ (fun i => zc i + h * v i)) := by
      simp only [hf]; ring
    rw [e3]
    calc _ ≤ 4 * h ^ 2 * Rv / m₀ ^ 3 * (1 / 2 * (1 - 1 / 2)) / 2 := hchord0
      _ = Rv / m₀ ^ 3 * h ^ 2 / 2 := by ring
  exact abs_qform_hessMat_le (es_pullZ zc ρ Q φ₂) hφz f zc v hh h0t.2.2 hpt.2.2 hmt.2.2 hchord

theorem es_branchCurv_smul (a : ℝ) (B G : MvPolynomial (Fin 3) ℝ) (σ c : ℝ) (e z : Fin 3 → ℝ) :
    branchCurv a B G σ (fun k => c * e k) z = c ^ 2 * branchCurv a B G σ e z := by
  simp only [branchCurv, eval_clearedRow_smul_dir]
  ring

/-- **The branch curvature at the center** is controlled by the pulled-back quadratic. -/
theorem es_curv_center {a : ℝ} {B G : MvPolynomial (Fin 3) ℝ} (hB : B.totalDegree ≤ 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {zc : Fin 3 → ℝ} {ρ Bq m₀ δ : ℝ}
    {P Q : Matrix (Fin 3) (Fin 3) ℝ} {φ₂ : MvPolynomial (Fin 3) ℝ} (hφ₂ : φ₂.totalDegree ≤ 2)
    (hloc : es_LocalOK a B G σ zc ρ P φ₂ m₀ δ) (hρ : 0 < ρ) (hm₀ : 0 < m₀) (hPQ : P * Q = 1)
    (hQ : ∀ j k, |Q j k| ≤ Bq) (e : Fin 3 → ℝ) {h Lκ : ℝ} (hh : 0 < h) (hLκ : 0 ≤ Lκ)
    (hhe : h * (Bq * ∑ k, |e k|) ≤ ρ)
    (hlip : ∀ t ∈ Icc (-h) h, |branchCurv a B G σ e (fun i => zc i + t * e i) -
      branchCurv a B G σ e zc| ≤ Lκ * |t|) :
    |branchCurv a B G σ e zc| ≤ |qform (hessMat (es_pullZ zc ρ Q φ₂)) e| + 4 * δ / h ^ 2 +
      Lκ * h := by
  have hφz : (es_pullZ zc ρ Q φ₂).totalDegree ≤ 2 := (es_pullZ_degree zc ρ Q φ₂).trans hφ₂
  have hBq : 0 ≤ Bq := (abs_nonneg _).trans (hQ 0 0)
  have hS : 0 ≤ Bq * ∑ k, |e k| := mul_nonneg hBq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hloc' (t : ℝ) (ht : t ∈ Icc (-h) h) := es_line_local hloc hρ hPQ hQ e t
    ((mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hS).trans hhe)
  set z₀ : Fin 3 → ℝ := fun i => zc i - h * e i with hz₀
  set p : Fin 3 → ℝ := fun i => 2 * h * e i with hp
  have hzτ (τ : ℝ) : (fun i => z₀ i + τ * p i) = fun i => zc i + ((2 * τ - 1) * h) * e i := by
    funext i; simp only [hz₀, hp]; ring
  have hτmem (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : (2 * τ - 1) * h ∈ Icc (-h) h :=
    ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
  have hreg (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      0 < eval (fun i => z₀ i + τ * p i) (disc a B G) ∧
        eval (fun i => z₀ i + τ * p i) B +
          σ * Real.sqrt (eval (fun i => z₀ i + τ * p i) (disc a B G)) ≠ 0 := by
    rw [hzτ]
    have := hloc' _ (hτmem τ hτ)
    exact ⟨lt_of_lt_of_le (by positivity) this.1, this.2.1⟩
  set κ₀ : ℝ := branchCurv a B G σ p zc with hκ₀
  set g₀ : ℝ → ℝ := fun τ => branch a B G σ (fun i => z₀ i + τ * p i) with hg₀
  set g₁ : ℝ → ℝ := fun τ => branchSlope a B G σ p (fun i => z₀ i + τ * p i) with hg₁
  set g₂ : ℝ → ℝ := fun τ => branchCurv a B G σ p (fun i => z₀ i + τ * p i) with hg₂
  let F : ℝ → ℝ := fun τ => g₀ τ - κ₀ * (τ - 1 / 2) ^ 2 / 2
  let F₁ : ℝ → ℝ := fun τ => g₁ τ - κ₀ * (τ - 1 / 2)
  let F₂ : ℝ → ℝ := fun τ => g₂ τ - κ₀
  have hd0 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt F (F₁ τ) τ := by
    intro τ hτ
    have h1 := hasDerivAt_branch_line a B G σ hσ z₀ p τ (hreg τ hτ).1 (hreg τ hτ).2
    have h2 : HasDerivAt (fun τ : ℝ => κ₀ * (τ - 1 / 2) ^ 2 / 2) (κ₀ * (τ - 1 / 2)) τ := by
      have := ((((hasDerivAt_id' τ).sub_const (1 / 2)).pow 2).const_mul κ₀).div_const 2
      exact this.congr_deriv (by push_cast; ring)
    exact h1.sub h2
  have hd1 : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt F₁ (F₂ τ) τ := by
    intro τ hτ
    have h1 := hasDerivAt_branchSlope_line a B G hB σ hσ z₀ p τ (hreg τ hτ).1 (hreg τ hτ).2
    have h2 : HasDerivAt (fun τ : ℝ => κ₀ * (τ - 1 / 2)) κ₀ τ := by
      have := ((hasDerivAt_id' τ).sub_const (1 / 2)).const_mul κ₀
      exact this.congr_deriv (by ring)
    exact h1.sub h2
  have hd2 : ∀ τ ∈ Icc (0 : ℝ) 1, |F₂ τ| ≤ 4 * h ^ 2 * (Lκ * h) := by
    intro τ hτ
    simp only [F₂, hg₂, hκ₀]
    rw [hzτ, hp, es_branchCurv_smul, es_branchCurv_smul, ← mul_sub, abs_mul, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * h)]
    have hl := hlip _ (hτmem τ hτ)
    have hb : |(2 * τ - 1) * h| ≤ h := abs_le.mpr (hτmem τ hτ)
    have : Lκ * |(2 * τ - 1) * h| ≤ Lκ * h := mul_le_mul_of_nonneg_left hb hLκ
    calc (2 * h) ^ 2 * |branchCurv a B G σ e (fun i => zc i + (2 * τ - 1) * h * e i) -
          branchCurv a B G σ e zc| ≤ (2 * h) ^ 2 * (Lκ * h) := by
          apply mul_le_mul_of_nonneg_left (hl.trans this) (by positivity)
      _ = 4 * h ^ 2 * (Lκ * h) := by ring
  have hch := chord_bound_of_second_deriv F F₁ F₂ (4 * h ^ 2 * (Lκ * h)) hd0 hd1 hd2 (1 / 2)
    ⟨by norm_num, by norm_num⟩
  -- unpack the chord
  have hF0 : F 0 = branch a B G σ (fun i => zc i - h * e i) - κ₀ / 8 := by
    simp only [F, hg₀]
    rw [hzτ]
    have : (fun i => zc i + (2 * 0 - 1) * h * e i) = fun i => zc i - h * e i := by
      funext i; ring
    rw [this]; ring
  have hF1 : F 1 = branch a B G σ (fun i => zc i + h * e i) - κ₀ / 8 := by
    simp only [F, hg₀]
    rw [hzτ]
    have : (fun i => zc i + (2 * 1 - 1) * h * e i) = fun i => zc i + h * e i := by
      funext i; ring
    rw [this]; ring
  have hFh : F (1 / 2) = branch a B G σ zc := by
    simp only [F, hg₀]
    rw [hzτ]
    have : (fun i => zc i + (2 * (1 / 2) - 1) * h * e i) = zc := by funext i; ring
    rw [this]; ring
  rw [hF0, hF1, hFh] at hch
  -- the quadratic's second difference
  have hsd := second_difference_hessian (es_pullZ zc ρ Q φ₂) hφz zc e h
  have hpt := hloc' h ⟨by linarith, le_rfl⟩
  have hmt := hloc' (-h) ⟨le_rfl, by linarith⟩
  have h0t := hloc' 0 ⟨by linarith, by linarith⟩
  simp only [] at hpt hmt h0t
  have hm : (fun i => zc i + (-h) * e i) = fun i => zc i - h * e i := by funext i; ring
  have h0 : (fun i => zc i + (0 : ℝ) * e i) = zc := by funext i; ring
  rw [hm] at hmt
  rw [h0] at h0t
  have hκ₀e : κ₀ = 4 * h ^ 2 * branchCurv a B G σ e zc := by
    rw [hκ₀, hp, es_branchCurv_smul]; ring
  -- combine
  have key : h ^ 2 * |branchCurv a B G σ e zc| ≤
      h ^ 2 * |qform (hessMat (es_pullZ zc ρ Q φ₂)) e| + 4 * δ + Lκ * h ^ 3 := by
    rw [hκ₀e] at hch
    have a1 := hpt.2.2; have a2 := hmt.2.2; have a3 := h0t.2.2
    set bp := branch a B G σ (fun i => zc i + h * e i)
    set bm := branch a B G σ (fun i => zc i - h * e i)
    set b0 := branch a B G σ zc
    set qp := eval (fun i => zc i + h * e i) (es_pullZ zc ρ Q φ₂)
    set qm := eval (fun i => zc i - h * e i) (es_pullZ zc ρ Q φ₂)
    set q0 := eval zc (es_pullZ zc ρ Q φ₂)
    set κc := branchCurv a B G σ e zc
    set H := qform (hessMat (es_pullZ zc ρ Q φ₂)) e
    have hh2 : 0 ≤ h ^ 2 := by positivity
    have e1 : |h ^ 2 * κc| ≤ |bp - 2 * b0 + bm| + Lκ * h ^ 3 := by
      have hc' : |(bp - 2 * b0 + bm) - h ^ 2 * κc| ≤ Lκ * h ^ 3 := by
        have : (bp - 2 * b0 + bm) - h ^ 2 * κc =
            -2 * (b0 - ((1 - 1 / 2) * (bm - 4 * h ^ 2 * κc / 8) +
              1 / 2 * (bp - 4 * h ^ 2 * κc / 8))) := by ring
        rw [this, abs_mul]
        have : |(-2 : ℝ)| = 2 := by norm_num
        rw [this]
        nlinarith [hch]
      have := abs_sub_abs_le_abs_sub (h ^ 2 * κc) (bp - 2 * b0 + bm)
      have := abs_sub_comm (bp - 2 * b0 + bm) (h ^ 2 * κc)
      linarith
    have e2 : |bp - 2 * b0 + bm| ≤ h ^ 2 * |H| + 4 * δ := by
      have hq : qp - 2 * q0 + qm = h ^ 2 * H := hsd
      have : bp - 2 * b0 + bm = (h ^ 2 * H) + (bp - qp) - 2 * (b0 - q0) + (bm - qm) := by
        rw [← hq]; ring
      rw [this]
      have t1 := abs_add_le (h ^ 2 * H + (bp - qp) - 2 * (b0 - q0)) (bm - qm)
      have t2 := abs_sub (h ^ 2 * H + (bp - qp)) (2 * (b0 - q0))
      have t3 := abs_add_le (h ^ 2 * H) (bp - qp)
      have t4 : |2 * (b0 - q0)| = 2 * |b0 - q0| := by
        rw [abs_mul]; norm_num
      have t5 : |h ^ 2 * H| = h ^ 2 * |H| := by rw [abs_mul, abs_of_nonneg hh2]
      linarith
    have : |h ^ 2 * κc| = h ^ 2 * |κc| := by rw [abs_mul, abs_of_nonneg hh2]
    linarith
  have hh2 : 0 < h ^ 2 := by positivity
  have : |branchCurv a B G σ e zc| ≤
      (h ^ 2 * |qform (hessMat (es_pullZ zc ρ Q φ₂)) e| + 4 * δ + Lκ * h ^ 3) / h ^ 2 := by
    rw [le_div_iff₀ hh2]; linarith
  calc _ ≤ (h ^ 2 * |qform (hessMat (es_pullZ zc ρ Q φ₂)) e| + 4 * δ + Lκ * h ^ 3) / h ^ 2 := this
    _ = _ := by field_simp

/-! ### Lipschitz control of the curvature quotient -/

theorem es_cube_sqrt_abs {σ D : ℝ} (hσ : σ = 1 ∨ σ = -1) (hD : 0 ≤ D) :
    |(σ * Real.sqrt D) ^ 3| = D * Real.sqrt D := by
  have hs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  rw [abs_pow, abs_mul, hs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have := Real.sq_sqrt hD
  nlinarith [Real.sqrt_nonneg D]

theorem es_curv_quot_lip {σ r₁ r₂ D₁ D₂ m₀ Dmax : ℝ} (hσ : σ = 1 ∨ σ = -1) (hm₀ : 0 < m₀)
    (h1 : m₀ ^ 2 ≤ D₁) (h2 : m₀ ^ 2 ≤ D₂) (h1' : D₁ ≤ Dmax) (h2' : D₂ ≤ Dmax) :
    |r₁ / (σ * Real.sqrt D₁) ^ 3 - r₂ / (σ * Real.sqrt D₂) ^ 3| ≤
      |r₁ - r₂| / m₀ ^ 3 + |r₂| * |D₁ - D₂| * (Real.sqrt Dmax + Dmax / (2 * m₀)) / m₀ ^ 6 := by
  have hD₁ : 0 < D₁ := lt_of_lt_of_le (by positivity) h1
  have hD₂ : 0 < D₂ := lt_of_lt_of_le (by positivity) h2
  have hs₁ : m₀ ≤ Real.sqrt D₁ := by
    rw [show m₀ = Real.sqrt (m₀ ^ 2) from (Real.sqrt_sq hm₀.le).symm]
    exact Real.sqrt_le_sqrt h1
  have hs₂ : m₀ ≤ Real.sqrt D₂ := by
    rw [show m₀ = Real.sqrt (m₀ ^ 2) from (Real.sqrt_sq hm₀.le).symm]
    exact Real.sqrt_le_sqrt h2
  set X₁ := (σ * Real.sqrt D₁) ^ 3 with hX₁
  set X₂ := (σ * Real.sqrt D₂) ^ 3 with hX₂
  have hX₁a : |X₁| = D₁ * Real.sqrt D₁ := es_cube_sqrt_abs hσ hD₁.le
  have hX₂a : |X₂| = D₂ * Real.sqrt D₂ := es_cube_sqrt_abs hσ hD₂.le
  have hm3 : m₀ ^ 3 ≤ D₁ * Real.sqrt D₁ := by
    have : m₀ ^ 2 * m₀ ≤ D₁ * Real.sqrt D₁ := mul_le_mul h1 hs₁ hm₀.le hD₁.le
    nlinarith
  have hm3' : m₀ ^ 3 ≤ D₂ * Real.sqrt D₂ := by
    have : m₀ ^ 2 * m₀ ≤ D₂ * Real.sqrt D₂ := mul_le_mul h2 hs₂ hm₀.le hD₂.le
    nlinarith
  have hX₁0 : X₁ ≠ 0 := by
    intro h; rw [h, abs_zero] at hX₁a; nlinarith [pow_pos hm₀ 3]
  have hX₂0 : X₂ ≠ 0 := by
    intro h; rw [h, abs_zero] at hX₂a; nlinarith [pow_pos hm₀ 3]
  -- the cube difference
  have hdiff : |X₂ - X₁| ≤ |D₁ - D₂| * (Real.sqrt Dmax + Dmax / (2 * m₀)) := by
    have hσ3 : σ ^ 3 = σ := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have e : X₂ - X₁ = σ * (D₂ * Real.sqrt D₂ - D₁ * Real.sqrt D₁) := by
      rw [hX₁, hX₂, mul_pow, mul_pow, hσ3]
      have a1 : Real.sqrt D₁ ^ 3 = D₁ * Real.sqrt D₁ := by
        have := Real.sq_sqrt hD₁.le; nlinarith [Real.sqrt_nonneg D₁]
      have a2 : Real.sqrt D₂ ^ 3 = D₂ * Real.sqrt D₂ := by
        have := Real.sq_sqrt hD₂.le; nlinarith [Real.sqrt_nonneg D₂]
      rw [a1, a2]; ring
    have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    rw [e, abs_mul, hσa, one_mul]
    have es : Real.sqrt D₂ - Real.sqrt D₁ = (D₂ - D₁) / (Real.sqrt D₂ + Real.sqrt D₁) := by
      have hsum : 0 < Real.sqrt D₂ + Real.sqrt D₁ := by linarith
      field_simp
      have := Real.sq_sqrt hD₁.le; have := Real.sq_sqrt hD₂.le
      nlinarith
    have e2 : D₂ * Real.sqrt D₂ - D₁ * Real.sqrt D₁ =
        (D₂ - D₁) * Real.sqrt D₁ + D₂ * (Real.sqrt D₂ - Real.sqrt D₁) := by ring
    rw [e2, es]
    have hsum : 2 * m₀ ≤ Real.sqrt D₂ + Real.sqrt D₁ := by linarith
    have hsq : Real.sqrt D₁ ≤ Real.sqrt Dmax := Real.sqrt_le_sqrt h1'
    have t1 : |(D₂ - D₁) * Real.sqrt D₁| ≤ |D₁ - D₂| * Real.sqrt Dmax := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    have t2 : |D₂ * ((D₂ - D₁) / (Real.sqrt D₂ + Real.sqrt D₁))| ≤
        |D₁ - D₂| * (Dmax / (2 * m₀)) := by
      rw [abs_mul, abs_div, abs_of_pos hD₂,
        abs_of_pos (by linarith : 0 < Real.sqrt D₂ + Real.sqrt D₁),
        abs_sub_comm]
      rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < Real.sqrt D₂ + Real.sqrt D₁)]
      have hdd : 0 ≤ |D₁ - D₂| := abs_nonneg _
      calc D₂ * |D₁ - D₂| ≤ Dmax * |D₁ - D₂| := mul_le_mul_of_nonneg_right h2' hdd
        _ = |D₁ - D₂| * (Dmax / (2 * m₀)) * (2 * m₀) := by field_simp
        _ ≤ |D₁ - D₂| * (Dmax / (2 * m₀)) * (Real.sqrt D₂ + Real.sqrt D₁) := by
            apply mul_le_mul_of_nonneg_left hsum
            have : 0 ≤ Dmax := le_trans (le_of_lt hD₂) h2'
            positivity
    calc _ ≤ |(D₂ - D₁) * Real.sqrt D₁| + |D₂ * ((D₂ - D₁) / (Real.sqrt D₂ + Real.sqrt D₁))| :=
          abs_add_le _ _
      _ ≤ |D₁ - D₂| * Real.sqrt Dmax + |D₁ - D₂| * (Dmax / (2 * m₀)) := add_le_add t1 t2
      _ = _ := by ring
  have esplit : r₁ / X₁ - r₂ / X₂ = (r₁ - r₂) / X₁ + r₂ * (X₂ - X₁) / (X₁ * X₂) := by
    field_simp; ring
  rw [esplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, hX₁a]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hm3
  · rw [abs_div, abs_mul, abs_mul, hX₁a, hX₂a]
    have hden : m₀ ^ 6 ≤ D₁ * Real.sqrt D₁ * (D₂ * Real.sqrt D₂) := by
      have := mul_le_mul hm3 hm3' (by positivity) (by nlinarith [pow_pos hm₀ 3])
      nlinarith
    calc |r₂| * |X₂ - X₁| / (D₁ * Real.sqrt D₁ * (D₂ * Real.sqrt D₂))
        ≤ |r₂| * |X₂ - X₁| / m₀ ^ 6 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ |r₂| * (|D₁ - D₂| * (Real.sqrt Dmax + Dmax / (2 * m₀))) / m₀ ^ 6 := by
          gcongr
      _ = _ := by ring

/-! ### The regular ball after the tangent shear -/

theorem es_regular_setup {q : ℕ} {Cdc : ℝ} (hCdc : 0 < Cdc)
    (hdb : ∀ (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q → ∀ E : ℝ, 0 ≤ E →
      (∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, |eval x P| ≤ E) →
      (∀ x y : Fin 3 → ℝ, x ∈ Icc (0 : Fin 3 → ℝ) 1 → y ∈ Icc (0 : Fin 3 → ℝ) 1 →
        |eval x P - eval y P| ≤ Cdc * E * ∑ i, |x i - y i|) ∧
      (∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ i, |eval x (pderiv i P)| ≤ Cdc * E))
    (hq : 2 ≤ q) (a : ℝ) (b g : MvPolynomial (Fin 3) ℝ) (hb : b.totalDegree ≤ 1)
    (hg : g.totalDegree ≤ q) (zc : Fin 3 → ℝ) (ξc A η : ℝ) (hA : 2 ≤ A) (ha : |a| ≤ A)
    (hη : 0 ≤ η) (hη' : 16 * A ^ 3 * η ≤ 1)
    (hdisc : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (disc a b g)| ≤ A)
    (hzc : ∀ i, A⁻¹ ≤ zc i ∧ zc i + A⁻¹ ≤ 1)
    (hres : |a * ξc ^ 2 + eval zc b * ξc + eval zc g| ≤ η)
    (hu : A⁻¹ ≤ |2 * a * ξc + eval zc b|) :
    let uc := 2 * a * ξc + eval zc b
    let ℓ := tangentShear b g zc ξc uc
    let σ : ℝ := if 0 < uc then 1 else -1
    let ρ := (A⁻¹) ^ 2 / (4 * (Cdc * A + 3 * (Cdc * A) + 1))
    (σ = 1 ∨ σ = -1) ∧ uc ≠ 0 ∧ |uc| ≤ A ∧ 0 < ρ ∧ ρ ≤ A⁻¹ ∧
      zc ∈ Icc (0 : Fin 3 → ℝ) 1 ∧
      (∀ z : Fin 3 → ℝ, ∑ i, |z i - zc i| ≤ ρ → z ∈ Icc (0 : Fin 3 → ℝ) 1 ∧
        (A⁻¹) ^ 2 / 2 ≤ eval z (disc a (shearB a b ℓ) (shearG a b g ℓ)) ∧
        A⁻¹ ≤ |eval z (shearB a b ℓ) +
          σ * Real.sqrt (eval z (disc a (shearB a b ℓ) (shearG a b g ℓ)))|) ∧
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z (shearB a b ℓ)| ≤ A + 2 * Cdc * A ^ 2) := by
  intro uc ℓ σ ρ
  have hA0 : 0 < A := by linarith
  have hAi : 0 < A⁻¹ := inv_pos.mpr hA0
  have hAi1 : A⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hA0 (by norm_num)]; linarith
  have hσ : σ = 1 ∨ σ = -1 := by
    simp only [σ]; split_ifs <;> simp
  have huc0 : uc ≠ 0 := by
    intro h; have := hu; simp only [uc] at h; rw [h, abs_zero] at this; linarith
  have hσuc : 0 < σ * uc := by
    simp only [σ]; split_ifs with h
    · linarith
    · have : uc < 0 := lt_of_le_of_ne (not_lt.mp h) huc0
      linarith
  have hzcbox : zc ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    constructor <;> intro i
    · show (0 : ℝ) ≤ zc i; linarith [(hzc i).1]
    · show zc i ≤ 1; linarith [(hzc i).2]
  -- disc at the center
  have hdzc : eval zc (disc a b g) =
      uc ^ 2 - 4 * a * (a * ξc ^ 2 + eval zc b * ξc + eval zc g) := by
    rw [eval_disc]; simp only [uc]; ring
  have huA : |uc| ≤ A := by
    have h1 := (abs_le.mp (hdisc zc hzcbox)).2
    have h2 : |4 * a * (a * ξc ^ 2 + eval zc b * ξc + eval zc g)| ≤ 4 * A * η := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hres (abs_nonneg _)
        (by positivity)
    have hA2 : 4 ≤ A ^ 2 := by nlinarith
    have hA3 : 4 * A ≤ 16 * A ^ 3 := by
      have h4 : A * 4 ≤ A * A ^ 2 := mul_le_mul_of_nonneg_left hA2 hA0.le
      have h5 : A ^ 3 = A * A ^ 2 := by ring
      nlinarith
    have h3 : 4 * A * η ≤ 1 := by
      have : 4 * A * η ≤ 16 * A ^ 3 * η := mul_le_mul_of_nonneg_right hA3 hη
      linarith
    have hsq : uc ^ 2 ≤ A ^ 2 := by
      have h5 := (abs_le.mp h2).2
      rw [hdzc] at h1
      nlinarith
    exact abs_le_of_sq_le_sq' hsq hA0.le |> fun h => abs_le.mpr ⟨h.1, h.2⟩
  -- the radius
  have hden4 : 0 < 4 * (Cdc * A + 3 * (Cdc * A) + 1) := by positivity
  have hρ0 : 0 < ρ := by simp only [ρ]; positivity
  have hρA : ρ ≤ A⁻¹ := by
    simp only [ρ]
    rw [div_le_iff₀ hden4]
    have : 1 ≤ 4 * (Cdc * A + 3 * (Cdc * A) + 1) := by nlinarith
    nlinarith [sq_nonneg A⁻¹]
  have hmem : ∀ z : Fin 3 → ℝ, ∑ i, |z i - zc i| ≤ ρ → z ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    intro z hz
    have hzi : ∀ i, |z i - zc i| ≤ A⁻¹ := by
      intro i
      have : |z i - zc i| ≤ ∑ j, |z j - zc j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (z j - zc j)) (Finset.mem_univ i)
      linarith
    constructor <;> intro i
    · show (0 : ℝ) ≤ z i
      have := (abs_le.mp (hzi i)).1; linarith [(hzc i).1]
    · show z i ≤ 1
      have := (abs_le.mp (hzi i)).2; linarith [(hzc i).2]
  obtain ⟨hlip, hgrad⟩ := hdb (disc a b g) (es_disc_degree a hq hb hg) A hA0.le hdisc
  have hSd : (∑ i : Fin 3, |eval zc (pderiv i (disc a b g))|) ≤ 3 * (Cdc * A) := by
    have h := fun i => hgrad zc hzcbox i
    simp only [Fin.sum_univ_three]; linarith [h 0, h 1, h 2]
  have hreg := regular_ball b g zc ξc uc a hb (a * ξc ^ 2 + eval zc b * ξc + eval zc g) σ A⁻¹ ρ
    (Cdc * A) rfl rfl hσ hσuc hAi (by simpa using hu)
    (by
      have h3 : 4 * A * η ≤ (A⁻¹) ^ 2 / 4 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        have : A⁻¹ ^ 2 * A ^ 3 = A := by field_simp
        nlinarith
      calc 4 * |a| * |a * ξc ^ 2 + eval zc b * ξc + eval zc g| ≤ 4 * A * η := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hres (abs_nonneg _)
              (by positivity)
        _ ≤ _ := h3)
    (fun z hz => by
      have := hlip z zc (hmem z hz) hzcbox
      exact this.trans (mul_le_mul_of_nonneg_left hz (by positivity)))
    (by
      simp only [ρ]
      rw [mul_div_assoc']
      rw [div_le_iff₀ hden4]
      nlinarith [sq_nonneg A⁻¹, hCdc])
    (by
      calc (∑ i : Fin 3, |eval zc (pderiv i (disc a b g))|) * ρ ≤ 3 * (Cdc * A) * ρ :=
            mul_le_mul_of_nonneg_right hSd hρ0.le
        _ ≤ (A⁻¹) ^ 2 := by
            simp only [ρ]
            rw [mul_div_assoc', div_le_iff₀ hden4]
            nlinarith [sq_nonneg A⁻¹, hCdc])
  refine ⟨hσ, huc0, huA, hρ0, hρA, hzcbox,
    fun z hz => ⟨hmem z hz, (hreg z hz).1, (hreg z hz).2.1⟩, ?_⟩
  intro z hz
  rw [eval_shearB_tangent b g zc ξc uc a hb rfl huc0 z]
  have hterm : ∀ i, |eval zc (pderiv i (disc a b g)) * (z i - zc i) / (2 * uc)| ≤
      Cdc * A * (A / 2) := by
    intro i
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := hgrad zc hzcbox i
    have h2 := es_box_sub_le hz hzcbox i
    have h3 : A⁻¹ ≤ |uc| := hu
    rw [div_le_iff₀ (by positivity)]
    calc |eval zc (pderiv i (disc a b g))| * |z i - zc i| ≤ Cdc * A * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ Cdc * A * (A / 2) * (2 * |uc|) := by
          have hX : 1 ≤ A / 2 * (2 * |uc|) := by
            have : A * A⁻¹ = 1 := by field_simp
            nlinarith
          have hCA : 0 ≤ Cdc * A := by positivity
          calc Cdc * A * 1 ≤ Cdc * A * (A / 2 * (2 * |uc|)) := mul_le_mul_of_nonneg_left hX hCA
            _ = Cdc * A * (A / 2) * (2 * |uc|) := by ring
  calc |uc + ∑ i : Fin 3, eval zc (pderiv i (disc a b g)) * (z i - zc i) / (2 * uc)|
      ≤ |uc| + ∑ i : Fin 3, |eval zc (pderiv i (disc a b g)) * (z i - zc i) / (2 * uc)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ A + 3 * (Cdc * A * (A / 2)) := by
        simp only [Fin.sum_univ_three]
        linarith [hterm 0, hterm 1, hterm 2]
    _ ≤ A + 2 * Cdc * A ^ 2 := by nlinarith [hCdc]


/-! ### Hessian entries from second-difference tests -/

theorem es_qform_single (H : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3) :
    qform H (Pi.single a 1) = H a a := by
  unfold qform
  fin_cases a <;> simp [Pi.single_apply]

theorem es_qform_single_add (H : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    qform H (Pi.single a 1 + Pi.single b 1) = H a a + H a b + H b a + H b b := by
  unfold qform
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Pi.single_apply] <;> ring

theorem es_qmass_le_of_tests (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : H.IsSymm) {T : ℝ}
    (h1 : ∀ a, |qform H (Pi.single a 1)| ≤ T)
    (h2 : ∀ a b, |qform H (Pi.single a 1 + Pi.single b 1)| ≤ T) :
    qmass H ≤ 14 * T := by
  have hent : ∀ a b, |H a b| ≤ 3 / 2 * T := by
    intro a b
    have e1 := h1 a
    have e2 := h1 b
    have e3 := h2 a b
    rw [es_qform_single] at e1 e2
    rw [es_qform_single_add] at e3
    have hs : H b a = H a b := hH.apply a b
    rw [hs] at e3
    rw [abs_le] at e1 e2 e3 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  have hT : 0 ≤ T := (abs_nonneg _).trans (h1 0)
  unfold qmass
  simp only [Fin.sum_univ_three]
  linarith [hent 0 0, hent 0 1, hent 0 2, hent 1 0, hent 1 1, hent 1 2, hent 2 0, hent 2 1,
    hent 2 2]

/-! ### The conic split of the pulled-back quadratic -/

theorem es_conic_step {A η₁ : ℝ} (hA : 2 ≤ A) (hη₁ : 0 ≤ η₁) (φz : MvPolynomial (Fin 3) ℝ)
    (hφz : φz.totalDegree ≤ 2) (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm)
    (hMmass : qmass M = 1) (P7 : Fin 7 → EuclideanSpace ℝ (Fin 3))
    (hP7 : ∀ i, ‖P7 i‖ ≤ 2 * A) (hzero : ∀ i, qform M (fun k => P7 i k) = 0)
    (hdet7 : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k →
      (2 * A)⁻¹ ≤ |Matrix.det (Matrix.of fun r t : Fin 3 => (![P7 i, P7 j, P7 k] r) t)|)
    (htest : ∀ i, |qform (hessMat φz) (fun k => P7 i k)| ≤ η₁) (zc : Fin 3 → ℝ) :
    ∃ μ : ℝ, |μ| ≤ 324 * (2 * A) ^ 8 * qmass (hessMat φz) ∧
      (∀ z : Fin 3 → ℝ,
        |eval z φz - eval z (affTaylor φz zc) - μ / 2 * eval z (qformPoly M zc)| ≤
          10 ^ 8 * (2 * A) ^ 30 * η₁ / 2 * (∑ i, |z i - zc i|) ^ 2) ∧
      (∀ e : Fin 3 → ℝ, |qform (hessMat φz) e - μ * qform M e| ≤
          10 ^ 8 * (2 * A) ^ 30 * η₁ * (∑ i, |e i|) ^ 2) := by
  have hA2 : 2 ≤ 2 * A := by linarith
  obtain ⟨μ, hμ, hsplit⟩ := quadratic_conic_split hA2 hη₁ φz hφz M hM hMmass
    (fun i k => P7 i k) (fun i k => (es_coord_le _ k).trans (hP7 i))
    (fun i j k hij hik hjk => by rw [← es_det3_of]; exact hdet7 i j k hij hik hjk)
    hzero htest zc
  refine ⟨μ, hμ, hsplit, fun e => ?_⟩
  have h := hsplit (fun i => zc i + e i)
  rw [quadratic_taylor_at φz hφz zc (fun i => zc i + e i), eval_qformPoly_eq_qform] at h
  simp only [add_sub_cancel_left] at h
  have e1 : qform (hessMat φz) e - μ * qform M e =
      2 * ((qform (hessMat φz) fun i => e i) / 2 - μ / 2 * qform M fun i => e i) := by ring
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-! ### The global identity step -/

theorem es_global_step {q : ℕ} (a : ℝ) (B G : MvPolynomial (Fin 3) ℝ) (hB : B.totalDegree ≤ 1)
    (hG : G.totalDegree ≤ q) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (zc : Fin 3 → ℝ)
    (P Q : Matrix (Fin 3) (Fin 3) ℝ) (hPQ : P * Q = 1) (α : Fin 3 → ℝ)
    {α₀ ρ m₀ R Bb Dmax : ℝ} (hα₀ : 0 < α₀) (hα : ∀ i, α₀ ≤ |α i| ∧ |α i| ≤ 1)
    (hρ : 0 < ρ) (hm₀ : 0 < m₀)
    (hD : ∀ s ∈ unitCube, m₀ ^ 2 ≤ eval (zmap zc ρ P s) (disc a B G))
    (hDup : ∀ s ∈ unitCube, eval (zmap zc ρ P s) (disc a B G) ≤ Dmax)
    (hden : ∀ s ∈ unitCube, m₀ ≤ |eval (zmap zc ρ P s) B +
      σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G))|)
    (hrow : ∀ s ∈ unitCube, ∀ i : Fin 3,
      |eval (zmap zc ρ P s) (clearedRow a B G (fun k => P k i))| ≤ R)
    (hrowα : ∀ s ∈ unitCube, |eval (zmap zc ρ P s) (clearedRow a B G (P.mulVec α))| ≤ R)
    (hBb : ∀ s ∈ unitCube, |eval (zmap zc ρ P s) B| ≤ Bb) :
    ∃ φ₂ : MvPolynomial (Fin 3) ℝ, φ₂.totalDegree ≤ 2 ∧
      es_LocalOK a B G σ zc ρ P φ₂ m₀ (localError ρ R m₀ α₀) ∧
      (∀ Rs : ℝ, 1 ≤ Rs → ∀ z : Fin 3 → ℝ, (∀ j, |es_sOf zc ρ Q z j| ≤ Rs) →
        |a * eval z (es_pullZ zc ρ Q φ₂) ^ 2 + eval z B * eval z (es_pullZ zc ρ Q φ₂) +
            eval z G| ≤
          growthConst (max 4 q) * Rs ^ (max 4 q) * (localError ρ R m₀ α₀ *
            (2 * Bb + Real.sqrt Dmax + |a| * localError ρ R m₀ α₀))) ∧
      (∀ Rs : ℝ, 1 ≤ Rs → ∀ z : Fin 3 → ℝ, (∀ j, |es_sOf zc ρ Q z j| ≤ Rs) →
        |a * eval z (es_pullZ zc ρ Q φ₂)| ≤
          growthConst 2 * Rs ^ 2 * ((Bb + Real.sqrt Dmax) / 2 + |a| * localError ρ R m₀ α₀)) := by
  have h0 : (0 : Fin 3 → ℝ) ∈ unitCube := fun j => by simp
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hBb 0 h0)
  have hden' : ∀ s ∈ unitCube, eval (zmap zc ρ P s) B +
      σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G)) ≠ 0 := by
    intro s hs h
    have := hden s hs
    rw [h, abs_zero] at this
    linarith
  -- `|a w| ≤ (|B| + √disc)/2` for the branch `w`
  have hab : ∀ s ∈ unitCube, |a * branch a B G σ (zmap zc ρ P s)| ≤ (Bb + Real.sqrt Dmax) / 2 := by
    intro s hs
    have hDs : 0 ≤ eval (zmap zc ρ P s) (disc a B G) := le_trans (by positivity) (hD s hs)
    obtain ⟨-, h2⟩ := branch_root a B G σ hσ (zmap zc ρ P s) hDs (hden' s hs)
    have e : a * branch a B G σ (zmap zc ρ P s) =
        (σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G)) - eval (zmap zc ρ P s) B) / 2 := by
      linarith
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsq : Real.sqrt (eval (zmap zc ρ P s) (disc a B G)) ≤ Real.sqrt Dmax :=
      Real.sqrt_le_sqrt (hDup s hs)
    have h3 := abs_sub (σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G)))
      (eval (zmap zc ρ P s) B)
    rw [abs_mul, abs_sign hσ, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h3
    have := hBb s hs
    apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith
  -- a bound `M₀` of the branch with `|a| M₀` controlled
  obtain ⟨M₀, hM, hM₀⟩ : ∃ M₀ : ℝ, (∀ s ∈ unitCube, |branch a B G σ (zmap zc ρ P s)| ≤ M₀) ∧
      |a| * (2 * M₀) ≤ Bb + Real.sqrt Dmax := by
    by_cases ha : a = 0
    · refine ⟨2 * Submission.Lib.K4ChartLifting.coeffL1 (pull zc ρ P G) / m₀, fun s hs => ?_,
        by rw [ha, abs_zero, zero_mul]; positivity⟩
      have hs1 : ∀ i, |s i| ≤ 1 := fun i => abs_le.mpr (hs i)
      have hG1 := Submission.Lib.K4QuadraticSheetCore.abs_eval_le_coeffL1 (pull zc ρ P G) s hs1
      rw [eval_pull] at hG1
      have hd := hden s hs
      have hdpos : 0 < |eval (zmap zc ρ P s) B +
          σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G))| := lt_of_lt_of_le hm₀ hd
      unfold branch
      rw [abs_div, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, div_le_div_iff₀ hdpos hm₀]
      have hc0 : 0 ≤ Submission.Lib.K4ChartLifting.coeffL1 (pull zc ρ P G) :=
        (abs_nonneg _).trans hG1
      calc 2 * |eval (zmap zc ρ P s) G| * m₀
          ≤ 2 * Submission.Lib.K4ChartLifting.coeffL1 (pull zc ρ P G) * m₀ := by gcongr
        _ ≤ 2 * Submission.Lib.K4ChartLifting.coeffL1 (pull zc ρ P G) *
            |eval (zmap zc ρ P s) B + σ * Real.sqrt (eval (zmap zc ρ P s) (disc a B G))| := by
          gcongr
    · have hapos : 0 < |a| := abs_pos.mpr ha
      refine ⟨(Bb + Real.sqrt Dmax) / (2 * |a|), fun s hs => ?_, ?_⟩
      · have := hab s hs
        rw [abs_mul] at this
        rw [le_div_iff₀ (by positivity)]
        linarith
      · have e : |a| * (2 * ((Bb + Real.sqrt Dmax) / (2 * |a|))) = Bb + Real.sqrt Dmax := by
          field_simp
        rw [e]
  obtain ⟨φ₂, hdeg, -, happrox, -, -, hgrow⟩ := exists_global_identity a B G hB hG σ hσ zc P α
    hα₀ hα hρ hm₀ hD hden' hM hrow hrowα hBb
  have hδ0 : 0 ≤ localError ρ R m₀ α₀ := (abs_nonneg _).trans (happrox 0 h0)
  refine ⟨φ₂, hdeg, fun s hs => ⟨hD s hs, hden' s hs, happrox s hs⟩, ?_, ?_⟩
  · intro Rs hRs z hz
    have h := hgrow Rs hRs (es_sOf zc ρ Q z) hz
    rw [eval_identityPoly, es_zmap_sOf hPQ hρ.ne'] at h
    rw [es_eval_pullZ]
    refine h.trans ?_
    have hg0 : 0 ≤ growthConst (max 4 q) * Rs ^ max 4 q :=
      mul_nonneg (growthConst_pos _).le (pow_nonneg (by linarith) _)
    apply mul_le_mul_of_nonneg_left _ hg0
    apply mul_le_mul_of_nonneg_left _ hδ0
    have : |a| * (2 * M₀ + localError ρ R m₀ α₀) =
        |a| * (2 * M₀) + |a| * localError ρ R m₀ α₀ := by ring
    rw [this]
    linarith
  · intro Rs hRs z hz
    rw [es_eval_pullZ]
    have hdegC : (C a * φ₂).totalDegree ≤ 2 := (es_totalDegree_C_mul_le a φ₂).trans hdeg
    have hcube : ∀ s ∈ unitCube, |eval s (C a * φ₂)| ≤
        (Bb + Real.sqrt Dmax) / 2 + |a| * localError ρ R m₀ α₀ := by
      intro s hs
      rw [eval_mul, eval_C]
      have e : a * eval s φ₂ = a * branch a B G σ (zmap zc ρ P s) -
          a * (branch a B G σ (zmap zc ρ P s) - eval s φ₂) := by ring
      rw [e]
      have h1 := hab s hs
      have h2 : |a * (branch a B G σ (zmap zc ρ P s) - eval s φ₂)| ≤
          |a| * localError ρ R m₀ α₀ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (happrox s hs) (abs_nonneg _)
      have := abs_sub (a * branch a B G σ (zmap zc ρ P s))
        (a * (branch a B G σ (zmap zc ρ P s) - eval s φ₂))
      linarith
    have hK0 : 0 ≤ (Bb + Real.sqrt Dmax) / 2 + |a| * localError ρ R m₀ α₀ :=
      add_nonneg (div_nonneg (add_nonneg hBb0 (Real.sqrt_nonneg _)) (by norm_num))
        (mul_nonneg (abs_nonneg _) hδ0)
    have h := abs_eval_le_of_unitCube 2 (C a * φ₂) hdegC _ hK0 hcube Rs hRs (es_sOf zc ρ Q z) hz
    rw [eval_mul, eval_C] at h
    exact h

/-! ### Lipschitz control of the branch curvature -/

theorem es_curv_lip {a : ℝ} {B G : MvPolynomial (Fin 3) ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {e z₁ z₂ : Fin 3 → ℝ} {m₀ Dmax Lr Ld Nr : ℝ} (hm₀ : 0 < m₀)
    (hD1 : m₀ ^ 2 ≤ eval z₁ (disc a B G)) (hD2 : m₀ ^ 2 ≤ eval z₂ (disc a B G))
    (hD1' : eval z₁ (disc a B G) ≤ Dmax) (hD2' : eval z₂ (disc a B G) ≤ Dmax)
    (hr2 : |eval z₂ (clearedRow a B G e)| ≤ Nr)
    (hr : |eval z₁ (clearedRow a B G e) - eval z₂ (clearedRow a B G e)| ≤ Lr)
    (hd : |eval z₁ (disc a B G) - eval z₂ (disc a B G)| ≤ Ld) :
    |branchCurv a B G σ e z₁ - branchCurv a B G σ e z₂| ≤
      Lr / m₀ ^ 3 + Nr * Ld * (Real.sqrt Dmax + Dmax / (2 * m₀)) / m₀ ^ 6 := by
  unfold branchCurv
  refine (es_curv_quot_lip hσ hm₀ hD1 hD2 hD1' hD2').trans ?_
  have hDm : 0 ≤ Dmax := le_trans (by positivity) (hD1.trans hD1')
  have hNr : 0 ≤ Nr := (abs_nonneg _).trans hr2
  gcongr

/-! ### Parallelepiped points stay near the center -/

theorem es_zmap_l1 {zc : Fin 3 → ℝ} {ρ c : ℝ} {P : Matrix (Fin 3) (Fin 3) ℝ} (hρ : 0 ≤ ρ)
    (hP : ∀ k j, |P k j| ≤ c) {s : Fin 3 → ℝ} (hs : s ∈ unitCube) :
    ∑ k, |zmap zc ρ P s k - zc k| ≤ 9 * c * ρ := by
  have hs1 : ∀ j, |s j| ≤ 1 := fun j => abs_le.mpr (hs j)
  have hk : ∀ k, |zmap zc ρ P s k - zc k| ≤ 3 * c * ρ := by
    intro k
    simp only [zmap, add_sub_cancel_left, abs_mul, abs_of_nonneg hρ, Matrix.mulVec, dotProduct]
    have hsum : |∑ j, P k j * s j| ≤ 3 * c := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hj : ∀ j, |P k j * s j| ≤ c := by
        intro j
        rw [abs_mul]
        calc |P k j| * |s j| ≤ c * 1 :=
              mul_le_mul (hP k j) (hs1 j) (abs_nonneg _) ((abs_nonneg _).trans (hP k j))
          _ = c := mul_one c
      simp only [Fin.sum_univ_three]
      linarith [hj 0, hj 1, hj 2]
    calc ρ * |∑ j, P k j * s j| ≤ ρ * (3 * c) := mul_le_mul_of_nonneg_left hsum hρ
      _ = 3 * c * ρ := by ring
  simp only [Fin.sum_univ_three]
  linarith [hk 0, hk 1, hk 2]


/-! ### Bookkeeping of the constants -/

theorem es_pow_mono {Λ : ℝ} (hΛ : 1 ≤ Λ) {m n : ℕ} (h : m ≤ n) : Λ ^ m ≤ Λ ^ n :=
  pow_le_pow_right₀ hΛ h

theorem es_cpow {Λ c : ℝ} (hΛ : 0 ≤ Λ) (hc : c ≤ Λ) (k : ℕ) : c * Λ ^ k ≤ Λ ^ (k + 1) := by
  calc c * Λ ^ k ≤ Λ * Λ ^ k := mul_le_mul_of_nonneg_right hc (pow_nonneg hΛ k)
    _ = Λ ^ (k + 1) := by ring

theorem es_sum_abs_single (a : Fin 3) : ∑ k, |(Pi.single a (1 : ℝ) : Fin 3 → ℝ) k| = 1 := by
  fin_cases a <;> simp [Fin.sum_univ_three, Pi.single_apply]

theorem es_sum_abs_single_add (a b : Fin 3) :
    ∑ k, |(Pi.single a (1 : ℝ) + Pi.single b 1 : Fin 3 → ℝ) k| ≤ 2 := by
  have h : ∀ k, |(Pi.single a (1 : ℝ) + Pi.single b 1 : Fin 3 → ℝ) k| ≤
      |(Pi.single a (1 : ℝ) : Fin 3 → ℝ) k| + |(Pi.single b (1 : ℝ) : Fin 3 → ℝ) k| :=
    fun k => abs_add_le _ _
  calc _ ≤ ∑ k, (|(Pi.single a (1 : ℝ) : Fin 3 → ℝ) k| +
        |(Pi.single b (1 : ℝ) : Fin 3 → ℝ) k|) := Finset.sum_le_sum fun k _ => h k
    _ = 2 := by rw [Finset.sum_add_distrib, es_sum_abs_single, es_sum_abs_single]; norm_num

theorem es_arith_lip {Λ A Crow Cdc Nc t sA : ℝ} (hΛ : 10 ^ 10 ≤ Λ) (hA : 0 ≤ A) (hAΛ : A ≤ Λ)
    (hCrowΛ : Crow ≤ Λ) (hCdcΛ : Cdc ≤ Λ) (hNc : 0 ≤ Nc) (ht : 0 ≤ t) (hsA : 0 ≤ sA)
    (hsAΛ : sA ≤ Λ) :
    Crow * Nc * t / Λ⁻¹ ^ 3 + Nc * (Cdc * A * t) * (sA + A / (2 * Λ⁻¹)) / Λ⁻¹ ^ 6 ≤
      Nc * Λ ^ 11 * t := by
  have hΛ0 : 0 < Λ := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have e : Crow * Nc * t / Λ⁻¹ ^ 3 + Nc * (Cdc * A * t) * (sA + A / (2 * Λ⁻¹)) / Λ⁻¹ ^ 6 =
      Nc * t * (Crow * Λ ^ 3 + Cdc * A * (sA + A * Λ / 2) * Λ ^ 6) := by
    field_simp
  rw [e, show Nc * Λ ^ 11 * t = Nc * t * Λ ^ 11 by ring]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hNc ht)
  have h1 : Crow * Λ ^ 3 ≤ Λ ^ 4 := es_cpow hΛ0.le hCrowΛ 3
  have h2 : Cdc * A * (sA + A * Λ / 2) * Λ ^ 6 ≤ Λ * Λ * (Λ + Λ * Λ / 2) * Λ ^ 6 := by gcongr
  have h3 : Λ * Λ * (Λ + Λ * Λ / 2) * Λ ^ 6 = Λ ^ 9 + Λ ^ 10 / 2 := by ring
  have h4 : Λ ^ 4 ≤ Λ ^ 10 := es_pow_mono hΛ1 (by norm_num)
  have h5 : Λ ^ 9 ≤ Λ ^ 10 := es_pow_mono hΛ1 (by norm_num)
  have h6 : 3 * Λ ^ 10 ≤ Λ ^ 11 := es_cpow hΛ0.le (by linarith) 10
  have h7 : 0 ≤ Λ ^ 10 := by positivity
  linarith

theorem es_arith_mu {Λ A μ Nc R : ℝ} {N : ℕ} (hΛ : 10 ^ 10 ≤ Λ) (hA : 0 ≤ A) (hAΛ : A ≤ Λ)
    (hNc : 0 ≤ Nc) (hR : 0 ≤ R) (hN : 44 ≤ N)
    (hμ : |μ| ≤ 324 * (2 * A) ^ 8 * (14 * (40 * Λ ^ 35 * R + 4 * Nc * Λ ^ 3))) :
    |μ| ≤ Λ ^ N * (Nc + R + 1) := by
  have hΛ0 : 0 < Λ := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have h3 : Λ ^ 3 ≤ Λ ^ 35 := es_pow_mono hΛ1 (by norm_num)
  have hin : 40 * Λ ^ 35 * R + 4 * Nc * Λ ^ 3 ≤ 40 * Λ ^ 35 * (Nc + R) := by
    have : Nc * Λ ^ 3 ≤ Nc * Λ ^ 35 := mul_le_mul_of_nonneg_left h3 hNc
    have : 0 ≤ Nc * Λ ^ 35 := by positivity
    nlinarith
  have hstep : 324 * (2 * A) ^ 8 * (14 * (40 * Λ ^ 35 * R + 4 * Nc * Λ ^ 3)) ≤
      324 * (2 * Λ) ^ 8 * (14 * (40 * Λ ^ 35 * (Nc + R))) := by
    have h0 : 0 ≤ 40 * Λ ^ 35 * R + 4 * Nc * Λ ^ 3 := by positivity
    calc 324 * (2 * A) ^ 8 * (14 * (40 * Λ ^ 35 * R + 4 * Nc * Λ ^ 3))
        ≤ 324 * (2 * Λ) ^ 8 * (14 * (40 * Λ ^ 35 * R + 4 * Nc * Λ ^ 3)) := by gcongr
      _ ≤ 324 * (2 * Λ) ^ 8 * (14 * (40 * Λ ^ 35 * (Nc + R))) := by gcongr
  have he : 324 * (2 * Λ) ^ 8 * (14 * (40 * Λ ^ 35 * (Nc + R))) =
      46448640 * Λ ^ 43 * (Nc + R) := by ring
  have hc : 46448640 * Λ ^ 43 ≤ Λ ^ N :=
    (es_cpow hΛ0.le (by linarith) 43).trans (es_pow_mono hΛ1 hN)
  calc |μ| ≤ 46448640 * Λ ^ 43 * (Nc + R) := by rw [← he]; exact hμ.trans hstep
    _ ≤ Λ ^ N * (Nc + R) := mul_le_mul_of_nonneg_right hc (add_nonneg hNc hR)
    _ ≤ Λ ^ N * (Nc + R + 1) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem es_arith_eta1 {Λ A R : ℝ} (hΛ : 10 ^ 10 ≤ Λ) (hA : 0 ≤ A) (hAΛ : A ≤ Λ) (hR : 0 ≤ R) :
    10 ^ 8 * (2 * A) ^ 30 * (40 * Λ ^ 35 * R + R * Λ ^ 3) ≤ Λ ^ 67 * R := by
  have hΛ0 : 0 < Λ := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have h3 : Λ ^ 3 ≤ Λ ^ 35 := es_pow_mono hΛ1 (by norm_num)
  have hin : 40 * Λ ^ 35 * R + R * Λ ^ 3 ≤ 41 * Λ ^ 35 * R := by
    have : R * Λ ^ 3 ≤ R * Λ ^ 35 := mul_le_mul_of_nonneg_left h3 hR
    linarith
  have hA30 : (2 * A) ^ 30 ≤ (2 * Λ) ^ 30 := by gcongr
  have h0 : 0 ≤ 40 * Λ ^ 35 * R + R * Λ ^ 3 := by positivity
  have hc : (10 : ℝ) ^ 8 * 2 ^ 30 * 41 ≤ Λ ^ 2 := by
    calc (10 : ℝ) ^ 8 * 2 ^ 30 * 41 ≤ (10 ^ 10) ^ 2 := by norm_num
      _ ≤ Λ ^ 2 := by gcongr
  calc 10 ^ 8 * (2 * A) ^ 30 * (40 * Λ ^ 35 * R + R * Λ ^ 3)
      ≤ 10 ^ 8 * (2 * Λ) ^ 30 * (41 * Λ ^ 35 * R) := by gcongr
    _ = (10 ^ 8 * 2 ^ 30 * 41) * (Λ ^ 65 * R) := by ring
    _ ≤ Λ ^ 2 * (Λ ^ 65 * R) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = Λ ^ 67 * R := by ring

set_option maxRecDepth 4096 in
theorem es_arith_conic {Λ A R η S : ℝ} {N : ℕ} (hΛ : 10 ^ 10 ≤ Λ) (hA : 0 ≤ A) (hAΛ : A ≤ Λ)
    (hR : 0 ≤ R) (hη : 0 ≤ η) (hS : 0 ≤ S) (hS3 : S ≤ 3) (hN : 68 ≤ N) :
    10 ^ 8 * (2 * A) ^ 30 * (40 * Λ ^ 35 * R + R * Λ ^ 3) / 2 * S ^ 2 ≤ Λ ^ N * (η + R) := by
  have hS2 : S ^ 2 ≤ 9 := by
    have := pow_le_pow_left₀ hS hS3 2
    norm_num at this
    exact this
  have hΛ0 : 0 < Λ := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have h1 := es_arith_eta1 hΛ hA hAΛ hR
  have h0 : 0 ≤ 10 ^ 8 * (2 * A) ^ 30 * (40 * Λ ^ 35 * R + R * Λ ^ 3) := by positivity
  have h67 : 0 ≤ Λ ^ 67 * R := by positivity
  calc 10 ^ 8 * (2 * A) ^ 30 * (40 * Λ ^ 35 * R + R * Λ ^ 3) / 2 * S ^ 2
      ≤ Λ ^ 67 * R / 2 * 9 :=
        mul_le_mul (div_le_div_of_nonneg_right h1 (by norm_num)) hS2 (sq_nonneg S)
          (div_nonneg h67 (by norm_num))
    _ ≤ Λ * (Λ ^ 67 * R) := by
        have : (9 / 2 : ℝ) ≤ Λ := by linarith
        calc Λ ^ 67 * R / 2 * 9 = 9 / 2 * (Λ ^ 67 * R) := by ring
          _ ≤ Λ * (Λ ^ 67 * R) := mul_le_mul_of_nonneg_right this h67
    _ = Λ ^ 68 * R := by ring
    _ ≤ Λ ^ N * R := by gcongr
    _ ≤ Λ ^ N * (η + R) := by gcongr; linarith

set_option maxRecDepth 4096 in
theorem es_arith_Nc {Λ A K₀ μ Nc R : ℝ} {N : ℕ} (hΛ : 10 ^ 10 ≤ Λ) (hA : 0 ≤ A) (hAΛ : A ≤ Λ)
    (hK₀ : 1 ≤ K₀) (hNc0 : 0 ≤ Nc) (hR : 0 ≤ R) (hN : 70 ≤ N)
    (h : Nc ≤ K₀ * (A ^ 2 * (|μ| + 10 ^ 8 * (2 * A) ^ 30 * (40 * Λ ^ 35 * R + R * Λ ^ 3) +
      40 * K₀ ^ 2 * Λ ^ 49 * R + Nc / (K₀ * Λ ^ 4)) + R)) :
    Nc ≤ Λ ^ N * K₀ ^ 3 * (|μ| + R) := by
  have hΛ0 : 0 < Λ := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have hK0 : 0 < K₀ := by linarith
  have hX1 := es_arith_eta1 hΛ hA hAΛ hR
  have hX0 : 0 ≤ 10 ^ 8 * (2 * A) ^ 30 * (40 * Λ ^ 35 * R + R * Λ ^ 3) := by positivity
  generalize 10 ^ 8 * (2 * A) ^ 30 * (40 * Λ ^ 35 * R + R * Λ ^ 3) = X at h hX1 hX0
  -- the self term
  have hA2 : A ^ 2 ≤ Λ ^ 2 := by gcongr
  have hself : K₀ * (A ^ 2 * (Nc / (K₀ * Λ ^ 4))) ≤ Nc / 2 := by
    have e : K₀ * (A ^ 2 * (Nc / (K₀ * Λ ^ 4))) = Nc * A ^ 2 / Λ ^ 4 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ≤ Λ ^ 2 := by nlinarith
    have h4 : 2 * Λ ^ 2 ≤ Λ ^ 4 := by
      calc 2 * Λ ^ 2 ≤ Λ ^ 2 * Λ ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = Λ ^ 4 := by ring
    have h5 : Nc * A ^ 2 ≤ Nc * Λ ^ 2 := mul_le_mul_of_nonneg_left hA2 hNc0
    have h6 : Nc * (2 * Λ ^ 2) ≤ Nc * Λ ^ 4 := mul_le_mul_of_nonneg_left h4 hNc0
    linarith
  have hY0 : 0 ≤ 40 * K₀ ^ 2 * Λ ^ 49 * R := by positivity
  have hmain : Nc / 2 ≤ K₀ * (A ^ 2 * (|μ| + X + 40 * K₀ ^ 2 * Λ ^ 49 * R)) + K₀ * R := by
    have e : K₀ * (A ^ 2 * (|μ| + X + 40 * K₀ ^ 2 * Λ ^ 49 * R + Nc / (K₀ * Λ ^ 4)) + R) =
        K₀ * (A ^ 2 * (|μ| + X + 40 * K₀ ^ 2 * Λ ^ 49 * R)) +
          K₀ * (A ^ 2 * (Nc / (K₀ * Λ ^ 4))) + K₀ * R := by ring
    linarith
  -- the bracket
  have hK2 : 1 ≤ K₀ ^ 2 := one_le_pow₀ hK₀
  have h67 : 1 ≤ Λ ^ 67 := one_le_pow₀ hΛ1
  have hL67 : 0 ≤ Λ ^ 67 := pow_nonneg hΛ0.le 67
  have hc1 : 1 ≤ K₀ ^ 2 * Λ ^ 67 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ K₀ ^ 2 * Λ ^ 67 := mul_le_mul hK2 h67 zero_le_one (le_trans zero_le_one hK2)
  have hm : |μ| ≤ K₀ ^ 2 * Λ ^ 67 * |μ| := le_mul_of_one_le_left (abs_nonneg _) hc1
  have hXc : X ≤ K₀ ^ 2 * Λ ^ 67 * R := by
    have : Λ ^ 67 * R ≤ K₀ ^ 2 * (Λ ^ 67 * R) :=
      le_mul_of_one_le_left (mul_nonneg hL67 hR) hK2
    linarith
  have hYc : 40 * K₀ ^ 2 * Λ ^ 49 * R ≤ K₀ ^ 2 * Λ ^ 67 * R := by
    have h50 : 40 * Λ ^ 49 ≤ Λ ^ 67 :=
      (es_cpow hΛ0.le (by linarith) 49).trans (es_pow_mono hΛ1 (by norm_num))
    have hKR : 0 ≤ K₀ ^ 2 * R := mul_nonneg (le_trans zero_le_one hK2) hR
    have : 40 * K₀ ^ 2 * Λ ^ 49 * R = K₀ ^ 2 * R * (40 * Λ ^ 49) := by ring
    rw [this]
    calc K₀ ^ 2 * R * (40 * Λ ^ 49) ≤ K₀ ^ 2 * R * Λ ^ 67 := mul_le_mul_of_nonneg_left h50 hKR
      _ = K₀ ^ 2 * Λ ^ 67 * R := by ring
  have hcm : 0 ≤ K₀ ^ 2 * Λ ^ 67 * |μ| :=
    mul_nonneg (le_trans zero_le_one hc1) (abs_nonneg _)
  have hbr : |μ| + X + 40 * K₀ ^ 2 * Λ ^ 49 * R ≤ 2 * (K₀ ^ 2 * Λ ^ 67) * (|μ| + R) := by
    linarith
  have hbr0 : 0 ≤ |μ| + X + 40 * K₀ ^ 2 * Λ ^ 49 * R := by
    have := abs_nonneg μ
    linarith
  have hu0 : 0 ≤ 2 * (K₀ ^ 2 * Λ ^ 67) * (|μ| + R) :=
    mul_nonneg (by linarith) (add_nonneg (abs_nonneg _) hR)
  have hfin : Nc ≤ 2 * K₀ * (Λ ^ 2 * (2 * (K₀ ^ 2 * Λ ^ 67) * (|μ| + R))) + 2 * K₀ * R := by
    have h1 : A ^ 2 * (|μ| + X + 40 * K₀ ^ 2 * Λ ^ 49 * R) ≤
        Λ ^ 2 * (2 * (K₀ ^ 2 * Λ ^ 67) * (|μ| + R)) :=
      mul_le_mul hA2 hbr hbr0 (sq_nonneg Λ)
    have h2 := mul_le_mul_of_nonneg_left h1 hK0.le
    linarith
  have hRR : R ≤ Λ ^ 2 * (2 * (K₀ ^ 2 * Λ ^ 67) * (|μ| + R)) := by
    have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ1
    have h2c : 1 ≤ 2 * (K₀ ^ 2 * Λ ^ 67) := by linarith
    have h3 : 1 ≤ Λ ^ 2 * (2 * (K₀ ^ 2 * Λ ^ 67)) := one_le_mul_of_one_le_of_one_le hΛ2 h2c
    have hRu : R ≤ |μ| + R := by linarith [abs_nonneg μ]
    calc R ≤ |μ| + R := hRu
      _ ≤ Λ ^ 2 * (2 * (K₀ ^ 2 * Λ ^ 67)) * (|μ| + R) :=
          le_mul_of_one_le_left (add_nonneg (abs_nonneg _) hR) h3
      _ = Λ ^ 2 * (2 * (K₀ ^ 2 * Λ ^ 67) * (|μ| + R)) := by ring
  have hfin2 : Nc ≤ 4 * K₀ * (Λ ^ 2 * (2 * (K₀ ^ 2 * Λ ^ 67) * (|μ| + R))) := by
    have := mul_le_mul_of_nonneg_left hRR (by linarith : (0 : ℝ) ≤ 2 * K₀)
    linarith
  have e : 4 * K₀ * (Λ ^ 2 * (2 * (K₀ ^ 2 * Λ ^ 67) * (|μ| + R))) =
      8 * Λ ^ 69 * (K₀ ^ 3 * (|μ| + R)) := by ring
  rw [e] at hfin2
  have hcN : 8 * Λ ^ 69 ≤ Λ ^ N :=
    (es_cpow hΛ0.le (by linarith) 69).trans (es_pow_mono hΛ1 (by omega))
  have h3 : 0 ≤ K₀ ^ 3 * (|μ| + R) :=
    mul_nonneg (pow_nonneg hK0.le 3) (add_nonneg (abs_nonneg _) hR)
  calc Nc ≤ 8 * Λ ^ 69 * (K₀ ^ 3 * (|μ| + R)) := hfin2
    _ ≤ Λ ^ N * (K₀ ^ 3 * (|μ| + R)) := mul_le_mul_of_nonneg_right hcN h3
    _ = Λ ^ N * K₀ ^ 3 * (|μ| + R) := by ring

set_option maxRecDepth 4096 in
theorem es_arith_window {Λ A C₂ Cg2 CgD Bb δ R η W sA aa : ℝ} {Dg N : ℕ}
    (hΛ : 10 ^ 10 ≤ Λ) (hA : 0 ≤ A) (hAΛ : A ≤ Λ) (hC₂ : 0 ≤ C₂) (hC₂Λ : C₂ ≤ Λ)
    (hCg2 : 0 ≤ Cg2) (hCg2Λ : Cg2 ≤ Λ) (hCgD : 0 ≤ CgD) (hCgDΛ : CgD ≤ Λ)
    (hBb : 0 ≤ Bb) (hBbΛ : Bb ≤ Λ ^ 2) (hsA : 0 ≤ sA) (hsAΛ : sA ≤ Λ) (haa : 0 ≤ aa)
    (hR : 0 ≤ R) (haR : aa * R ≤ 1) (hη : 0 ≤ η) (hW : 0 ≤ W)
    (hδ : δ = 10 * Λ ^ 19 * R) (hN : 8 * Dg + 124 ≤ N) :
    147456 * (1 + A * (C₂ * (A + 2 * Bb + Cg2 * (Λ ^ 8) ^ 2 * ((Bb + sA) / 2 + aa * δ)))) ^ 2 *
        A * (η + W + CgD * (Λ ^ 8) ^ Dg * (δ * (2 * Bb + sA + aa * δ))) ≤
      Λ ^ N * (η + R + W) := by
  have hΛ0 : 0 < Λ := by linarith
  have hΛ1 : 1 ≤ Λ := by linarith
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  -- only `|a| R` has to be small: `|a| δ ≤ 10 Λ¹⁹`
  have haδ : aa * δ ≤ 10 * Λ ^ 19 := by
    rw [hδ]
    have h0 : 0 ≤ 10 * Λ ^ 19 := by positivity
    calc aa * (10 * Λ ^ 19 * R) = 10 * Λ ^ 19 * (aa * R) := by ring
      _ ≤ 10 * Λ ^ 19 * 1 := mul_le_mul_of_nonneg_left haR h0
      _ = 10 * Λ ^ 19 := mul_one _
  have p19 : Λ ^ 19 ≤ Λ ^ 20 := es_pow_mono hΛ1 (by norm_num)
  -- powers
  have p1 : Λ ≤ Λ ^ 20 := by
    calc Λ = Λ ^ 1 := (pow_one Λ).symm
      _ ≤ Λ ^ 20 := es_pow_mono hΛ1 (by norm_num)
  have p2 : Λ ^ 2 ≤ Λ ^ 20 := es_pow_mono hΛ1 (by norm_num)
  -- the inner bracket of `Ba`
  have hX1 : (Bb + sA) / 2 + aa * δ ≤ 11 * Λ ^ 20 := by linarith
  have hX10 : 0 ≤ (Bb + sA) / 2 + aa * δ := by positivity
  have hBa : Cg2 * (Λ ^ 8) ^ 2 * ((Bb + sA) / 2 + aa * δ) ≤ Λ ^ 38 := by
    calc Cg2 * (Λ ^ 8) ^ 2 * ((Bb + sA) / 2 + aa * δ) ≤ Λ * (Λ ^ 8) ^ 2 * (11 * Λ ^ 20) := by
          gcongr
      _ = 11 * Λ ^ 37 := by ring
      _ ≤ Λ ^ 38 := es_cpow hΛ0.le (by linarith) 37
  have hBa0 : 0 ≤ Cg2 * (Λ ^ 8) ^ 2 * ((Bb + sA) / 2 + aa * δ) := by positivity
  set Ba := Cg2 * (Λ ^ 8) ^ 2 * ((Bb + sA) / 2 + aa * δ) with hBadef
  have hY : A + 2 * Bb + Ba ≤ 4 * Λ ^ 38 := by
    have q1 : Λ ≤ Λ ^ 38 := by
      calc Λ = Λ ^ 1 := (pow_one Λ).symm
        _ ≤ Λ ^ 38 := es_pow_mono hΛ1 (by norm_num)
    have q2 : Λ ^ 2 ≤ Λ ^ 38 := es_pow_mono hΛ1 (by norm_num)
    linarith
  have hY0 : 0 ≤ A + 2 * Bb + Ba := by positivity
  have hZ : 1 + A * (C₂ * (A + 2 * Bb + Ba)) ≤ 5 * Λ ^ 40 := by
    have h1 : A * (C₂ * (A + 2 * Bb + Ba)) ≤ Λ * (Λ * (4 * Λ ^ 38)) := by gcongr
    have h2 : Λ * (Λ * (4 * Λ ^ 38)) = 4 * Λ ^ 40 := by ring
    have h3 : 1 ≤ Λ ^ 40 := one_le_pow₀ hΛ1
    linarith
  have hZ0 : 0 ≤ 1 + A * (C₂ * (A + 2 * Bb + Ba)) := by positivity
  have hpre : 147456 * (1 + A * (C₂ * (A + 2 * Bb + Ba))) ^ 2 * A ≤ Λ ^ 83 := by
    calc 147456 * (1 + A * (C₂ * (A + 2 * Bb + Ba))) ^ 2 * A ≤
        147456 * (5 * Λ ^ 40) ^ 2 * Λ := by gcongr
      _ = 3686400 * Λ ^ 81 := by ring
      _ ≤ Λ ^ 2 * Λ ^ 81 := by
          gcongr
          nlinarith
      _ = Λ ^ 83 := by ring
  -- the identity error `Eb`
  have hEb : CgD * (Λ ^ 8) ^ Dg * (δ * (2 * Bb + sA + aa * δ)) ≤ Λ ^ (8 * Dg + 41) * R := by
    have h1 : 2 * Bb + sA + aa * δ ≤ 13 * Λ ^ 20 := by linarith
    have h2 : δ * (2 * Bb + sA + aa * δ) ≤ 10 * Λ ^ 19 * R * (13 * Λ ^ 20) := by
      rw [hδ]
      have : 0 ≤ 10 * Λ ^ 19 * R := by positivity
      exact mul_le_mul_of_nonneg_left (by rw [← hδ]; exact h1) this
    have h3 : 0 ≤ δ * (2 * Bb + sA + aa * δ) := by positivity
    calc CgD * (Λ ^ 8) ^ Dg * (δ * (2 * Bb + sA + aa * δ)) ≤
        Λ * (Λ ^ 8) ^ Dg * (10 * Λ ^ 19 * R * (13 * Λ ^ 20)) := by gcongr
      _ = 130 * Λ ^ (8 * Dg + 40) * R := by rw [← pow_mul]; ring
      _ ≤ Λ * Λ ^ (8 * Dg + 40) * R := by gcongr; linarith
      _ = Λ ^ (8 * Dg + 41) * R := by ring
  have hEb0 : 0 ≤ CgD * (Λ ^ 8) ^ Dg * (δ * (2 * Bb + sA + aa * δ)) := by positivity
  have hsum : η + W + CgD * (Λ ^ 8) ^ Dg * (δ * (2 * Bb + sA + aa * δ)) ≤
      Λ ^ (8 * Dg + 41) * (η + R + W) := by
    have h1 : 1 ≤ Λ ^ (8 * Dg + 41) := one_le_pow₀ hΛ1
    have : 0 ≤ η + W := by positivity
    nlinarith
  have hsum0 : 0 ≤ η + W + CgD * (Λ ^ 8) ^ Dg * (δ * (2 * Bb + sA + aa * δ)) := by positivity
  calc 147456 * (1 + A * (C₂ * (A + 2 * Bb + Ba))) ^ 2 * A *
        (η + W + CgD * (Λ ^ 8) ^ Dg * (δ * (2 * Bb + sA + aa * δ)))
      ≤ Λ ^ 83 * (Λ ^ (8 * Dg + 41) * (η + R + W)) := by
        apply mul_le_mul hpre hsum hsum0 (by positivity)
    _ = Λ ^ (8 * Dg + 124) * (η + R + W) := by ring
    _ ≤ Λ ^ N * (η + R + W) := by gcongr


theorem es_le_pow_self {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) : x ≤ x ^ n := by
  calc x = x ^ 1 := (pow_one x).symm
    _ ≤ x ^ n := pow_le_pow_right₀ hx hn

theorem es_sqrt_le_self {A : ℝ} (hA : 1 ≤ A) : Real.sqrt A ≤ A := by
  calc Real.sqrt A ≤ Real.sqrt (A ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = A := Real.sqrt_sq (by linarith)

set_option maxHeartbeats 4000000 in
/-- **Stage III with explicit constants.** -/
theorem es_main (q : ℕ) (hq : 3 ≤ q) :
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
  refine ⟨ℓ, es_pullZ zc ρ Q φ₂, μ, hℓdeg, hφz, hNcfin, hμfin, hconic, ?_⟩
  intro l X F₁ F₂
  have hw := es_window_line a b g ℓ (es_pullZ zc ρ Q φ₂) hb hφz hℓdeg hA hη hW hEb0 hBa0 hBb0
    hC₂ hmarkov hE haφ hBbox (z₀ l) (d l) (x₀ l) (x₁ l) (κ l) (tev l) (hbox l) (hlres l)
    (hκ l) (hslope l) (hev l)
  exact ⟨fun h t ht => (hw.1 h t ht).trans hfin,
    fun h => ⟨(hw.2 h).1, fun t ht => ((hw.2 h).2 t ht).trans hfin⟩⟩

set_option maxRecDepth 4096 in
/-- **Stage III (the steep sheets), steep form.** At a regular event `(zc, ξc)` of the hidden
equation `a w² + b w + g = 0`, the tangent shear `ℓ` and a quadratic `φ₂` describe the branch
through the event: `φ₂` is its affine Taylor polynomial at `zc` plus `(μ/2) qformPoly M zc` up to
`O(η + R)` on the whole box, where `μ` is comparable to the curvature scale `Nc`; and on every
window line one of the two sheets `F₁` (the branch) or `F₂/a` (the other root) is small.

`Nc` bounds the cleared rows on the box and is attained at `zc` up to the factor `K₀`. The rows
`R` need not be small: only `η` and `|a| R` are (the steep regime, `R` large, `a` tiny). -/
theorem engine_sheets_steep (q : ℕ) (hq : 3 ≤ q) :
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
        ∀ l,
          let X : ℝ → ℝ := fun t => x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ
          let F₁ : ℝ → ℝ := fun t => X t - eval (fun i => z₀ l i + t * d l i) φ₂
          let F₂ : ℝ → ℝ := fun t => a * (X t + eval (fun i => z₀ l i + t * d l i) φ₂) +
            eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ)
          (|a * F₁ (tev l)| ≤ |F₂ (tev l)| →
            ∀ t ∈ Icc (0 : ℝ) 1, |F₁ t| ≤ Cs * A ^ Cs * (η + R + W)) ∧
          (|F₂ (tev l)| < |a * F₁ (tev l)| →
            a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, |F₂ t / a| ≤ Cs * A ^ Cs * (η + R + W)) := by
  obtain ⟨Kq, hKq1, hmain⟩ := es_main q hq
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
  have hCA1 : 1 ≤ Cs * A ^ Cs :=
    one_le_mul_of_one_le_of_one_le (hKqN.trans hCsK) hAC1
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
  obtain ⟨ℓ, φ₂, μ, h1, h2, h3, h4, h5, h6⟩ := hmain a b g M P7 zc ξc A η R Nc W K₀ z₀ d x₀ x₁ κ
    tev hb hg hA ha hη hR hW hM hMmass hP7 hdet7 hdisc hrowR hzc hres hu hK₀ hH1 hH2 hbox hlres
    hκ hslope hev hη' haR
  refine ⟨ℓ, φ₂, μ, h1, h2, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 ≤ K₀ ^ 3 * (|μ| + R) := by positivity
    calc Nc ≤ (Kq * A) ^ N * K₀ ^ 3 * (|μ| + R) := h3
      _ = (Kq * A) ^ N * (K₀ ^ 3 * (|μ| + R)) := by ring
      _ ≤ Cs * A ^ Cs * (K₀ ^ 3 * (|μ| + R)) := mul_le_mul_of_nonneg_right hbig h0
      _ = Cs * A ^ Cs * K₀ ^ 3 * (|μ| + R) := by ring
  · exact h4.trans (mul_le_mul_of_nonneg_right hbig (by linarith))
  · intro z hz
    exact (h5 z hz).trans (mul_le_mul_of_nonneg_right hbig (by linarith))
  · intro l X F₁ F₂
    have h := h6 l
    have hw : (Kq * A) ^ N * (η + R + W) ≤ Cs * A ^ Cs * (η + R + W) :=
      mul_le_mul_of_nonneg_right hbig (by linarith)
    exact ⟨fun h' t ht => (h.1 h' t ht).trans hw,
      fun h' => ⟨(h.2 h').1, fun t ht => ((h.2 h').2 t ht).trans hw⟩⟩

set_option maxRecDepth 4096 in
/-- **Stage III (the steep sheets).** The form of `engine_sheets_steep` with the smallness
hypothesis `Cs A^Cs (η + R) ≤ 1`, which implies the steep one since `|a| ≤ A`. -/
theorem engine_sheets (q : ℕ) (hq : 3 ≤ q) :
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
      Cs * A ^ Cs * (η + R) ≤ 1 →
      ∃ (ℓ φ₂ : MvPolynomial (Fin 3) ℝ) (μ : ℝ),
        ℓ.totalDegree ≤ 1 ∧ φ₂.totalDegree ≤ 2 ∧
        Nc ≤ Cs * A ^ Cs * K₀ ^ 3 * (|μ| + R) ∧ |μ| ≤ Cs * A ^ Cs * (Nc + R + 1) ∧
        (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
          |eval z φ₂ - eval z (affTaylor φ₂ zc) - μ / 2 * eval z (qformPoly M zc)| ≤
            Cs * A ^ Cs * (η + R)) ∧
        ∀ l,
          let X : ℝ → ℝ := fun t => x₀ l + t * x₁ l - eval (fun i => z₀ l i + t * d l i) ℓ
          let F₁ : ℝ → ℝ := fun t => X t - eval (fun i => z₀ l i + t * d l i) φ₂
          let F₂ : ℝ → ℝ := fun t => a * (X t + eval (fun i => z₀ l i + t * d l i) φ₂) +
            eval (fun i => z₀ l i + t * d l i) (shearB a b ℓ)
          (|a * F₁ (tev l)| ≤ |F₂ (tev l)| →
            ∀ t ∈ Icc (0 : ℝ) 1, |F₁ t| ≤ Cs * A ^ Cs * (η + R + W)) ∧
          (|F₂ (tev l)| < |a * F₁ (tev l)| →
            a ≠ 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, |F₂ t / a| ≤ Cs * A ^ Cs * (η + R + W)) := by
  obtain ⟨Kq, hKq1, hmain⟩ := es_main q hq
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
  have hCA1 : 1 ≤ Cs * A ^ Cs :=
    one_le_mul_of_one_le_of_one_le (hKqN.trans hCsK) hAC1
  have hη' : 16 * A ^ 3 * η ≤ 1 := by
    have h16 : 16 * A ^ 3 ≤ Cs * A ^ Cs :=
      mul_le_mul hCs16 (hApow 3 (by push_cast; linarith)) (by positivity) (by linarith)
    have h1 := mul_le_mul_of_nonneg_right h16 hη
    have h2 : Cs * A ^ Cs * η ≤ Cs * A ^ Cs * (η + R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have haR : |a| * R ≤ 1 := by
    have hAC : A ≤ Cs * A ^ Cs := by
      have h1 : A ^ (1 : ℕ) ≤ A ^ Cs := hApow 1 (by push_cast; linarith)
      rw [pow_one] at h1
      have h2 : A ^ Cs ≤ Cs * A ^ Cs := le_mul_of_one_le_left (by linarith) (by linarith)
      linarith
    have h1 : |a| * R ≤ A * R := mul_le_mul_of_nonneg_right ha hR
    have h2 : A * R ≤ Cs * A ^ Cs * R := mul_le_mul_of_nonneg_right hAC hR
    have h3 : Cs * A ^ Cs * R ≤ Cs * A ^ Cs * (η + R) :=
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
  obtain ⟨ℓ, φ₂, μ, h1, h2, h3, h4, h5, h6⟩ := hmain a b g M P7 zc ξc A η R Nc W K₀ z₀ d x₀ x₁ κ
    tev hb hg hA ha hη hR hW hM hMmass hP7 hdet7 hdisc hrowR hzc hres hu hK₀ hH1 hH2 hbox hlres
    hκ hslope hev hη' haR
  refine ⟨ℓ, φ₂, μ, h1, h2, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 ≤ K₀ ^ 3 * (|μ| + R) := by positivity
    calc Nc ≤ (Kq * A) ^ N * K₀ ^ 3 * (|μ| + R) := h3
      _ = (Kq * A) ^ N * (K₀ ^ 3 * (|μ| + R)) := by ring
      _ ≤ Cs * A ^ Cs * (K₀ ^ 3 * (|μ| + R)) := mul_le_mul_of_nonneg_right hbig h0
      _ = Cs * A ^ Cs * K₀ ^ 3 * (|μ| + R) := by ring
  · exact h4.trans (mul_le_mul_of_nonneg_right hbig (by linarith))
  · intro z hz
    exact (h5 z hz).trans (mul_le_mul_of_nonneg_right hbig (by linarith))
  · intro l X F₁ F₂
    have h := h6 l
    have hw : (Kq * A) ^ N * (η + R + W) ≤ Cs * A ^ Cs * (η + R + W) :=
      mul_le_mul_of_nonneg_right hbig (by linarith)
    exact ⟨fun h' t ht => (h.1 h' t ht).trans hw,
      fun h' => ⟨(h.2 h').1, fun t ht => ((h.2 h').2 t ht).trans hw⟩⟩

end
end ConicEngine
end Submission.Obl.k4_profile_adapted_degree_reduction
