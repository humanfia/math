import Submission.P2M.Context_bf845dbaaaaf43dfab7da01ac05a7a59
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_characteristic_slope_bound
import Submission.Theorems.Thm_Geometry_Equichordal_fanAxialMultiplier_even_lower_bound
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_centers_reflected_separation
import Submission.Theorems.Thm_Geometry_Equichordal_fan_half_integer_center_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fanDirectionFunction_quadratic_bound
import Mathlib.Tactic
                                                                                
                                                                            
                                                                             
                                                                             
                                                                       
                                                                             
                     

open Geometry.Equichordal Metric Set Filter Topology

theorem _root_.P2M_Sol_7f500976b1a340739da58d5c8dde1e04.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (P Q R : ℝ) (hP : 0 ≤ P) (hQ : 0 < Q) (hR : 0 < R)
    (hfamily : ∀ (w : List Bool) (z : ℂ), ‖z‖ < R →
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).1 -
        fanHalfCenter (fanWordIndex 0 w)‖ ≤ P * ‖z‖ ^ 2 ∧
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).2‖ ≤ Q * ‖z‖) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ 0 < C ∧
      ∀ (w : List Bool) (z : ℂ), ‖z‖ < r →
        ‖(fanWordCurve (b : ℂ) μ φ w z).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
          C * fanWordCharacteristic b w * ‖z‖ ^ 2 ∧
        ‖(fanWordCurve (b : ℂ) μ φ w z).2‖ ≤
          C * fanWordCharacteristic b w * ‖z‖ := by
  let μ := (1 - 2 * b) / (1 + 2 * b)
  let ν := μ * ((3 - 2 * b) / (3 + 2 * b))
  let Ψ := fanWordCurve (b : ℂ) μ φ
  obtain ⟨hμ, hμ1, hμν, _, _, hmult⟩ := fanAxialMultiplier_even_lower_bound b hb hb1
  change 0 < μ at hμ
  change μ < 1 at hμ1
  change μ ^ 2 < ν at hμν
  have hν : 0 < ν := lt_trans (sq_pos_of_pos hμ) hμν
  let α := μ ^ 2 / ν
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hα1 : α < 1 := (div_lt_one hν).2 hμν
  obtain ⟨r₀, H, hr₀, hr₀R, hH, hslope⟩ :=
    fanWordCurve_characteristic_slope_bound b hb hb1 φ P Q R hP hQ hR hfamily
  let K := Q * Real.exp (H * r₀ ^ 2)
  have hK : 0 < K := mul_pos hQ (Real.exp_pos _)
  have hchar : ∀ w : List Bool, 0 < fanWordCharacteristic b w ∧
      fanWordCharacteristic b w ≤ 1 := by
    obtain ⟨hq, hq1, hh⟩ := fanWordCharacteristic_product_bounds b hb hb1
    intro w
    exact ⟨(hh w).2.1, (hh w).2.2.1.trans (pow_le_one₀ hq.le hq1.le)⟩
  have hslope' : ∀ w z, ‖z‖ < r₀ → ‖(Ψ w z).2‖ ≤ K * fanWordCharacteristic b w * ‖z‖ := by
    intro w z hz
    have hc := (hchar w).1
    apply (hslope w z hz).trans
    have hs : ‖z‖ ^ 2 ≤ r₀ ^ 2 := by nlinarith [norm_nonneg z]
    calc
      _ ≤ fanWordCharacteristic b w * Q * ‖z‖ * Real.exp (H * r₀ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hH))
          (by positivity)
      _ = _ := by dsimp [K]; ring
  obtain ⟨ρ, hρ, _, hquad⟩ := fanDirectionFunction_quadratic_bound
  let r := min r₀ (ρ / Q)
  have hr : 0 < r := lt_min hr₀ (div_pos hρ hQ)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrR : r < R := hrr₀.trans_lt hr₀R
  have hnormμ : ∀ z : ℂ, ‖(μ : ℂ) * z‖ = μ * ‖z‖ := by
    intro z
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
  have hscale : ∀ z : ℂ, ‖(μ : ℂ) * z‖ ≤ ‖z‖ := by
    intro z
    rw [hnormμ]
    exact mul_le_of_le_one_left (norm_nonneg z) hμ1.le
  let Cₓ := P + 4 * K ^ 2 / (1 - α) + 1
  have hCₓ : 0 < Cₓ := by dsimp [Cₓ]; positivity
  have hPC : P ≤ Cₓ := by
    dsimp [Cₓ]
    have : 0 ≤ 4 * K ^ 2 / (1 - α) := by positivity
    linarith
  have hbudget : Cₓ * α + 4 * K ^ 2 ≤ Cₓ := by
    have heq : Cₓ * (1 - α) = P * (1 - α) + 4 * K ^ 2 + (1 - α) := by
      dsimp [Cₓ]
      field_simp [show 1 - α ≠ 0 by linarith]
      <;> ring
    nlinarith [mul_nonneg hP (show 0 ≤ 1 - α by linarith)]
  have hx : ∀ w z, ‖z‖ < r →
      ‖(Ψ w z).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
        Cₓ * fanWordCharacteristic b w * ‖z‖ ^ 2 := by
    intro w
    induction w with
    | nil =>
      intro z hz
      simpa only [fanWordCharacteristic, fanWordTrace, List.map_nil, List.prod_nil, mul_one]
        using (hfamily [] z (hz.trans hrR)).1.trans
          (mul_le_mul_of_nonneg_right hPC (sq_nonneg ‖z‖))
    | cons s w ih =>
      intro z hz
      let c := fanWordCharacteristic b (s :: w)
      have hc : 0 < c ∧ c ≤ 1 := hchar (s :: w)
      have hclow : ν * fanWordCharacteristic b w ≤ c := by
        have hm := hmult (fanWordIndex 0 w) (fanWord_centers_reflected_separation.1 w)
        exact mul_le_mul_of_nonneg_right hm (hchar w).1.le
      have hcoeff : μ ^ 2 * fanWordCharacteristic b w ≤ α * c := by
        calc
          _ = α * (ν * fanWordCharacteristic b w) := by dsimp [α]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hclow hα
      have hi := ih ((μ : ℂ) * z) ((hscale z).trans_lt hz)
      rw [hnormμ] at hi
      have hinput : ‖(Ψ w ((μ : ℂ) * z)).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
          Cₓ * α * c * ‖z‖ ^ 2 := by
        apply hi.trans
        nlinarith [mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hCₓ.le (sq_nonneg ‖z‖))]
      have hs := hslope' (s :: w) z (hz.trans_le hrr₀)
      have hsq : ‖(Ψ (s :: w) z).2‖ ^ 2 ≤ K ^ 2 * c * ‖z‖ ^ 2 := by
        have hsq1 : ‖(Ψ (s :: w) z).2‖ ^ 2 ≤ (K * c * ‖z‖) ^ 2 := by
          nlinarith [norm_nonneg (Ψ (s :: w) z).2]
        have hc2 : c ^ 2 ≤ c := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hc2 (mul_nonneg (sq_nonneg K) (sq_nonneg ‖z‖))]
      have hrho : ‖(Ψ (s :: w) z).2‖ < ρ := by
        apply (hfamily (s :: w) z (hz.trans hrR)).2.trans_lt
        simpa only [mul_comm] using
          (lt_div_iff₀ hQ).1 (hz.trans_le (min_le_right r₀ (ρ / Q)))
      have hnext := (fan_half_integer_center_bounds b hb hb1 (fanWordIndex 0 w)).2.2.2.2.2 s
      have hid : (Ψ (s :: w) z).1 - fanHalfCenter (fanWordIndex 0 (s :: w)) =
          -((Ψ w ((μ : ℂ) * z)).1 - fanHalfCenter (fanWordIndex 0 w)) +
            (if s then 1 else -1) * (fanDirectionFunction (Ψ (s :: w) z).2 - 1) := by
        change _ - fanHalfCenter (fanNextIndex s (fanWordIndex 0 w)) = _
        rw [hnext]
        dsimp [Ψ, fanWordCurve, fanPredecessor]
        ring
      have hstep : ‖(Ψ (s :: w) z).1 - fanHalfCenter (fanWordIndex 0 (s :: w))‖ ≤
          ‖(Ψ w ((μ : ℂ) * z)).1 - fanHalfCenter (fanWordIndex 0 w)‖ +
            4 * ‖(Ψ (s :: w) z).2‖ ^ 2 := by
        rw [hid]
        apply (norm_add_le _ _).trans
        rw [norm_neg, norm_mul]
        have hsign : ‖(if s then 1 else -1 : ℂ)‖ = 1 := by cases s <;> norm_num
        rw [hsign, one_mul]
        exact add_le_add le_rfl (hquad _ hrho)
      calc
        _ ≤ Cₓ * α * c * ‖z‖ ^ 2 + 4 * (K ^ 2 * c * ‖z‖ ^ 2) :=
          hstep.trans (add_le_add hinput (mul_le_mul_of_nonneg_left hsq (by norm_num)))
        _ = (Cₓ * α + 4 * K ^ 2) * (c * ‖z‖ ^ 2) := by ring
        _ ≤ Cₓ * (c * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hbudget (mul_nonneg hc.1.le (sq_nonneg _))
        _ = _ := by ring
  refine ⟨r, max Cₓ K, hr, hrR, lt_of_lt_of_le hCₓ (le_max_left _ _), ?_⟩
  intro w z hz
  constructor
  · exact (hx w z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Cₓ K) (hchar w).1.le) (sq_nonneg ‖z‖))
  · exact (hslope' w z (hz.trans_le hrr₀)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Cₓ K) (hchar w).1.le) (norm_nonneg z))

