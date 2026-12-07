-- Adapted from this LOT tree, o008/x0024 at a1bfcad, Submission/Obl/Weinstein__fixedDegreeCriticalFamily/GaussianVolume.lean.
import Mathlib

namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.GaussianVolume

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal

noncomputable section

private def weight (n : ℕ) : ℝ := ((n:ℝ)+1)^3 * exp (-(n:ℝ))

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by dsimp only [weight]; positivity

private theorem summable_weight : Summable weight := by
  have h : Summable (fun n : ℕ => (n:ℝ)^3*exp (-(n:ℝ))) := by
    simpa using Real.summable_pow_mul_exp_neg_nat_mul 3 (r := 1) zero_lt_one
  apply (((summable_nat_add_iff 1).mpr h).mul_left (exp 1)).congr
  intro n
  rw [mul_left_comm,← exp_add]
  simp [weight]

def constant : ℝ := ∑' n, weight n

theorem constant_nonneg : 0 ≤ constant := tsum_nonneg weight_nonneg

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

/-- Cubic volume bounds for all sublevel sets of a radial coordinate give the
uniform integral of its Gaussian at every spatial scale. -/
theorem radial (q : Y → ℝ) (hq : Measurable q) (hq₀ : ∀ y, 0 ≤ q y)
    {B : ℝ} (hB : 0 ≤ B) (hvol : ∀ R > (0:ℝ), ν {y | q y ≤ R} ≤ ENNReal.ofReal (B*R^3))
    {W : ℝ} (hW : 0 < W) :
    Integrable (fun y => exp (-((q y/W)^2))) ν ∧
    (∫ y, exp (-((q y/W)^2)) ∂ν) ≤ constant*B*W^3 := by
  let U (n : ℕ) := {y | q y ≤ ((n:ℝ)+1)*W}
  let k (n : ℕ) := ENNReal.ofReal (exp (-(n:ℝ)))
  let F (n : ℕ) := (U n).indicator (fun _ => k n)
  let g (y : Y) := exp (-((q y/W)^2))
  have hgm : Measurable g := by dsimp only [g]; fun_prop
  have hU (n) : MeasurableSet (U n) := measurableSet_le hq measurable_const
  have hF (n) : Measurable (F n) := measurable_const.indicator (hU n)
  have hg (y) : ENNReal.ofReal (g y) ≤ ∑' n, F n y := by
    let d := q y/W
    let n := ⌊d⌋₊
    have hd : 0 ≤ d := div_nonneg (hq₀ _) hW.le
    have h₁ : (n:ℝ) ≤ d := Nat.floor_le hd
    have h₂ : d < (n:ℝ)+1 := Nat.lt_floor_add_one d
    have hmem : y ∈ U n := ((div_lt_iff₀ hW).mp h₂).le
    have h₃ : (n:ℝ) ≤ (n:ℝ)^2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · rw [h]; norm_num
      · have h' : (1:ℝ) ≤ n := by exact_mod_cast h
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr h')]
    refine le_trans ?_ (le_tsum (fun j => F j y) n)
    rw [show F n y = k n from indicator_of_mem hmem _]
    apply ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    exact neg_le_neg (h₃.trans ((sq_le_sq₀ (Nat.cast_nonneg n) hd).mpr h₁))
  have hterm (n : ℕ) : (∫⁻ y, F n y ∂ν) ≤ ENNReal.ofReal (weight n*(B*W^3)) := by
    have hR : 0 < ((n:ℝ)+1)*W := mul_pos (by positivity) hW
    calc
      _ = k n * ν (U n) := by simp [F,lintegral_indicator (hU n)]
      _ ≤ k n * ENNReal.ofReal (B*(((n:ℝ)+1)*W)^3) := by gcongr; exact hvol _ hR
      _ = _ := by rw [show k n = _ from rfl,← ENNReal.ofReal_mul (exp_nonneg _)]; congr 1; dsimp only [weight]; ring
  have hl : (∫⁻ y, ENNReal.ofReal (g y) ∂ν) ≤ ENNReal.ofReal (constant*B*W^3) := by
    refine (lintegral_mono hg).trans ?_
    rw [lintegral_tsum (fun n => (hF n).aemeasurable)]
    apply (tsum_le_tsum hterm).trans_eq
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (weight_nonneg n) (by positivity))
      (summable_weight.mul_right (B*W^3)),tsum_mul_right]
    congr 1; delta constant; ring
  have hpos (y : Y) : 0 ≤ g y := exp_nonneg _
  have hi : Integrable g ν := ⟨hgm.aestronglyMeasurable,by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpos)]
    exact hl.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpos) hgm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal (by positivity [constant_nonneg]))

/-- A normalized three-dimensional Gaussian at spatial width W. -/
def density (W d : ℝ) := (W^3)⁻¹ * exp (-((d/W)^2))

theorem density_nonneg {W : ℝ} (hW : 0 ≤ W) (d : ℝ) : 0 ≤ density W d := by
  dsimp only [density]; positivity

/-- The normalized Gaussian has bounded mass and its squared integral costs
exactly an additional factor W⁻³. -/
theorem normalized (q : Y → ℝ) (hq : Measurable q) (hq₀ : ∀ y, 0 ≤ q y)
    {B : ℝ} (hB : 0 ≤ B) (hvol : ∀ R > (0:ℝ), ν {y | q y ≤ R} ≤ ENNReal.ofReal (B*R^3))
    {W : ℝ} (hW : 0 < W) :
    let f := fun y => density W (q y)
    Integrable f ν ∧ Integrable (fun y => (f y)^2) ν ∧
    (∫ y, f y ∂ν) ≤ constant*B ∧ (∫ y, (f y)^2 ∂ν) ≤ constant*B*(W^3)⁻¹ := by
  obtain ⟨hi,h⟩ := radial ν q hq hq₀ hB hvol hW
  let f := fun y => density W (q y)
  have hp (y) : 0 ≤ f y := density_nonneg hW.le _
  have hscale : 0 ≤ (W^3)⁻¹ := by positivity
  have hint : Integrable f ν := hi.const_mul _
  have hf : (∫ y, f y ∂ν) ≤ constant*B := by
    dsimp only [f,density]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h hscale).trans_eq (by field_simp)
  have hsq (y) : (f y)^2 ≤ (W^3)⁻¹ * f y := by
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (hp y)
    exact mul_le_of_le_one_right hscale (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have hsqI : Integrable (fun y => (f y)^2) ν := (hint.const_mul (W^3)⁻¹).mono'
    (hint.aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun y => by
      change |f y ^ 2| ≤ _; rw [abs_of_nonneg (sq_nonneg (f y))]; exact hsq y)
  refine ⟨hint,hsqI,hf,?_⟩
  calc
    _ ≤ ∫ y, (W^3)⁻¹ * f y ∂ν := integral_mono_ae hsqI (hint.const_mul _) (Filter.Eventually.of_forall hsq)
    _ ≤ _ := by rw [integral_const_mul,mul_comm (constant*B)]; exact mul_le_mul_of_nonneg_left hf hscale

/-- A density bounded above by a multiple of Haar volume has the required
cubic sublevel estimates. The radial distance may use a different norm at
each center, provided it dominates a fixed multiple of coordinate distance. -/
theorem coordinate_sublevels {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] (m : Measure Z) [m.IsAddHaarMeasure]
    (dim : Module.finrank ℝ Z = 3) (ν : Measure Z) (D : ℝ≥0) (hν : ν ≤ (D:ℝ≥0∞) • m)
    (L : ℝ) (hL : 0 < L) (x : Z) (q : Z → ℝ) (h : ∀ y, ‖y-x‖ ≤ L*q y) :
    ∀ R > (0:ℝ), ν {y | q y ≤ R} ≤ ENNReal.ofReal ((D*(m.real (Metric.closedBall 0 1))*L^3)*R^3) := by
  intro R hR
  have hsub : {y | q y ≤ R} ⊆ Metric.closedBall x (L*R) := by
    intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (h y).trans (mul_le_mul_of_nonneg_left hy hL.le)
  have hball := Measure.addHaar_closedBall' m x (mul_nonneg hL.le hR.le)
  have hf : m (Metric.closedBall (0:Z) 1) ≠ ⊤ := (isCompact_closedBall (0:Z) 1).measure_ne_top
  have hD : (D:ℝ≥0∞) = ENNReal.ofReal D := ENNReal.coe_nnreal_eq D
  calc
    _ ≤ ((D:ℝ≥0∞) • m) (Metric.closedBall x (L*R)) := (measure_mono hsub).trans (hν _)
    _ = (D:ℝ≥0∞) * m (Metric.closedBall x (L*R)) := rfl
    _ = _ := by
      rw [hball,dim,hD,← ENNReal.ofReal_toReal hf,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [Measure.real]; ring


end
end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.GaussianVolume
