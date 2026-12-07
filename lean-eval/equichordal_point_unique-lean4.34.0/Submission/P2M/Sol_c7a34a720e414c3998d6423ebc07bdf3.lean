import Submission.P2M.Context_96286b7ee57a45b8ad6379f8b0edde65
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Theorems.Thm_Geometry_Equichordal_fanPredecessor_local_analytic_curve
import Submission.Theorems.Thm_Geometry_Equichordal_half_integer_transverse_factor_bound
import Mathlib.Tactic
                                                              
                                                                            
                                                                             
                     

open Geometry.Equichordal Metric Set

theorem _root_.P2M_Sol_c7a34a720e414c3998d6423ebc07bdf3.solution (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = (fanHalfCenter 0, 0)) (hφd : HasDerivAt φ (0, 1) 0)
    (w : List Bool) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let ψ := fanWordCurve (b : ℂ) μ φ w
    AnalyticAt ℂ ψ 0 ∧
    ψ 0 = (fanHalfCenter (fanWordIndex 0 w), 0) ∧
    HasDerivAt ψ (0, (fanWordCharacteristic b w : ℂ)) 0 := by
  let μ := (1 - 2 * b) / (1 + 2 * b)
  change AnalyticAt ℂ (fanWordCurve (b : ℂ) μ φ w) 0 ∧ _
  have hmult : ∀ k : ℤ, 0 < fanAxialMultiplier b k := by
    intro k
    exact (half_integer_transverse_factor_bound b hb hb').2.2 k |>.1
  have hpoles : ∀ k : ℤ,
      fanHalfCenter k + (b : ℂ) ≠ 0 ∧ fanHalfCenter k - (b : ℂ) ≠ 0 := by
    intro k
    have hp : (-1 / 2 + (k : ℝ) + b) ≠ 0 := by
      intro h
      have := hmult k
      simp [fanAxialMultiplier, h] at this
    have hm : (-1 / 2 + (k : ℝ) - b) ≠ 0 := by
      intro h
      have := hmult k
      simp [fanAxialMultiplier, h] at this
    constructor
    · simpa [fanHalfCenter] using (Complex.ofReal_ne_zero.mpr hp)
    · simpa [fanHalfCenter] using (Complex.ofReal_ne_zero.mpr hm)
  have hcenter : ∀ s : Bool, ∀ k : ℤ,
      (if s then 1 else -1) - fanHalfCenter k = fanHalfCenter (fanNextIndex s k) := by
    intro s k
    cases s <;> simp [fanHalfCenter, fanNextIndex] <;> push_cast <;> ring
  have hfactor : ∀ k : ℤ,
      fanTransverseFactor (b : ℂ) (μ : ℂ) (fanHalfCenter k) =
        (fanAxialMultiplier b k : ℂ) := by
    intro k
    simp [fanTransverseFactor, fanSlopeTransfer, fanAxialMultiplier, fanHalfCenter, μ]
  induction w with
  | nil => simpa [fanWordCurve, fanWordIndex, fanWordCharacteristic, fanWordTrace] using
      (show AnalyticAt ℂ φ 0 ∧ φ 0 = (fanHalfCenter 0, 0) ∧
        HasDerivAt φ (0, 1) 0 from ⟨hφ, hφ0, hφd⟩)
  | cons s w ih =>
    obtain ⟨hzero, hd, r, hr, han, _⟩ := fanPredecessor_local_analytic_curve
      (b : ℂ) (μ : ℂ) (fanHalfCenter (fanWordIndex 0 w)) s
      (fanWordCurve (b : ℂ) μ φ w) ih.1 ih.2.1 (hpoles _).1
      (by rw [hcenter]; exact (hpoles _).2)
    refine ⟨han 0 (mem_ball_self hr), ?_, ?_⟩
    · simpa [fanWordCurve, hcenter, fanWordIndex, μ] using hzero
    · rw [ih.2.2.deriv, hfactor] at hd
      simpa [fanWordCurve, fanWordCharacteristic, fanWordTrace, μ] using hd

