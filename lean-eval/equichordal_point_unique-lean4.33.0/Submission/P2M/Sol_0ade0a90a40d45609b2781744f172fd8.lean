import Submission.P2M.Context_6bb97f7b764143e5ac5bf8ca661f630c
import Submission.Theorems.Thm_Geometry_Equichordal_fanHistory_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCurve_analytic_derivative
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fan_half_integer_center_bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
                                                               
                                                                         
                                                                             
                                                                       
                                           
                                           
                                          
                                          
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_0ade0a90a40d45609b2781744f172fd8.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 = (fanHalfCenter 0, 0)) (hφd : HasDerivAt φ (0, 1) 0)
    (n : ℕ) (w : Fin n → Bool) (j : Fin (n + 1)) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let u := (List.ofFn w).drop j.val
    let a := fanHalfCenter (fanWordIndex 0 u)
    let v := (a - (b : ℂ)) * ((μ : ℂ) ^ j.val * (fanWordCharacteristic b u : ℂ))
    fanHistory (b : ℂ) μ φ w 0 j = (a, 0) ∧
      HasDerivAt (fun z ↦ fanHistory (b : ℂ) μ φ w z j) (0, v) 0 ∧ v ≠ 0 := by
  dsimp only
  let μ := (1 - 2 * b) / (1 + 2 * b)
  let u := (List.ofFn w).drop j.val
  let a := fanHalfCenter (fanWordIndex 0 u)
  let d : ℂ := (μ : ℂ) ^ j.val * (fanWordCharacteristic b u : ℂ)
  have H := fanWordCurve_analytic_derivative b hb hb1 φ hφ hφ0 hφd u
  change AnalyticAt ℂ (fanWordCurve (b : ℂ) μ φ u) 0 ∧
    fanWordCurve (b : ℂ) μ φ u 0 = (a, 0) ∧
    HasDerivAt (fanWordCurve (b : ℂ) μ φ u) (0, (fanWordCharacteristic b u : ℂ)) 0 at H
  have hcoord : (fun z ↦ fanHistory (b : ℂ) μ φ w z j) = fun z ↦
      semiProjectivePoint (b : ℂ)
        (fanWordCurve (b : ℂ) μ φ u ((μ : ℂ) ^ j.val * z)).1
        (fanWordCurve (b : ℂ) μ φ u ((μ : ℂ) ^ j.val * z)).2 :=
    funext fun z ↦ (fanHistory_coordinates (b : ℂ) μ φ n w z).2 j
  have hscale : HasDerivAt (fun z : ℂ ↦ (μ : ℂ) ^ j.val * z) ((μ : ℂ) ^ j.val) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul ((μ : ℂ) ^ j.val)
  have hd : HasDerivAt (fun z ↦ fanWordCurve (b : ℂ) μ φ u ((μ : ℂ) ^ j.val * z))
      (0, d) 0 := by
    simpa [Function.comp_def, d] using H.2.2.scomp_of_eq 0 hscale (by simp)
  have hx : HasDerivAt
      (fun z ↦ (fanWordCurve (b : ℂ) μ φ u ((μ : ℂ) ^ j.val * z)).1) 0 0 := by
    convert! (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd using 1
  have hy : HasDerivAt
      (fun z ↦ (fanWordCurve (b : ℂ) μ φ u ((μ : ℂ) ^ j.val * z)).2) d 0 := by
    convert! (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hd using 1
  have Hbound := fan_half_integer_center_bounds b hb hb1 (fanWordIndex 0 u)
  have ha : a - (b : ℂ) ≠ 0 := by
    apply norm_pos_iff.mp
    exact lt_of_lt_of_le (sub_pos.mpr hb1) Hbound.2.2.1
  have hμpos : 0 < μ := Hbound.1
  have hcpos : 0 < fanWordCharacteristic b u :=
    ((fanWordCharacteristic_product_bounds b hb hb1).2.2 u).2.1
  change fanHistory (b : ℂ) μ φ w 0 j = (a, 0) ∧
    HasDerivAt (fun z ↦ fanHistory (b : ℂ) μ φ w z j) (0, (a - (b : ℂ)) * d) 0 ∧
    (a - (b : ℂ)) * d ≠ 0
  refine ⟨?_, ?_, ?_⟩
  · change (fun z ↦ fanHistory (b : ℂ) μ φ w z j) 0 = _
    rw [hcoord]
    simp [H.2.1, semiProjectivePoint]
  · rw [hcoord]
    simpa [semiProjectivePoint, H.2.1] using hx.prodMk ((hx.sub_const (b : ℂ)).mul hy)
  · exact mul_ne_zero ha (mul_ne_zero
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hμpos.ne'))
      (Complex.ofReal_ne_zero.mpr hcpos.ne'))

