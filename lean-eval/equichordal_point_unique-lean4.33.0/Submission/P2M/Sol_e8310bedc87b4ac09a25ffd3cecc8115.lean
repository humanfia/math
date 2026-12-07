import Submission.P2M.Context_771b32c0875a415898355c035a6778ee
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_axis_formulas
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics
                                                                   
                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

private def xCoord (p : Plane) : ℝ := p 0
private def yCoord (p : Plane) : ℝ := p 1

variable {b : ℝ} {X : Plane}

private theorem axisPoint_norm_sub (x y : ℝ) :
    ‖axisPoint x - axisPoint y‖ = |x - y| :=
  (endpointFlip_axis_formulas x y).1

private theorem endpointFlip_axis_of_lt {x b : ℝ} (h : x < b) :
    endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x + 1) :=
  (endpointFlip_axis_formulas x b).2.1 h

private theorem endpointFlip_axis_of_gt {x b : ℝ} (h : b < x) :
    endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x - 1) :=
  (endpointFlip_axis_formulas x b).2.2 h

private theorem tdyn_fixed_axis {b : ℝ} {X : Plane}
    (hb : b ∈ Set.Ioo 0 (1/2)) (hX : X ∈ dynDomain b)
    (hfix : tdynFormula b X = X) :
    ∃ x : ℝ, X = axisPoint x := by
  let B : Plane := axisPoint b
  let A : Plane := axisPoint (-b)
  let Y : Plane := endpointFlip B X
  have hXB : X ∈ flipDomain B := by
    exact hX.1
  have hYA : Y ∈ flipDomain A := by
    exact hX.2
  let r : ℝ := ‖X - B‖
  let s : ℝ := ‖Y - A‖
  have hr0 : 0 < r := hXB.1
  have hs0 : 0 < s := hYA.1
  have hrne : r ≠ 0 := hr0.ne'
  have hsne : s ≠ 0 := hs0.ne'
  have hYdef : Y = X - r⁻¹ • (X - B) := by
    rfl
  have hfixed : endpointFlip A Y = X := by
    simpa only [tdynFormula, A, B, Y] using hfix
  have hXdef : X = Y - s⁻¹ • (Y - A) := by
    simpa only [endpointFlip, s] using hfixed.symm
  have hBaff : r • Y + (1 - r) • X = B := by
    rw [hYdef, smul_sub, smul_smul, mul_inv_cancel₀ hrne, one_smul]
    exact by module
  have hAaff : s • X + (1 - s) • Y = A := by
    rw [hXdef, smul_sub, smul_smul, mul_inv_cancel₀ hsne, one_smul]
    exact by module
  have hBA : B - A = (r + s - 1) • (Y - X) := by
    rw [← hBaff, ← hAaff]
    exact by module
  have hAB : A ≠ B := by
    intro heq
    have hx := congrArg xCoord heq
    simp [A, B, xCoord, axisPoint] at hx
    linarith [hb.1]
  have hk : r + s - 1 ≠ 0 := by
    intro hk
    have hzero : B - A = 0 := by rw [hBA, hk, zero_smul]
    exact hAB (sub_eq_zero.mp hzero).symm
  have hyBA := congrArg yCoord hBA
  have hyDiff : yCoord Y - yCoord X = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hk
    simpa [A, B, yCoord, axisPoint] using hyBA.symm
  have hyYX : yCoord Y = yCoord X := sub_eq_zero.mp hyDiff
  have hyB := congrArg yCoord hBaff
  have hyX : yCoord X = 0 := by
    change r * yCoord Y + (1 - r) * yCoord X = 0 at hyB
    rw [hyYX] at hyB
    linarith
  refine ⟨xCoord X, ?_⟩
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i
  · simp [axisPoint, xCoord]
  · simpa [axisPoint, yCoord] using hyX

theorem _root_.P2M_Sol_e8310bedc87b4ac09a25ffd3cecc8115.solution
    (hb : b ∈ Set.Ioo 0 (1/2)) (hX : X ∈ dynDomain b) :
    tdynFormula b X = X ↔
      ∃ x : ℝ, X = axisPoint x ∧
        x ∈ Set.Ioo (b-1) (-b) ∪ Set.Ioo b (1-b) := by
  constructor
  · intro hfix
    obtain ⟨x, rfl⟩ := tdyn_fixed_axis hb hX hfix
    refine ⟨x, rfl, ?_⟩
    have hXB : axisPoint x ∈ flipDomain (axisPoint b) := hX.1
    have hYA : endpointFlip (axisPoint b) (axisPoint x) ∈
        flipDomain (axisPoint (-b)) := hX.2
    have hxne : x ≠ b := by
      have hpos := hXB.1
      rw [axisPoint_norm_sub, abs_pos] at hpos
      exact sub_ne_zero.mp hpos
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · have hrlt := hXB.2
      rw [axisPoint_norm_sub, abs_of_neg (sub_neg.mpr hlt)] at hrlt
      have hxlower : b - 1 < x := by linarith
      rw [endpointFlip_axis_of_lt hlt] at hYA
      have hslt := hYA.2
      rw [axisPoint_norm_sub] at hslt
      have hargpos : 0 < (x + 1) - (-b) := by linarith [hb.1]
      rw [abs_of_pos hargpos] at hslt
      exact Or.inl ⟨hxlower, by linarith⟩
    · rw [endpointFlip_axis_of_gt hgt] at hYA
      have htpos : 0 < |(x - 1) - (-b)| := by
        simpa only [axisPoint_norm_sub] using hYA.1
      have htne : x - 1 ≠ -b := sub_ne_zero.mp (abs_pos.mp htpos)
      rcases lt_or_gt_of_ne htne with htlt | htgt
      · exact Or.inr ⟨hgt, by linarith⟩
      · have hbad := hfix
        rw [tdynFormula, endpointFlip_axis_of_gt hgt,
          endpointFlip_axis_of_gt htgt] at hbad
        have hxcoord := congrArg xCoord hbad
        simp [xCoord, axisPoint] at hxcoord
        linarith
  · rintro ⟨x, rfl, hx | hx⟩
    · have hlt : x < b := by linarith [hx.2, hb.1]
      have hgt : -b < x + 1 := by linarith [hx.1, hb.1]
      rw [tdynFormula, endpointFlip_axis_of_lt hlt,
        endpointFlip_axis_of_gt hgt]
      congr 1
      ring
    · have hgt : b < x := hx.1
      have hlt : x - 1 < -b := by linarith [hx.2]
      rw [tdynFormula, endpointFlip_axis_of_gt hgt,
        endpointFlip_axis_of_lt hlt]
      congr 1
      ring

