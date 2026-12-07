import Submission.P2M.Context_f94cfe5688334b1baed7b2002ef4d911
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_axis_formulas
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Submission.Theorems.Thm_Geometry_Equichordal_lineSection_data
                                                                   
                                                         
                                                         

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

private def xCoord (p : Plane) : ℝ := p 0
private def yCoord (p : Plane) : ℝ := p 1

private theorem axisPoint_norm_sub (x y : ℝ) :
    ‖axisPoint x - axisPoint y‖ = |x - y| :=
  (endpointFlip_axis_formulas x y).1

private theorem endpointFlip_axis_of_lt {x b : ℝ} (h : x < b) :
    endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x + 1) :=
  (endpointFlip_axis_formulas x b).2.1 h

private theorem endpointFlip_axis_of_gt {x b : ℝ} (h : b < x) :
    endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x - 1) :=
  (endpointFlip_axis_formulas x b).2.2 h

theorem _root_.P2M_Sol_14526c923cab43eebf8b051e5a9503cd.solution (cfg : GeneralizedConfig) :
    Nonempty (AxisEndpointData cfg) := by
  let P : Plane := axisPoint (-cfg.b)
  let u : Plane := axisPoint 1
  have hu0 : u ≠ 0 := by
    intro hzero
    have hx := congrArg xCoord hzero
    simp [u, xCoord, axisPoint] at hx
  have hu : u ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have haxis : planeComplexIso u = 1 := by
      simp [u, planeComplexIso, axisPoint]
    calc
      ‖u‖ = ‖planeComplexIso u‖ := (planeComplexIso.norm_map u).symm
      _ = 1 := by rw [haxis]; norm_num
  obtain ⟨α, β, hα, hβ, _hsection, hinterior, hfrontier⟩ :=
    lineSection_data cfg.compact_K cfg.convex_K cfg.chord_left.1 hu0
  have hQrepr : P + (2 * cfg.b) • u = axisPoint cfg.b := by
    dsimp [P, u]
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i
    · simp [axisPoint]
      ring
    · simp [axisPoint]
  have h2b : (2 * cfg.b : ℝ) ∈ Set.Ioo α β := by
    apply (hinterior (2 * cfg.b)).mp
    rw [hQrepr]
    exact cfg.chord_right.1
  obtain ⟨a, d, ha, hd, hA, hD, _, hlen⟩ := cfg.chord_left.2.2 u hu
  have haβ : a = β := ((hfrontier a).mp hA).resolve_left (by linarith)
  have hdfront : P + (-d) • u ∈ frontier cfg.K := by
    simpa only [neg_smul, ← sub_eq_add_neg] using hD
  have hdα : -d = α := ((hfrontier (-d)).mp hdfront).resolve_right (by linarith)
  have hab : a + d = 1 := by
    have hsub : P + a • u - (P - d • u) = (a + d) • u := by module
    change dist (P + a • u) (P - d • u) = 1 at hlen
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (add_pos ha hd), mem_sphere_zero_iff_norm.mp hu, mul_one] at hlen
    exact hlen
  have hlength : β - α = 1 := by linarith
  have hnegα : 0 < -α := neg_pos.mpr hα
  have hβlt : β < 1 := by linarith
  have hnegαlt : -α < 1 := by linarith
  let center : ℝ := -cfg.b + (α + β) / 2
  let left : Plane := P + α • u
  let right : Plane := P + β • u
  have haxisAdd (a t : ℝ) :
      axisPoint a + t • axisPoint 1 = axisPoint (a + t) := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i <;> simp [axisPoint]
  have hleftAxis : left = axisPoint (-cfg.b + α) := by
    exact haxisAdd (-cfg.b) α
  have hrightAxis : right = axisPoint (-cfg.b + β) := by
    exact haxisAdd (-cfg.b) β
  have hleftEq : left = axisPoint (center - 1/2) := by
    rw [hleftAxis]
    congr 1
    dsimp [center]
    linarith
  have hrightEq : right = axisPoint (center + 1/2) := by
    rw [hrightAxis]
    congr 1
    dsimp [center]
    linarith
  have hcenter : |center| < 1/2 - cfg.b := by
    rw [abs_lt]
    dsimp [center]
    constructor <;> linarith [h2b.1, h2b.2]
  have hfrontAxis :
      frontier cfg.K ∩ {p | yCoord p = 0} = {left, right} := by
    ext p
    constructor
    · rintro ⟨hpfront, hpy⟩
      change yCoord p = 0 at hpy
      let t : ℝ := xCoord p + cfg.b
      have hrepr : p = P + t • u := by
        apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
        ext i
        fin_cases i
        · simp [P, u, t, xCoord, axisPoint]
        · simpa [P, u, t, yCoord, axisPoint] using hpy
      have htfront : P + t • u ∈ frontier cfg.K := by
        rw [← hrepr]
        exact hpfront
      rcases (hfrontier t).mp htfront with ht | ht
      · have hpLeft : p = left := by rw [hrepr, ht]
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
          (Or.inl hpLeft : p = left ∨ p = right)
      · have hpRight : p = right := by rw [hrepr, ht]
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
          (Or.inr hpRight : p = left ∨ p = right)
    · intro hp
      have hp' : p = left ∨ p = right := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hp
      rcases hp' with rfl | rfl
      · refine ⟨(hfrontier α).mpr (Or.inl rfl), ?_⟩
        simp [left, P, u, yCoord, axisPoint]
      · refine ⟨(hfrontier β).mpr (Or.inr rfl), ?_⟩
        simp [right, P, u, yCoord, axisPoint]
  have hleftlt : -cfg.b + α < cfg.b := by linarith [h2b.1]
  have hrightgt : cfg.b < -cfg.b + β := by linarith [h2b.2]
  have hleftDyn : left ∈ dynDomain cfg.b := by
    rw [hleftAxis]
    constructor
    · constructor
      · rw [axisPoint_norm_sub, abs_of_neg (sub_neg.mpr hleftlt)]
        linarith [h2b.1]
      · rw [axisPoint_norm_sub, abs_of_neg (sub_neg.mpr hleftlt)]
        linarith [h2b.2]
    · rw [endpointFlip_axis_of_lt hleftlt]
      have hcoord : -cfg.b + α + 1 = -cfg.b + β := by linarith
      rw [hcoord]
      constructor
      · rw [axisPoint_norm_sub]
        have heq : -cfg.b + β - -cfg.b = β := by ring
        rw [heq, abs_of_pos hβ]
        exact hβ
      · rw [axisPoint_norm_sub]
        have heq : -cfg.b + β - -cfg.b = β := by ring
        rw [heq, abs_of_pos hβ]
        exact hβlt
  have hrightDyn : right ∈ dynDomain cfg.b := by
    rw [hrightAxis]
    constructor
    · constructor
      · rw [axisPoint_norm_sub, abs_of_pos (sub_pos.mpr hrightgt)]
        linarith [h2b.2]
      · rw [axisPoint_norm_sub, abs_of_pos (sub_pos.mpr hrightgt)]
        linarith [hβlt, cfg.b_pos]
    · rw [endpointFlip_axis_of_gt hrightgt]
      have hcoord : -cfg.b + β - 1 = -cfg.b + α := by linarith
      rw [hcoord]
      constructor
      · rw [axisPoint_norm_sub]
        have heq : -cfg.b + α - -cfg.b = α := by ring
        rw [heq, abs_of_neg hα]
        exact hnegα
      · rw [axisPoint_norm_sub]
        have heq : -cfg.b + α - -cfg.b = α := by ring
        rw [heq, abs_of_neg hα]
        exact hnegαlt
  let n : ℝ := (1/2 - cfg.b)^2 - center^2
  let d : ℝ := (1/2 + cfg.b)^2 - center^2
  have hc : -(1/2 - cfg.b) < center ∧ center < 1/2 - cfg.b := abs_lt.mp hcenter
  have hn : 0 < n := by
    have hp : 0 < (1/2 - cfg.b - center) * (1/2 - cfg.b + center) :=
      mul_pos (by linarith [hc.2]) (by linarith [hc.1])
    dsimp only [n]
    nlinarith
  have hnd : n < d := by
    dsimp only [n, d]
    nlinarith [cfg.b_pos]
  have hdpos : 0 < d := hn.trans hnd
  have hqpos : 0 < n / d := div_pos hn hdpos
  have hqlt : n / d < 1 := (div_lt_one hdpos).mpr hnd
  exact ⟨{
    center := center
    left := left
    right := right
    left_eq := hleftEq
    right_eq := hrightEq
    center_bound := hcenter
    frontier_axis := hfrontAxis
    left_in_dynDomain := hleftDyn
    right_in_dynDomain := hrightDyn
    leftNormalMultiplier := n / d
    rightNormalMultiplier := (n / d)⁻¹
    leftMultiplier_eq := rfl
    rightMultiplier_eq := rfl
    leftMultiplier_contracts := ⟨hqpos, hqlt⟩
    rightMultiplier_expands := (one_lt_inv₀ hqpos).mpr hqlt }⟩

