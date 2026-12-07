import Submission.SchlafliEnumeration

noncomputable section

namespace Submission.SchlafliWindows

open LeanEval.Geometry.SchlafliClassification
open Submission.AdjacentPanels
open Submission.CoxeterRelations
open Submission.FundamentalAngle
open Submission.FlagPanels
open Submission.PanelCartan
open Submission.PanelOrders
open Submission.SchlafliBounds
open Submission.SchlafliEnumeration
open Submission.SchlafliLongGram

private theorem adjacent_product_eq_one_of_order_eq_three
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val)
    (hm :
      panelProductOrder P hP hdiamond F i j = 3) :
    panelCartan P hP hdiamond F i j *
        panelCartan P hP hdiamond F j i =
      1 := by
  rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
      P hP hdiamond F hij,
    hm]
  norm_num [Real.cos_pi_div_three]

private theorem adjacent_product_eq_two_of_order_eq_four
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val)
    (hm :
      panelProductOrder P hP hdiamond F i j = 4) :
    panelCartan P hP hdiamond F i j *
        panelCartan P hP hdiamond F j i =
      2 := by
  rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
      P hP hdiamond F hij,
    hm, Nat.cast_ofNat, Real.cos_pi_div_four]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := by
    norm_num
  nlinarith

private theorem adjacent_product_bounds_of_order_eq_five
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val)
    (hm :
      panelProductOrder P hP hdiamond F i j = 5) :
    (5 : ℝ) / 2 <
        panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i ∧
      panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i <
        3 := by
  have hsqrtSq : Real.sqrt 5 ^ 2 = 5 := by
    norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 5 :=
    Real.sqrt_nonneg 5
  have hsqrtGt : 2 < Real.sqrt 5 := by
    nlinarith
  have hsqrtLt : Real.sqrt 5 < 3 := by
    nlinarith
  rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
      P hP hdiamond F hij,
    hm, Nat.cast_ofNat, Real.cos_pi_div_five]
  constructor <;> nlinarith

/-- In a five-node string, the only possible four-edge order patterns are
all threes or a single four at one endpoint. -/
theorem five_node_order_window {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j k l r : Fin d}
    (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val)
    (hkl : k.val + 1 = l.val)
    (hlr : l.val + 1 = r.val) :
    let p := panelProductOrder P hP hdiamond F i j
    let q := panelProductOrder P hP hdiamond F j k
    let s := panelProductOrder P hP hdiamond F k l
    let t := panelProductOrder P hP hdiamond F l r
    (p = 3 ∧ q = 3 ∧ s = 3 ∧ t = 3) ∨
      (p = 4 ∧ q = 3 ∧ s = 3 ∧ t = 3) ∨
      (p = 3 ∧ q = 3 ∧ s = 3 ∧ t = 4) := by
  dsimp only
  let p := panelProductOrder P hP hdiamond F i j
  let q := panelProductOrder P hP hdiamond F j k
  let s := panelProductOrder P hP hdiamond F k l
  let t := panelProductOrder P hP hdiamond F l r
  let A :=
    panelCartan P hP hdiamond F i j *
      panelCartan P hP hdiamond F j i
  let B :=
    panelCartan P hP hdiamond F j k *
      panelCartan P hP hdiamond F k j
  let C :=
    panelCartan P hP hdiamond F k l *
      panelCartan P hP hdiamond F l k
  let D :=
    panelCartan P hP hdiamond F l r *
      panelCartan P hP hdiamond F r l
  have hpLower :
      3 ≤ p :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hij
  have hqLower :
      3 ≤ q :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hjk
  have hsLower :
      3 ≤ s :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hkl
  have htLower :
      3 ≤ t :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hlr
  have hpqUpper :=
    adjacent_panelProductOrders_le_five
      P hP hdiamond F hij hjk
  have hstUpper :=
    adjacent_panelProductOrders_le_five
      P hP hdiamond F hkl hlr
  have hpUpper : p ≤ 5 := hpqUpper.1
  have hqUpper : q ≤ 5 := hpqUpper.2
  have hsUpper : s ≤ 5 := hstUpper.1
  have htUpper : t ≤ 5 := hstUpper.2
  have hpq :=
    adjacent_orders_one_eq_three
      P hP hdiamond F hij hjk
  have hqs :=
    adjacent_orders_one_eq_three
      P hP hdiamond F hjk hkl
  have hst :=
    adjacent_orders_one_eq_three
      P hP hdiamond F hkl hlr
  have hps :=
    outer_orders_one_eq_three
      P hP hdiamond F hij hjk hkl
  have hqt :=
    outer_orders_one_eq_three
      P hP hdiamond F hjk hkl hlr
  have hfive :=
    five_node_panelCartan_inequality
      P hP hdiamond F hij hjk hkl hlr
  have hqThree : q = 3 := by
    by_contra hq
    have hpThree : p = 3 := hpq.resolve_right hq
    have hsThree : s = 3 := hqs.resolve_left hq
    have htThree : t = 3 := hqt.resolve_left hq
    have hA : A = 1 :=
      adjacent_product_eq_one_of_order_eq_three
        P hP hdiamond F hij hpThree
    have hC : C = 1 :=
      adjacent_product_eq_one_of_order_eq_three
        P hP hdiamond F hkl hsThree
    have hD : D = 1 :=
      adjacent_product_eq_one_of_order_eq_three
        P hP hdiamond F hlr htThree
    have hqFour : 4 ≤ q := by omega
    have hB : 2 ≤ B :=
      two_le_adjacent_panelCartan_product
        P hP hdiamond F hjk hqFour
    dsimp only [A, B, C, D] at hA hB hC hD
    nlinarith
  have hsThree : s = 3 := by
    by_contra hs
    have hqThree' : q = 3 := hqThree
    have hpThree : p = 3 := hps.resolve_right hs
    have htThree : t = 3 := hst.resolve_left hs
    have hA : A = 1 :=
      adjacent_product_eq_one_of_order_eq_three
        P hP hdiamond F hij hpThree
    have hB : B = 1 :=
      adjacent_product_eq_one_of_order_eq_three
        P hP hdiamond F hjk hqThree'
    have hD : D = 1 :=
      adjacent_product_eq_one_of_order_eq_three
        P hP hdiamond F hlr htThree
    have hsFour : 4 ≤ s := by omega
    have hC : 2 ≤ C :=
      two_le_adjacent_panelCartan_product
        P hP hdiamond F hkl hsFour
    dsimp only [A, B, C, D] at hA hB hC hD
    nlinarith
  have hB : B = 1 :=
    adjacent_product_eq_one_of_order_eq_three
      P hP hdiamond F hjk hqThree
  have hC : C = 1 :=
    adjacent_product_eq_one_of_order_eq_three
      P hP hdiamond F hkl hsThree
  have hAUpper : A < 4 := by
    exact panelCartan_mul_swap_lt_four
      P hP hdiamond F (by
        intro h
        subst j
        omega)
  have hDLower : 1 ≤ D := by
    dsimp only [D]
    rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
      P hP hdiamond F hlr]
    have hbound :=
      quarter_le_cos_sq_pi_div htLower
    nlinarith
  have hDUpper : D < 4 := by
    exact panelCartan_mul_swap_lt_four
      P hP hdiamond F (by
        intro h
        subst r
        omega)
  have hpNeFive : p ≠ 5 := by
    intro hpFive
    have hA :=
      adjacent_product_bounds_of_order_eq_five
        P hP hdiamond F hij hpFive
    have haux : 0 ≤ (D - 1) * (3 - A) :=
      mul_nonneg (sub_nonneg.mpr hDLower)
        (sub_nonneg.mpr hA.2.le)
    dsimp only [A, B, C, D] at hA haux
    nlinarith
  have htNeFive : t ≠ 5 := by
    intro htFive
    have hD :=
      adjacent_product_bounds_of_order_eq_five
        P hP hdiamond F hlr htFive
    have hALower : 1 ≤ A := by
      dsimp only [A]
      rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
        P hP hdiamond F hij]
      have hbound :=
        quarter_le_cos_sq_pi_div hpLower
      nlinarith
    have haux : 0 ≤ (A - 1) * (3 - D) :=
      mul_nonneg (sub_nonneg.mpr hALower)
        (sub_nonneg.mpr hD.2.le)
    dsimp only [A, B, C, D] at hD haux
    nlinarith
  have hnotBothFour : ¬(p = 4 ∧ t = 4) := by
    rintro ⟨hpFour, htFour⟩
    have hA : A = 2 :=
      adjacent_product_eq_two_of_order_eq_four
        P hP hdiamond F hij hpFour
    have hD : D = 2 :=
      adjacent_product_eq_two_of_order_eq_four
        P hP hdiamond F hlr htFour
    dsimp only [A, B, C, D] at hA hD
    nlinarith
  omega

end Submission.SchlafliWindows
