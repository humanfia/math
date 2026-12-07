import Submission.SchlafliBounds
import Submission.SchlafliLongGram

noncomputable section

namespace Submission.SchlafliEnumeration

open LeanEval.Geometry.SchlafliClassification
open Submission.AdjacentPanels
open Submission.CoxeterRelations
open Submission.FundamentalAngle
open Submission.FlagPanels
open Submission.PanelCartan
open Submission.SchlafliBounds
open Submission.SchlafliGram
open Submission.SchlafliInvariant
open Submission.SchlafliLongGram

/-- From order four onward, the squared fundamental cosine is at least
one half. -/
theorem half_le_cos_sq_pi_div {m : ℕ} (hm : 4 ≤ m) :
    (1 : ℝ) / 2 ≤ Real.cos (Real.pi / m) ^ 2 := by
  have hmReal : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hm)
  have hangle :
      Real.pi / m ≤ Real.pi / 4 := by
    rw [div_le_div_iff₀ hmReal (by norm_num : (0 : ℝ) < 4)]
    have hmReal' : (4 : ℝ) ≤ m := by
      exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hcos :
      Real.cos (Real.pi / 4) ≤
        Real.cos (Real.pi / m) :=
    Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity)
      (by nlinarith [Real.pi_pos])
      hangle
  rw [Real.cos_pi_div_four] at hcos
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := by
    norm_num
  have hcosNonneg :
      0 ≤ Real.cos (Real.pi / m) := by
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    linarith
  have hsum :
      0 ≤ Real.cos (Real.pi / m) + Real.sqrt 2 / 2 := by
    have hsqrtNonneg : 0 ≤ Real.sqrt 2 :=
      Real.sqrt_nonneg 2
    positivity
  have hproduct :
      0 ≤
        (Real.cos (Real.pi / m) - Real.sqrt 2 / 2) *
          (Real.cos (Real.pi / m) + Real.sqrt 2 / 2) :=
    mul_nonneg (sub_nonneg.mpr hcos) hsum
  nlinarith

theorem one_le_adjacent_panelCartan_product
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val) :
    1 ≤
      panelCartan P hP hdiamond F i j *
        panelCartan P hP hdiamond F j i := by
  have hm :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hij
  rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
    P hP hdiamond F hij]
  have hbound :=
    quarter_le_cos_sq_pi_div hm
  nlinarith

theorem two_le_adjacent_panelCartan_product
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val)
    (hm :
      4 ≤ panelProductOrder P hP hdiamond F i j) :
    2 ≤
      panelCartan P hP hdiamond F i j *
        panelCartan P hP hdiamond F j i := by
  rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
    P hP hdiamond F hij]
  have hbound :=
    half_le_cos_sq_pi_div hm
  nlinarith

/-- Among two consecutive Schläfli entries, at least one is three. -/
theorem adjacent_orders_one_eq_three {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j k : Fin d}
    (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) :
    panelProductOrder P hP hdiamond F i j = 3 ∨
      panelProductOrder P hP hdiamond F j k = 3 := by
  let A :=
    panelCartan P hP hdiamond F i j *
      panelCartan P hP hdiamond F j i
  let B :=
    panelCartan P hP hdiamond F j k *
      panelCartan P hP hdiamond F k j
  have hp :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hij
  have hq :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hjk
  by_contra h
  push Not at h
  have hpFour :
      4 ≤ panelProductOrder P hP hdiamond F i j := by
    omega
  have hqFour :
      4 ≤ panelProductOrder P hP hdiamond F j k := by
    omega
  have hA : 2 ≤ A :=
    two_le_adjacent_panelCartan_product
      P hP hdiamond F hij hpFour
  have hB : 2 ≤ B :=
    two_le_adjacent_panelCartan_product
      P hP hdiamond F hjk hqFour
  have hminor :=
    adjacent_panelCartan_products_add_lt_four
      P hP hdiamond F hij hjk
  dsimp only [A, B] at hA hB
  linarith

/-- Among the first and third entries of any three-entry Schläfli
substring, at least one is three. -/
theorem outer_orders_one_eq_three {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j k l : Fin d}
    (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val)
    (hkl : k.val + 1 = l.val) :
    panelProductOrder P hP hdiamond F i j = 3 ∨
      panelProductOrder P hP hdiamond F k l = 3 := by
  let A :=
    panelCartan P hP hdiamond F i j *
      panelCartan P hP hdiamond F j i
  let B :=
    panelCartan P hP hdiamond F j k *
      panelCartan P hP hdiamond F k j
  let C :=
    panelCartan P hP hdiamond F k l *
      panelCartan P hP hdiamond F l k
  have hp :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hij
  have hr :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hkl
  by_contra h
  push Not at h
  have hpFour :
      4 ≤ panelProductOrder P hP hdiamond F i j := by
    omega
  have hrFour :
      4 ≤ panelProductOrder P hP hdiamond F k l := by
    omega
  have hA : 2 ≤ A :=
    two_le_adjacent_panelCartan_product
      P hP hdiamond F hij hpFour
  have hB : 1 ≤ B :=
    one_le_adjacent_panelCartan_product
      P hP hdiamond F hjk
  have hC : 2 ≤ C :=
    two_le_adjacent_panelCartan_product
      P hP hdiamond F hkl hrFour
  have hAlt : 0 ≤ (A - 2) * (4 - C) :=
    mul_nonneg (sub_nonneg.mpr hA)
      (sub_nonneg.mpr
        (le_of_lt
          (panelCartan_mul_swap_lt_four
            P hP hdiamond F (by
              intro hkl'
              subst l
              omega))))
  have hfour :=
    four_node_panelCartan_inequality
      P hP hdiamond F hij hjk hkl
  dsimp only [A, B, C] at hA hB hC hAlt
  nlinarith

/-- The two entries of a regular three-polytope have precisely one of
the five classical numerical patterns. -/
theorem schlafliSymbol_three_classification
    (P : ConvexPolytope 3) (hP : P.IsRegular) :
    (schlafliSymbol P hP 0 = 3 ∧
        schlafliSymbol P hP 1 = 3) ∨
      (schlafliSymbol P hP 0 = 4 ∧
        schlafliSymbol P hP 1 = 3) ∨
      (schlafliSymbol P hP 0 = 3 ∧
        schlafliSymbol P hP 1 = 4) ∨
      (schlafliSymbol P hP 0 = 5 ∧
        schlafliSymbol P hP 1 = 3) ∨
      (schlafliSymbol P hP 0 = 3 ∧
        schlafliSymbol P hP 1 = 5) := by
  have hpLower :=
    three_le_schlafliSymbol P hP (0 : Fin 2)
  have hqLower :=
    three_le_schlafliSymbol P hP (1 : Fin 2)
  have hpUpper :=
    schlafliSymbol_le_five P hP (by norm_num) (0 : Fin 2)
  have hqUpper :=
    schlafliSymbol_le_five P hP (by norm_num) (1 : Fin 2)
  have hone :
      schlafliSymbol P hP 0 = 3 ∨
        schlafliSymbol P hP 1 = 3 := by
    rw [schlafliSymbol_apply, schlafliSymbol_apply]
    exact
      adjacent_orders_one_eq_three
        P hP (regularDiamond P hP) (regularBaseFlag P hP)
        (i := leftRank (0 : Fin 2))
        (j := rightRank (0 : Fin 2))
        (k := rightRank (1 : Fin 2))
        (by rfl) (by rfl)
  omega

/-- The three entries of a regular four-polytope have precisely one of
Schläfli's six numerical patterns. -/
theorem schlafliSymbol_four_classification
    (P : ConvexPolytope 4) (hP : P.IsRegular) :
    (schlafliSymbol P hP 0 = 3 ∧
        schlafliSymbol P hP 1 = 3 ∧
          schlafliSymbol P hP 2 = 3) ∨
      (schlafliSymbol P hP 0 = 4 ∧
        schlafliSymbol P hP 1 = 3 ∧
          schlafliSymbol P hP 2 = 3) ∨
      (schlafliSymbol P hP 0 = 3 ∧
        schlafliSymbol P hP 1 = 3 ∧
          schlafliSymbol P hP 2 = 4) ∨
      (schlafliSymbol P hP 0 = 3 ∧
        schlafliSymbol P hP 1 = 4 ∧
          schlafliSymbol P hP 2 = 3) ∨
      (schlafliSymbol P hP 0 = 5 ∧
        schlafliSymbol P hP 1 = 3 ∧
          schlafliSymbol P hP 2 = 3) ∨
      (schlafliSymbol P hP 0 = 3 ∧
        schlafliSymbol P hP 1 = 3 ∧
          schlafliSymbol P hP 2 = 5) := by
  have hpLower :=
    three_le_schlafliSymbol P hP (0 : Fin 3)
  have hqLower :=
    three_le_schlafliSymbol P hP (1 : Fin 3)
  have hrLower :=
    three_le_schlafliSymbol P hP (2 : Fin 3)
  have hpUpper :=
    schlafliSymbol_le_five P hP (by norm_num) (0 : Fin 3)
  have hqUpper :=
    schlafliSymbol_le_five P hP (by norm_num) (1 : Fin 3)
  have hrUpper :=
    schlafliSymbol_le_five P hP (by norm_num) (2 : Fin 3)
  have hleft :
      schlafliSymbol P hP 0 = 3 ∨
        schlafliSymbol P hP 1 = 3 := by
    rw [schlafliSymbol_apply, schlafliSymbol_apply]
    exact
      adjacent_orders_one_eq_three
        P hP (regularDiamond P hP) (regularBaseFlag P hP)
        (i := leftRank (0 : Fin 3))
        (j := rightRank (0 : Fin 3))
        (k := rightRank (1 : Fin 3))
        (by rfl) (by rfl)
  have hright :
      schlafliSymbol P hP 1 = 3 ∨
        schlafliSymbol P hP 2 = 3 := by
    rw [schlafliSymbol_apply, schlafliSymbol_apply]
    exact
      adjacent_orders_one_eq_three
        P hP (regularDiamond P hP) (regularBaseFlag P hP)
        (i := leftRank (1 : Fin 3))
        (j := rightRank (1 : Fin 3))
        (k := rightRank (2 : Fin 3))
        (by rfl) (by rfl)
  have houter :
      schlafliSymbol P hP 0 = 3 ∨
        schlafliSymbol P hP 2 = 3 := by
    rw [schlafliSymbol_apply, schlafliSymbol_apply]
    exact
      outer_orders_one_eq_three
        P hP (regularDiamond P hP) (regularBaseFlag P hP)
        (i := leftRank (0 : Fin 3))
        (j := rightRank (0 : Fin 3))
        (k := leftRank (2 : Fin 3))
        (l := rightRank (2 : Fin 3))
        (by rfl) (by rfl) (by rfl)
  have hmiddleNot :
      ¬(schlafliSymbol P hP 0 = 3 ∧
        schlafliSymbol P hP 1 = 5 ∧
          schlafliSymbol P hP 2 = 3) := by
    rintro ⟨hp, hq, hr⟩
    have hpOrder := hp
    have hqOrder := hq
    have hrOrder := hr
    rw [schlafliSymbol_apply] at hpOrder hqOrder hrOrder
    have hj :
        rightRank (d := 4) (0 : Fin 3) =
          leftRank (d := 4) (1 : Fin 3) := by
      apply Fin.ext
      rfl
    have hk :
        rightRank (d := 4) (1 : Fin 3) =
          leftRank (d := 4) (2 : Fin 3) := by
      apply Fin.ext
      rfl
    rw [hj] at hpOrder
    rw [hk] at hqOrder
    have hdet :=
      four_node_panelCartan_inequality
        P hP (regularDiamond P hP) (regularBaseFlag P hP)
        (i := leftRank (0 : Fin 3))
        (j := leftRank (1 : Fin 3))
        (k := leftRank (2 : Fin 3))
        (l := rightRank (2 : Fin 3))
        (by rfl) (by rfl) (by rfl)
    rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
          P hP (regularDiamond P hP)
            (regularBaseFlag P hP) (by rfl),
        adjacent_panelCartan_product_eq_four_mul_cos_sq
          P hP (regularDiamond P hP)
            (regularBaseFlag P hP) (by rfl),
        adjacent_panelCartan_product_eq_four_mul_cos_sq
          P hP (regularDiamond P hP)
            (regularBaseFlag P hP) (by rfl),
        hpOrder, hqOrder, hrOrder] at hdet
    norm_num [Real.cos_pi_div_three,
      Real.cos_pi_div_five] at hdet
    nlinarith
      [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
       Real.sqrt_nonneg 5]
  have hqUpperFour :
      schlafliSymbol P hP 1 ≤ 4 := by
    by_contra hqNot
    have hqFive : schlafliSymbol P hP 1 = 5 := by
      omega
    have hpThree : schlafliSymbol P hP 0 = 3 :=
      hleft.resolve_right (by omega)
    have hrThree : schlafliSymbol P hP 2 = 3 :=
      hright.resolve_left (by omega)
    exact hmiddleNot ⟨hpThree, hqFive, hrThree⟩
  rcases hleft with hleft | hleft <;>
    rcases hright with hright | hright <;>
    rcases houter with houter | houter <;>
    omega

end Submission.SchlafliEnumeration
