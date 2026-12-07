import Submission.FundamentalAngle
import Submission.SchlafliGram
import Submission.SchlafliInvariant

noncomputable section

namespace Submission.SchlafliBounds

open LeanEval.Geometry.SchlafliClassification
open Submission.AdjacentPanels
open Submission.CoxeterRelations
open Submission.FundamentalAngle
open Submission.FlagPanels
open Submission.PanelCartan
open Submission.SchlafliGram
open Submission.SchlafliInvariant

/-- For an integer denominator at least three, the squared cosine of
`π / m` is at least one quarter. -/
theorem quarter_le_cos_sq_pi_div {m : ℕ} (hm : 3 ≤ m) :
    (1 : ℝ) / 4 ≤ Real.cos (Real.pi / m) ^ 2 := by
  have hmReal : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hm)
  have hangle :
      Real.pi / m ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ hmReal (by norm_num : (0 : ℝ) < 3)]
    have hmReal' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hcos :
      Real.cos (Real.pi / 3) ≤
        Real.cos (Real.pi / m) :=
    Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity)
      (by nlinarith [Real.pi_pos])
      hangle
  rw [Real.cos_pi_div_three] at hcos
  have hcosNonneg :
      0 ≤ Real.cos (Real.pi / m) := by linarith
  nlinarith

/-- For an integer denominator at least six, the squared cosine of
`π / m` is at least three quarters. -/
theorem three_quarters_le_cos_sq_pi_div {m : ℕ} (hm : 6 ≤ m) :
    (3 : ℝ) / 4 ≤ Real.cos (Real.pi / m) ^ 2 := by
  have hmReal : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 6) hm)
  have hangle :
      Real.pi / m ≤ Real.pi / 6 := by
    rw [div_le_div_iff₀ hmReal (by norm_num : (0 : ℝ) < 6)]
    have hmReal' : (6 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hcos :
      Real.cos (Real.pi / 6) ≤
        Real.cos (Real.pi / m) :=
    Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity)
      (by nlinarith [Real.pi_pos])
      hangle
  have hcosSixNonneg :
      0 ≤ Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    positivity
  have hcosNonneg :
      0 ≤ Real.cos (Real.pi / m) :=
    hcosSixNonneg.trans hcos
  nlinarith [Real.sq_cos_pi_div_six]

/-- Each of two neighboring Schläfli entries in a three-node principal
minor is at most five. -/
theorem adjacent_panelProductOrders_le_five {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j k : Fin d}
    (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val) :
    panelProductOrder P hP hdiamond F i j ≤ 5 ∧
      panelProductOrder P hP hdiamond F j k ≤ 5 := by
  let p := panelProductOrder P hP hdiamond F i j
  let q := panelProductOrder P hP hdiamond F j k
  have hpThree : 3 ≤ p :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hij
  have hqThree : 3 ≤ q :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hjk
  have hminor :=
    adjacent_panelCartan_products_add_lt_four
      P hP hdiamond F hij hjk
  rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
        P hP hdiamond F hij,
      adjacent_panelCartan_product_eq_four_mul_cos_sq
        P hP hdiamond F hjk]
      at hminor
  constructor
  · by_contra hp
    have hpSix : 6 ≤ p := by omega
    have hpBound :=
      three_quarters_le_cos_sq_pi_div hpSix
    have hqBound :=
      quarter_le_cos_sq_pi_div hqThree
    dsimp only [p, q] at hpBound hqBound
    nlinarith
  · by_contra hq
    have hqSix : 6 ≤ q := by omega
    have hpBound :=
      quarter_le_cos_sq_pi_div hpThree
    have hqBound :=
      three_quarters_le_cos_sq_pi_div hqSix
    dsimp only [p, q] at hpBound hqBound
    nlinarith

/-- Every Schläfli entry of a regular polytope of dimension at least
three lies in `{3,4,5}`. -/
theorem schlafliSymbol_le_five {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hd : 3 ≤ d) (r : Fin (d - 1)) :
    schlafliSymbol P hP r ≤ 5 := by
  let hdiamond := regularDiamond P hP
  let F := regularBaseFlag P hP
  by_cases hr : r.val = 0
  · let i : Fin d := ⟨0, by omega⟩
    let j : Fin d := ⟨1, by omega⟩
    let k : Fin d := ⟨2, by omega⟩
    have hbounds :=
      adjacent_panelProductOrders_le_five
        P hP hdiamond F
        (i := i) (j := j) (k := k)
        (by rfl) (by rfl)
    have hrZero : r = ⟨0, by omega⟩ := by
      apply Fin.ext
      exact hr
    rw [hrZero]
    simpa only [schlafliSymbol_apply, leftRank, rightRank,
      i, j, hdiamond, F] using hbounds.1
  · let i : Fin d := ⟨r.val - 1, by omega⟩
    let j : Fin d := ⟨r.val, by omega⟩
    let k : Fin d := ⟨r.val + 1, by omega⟩
    have hbounds :=
      adjacent_panelProductOrders_le_five
        P hP hdiamond F
        (i := i) (j := j) (k := k)
        (by
          dsimp only [i, j]
          omega)
        (by rfl)
    simpa only [schlafliSymbol_apply, leftRank, rightRank,
      j, k, hdiamond, F] using hbounds.2

end Submission.SchlafliBounds
