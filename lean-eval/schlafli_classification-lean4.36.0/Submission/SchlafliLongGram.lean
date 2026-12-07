import Submission.FundamentalAngle
import Submission.SchlafliGram

noncomputable section

namespace Submission.SchlafliLongGram

open LeanEval.Geometry.SchlafliClassification
open Submission.AdjacentPanels
open Submission.ChamberReflections
open Submission.CoxeterRelations
open Submission.FundamentalAngle
open Submission.FlagInvariants
open Submission.FlagPanels
open Submission.PanelCartan
open Submission.PanelNormals
open Submission.PanelOrders
open Submission.SchlafliGram

/-- A panel normal rescaled to have Euclidean norm one. -/
noncomputable def unitPanelNormal {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) : E d :=
  ‖panelNormal P hP hdiamond F i‖⁻¹ •
    panelNormal P hP hdiamond F i

@[simp]
theorem inner_unitPanelNormal_self {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) :
    inner ℝ
        (unitPanelNormal P hP hdiamond F i)
        (unitPanelNormal P hP hdiamond F i) =
      1 := by
  rw [unitPanelNormal, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hn :
      ‖panelNormal P hP hdiamond F i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (panelNormal_ne_zero P hP hdiamond F i)
  field_simp

theorem inner_unitPanelNormals_sq {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) :
    inner ℝ
          (unitPanelNormal P hP hdiamond F i)
          (unitPanelNormal P hP hdiamond F j) ^ 2 =
      panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i /
        4 := by
  have hni :
      ‖panelNormal P hP hdiamond F i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (panelNormal_ne_zero P hP hdiamond F i)
  have hnj :
      ‖panelNormal P hP hdiamond F j‖ ≠ 0 :=
    norm_ne_zero_iff.mpr
      (panelNormal_ne_zero P hP hdiamond F j)
  rw [panelCartan_mul_swap]
  simp only [unitPanelNormal, real_inner_smul_left,
    real_inner_smul_right]
  field_simp [hni, hnj]

theorem inner_unitPanelNormals_eq_zero_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) (hij : i.val + 1 < j.val) :
    inner ℝ
        (unitPanelNormal P hP hdiamond F i)
        (unitPanelNormal P hP hdiamond F j) =
      0 := by
  rw [unitPanelNormal, unitPanelNormal,
    real_inner_smul_left, real_inner_smul_right,
    inner_panelNormals_eq_zero_of_separated
      P hP hdiamond F i j hij,
    mul_zero, mul_zero]

/-- Distinct unit panel normals meet at a nonobtuse exterior angle. -/
theorem inner_unitPanelNormals_nonpos_of_ne {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i ≠ j) :
    inner ℝ
        (unitPanelNormal P hP hdiamond F i)
        (unitPanelNormal P hP hdiamond F j) ≤
      0 := by
  have hnpos :
      0 < ‖panelNormal P hP hdiamond F i‖ :=
    norm_pos_iff.mpr
      (panelNormal_ne_zero P hP hdiamond F i)
  have hraw :
      inner ℝ
          (panelNormal P hP hdiamond F i)
          (panelNormal P hP hdiamond F j) ≤
        0 := by
    have hcartan :=
      panelCartan_nonpos_of_ne
        P hP hdiamond F hij
    rw [panelCartan_apply] at hcartan
    have hfactor :
        0 < 2 / ‖panelNormal P hP hdiamond F i‖ ^ 2 := by
      apply div_pos
      · norm_num
      · exact sq_pos_of_pos hnpos
    nlinarith
  rw [unitPanelNormal, unitPanelNormal,
    real_inner_smul_left, real_inner_smul_right]
  exact
    mul_nonpos_of_nonneg_of_nonpos
      (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) hraw)

/-- The signed normalized Gram entry of adjacent panels is the negative
cosine of the fundamental angle. -/
theorem inner_unitPanelNormals_eq_neg_cos_of_adjacent
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val) :
    inner ℝ
        (unitPanelNormal P hP hdiamond F i)
        (unitPanelNormal P hP hdiamond F j) =
      -Real.cos
        (Real.pi /
          panelProductOrder P hP hdiamond F i j) := by
  let m := panelProductOrder P hP hdiamond F i j
  have hm :
      3 ≤ m :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hij
  have hmReal : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hm)
  have hanglePos : 0 < Real.pi / (m : ℝ) := by
    positivity
  have hangleLt : Real.pi / (m : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hmReal (by norm_num : (0 : ℝ) < 2)]
    have hmReal' : (3 : ℝ) ≤ m := by
      exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hcosPos :
      0 < Real.cos (Real.pi / (m : ℝ)) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], hangleLt⟩
  have hijne : i ≠ j := by
    intro h
    subst j
    omega
  have hsquare :=
    inner_unitPanelNormals_sq
      P hP hdiamond F i j
  rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
      P hP hdiamond F hij] at hsquare
  have hnonpos :=
    inner_unitPanelNormals_nonpos_of_ne
      P hP hdiamond F hijne
  dsimp only [m] at hcosPos
  nlinarith

/-- An adjacent order-three edge has normalized Gram entry `-1/2`. -/
theorem inner_unitPanelNormals_eq_neg_half_of_order_eq_three
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val)
    (hm :
      panelProductOrder P hP hdiamond F i j = 3) :
    inner ℝ
        (unitPanelNormal P hP hdiamond F i)
        (unitPanelNormal P hP hdiamond F j) =
      -(1 : ℝ) / 2 := by
  have hijne : i ≠ j := by
    intro h
    subst j
    omega
  have hsquare :=
    inner_unitPanelNormals_sq
      P hP hdiamond F i j
  rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
      P hP hdiamond F hij,
    hm] at hsquare
  norm_num [Real.cos_pi_div_three] at hsquare
  have hnonpos :=
    inner_unitPanelNormals_nonpos_of_ne
      P hP hdiamond F hijne
  nlinarith

/-- An adjacent order-four edge has normalized Gram entry
`-√2/2`. -/
theorem inner_unitPanelNormals_eq_neg_sqrt_two_div_two_of_order_eq_four
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val)
    (hm :
      panelProductOrder P hP hdiamond F i j = 4) :
    inner ℝ
        (unitPanelNormal P hP hdiamond F i)
        (unitPanelNormal P hP hdiamond F j) =
      -(Real.sqrt 2) / 2 := by
  have hijne : i ≠ j := by
    intro h
    subst j
    omega
  have hsquare :=
    inner_unitPanelNormals_sq
      P hP hdiamond F i j
  rw [adjacent_panelCartan_product_eq_four_mul_cos_sq
      P hP hdiamond F hij,
    hm] at hsquare
  norm_num [Real.cos_pi_div_four] at hsquare
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := by
    norm_num
  have hsqrtNonneg : 0 ≤ Real.sqrt 2 :=
    Real.sqrt_nonneg 2
  have hnonpos :=
    inner_unitPanelNormals_nonpos_of_ne
      P hP hdiamond F hijne
  nlinarith

theorem panelNormalBasis_repr_unitPanelNormal {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) :
    (panelNormalBasis P hP hdiamond F).repr
        (unitPanelNormal P hP hdiamond F i) j =
      if i = j
      then ‖panelNormal P hP hdiamond F i‖⁻¹
      else 0 := by
  have hrepr :
      (panelNormalBasis P hP hdiamond F).repr
          (panelNormal P hP hdiamond F i) j =
        if i = j then 1 else 0 := by
    rw [← panelNormalBasis_apply]
    exact
      (panelNormalBasis P hP hdiamond F).repr_self_apply
        i j
  rw [unitPanelNormal, map_smul]
  simp only [Finsupp.smul_apply, smul_eq_mul, hrepr]
  split <;> simp_all

/-- Positivity of a four-vector tridiagonal Gram determinant, proved by
an explicit continuant vector. -/
private theorem fourChain_continuant_pos
    {d : ℕ} (v₀ v₁ v₂ v₃ : E d)
    (h₀₀ : inner ℝ v₀ v₀ = 1)
    (h₁₁ : inner ℝ v₁ v₁ = 1)
    (h₂₂ : inner ℝ v₂ v₂ = 1)
    (h₃₃ : inner ℝ v₃ v₃ = 1)
    (h₀₂ : inner ℝ v₀ v₂ = 0)
    (h₀₃ : inner ℝ v₀ v₃ = 0)
    (h₁₃ : inner ℝ v₁ v₃ = 0)
    (a b c : ℝ)
    (h₀₁ : inner ℝ v₀ v₁ = a)
    (h₁₂ : inner ℝ v₁ v₂ = b)
    (h₂₃ : inner ℝ v₂ v₃ = c)
    (hD₃ : 0 < 1 - a ^ 2 - b ^ 2)
    (hw :
      (-a * b * c) • v₀ +
            (b * c) • v₁ +
          (-(1 - a ^ 2) * c) • v₂ +
        (1 - a ^ 2 - b ^ 2) • v₃ ≠
      0) :
    0 <
      1 - a ^ 2 - b ^ 2 - c ^ 2 +
        a ^ 2 * c ^ 2 := by
  let w : E d :=
    (-a * b * c) • v₀ +
          (b * c) • v₁ +
        (-(1 - a ^ 2) * c) • v₂ +
      (1 - a ^ 2 - b ^ 2) • v₃
  have h₁₀ : inner ℝ v₁ v₀ = a := by
    rw [real_inner_comm]
    exact h₀₁
  have h₂₀ : inner ℝ v₂ v₀ = 0 := by
    rw [real_inner_comm]
    exact h₀₂
  have h₃₀ : inner ℝ v₃ v₀ = 0 := by
    rw [real_inner_comm]
    exact h₀₃
  have h₂₁ : inner ℝ v₂ v₁ = b := by
    rw [real_inner_comm]
    exact h₁₂
  have h₃₁ : inner ℝ v₃ v₁ = 0 := by
    rw [real_inner_comm]
    exact h₁₃
  have h₃₂ : inner ℝ v₃ v₂ = c := by
    rw [real_inner_comm]
    exact h₂₃
  have hformula :
      inner ℝ w w =
        (1 - a ^ 2 - b ^ 2) *
          (1 - a ^ 2 - b ^ 2 - c ^ 2 +
            a ^ 2 * c ^ 2) := by
    simp only [w, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [h₀₀, h₁₁, h₂₂, h₃₃,
      h₀₁, h₁₀, h₀₂, h₂₀, h₀₃, h₃₀,
      h₁₂, h₂₁, h₁₃, h₃₁, h₂₃, h₃₂]
    ring
  have hwpos : 0 < inner ℝ w w :=
    real_inner_self_pos.mpr (by simpa only [w] using hw)
  rw [hformula] at hwpos
  exact pos_of_mul_pos_right hwpos hD₃.le

/-- Every four consecutive panel normals have positive tridiagonal Gram
determinant. -/
theorem four_node_panelCartan_inequality {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j k l : Fin d}
    (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val)
    (hkl : k.val + 1 = l.val) :
    0 <
      16 -
          4 *
            (panelCartan P hP hdiamond F i j *
                panelCartan P hP hdiamond F j i +
              panelCartan P hP hdiamond F j k *
                panelCartan P hP hdiamond F k j +
              panelCartan P hP hdiamond F k l *
                panelCartan P hP hdiamond F l k) +
        (panelCartan P hP hdiamond F i j *
            panelCartan P hP hdiamond F j i) *
          (panelCartan P hP hdiamond F k l *
            panelCartan P hP hdiamond F l k) := by
  let v₀ := unitPanelNormal P hP hdiamond F i
  let v₁ := unitPanelNormal P hP hdiamond F j
  let v₂ := unitPanelNormal P hP hdiamond F k
  let v₃ := unitPanelNormal P hP hdiamond F l
  let a := inner ℝ v₀ v₁
  let b := inner ℝ v₁ v₂
  let c := inner ℝ v₂ v₃
  let D₃ : ℝ := 1 - a ^ 2 - b ^ 2
  have hi_ne_j : i ≠ j := by
    intro h
    subst j
    omega
  have hi_ne_k : i ≠ k := by
    intro h
    subst k
    omega
  have hi_ne_l : i ≠ l := by
    intro h
    subst l
    omega
  have hj_ne_k : j ≠ k := by
    intro h
    subst k
    omega
  have hj_ne_l : j ≠ l := by
    intro h
    subst l
    omega
  have hk_ne_l : k ≠ l := by
    intro h
    subst l
    omega
  have ha :
      a ^ 2 =
        panelCartan P hP hdiamond F i j *
            panelCartan P hP hdiamond F j i /
          4 :=
    inner_unitPanelNormals_sq
      P hP hdiamond F i j
  have hb :
      b ^ 2 =
        panelCartan P hP hdiamond F j k *
            panelCartan P hP hdiamond F k j /
          4 :=
    inner_unitPanelNormals_sq
      P hP hdiamond F j k
  have hc :
      c ^ 2 =
        panelCartan P hP hdiamond F k l *
            panelCartan P hP hdiamond F l k /
          4 :=
    inner_unitPanelNormals_sq
      P hP hdiamond F k l
  have hD₃ : 0 < D₃ := by
    have hminor :=
      adjacent_panelCartan_products_add_lt_four
        P hP hdiamond F hij hjk
    dsimp only [D₃]
    rw [ha, hb]
    linarith
  let w : E d :=
    (-a * b * c) • v₀ +
          (b * c) • v₁ +
        (-(1 - a ^ 2) * c) • v₂ +
      D₃ • v₃
  have hw : w ≠ 0 := by
    intro hwzero
    let B := panelNormalBasis P hP hdiamond F
    have hcoord :=
      congrArg (fun z : E d => B.repr z l) hwzero
    simp only [w, map_add, map_smul, map_zero] at hcoord
    dsimp only [B, v₀, v₁, v₂, v₃] at hcoord
    simp only [Finsupp.add_apply, Finsupp.smul_apply] at hcoord
    rw [panelNormalBasis_repr_unitPanelNormal,
      panelNormalBasis_repr_unitPanelNormal,
      panelNormalBasis_repr_unitPanelNormal,
      panelNormalBasis_repr_unitPanelNormal] at hcoord
    simp only [if_neg hi_ne_l, if_neg hj_ne_l,
      if_neg hk_ne_l, if_pos] at hcoord
    have hnorm :
        ‖panelNormal P hP hdiamond F l‖⁻¹ ≠ 0 :=
      inv_ne_zero
        (norm_ne_zero_iff.mpr
          (panelNormal_ne_zero P hP hdiamond F l))
    exact
      (mul_ne_zero hD₃.ne' hnorm)
        (by simpa [D₃] using hcoord)
  have h₀₂ :
      inner ℝ v₀ v₂ = 0 :=
    inner_unitPanelNormals_eq_zero_of_separated
      P hP hdiamond F i k (by omega)
  have h₀₃ :
      inner ℝ v₀ v₃ = 0 :=
    inner_unitPanelNormals_eq_zero_of_separated
      P hP hdiamond F i l (by omega)
  have h₁₃ :
      inner ℝ v₁ v₃ = 0 :=
    inner_unitPanelNormals_eq_zero_of_separated
      P hP hdiamond F j l (by omega)
  have hcontinuant :=
    fourChain_continuant_pos
      v₀ v₁ v₂ v₃
      (inner_unitPanelNormal_self P hP hdiamond F i)
      (inner_unitPanelNormal_self P hP hdiamond F j)
      (inner_unitPanelNormal_self P hP hdiamond F k)
      (inner_unitPanelNormal_self P hP hdiamond F l)
      h₀₂ h₀₃ h₁₃ a b c rfl rfl rfl hD₃
      (by simpa only [D₃, w] using hw)
  rw [ha, hb, hc] at hcontinuant
  nlinarith

/-- Positivity of a five-vector tridiagonal Gram determinant, again via
the explicit continuant vector. -/
private theorem fiveChain_continuant_pos
    {d : ℕ} (v₀ v₁ v₂ v₃ v₄ : E d)
    (h₀₀ : inner ℝ v₀ v₀ = 1)
    (h₁₁ : inner ℝ v₁ v₁ = 1)
    (h₂₂ : inner ℝ v₂ v₂ = 1)
    (h₃₃ : inner ℝ v₃ v₃ = 1)
    (h₄₄ : inner ℝ v₄ v₄ = 1)
    (h₀₂ : inner ℝ v₀ v₂ = 0)
    (h₀₃ : inner ℝ v₀ v₃ = 0)
    (h₀₄ : inner ℝ v₀ v₄ = 0)
    (h₁₃ : inner ℝ v₁ v₃ = 0)
    (h₁₄ : inner ℝ v₁ v₄ = 0)
    (h₂₄ : inner ℝ v₂ v₄ = 0)
    (a b c e : ℝ)
    (h₀₁ : inner ℝ v₀ v₁ = a)
    (h₁₂ : inner ℝ v₁ v₂ = b)
    (h₂₃ : inner ℝ v₂ v₃ = c)
    (h₃₄ : inner ℝ v₃ v₄ = e)
    (hD₄ :
      0 <
        1 - a ^ 2 - b ^ 2 - c ^ 2 +
          a ^ 2 * c ^ 2)
    (hw :
      (a * b * c * e) • v₀ +
              (-b * c * e) • v₁ +
            ((1 - a ^ 2) * c * e) • v₂ +
          (-(1 - a ^ 2 - b ^ 2) * e) • v₃ +
        (1 - a ^ 2 - b ^ 2 - c ^ 2 +
          a ^ 2 * c ^ 2) • v₄ ≠
      0) :
    0 <
      1 - a ^ 2 - b ^ 2 - c ^ 2 - e ^ 2 +
        a ^ 2 * c ^ 2 + a ^ 2 * e ^ 2 +
          b ^ 2 * e ^ 2 := by
  let D₃ : ℝ := 1 - a ^ 2 - b ^ 2
  let D₄ : ℝ :=
    1 - a ^ 2 - b ^ 2 - c ^ 2 +
      a ^ 2 * c ^ 2
  let w : E d :=
    (a * b * c * e) • v₀ +
            (-b * c * e) • v₁ +
          ((1 - a ^ 2) * c * e) • v₂ +
        (-D₃ * e) • v₃ +
      D₄ • v₄
  have h₁₀ : inner ℝ v₁ v₀ = a := by
    rw [real_inner_comm]
    exact h₀₁
  have h₂₀ : inner ℝ v₂ v₀ = 0 := by
    rw [real_inner_comm]
    exact h₀₂
  have h₃₀ : inner ℝ v₃ v₀ = 0 := by
    rw [real_inner_comm]
    exact h₀₃
  have h₄₀ : inner ℝ v₄ v₀ = 0 := by
    rw [real_inner_comm]
    exact h₀₄
  have h₂₁ : inner ℝ v₂ v₁ = b := by
    rw [real_inner_comm]
    exact h₁₂
  have h₃₁ : inner ℝ v₃ v₁ = 0 := by
    rw [real_inner_comm]
    exact h₁₃
  have h₄₁ : inner ℝ v₄ v₁ = 0 := by
    rw [real_inner_comm]
    exact h₁₄
  have h₃₂ : inner ℝ v₃ v₂ = c := by
    rw [real_inner_comm]
    exact h₂₃
  have h₄₂ : inner ℝ v₄ v₂ = 0 := by
    rw [real_inner_comm]
    exact h₂₄
  have h₄₃ : inner ℝ v₄ v₃ = e := by
    rw [real_inner_comm]
    exact h₃₄
  have hformula :
      inner ℝ w w =
        D₄ *
          (1 - a ^ 2 - b ^ 2 - c ^ 2 - e ^ 2 +
            a ^ 2 * c ^ 2 + a ^ 2 * e ^ 2 +
              b ^ 2 * e ^ 2) := by
    simp only [w, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [h₀₀, h₁₁, h₂₂, h₃₃, h₄₄,
      h₀₁, h₁₀, h₀₂, h₂₀, h₀₃, h₃₀, h₀₄, h₄₀,
      h₁₂, h₂₁, h₁₃, h₃₁, h₁₄, h₄₁,
      h₂₃, h₃₂, h₂₄, h₄₂, h₃₄, h₄₃]
    dsimp only [D₃, D₄]
    ring
  have hwpos : 0 < inner ℝ w w :=
    real_inner_self_pos.mpr
      (by simpa only [w, D₃, D₄] using hw)
  rw [hformula] at hwpos
  exact
    pos_of_mul_pos_right hwpos
      (by simpa only [D₄] using hD₄.le)

/-- Every five consecutive panel normals have positive tridiagonal Gram
determinant. -/
theorem five_node_panelCartan_inequality {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j k l r : Fin d}
    (hij : i.val + 1 = j.val)
    (hjk : j.val + 1 = k.val)
    (hkl : k.val + 1 = l.val)
    (hlr : l.val + 1 = r.val) :
    0 <
      16 -
          4 *
            (panelCartan P hP hdiamond F i j *
                panelCartan P hP hdiamond F j i +
              panelCartan P hP hdiamond F j k *
                panelCartan P hP hdiamond F k j +
              panelCartan P hP hdiamond F k l *
                panelCartan P hP hdiamond F l k +
              panelCartan P hP hdiamond F l r *
                panelCartan P hP hdiamond F r l) +
        (panelCartan P hP hdiamond F i j *
            panelCartan P hP hdiamond F j i) *
          (panelCartan P hP hdiamond F k l *
            panelCartan P hP hdiamond F l k) +
        (panelCartan P hP hdiamond F i j *
            panelCartan P hP hdiamond F j i) *
          (panelCartan P hP hdiamond F l r *
            panelCartan P hP hdiamond F r l) +
        (panelCartan P hP hdiamond F j k *
            panelCartan P hP hdiamond F k j) *
          (panelCartan P hP hdiamond F l r *
            panelCartan P hP hdiamond F r l) := by
  let v₀ := unitPanelNormal P hP hdiamond F i
  let v₁ := unitPanelNormal P hP hdiamond F j
  let v₂ := unitPanelNormal P hP hdiamond F k
  let v₃ := unitPanelNormal P hP hdiamond F l
  let v₄ := unitPanelNormal P hP hdiamond F r
  let a := inner ℝ v₀ v₁
  let b := inner ℝ v₁ v₂
  let c := inner ℝ v₂ v₃
  let e := inner ℝ v₃ v₄
  let D₄ : ℝ :=
    1 - a ^ 2 - b ^ 2 - c ^ 2 +
      a ^ 2 * c ^ 2
  have hi_ne_r : i ≠ r := by
    intro h
    subst r
    omega
  have hj_ne_r : j ≠ r := by
    intro h
    subst r
    omega
  have hk_ne_r : k ≠ r := by
    intro h
    subst r
    omega
  have hl_ne_r : l ≠ r := by
    intro h
    subst r
    omega
  have ha :=
    inner_unitPanelNormals_sq
      P hP hdiamond F i j
  have hb :=
    inner_unitPanelNormals_sq
      P hP hdiamond F j k
  have hc :=
    inner_unitPanelNormals_sq
      P hP hdiamond F k l
  have he :=
    inner_unitPanelNormals_sq
      P hP hdiamond F l r
  change
    a ^ 2 =
      panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i /
        4 at ha
  change
    b ^ 2 =
      panelCartan P hP hdiamond F j k *
          panelCartan P hP hdiamond F k j /
        4 at hb
  change
    c ^ 2 =
      panelCartan P hP hdiamond F k l *
          panelCartan P hP hdiamond F l k /
        4 at hc
  change
    e ^ 2 =
      panelCartan P hP hdiamond F l r *
          panelCartan P hP hdiamond F r l /
        4 at he
  have hD₄ : 0 < D₄ := by
    have hfour :=
      four_node_panelCartan_inequality
        P hP hdiamond F hij hjk hkl
    dsimp only [D₄]
    rw [ha, hb, hc]
    nlinarith
  let D₃ : ℝ := 1 - a ^ 2 - b ^ 2
  let w : E d :=
    (a * b * c * e) • v₀ +
            (-b * c * e) • v₁ +
          ((1 - a ^ 2) * c * e) • v₂ +
        (-D₃ * e) • v₃ +
      D₄ • v₄
  have hw : w ≠ 0 := by
    intro hwzero
    let B := panelNormalBasis P hP hdiamond F
    have hcoord :=
      congrArg (fun z : E d => B.repr z r) hwzero
    simp only [w, map_add, map_smul, map_zero] at hcoord
    dsimp only [B, v₀, v₁, v₂, v₃, v₄] at hcoord
    simp only [Finsupp.add_apply, Finsupp.smul_apply] at hcoord
    rw [panelNormalBasis_repr_unitPanelNormal,
      panelNormalBasis_repr_unitPanelNormal,
      panelNormalBasis_repr_unitPanelNormal,
      panelNormalBasis_repr_unitPanelNormal,
      panelNormalBasis_repr_unitPanelNormal] at hcoord
    simp only [if_neg hi_ne_r, if_neg hj_ne_r,
      if_neg hk_ne_r, if_neg hl_ne_r, if_pos] at hcoord
    have hnorm :
        ‖panelNormal P hP hdiamond F r‖⁻¹ ≠ 0 :=
      inv_ne_zero
        (norm_ne_zero_iff.mpr
          (panelNormal_ne_zero P hP hdiamond F r))
    exact
      (mul_ne_zero hD₄.ne' hnorm)
        (by simpa [D₄] using hcoord)
  have h₀₂ :
      inner ℝ v₀ v₂ = 0 :=
    inner_unitPanelNormals_eq_zero_of_separated
      P hP hdiamond F i k (by omega)
  have h₀₃ :
      inner ℝ v₀ v₃ = 0 :=
    inner_unitPanelNormals_eq_zero_of_separated
      P hP hdiamond F i l (by omega)
  have h₀₄ :
      inner ℝ v₀ v₄ = 0 :=
    inner_unitPanelNormals_eq_zero_of_separated
      P hP hdiamond F i r (by omega)
  have h₁₃ :
      inner ℝ v₁ v₃ = 0 :=
    inner_unitPanelNormals_eq_zero_of_separated
      P hP hdiamond F j l (by omega)
  have h₁₄ :
      inner ℝ v₁ v₄ = 0 :=
    inner_unitPanelNormals_eq_zero_of_separated
      P hP hdiamond F j r (by omega)
  have h₂₄ :
      inner ℝ v₂ v₄ = 0 :=
    inner_unitPanelNormals_eq_zero_of_separated
      P hP hdiamond F k r (by omega)
  have hcontinuant :=
    fiveChain_continuant_pos
      v₀ v₁ v₂ v₃ v₄
      (inner_unitPanelNormal_self P hP hdiamond F i)
      (inner_unitPanelNormal_self P hP hdiamond F j)
      (inner_unitPanelNormal_self P hP hdiamond F k)
      (inner_unitPanelNormal_self P hP hdiamond F l)
      (inner_unitPanelNormal_self P hP hdiamond F r)
      h₀₂ h₀₃ h₀₄ h₁₃ h₁₄ h₂₄
      a b c e rfl rfl rfl rfl hD₄
      (by simpa only [D₃, D₄, w] using hw)
  rw [ha, hb, hc, he] at hcontinuant
  nlinarith

end Submission.SchlafliLongGram
