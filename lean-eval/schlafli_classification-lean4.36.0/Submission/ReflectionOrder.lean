import Submission.AdjacentPanels
import Submission.PanelCartan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

noncomputable section

namespace Submission.ReflectionOrder

open LeanEval.Geometry.SchlafliClassification
open Submission.AdjacentPanels
open Submission.FlagPanels
open Submission.PanelCartan
open Submission.PanelNormals
open Submission.PanelOrders
open Submission.PanelReflections
open Submission.CoxeterRelations

/-- A real zero of `S_(m-1)` is twice the cosine of a strictly interior
integral multiple of `π / m`. -/
theorem eq_two_mul_cos_of_chebyshevS_pred_eq_zero
    {m : ℕ} (hm : 2 ≤ m) {t : ℝ}
    (ht :
      (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).eval t = 0) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧
      t = 2 * Real.cos ((r : ℝ) * Real.pi / m) := by
  have hindex :
      (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by
    omega
  rw [hindex, Polynomial.Chebyshev.S_eq_U_comp_half_mul_X,
    Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at ht
  have hinvTwo : (⅟(2 : ℝ)) = 1 / 2 := by
    norm_num
  rw [hinvTwo] at ht
  have hroot :
      t / 2 ∈
        (Polynomial.Chebyshev.U ℝ (m - 1 : ℕ)).roots := by
    apply (Polynomial.mem_roots
      (Polynomial.Chebyshev.U_ne_zero ℝ (m - 1 : ℕ)
        (by omega))).2
    simpa [div_eq_mul_inv, mul_comm] using ht
  rw [Polynomial.Chebyshev.roots_U_real,
    Finset.mem_val] at hroot
  have hmem :
      t / 2 ∈
        (Finset.range (m - 1)).image
          (fun k : ℕ =>
            Real.cos
              (((k + 1 : ℕ) : ℝ) * Real.pi /
                ((m - 1 : ℕ) + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hroot
  rcases Finset.mem_image.mp hmem with ⟨k, hk, hkt⟩
  have hklt : k < m - 1 :=
    Finset.mem_range.mp hk
  refine ⟨k + 1, by omega, by omega, ?_⟩
  have hmcast :
      ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
  rw [hmcast] at hkt
  linarith

/-- For two adjacent distinguished panels, the Chebyshev coefficient in
the reflection-product formula vanishes at the product order. -/
theorem chebyshevS_pred_panelCartan_sub_two_eq_zero {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val) :
    (Polynomial.Chebyshev.S ℝ
        ((panelProductOrder P hP hdiamond F i j : ℤ) - 1)).eval
          (panelCartan P hP hdiamond F i j *
              panelCartan P hP hdiamond F j i - 2) =
      0 := by
  let x := panelNormal P hP hdiamond F i
  let y := panelNormal P hP hdiamond F j
  let f := panelCoroot P hP hdiamond F i
  let g := panelCoroot P hP hdiamond F j
  let hf : f x = 2 :=
    panelCoroot_apply_self P hP hdiamond F i
  let hg : g y = 2 :=
    panelCoroot_apply_self P hP hdiamond F j
  let u : E d ≃ₗ[ℝ] E d :=
    Module.reflection hf * Module.reflection hg
  let m := panelProductOrder P hP hdiamond F i j
  have hijne : i ≠ j := by
    intro h
    subst j
    omega
  have hgx_ne : g x ≠ 0 := by
    intro hgx
    have hinner : inner ℝ y x = 0 := by
      have hfactor :
          2 / ‖y‖ ^ 2 ≠ 0 := by
        apply div_ne_zero
        · norm_num
        · exact pow_ne_zero 2
            (norm_ne_zero_iff.mpr
              (panelNormal_ne_zero P hP hdiamond F j))
      exact (mul_eq_zero.mp (by
        simpa [g, x, y] using hgx)).resolve_left hfactor
    have hfy : f y = 0 := by
      rw [show f y =
          (2 / ‖x‖ ^ 2) * inner ℝ x y by
        simp [f, x, y, panelCoroot_apply]]
      rw [real_inner_comm, hinner, mul_zero]
    have hcomm :
        Module.reflection hf * Module.reflection hg =
          Module.reflection hg * Module.reflection hf := by
      apply LinearEquiv.ext
      intro z
      simp only [LinearEquiv.mul_apply, Module.reflection_apply,
        map_sub, map_smul, hgx, hfy]
      module
    have hrf :
        Module.reflection hf * Module.reflection hf = 1 := by
      apply LinearEquiv.ext
      intro z
      change
        Module.reflection hf (Module.reflection hf z) = z
      exact Module.involutive_reflection hf z
    have hrg :
        Module.reflection hg * Module.reflection hg = 1 := by
      apply LinearEquiv.ext
      intro z
      change
        Module.reflection hg (Module.reflection hg z) = z
      exact Module.involutive_reflection hg z
    have hu_sq : u ^ 2 = 1 := by
      change
        (Module.reflection hf * Module.reflection hg) ^ 2 = 1
      rw [pow_two]
      calc
        (Module.reflection hf * Module.reflection hg) *
              (Module.reflection hf * Module.reflection hg) =
            Module.reflection hf *
              (Module.reflection hg * Module.reflection hf) *
                Module.reflection hg := by
                  simp only [mul_assoc]
        _ = Module.reflection hf *
              (Module.reflection hf * Module.reflection hg) *
                Module.reflection hg := by
                  rw [hcomm]
        _ = (Module.reflection hf * Module.reflection hf) *
              (Module.reflection hg * Module.reflection hg) := by
                simp only [mul_assoc]
        _ = 1 := by rw [hrf, hrg, one_mul]
    have hu_order_le : orderOf u ≤ 2 :=
      orderOf_le_of_pow_eq_one (by norm_num) hu_sq
    have hm_order :
        orderOf u = m := by
      exact modulePanelReflections_orderOf
        P hP hdiamond F i j
    have hm_three : 3 ≤ m :=
      three_le_panelProductOrder_of_adjacent
        P hP hdiamond F hij
    omega
  have hu_order :
      orderOf u = m := by
    exact modulePanelReflections_orderOf
      P hP hdiamond F i j
  have hu_pow : u ^ m = 1 := by
    rw [← hu_order]
    exact pow_orderOf_eq_one u
  have hformula :=
    Module.reflection_mul_reflection_pow_apply_self
      hf hg m
        (f y * g x - 2)
        (by rfl)
  rw [show Module.reflection hf * Module.reflection hg = u by rfl,
    hu_pow] at hformula
  change x = _ at hformula
  let b := panelNormalBasis P hP hdiamond F
  have hx : x = b i := by
    simp only [x, b, panelNormalBasis_apply]
  have hy : y = b j := by
    simp only [y, b, panelNormalBasis_apply]
  have hxj : b.repr x j = 0 := by
    rw [hx, Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne hijne.symm
  have hyj : b.repr y j = 1 := by
    rw [hy, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hcoordinate :=
    congrArg (fun z : E d => b.repr z j) hformula
  have hcoefficient :
      (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).eval
          (f y * g x - 2) *
            -g x =
        0 := by
    simp only [map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, hxj, hyj, smul_eq_mul,
      mul_zero, mul_one, zero_add] at hcoordinate
    exact hcoordinate.symm
  have hchebyshev :
      (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).eval
          (f y * g x - 2) =
        0 :=
    (mul_eq_zero.mp hcoefficient).resolve_right
      (neg_ne_zero.mpr hgx_ne)
  simpa [m, f, g, x, y, panelCartan] using hchebyshev

/-- At the same reflection-product order, the next Chebyshev coefficient
equals one.  Together with the preceding vanishing result, this records both
basis coordinates of the identity action on the first panel normal. -/
theorem chebyshevS_panelCartan_sub_two_eq_one {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val) :
    (Polynomial.Chebyshev.S ℝ
        (panelProductOrder P hP hdiamond F i j : ℤ)).eval
          (panelCartan P hP hdiamond F i j *
              panelCartan P hP hdiamond F j i - 2) =
      1 := by
  let x := panelNormal P hP hdiamond F i
  let y := panelNormal P hP hdiamond F j
  let f := panelCoroot P hP hdiamond F i
  let g := panelCoroot P hP hdiamond F j
  let hf : f x = 2 :=
    panelCoroot_apply_self P hP hdiamond F i
  let hg : g y = 2 :=
    panelCoroot_apply_self P hP hdiamond F j
  let u : E d ≃ₗ[ℝ] E d :=
    Module.reflection hf * Module.reflection hg
  let m := panelProductOrder P hP hdiamond F i j
  have hijne : i ≠ j := by
    intro h
    subst j
    omega
  have hu_order :
      orderOf u = m := by
    exact modulePanelReflections_orderOf
      P hP hdiamond F i j
  have hu_pow : u ^ m = 1 := by
    rw [← hu_order]
    exact pow_orderOf_eq_one u
  have hformula :=
    Module.reflection_mul_reflection_pow_apply_self
      hf hg m
        (f y * g x - 2)
        (by rfl)
  rw [show Module.reflection hf * Module.reflection hg = u by rfl,
    hu_pow] at hformula
  change x = _ at hformula
  let b := panelNormalBasis P hP hdiamond F
  have hx : x = b i := by
    simp only [x, b, panelNormalBasis_apply]
  have hy : y = b j := by
    simp only [y, b, panelNormalBasis_apply]
  have hxi : b.repr x i = 1 := by
    rw [hx, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hyi : b.repr y i = 0 := by
    rw [hy, Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne hijne
  have hcoordinate :=
    congrArg (fun z : E d => b.repr z i) hformula
  have hpred :
      (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).eval
          (f y * g x - 2) =
        0 := by
    simpa [m, f, g, x, y, panelCartan] using
      chebyshevS_pred_panelCartan_sub_two_eq_zero
        P hP hdiamond F hij
  have hnext :
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval
          (f y * g x - 2) =
        1 := by
    simp only [map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, hxi, hyi, hpred, smul_eq_mul,
      add_zero, mul_one, zero_mul, mul_zero] at hcoordinate
    exact hcoordinate.symm
  simpa [m, f, g, x, y, panelCartan] using hnext

/-- Consequently, an adjacent Cartan product lies at one of the explicit
trigonometric values allowed by its finite reflection-product order. -/
theorem exists_panelCartan_product_eq_two_add_two_mul_cos {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val) :
    ∃ r : ℕ,
      0 < r ∧
      r < panelProductOrder P hP hdiamond F i j ∧
      panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i =
        2 + 2 * Real.cos
          ((r : ℝ) * Real.pi /
            panelProductOrder P hP hdiamond F i j) := by
  let m := panelProductOrder P hP hdiamond F i j
  have hm : 2 ≤ m := by
    exact (by
      have := three_le_panelProductOrder_of_adjacent
        P hP hdiamond F hij
      omega)
  rcases eq_two_mul_cos_of_chebyshevS_pred_eq_zero hm
      (chebyshevS_pred_panelCartan_sub_two_eq_zero
        P hP hdiamond F hij) with
    ⟨r, hrpos, hrlt, hr⟩
  refine ⟨r, hrpos, hrlt, ?_⟩
  dsimp only [m] at hrlt hr
  linarith

/-- The root index in the trigonometric Cartan-product description is even.
This is the additional restriction supplied by the second basis coordinate
of the identity reflection product. -/
theorem exists_even_panelCartan_product_eq_two_add_two_mul_cos {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val) :
    ∃ r : ℕ,
      0 < r ∧
      r < panelProductOrder P hP hdiamond F i j ∧
      Even r ∧
      panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i =
        2 + 2 * Real.cos
          ((r : ℝ) * Real.pi /
            panelProductOrder P hP hdiamond F i j) := by
  let m := panelProductOrder P hP hdiamond F i j
  have hm : 2 ≤ m := by
    have := three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hij
    omega
  have hpred :=
    chebyshevS_pred_panelCartan_sub_two_eq_zero
      P hP hdiamond F hij
  rcases eq_two_mul_cos_of_chebyshevS_pred_eq_zero hm hpred with
    ⟨r, hrpos, hrlt, hr⟩
  let θ : ℝ := (r : ℝ) * Real.pi / m
  have hmreal : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) hm)
  have hθpos : 0 < θ := by
    dsimp only [θ]
    positivity
  have hθlt : θ < Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ hmreal]
    have hrreal : (r : ℝ) < m := by
      exact_mod_cast hrlt
    nlinarith [Real.pi_pos]
  have hsinθ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hnext :
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval
          (2 * Real.cos θ) =
        1 := by
    rw [← hr]
    simpa [m] using
      chebyshevS_panelCartan_sub_two_eq_one
        P hP hdiamond F hij
  have htrig :=
    Polynomial.Chebyshev.S_two_mul_real_cos θ (m : ℤ)
  rw [hnext, one_mul] at htrig
  have hangle :
      (((m : ℤ) : ℝ) + 1) * θ =
        θ + (r : ℝ) * Real.pi := by
    dsimp only [θ]
    rw [Int.cast_natCast]
    field_simp [ne_of_gt hmreal]
    ring
  rw [hangle, Real.sin_add_nat_mul_pi] at htrig
  have hpow : (-1 : ℝ) ^ r = 1 := by
    nlinarith
  have hreven : Even r :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp hpow
  refine ⟨r, hrpos, hrlt, hreven, ?_⟩
  dsimp only [m] at hrlt hr ⊢
  linarith

/-- Equivalently, the adjacent Cartan product is four times the square of
the cosine of an integral submultiple of `π`. -/
theorem exists_panelCartan_product_eq_four_mul_cos_sq {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val) :
    ∃ q : ℕ,
      0 < q ∧
      2 * q < panelProductOrder P hP hdiamond F i j ∧
      panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i =
        4 * Real.cos
          ((q : ℝ) * Real.pi /
            panelProductOrder P hP hdiamond F i j) ^ 2 := by
  rcases
      exists_even_panelCartan_product_eq_two_add_two_mul_cos
        P hP hdiamond F hij with
    ⟨r, hrpos, hrlt, ⟨q, hq⟩, hproduct⟩
  subst r
  refine ⟨q, by omega, by omega, ?_⟩
  calc
    panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i =
        2 + 2 * Real.cos
          ((((q + q : ℕ) : ℝ) * Real.pi) /
            panelProductOrder P hP hdiamond F i j) :=
      hproduct
    _ = 4 * Real.cos
          ((q : ℝ) * Real.pi /
            panelProductOrder P hP hdiamond F i j) ^ 2 := by
      rw [show
        (((q + q : ℕ) : ℝ) * Real.pi) /
              panelProductOrder P hP hdiamond F i j =
            2 * ((q : ℝ) * Real.pi /
              panelProductOrder P hP hdiamond F i j) by
        push_cast
        ring]
      rw [Real.cos_two_mul]
      ring

end Submission.ReflectionOrder
