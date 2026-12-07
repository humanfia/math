import Submission.ChamberReflections
import Submission.ReflectionOrder

noncomputable section

namespace Submission.FundamentalAngle

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

open LeanEval.Geometry.SchlafliClassification
open Submission.AdjacentPanels
open Submission.ChamberReflections
open Submission.CoxeterRelations
open Submission.FlagPanels
open Submission.PanelCartan
open Submission.PanelNormals
open Submission.PanelOrders
open Submission.PanelReflections
open Submission.ReflectionOrder

/-- If a power of a product of two nondegenerate reflections fixes the
first reflecting root, then it is the identity.  The proof decomposes an
arbitrary vector into the two-root plane and the common fixed subspace. -/
private theorem reflectionProduct_pow_eq_one_of_fix_root
    {d : ℕ} {x y : E d}
    (f g : Module.Dual ℝ (E d))
    (hf : f x = 2) (hg : g y = 2)
    (hproduct : f y * g x < 4)
    (hgx : g x ≠ 0) (p : ℕ)
    (hfix :
      ((Module.reflection hf * Module.reflection hg) ^ p) x = x) :
    (Module.reflection hf * Module.reflection hg) ^ p = 1 := by
  let A : ℝ := f y
  let B : ℝ := g x
  let D : ℝ := 4 - A * B
  let u : E d ≃ₗ[ℝ] E d :=
    Module.reflection hf * Module.reflection hg
  let T : E d ≃ₗ[ℝ] E d := u ^ p
  have hTx : T x = x := by
    simpa only [T, u] using hfix
  have hux :
      u x = (A * B - 1) • x + (-B) • y := by
    simp only [u, LinearEquiv.mul_apply,
      Module.reflection_apply, map_sub, map_smul, hf,
      A, B]
    module
  have hcomm : T * u = u * T := by
    dsimp only [T]
    exact pow_mul_comm' u p
  have hTux : T (u x) = u x := by
    calc
      T (u x) = (T * u) x := rfl
      _ = (u * T) x := by rw [hcomm]
      _ = u (T x) := rfl
      _ = u x := by rw [hTx]
  have hTy : T y = y := by
    rw [hux] at hTux
    simp only [map_add, map_smul, hTx] at hTux
    apply smul_right_injective (E d) (neg_ne_zero.mpr hgx)
    exact add_left_cancel hTux
  apply LinearEquiv.ext
  intro z
  let a : ℝ := (2 * f z - A * g z) / D
  let b : ℝ := (2 * g z - B * f z) / D
  let z₀ : E d := z - a • x - b • y
  have hden : 4 - f y * g x ≠ 0 := by
    linarith
  have hfz₀ : f z₀ = 0 := by
    simp only [z₀, map_sub, map_smul, hf, smul_eq_mul]
    dsimp only [a, b, D, A, B]
    field_simp [hden]
    ring
  have hgz₀ : g z₀ = 0 := by
    simp only [z₀, map_sub, map_smul, hg, smul_eq_mul]
    dsimp only [a, b, D, A, B]
    field_simp [hden]
    ring
  have huz₀ : u z₀ = z₀ := by
    simp [u, Module.reflection_apply, hfz₀, hgz₀]
  have hTz₀ : T z₀ = z₀ := by
    have hpow : ∀ n : ℕ, (u ^ n) z₀ = z₀ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ', LinearEquiv.mul_apply, ih, huz₀]
    exact hpow p
  have hz : z = z₀ + a • x + b • y := by
    dsimp only [z₀]
    abel
  change T z = z
  rw [hz]
  simp only [map_add, map_smul, hTz₀, hTx, hTy]

/-- The two alternating reflection words applied to the first simple root
inherit the one-sign coordinate property from the flag chambers. -/
private theorem alternatingRoots_haveSign
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i j : Fin d) (k : ℕ) :
    let x := panelNormal P hP hdiamond F i
    let hf := panelCoroot_apply_self P hP hdiamond F i
    let hg := panelCoroot_apply_self P hP hdiamond F j
    let u := Module.reflection hf * Module.reflection hg
    ((∀ r : Fin d,
        0 ≤
          (panelNormalBasis P hP hdiamond F).repr
            ((u ^ k) x) r) ∨
      (∀ r : Fin d,
        (panelNormalBasis P hP hdiamond F).repr
            ((u ^ k) x) r ≤
          0)) ∧
    ((∀ r : Fin d,
        0 ≤
          (panelNormalBasis P hP hdiamond F).repr
            ((Module.reflection hg * u ^ k) x) r) ∨
      (∀ r : Fin d,
        (panelNormalBasis P hP hdiamond F).repr
            ((Module.reflection hg * u ^ k) x) r ≤
          0)) := by
  dsimp only
  let si := panelGenerator P hP hdiamond F i
  let sj := panelGenerator P hP hdiamond F j
  let Ri :=
    (panelHyperplane P hP hdiamond F i).reflection
  let Rj :=
    (panelHyperplane P hP hdiamond F j).reflection
  let uIso := Ri * Rj
  let f := panelCoroot P hP hdiamond F i
  let g := panelCoroot P hP hdiamond F j
  let hf : f (panelNormal P hP hdiamond F i) = 2 :=
    panelCoroot_apply_self P hP hdiamond F i
  let hg : g (panelNormal P hP hdiamond F j) = 2 :=
    panelCoroot_apply_self P hP hdiamond F j
  let u := Module.reflection hf * Module.reflection hg
  have hu :
      linearIsometryToLinearEquivHom uIso = u := by
    change
      Ri.toLinearEquiv * Rj.toLinearEquiv =
        Module.reflection hf * Module.reflection hg
    rw [show Ri.toLinearEquiv =
        Module.reflection hf by
      exact panelReflection_toLinearEquiv
        P hP hdiamond F i,
      show Rj.toLinearEquiv =
        Module.reflection hg by
      exact panelReflection_toLinearEquiv
        P hP hdiamond F j]
  have hword :
      symmetryLinearHom P ((si * sj) ^ k) =
        uIso ^ k := by
    rw [map_pow, map_mul]
    simp only [si, sj,
      symmetryLinearHom_panelGenerator, uIso, Ri, Rj]
  have hwordJ :
      symmetryLinearHom P (sj * (si * sj) ^ k) =
        Rj * uIso ^ k := by
    rw [map_mul, hword]
    simp only [sj, symmetryLinearHom_panelGenerator]
    rfl
  have hpow :
      linearIsometryToLinearEquivHom (uIso ^ k) =
        u ^ k := by
    rw [map_pow, hu]
  have hpowApply (z : E d) :
      (uIso ^ k) z = (u ^ k) z :=
    LinearEquiv.congr_fun hpow z
  have hwordJLinear :
      linearIsometryToLinearEquivHom
          (Rj * uIso ^ k) =
        Module.reflection hg * u ^ k := by
    rw [map_mul, hpow]
    change
      Rj.toLinearEquiv * u ^ k =
        Module.reflection hg * u ^ k
    rw [show Rj.toLinearEquiv =
        Module.reflection hg by
      exact panelReflection_toLinearEquiv
        P hP hdiamond F j]
  have hwordJApply (z : E d) :
      (Rj * uIso ^ k) z =
        (Module.reflection hg * u ^ k) z :=
    LinearEquiv.congr_fun hwordJLinear z
  constructor
  · have hroot :=
      panelNormalBasis_repr_symmetry_hasSign
        P hP hdiamond F ((si * sj) ^ k) i
    rw [hword] at hroot
    simpa only [hpowApply] using hroot
  · have hroot :=
      panelNormalBasis_repr_symmetry_hasSign
        P hP hdiamond F (sj * (si * sj) ^ k) i
    rw [hwordJ] at hroot
    simpa only [hwordJApply] using hroot

/-- The angle between two adjacent distinguished panel mirrors is the
fundamental angle determined by the exact order of their product. -/
theorem adjacent_panelCartan_product_eq_four_mul_cos_sq
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i.val + 1 = j.val) :
    panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i =
      4 * Real.cos
        (Real.pi /
          panelProductOrder P hP hdiamond F i j) ^ 2 := by
  let m := panelProductOrder P hP hdiamond F i j
  rcases
      exists_panelCartan_product_eq_four_mul_cos_sq
        P hP hdiamond F hij with
    ⟨q, hqpos, hqbound, hproduct⟩
  change 2 * q < m at hqbound
  change
    panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i =
      4 * Real.cos ((q : ℝ) * Real.pi / m) ^ 2 at hproduct
  have hmThree : 3 ≤ m :=
    three_le_panelProductOrder_of_adjacent
      P hP hdiamond F hij
  have hmReal : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hmThree)
  have hqReal : (0 : ℝ) < q := by
    exact_mod_cast hqpos
  have hanglePos :
      0 < (q : ℝ) * Real.pi / m := by
    positivity
  have hangleLt :
      (q : ℝ) * Real.pi / m < Real.pi / 2 := by
    apply (div_lt_iff₀ hmReal).2
    have hqboundReal : (2 : ℝ) * q < m := by
      exact_mod_cast hqbound
    have hmul :=
      mul_lt_mul_of_pos_right hqboundReal Real.pi_pos
    nlinarith
  have hcosPos :
      0 < Real.cos ((q : ℝ) * Real.pi / m) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], hangleLt⟩
  have hproductPos :
      0 <
        panelCartan P hP hdiamond F i j *
          panelCartan P hP hdiamond F j i := by
    rw [hproduct]
    positivity
  have hijne : i ≠ j := by
    intro h
    subst j
    omega
  have hji : j ≠ i := hijne.symm
  have hcartanIJ :
      panelCartan P hP hdiamond F i j < 0 := by
    have hijNonpos :=
      panelCartan_nonpos_of_ne
        P hP hdiamond F hijne
    have hjiNonpos :=
      panelCartan_nonpos_of_ne
        P hP hdiamond F hji
    nlinarith
  have hcartanJI :
      panelCartan P hP hdiamond F j i < 0 := by
    have hijNonpos :=
      panelCartan_nonpos_of_ne
        P hP hdiamond F hijne
    have hjiNonpos :=
      panelCartan_nonpos_of_ne
        P hP hdiamond F hji
    nlinarith
  by_cases hqOne : q = 1
  · subst q
    simpa only [Nat.cast_one, one_mul] using hproduct
  have hqTwo : 2 ≤ q := by omega
  let x := panelNormal P hP hdiamond F i
  let y := panelNormal P hP hdiamond F j
  let f := panelCoroot P hP hdiamond F i
  let g := panelCoroot P hP hdiamond F j
  let hf : f x = 2 :=
    panelCoroot_apply_self P hP hdiamond F i
  let hg : g y = 2 :=
    panelCoroot_apply_self P hP hdiamond F j
  let t : ℝ := f y * g x - 2
  let u : E d ≃ₗ[ℝ] E d :=
    Module.reflection hf * Module.reflection hg
  have hfy :
      f y = panelCartan P hP hdiamond F i j :=
    rfl
  have hgx :
      g x = panelCartan P hP hdiamond F j i :=
    rfl
  have hgxNeg : g x < 0 := by
    simpa only [hgx] using hcartanJI
  have hgxNe : g x ≠ 0 := ne_of_lt hgxNeg
  let θ : ℝ := 2 * (q : ℝ) * Real.pi / m
  have hθPos : 0 < θ := by
    dsimp only [θ]
    positivity
  have hθLtPi : θ < Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ hmReal]
    have hqboundReal : ((2 * q : ℕ) : ℝ) < m := by
      exact_mod_cast hqbound
    push_cast at hqboundReal
    nlinarith [Real.pi_pos]
  have hsinθPos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθPos hθLtPi
  have ht : t = 2 * Real.cos θ := by
    dsimp only [t, θ]
    rw [hfy, hgx, hproduct]
    rw [show
      2 * (q : ℝ) * Real.pi / m =
        2 * ((q : ℝ) * Real.pi / m) by ring,
      Real.cos_two_mul]
    ring
  let k := m / (2 * q)
  have hdenPos : 0 < 2 * q := by positivity
  have hkLower : 2 * q * k ≤ m := by
    simpa only [k] using Nat.mul_div_le m (2 * q)
  have hkUpper : m < 2 * q * (k + 1) := by
    simpa only [k] using
      Nat.lt_mul_div_succ m hdenPos
  have hkPos : 0 < k := by
    by_contra hk
    have hkZero : k = 0 := Nat.eq_zero_of_not_pos hk
    have hmLt : m < 2 * q := by
      simpa [hkZero] using hkUpper
    omega
  have hqDvdM : q ∣ m := by
    by_cases hkEq : 2 * q * k = m
    · refine ⟨2 * k, ?_⟩
      calc
        m = 2 * q * k := hkEq.symm
        _ = q * (2 * k) := by ring
    have hkStrict : 2 * q * k < m := by omega
    have hkθPos : 0 < (k : ℝ) * θ := by positivity
    have hkθLt : (k : ℝ) * θ < Real.pi := by
      dsimp only [θ]
      have hkStrictReal : ((2 * q * k : ℕ) : ℝ) < m := by
        exact_mod_cast hkStrict
      push_cast at hkStrictReal
      rw [show
        (k : ℝ) * (2 * (q : ℝ) * Real.pi / m) =
          (2 * (q : ℝ) * k * Real.pi) / m by ring]
      apply (div_lt_iff₀ hmReal).2
      have hmul :=
        mul_lt_mul_of_pos_right hkStrictReal Real.pi_pos
      nlinarith
    have hsuccθGt :
        Real.pi < ((k + 1 : ℕ) : ℝ) * θ := by
      dsimp only [θ]
      have hkUpperReal :
          (m : ℝ) < ((2 * q * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hkUpper
      push_cast at hkUpperReal
      rw [show
        ((k + 1 : ℕ) : ℝ) *
            (2 * (q : ℝ) * Real.pi / m) =
          (2 * (q : ℝ) * (k + 1) * Real.pi) / m by
        push_cast
        ring]
      apply (lt_div_iff₀ hmReal).2
      have hmul :=
        mul_lt_mul_of_pos_right hkUpperReal Real.pi_pos
      nlinarith
    have hsuccNatUpper :
        2 * q * (k + 1) < 2 * m := by
      calc
        2 * q * (k + 1) =
            2 * q * k + 2 * q := by ring
        _ ≤ m + 2 * q := Nat.add_le_add_right hkLower _
        _ < 2 * m := by omega
    have hsuccθLt :
        ((k + 1 : ℕ) : ℝ) * θ < 2 * Real.pi := by
      dsimp only [θ]
      have hsuccUpperReal :
          ((2 * q * (k + 1) : ℕ) : ℝ) < 2 * m := by
        exact_mod_cast hsuccNatUpper
      push_cast at hsuccUpperReal
      rw [show
        ((k + 1 : ℕ) : ℝ) *
            (2 * (q : ℝ) * Real.pi / m) =
          (2 * (q : ℝ) * (k + 1) * Real.pi) / m by
        push_cast
        ring]
      apply (div_lt_iff₀ hmReal).2
      have hmul :=
        mul_lt_mul_of_pos_right hsuccUpperReal Real.pi_pos
      nlinarith
    have hsinKPos :
        0 < Real.sin ((k : ℝ) * θ) :=
      Real.sin_pos_of_pos_of_lt_pi hkθPos hkθLt
    have hsinSuccNeg :
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) < 0 := by
      have hcomplementPos :
          0 <
            Real.sin
              (2 * Real.pi -
                ((k + 1 : ℕ) : ℝ) * θ) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · linarith
        · linarith
      rw [Real.sin_two_pi_sub] at hcomplementPos
      linarith
    let Sprev : ℝ :=
      (Polynomial.Chebyshev.S ℝ ((k : ℤ) - 1)).eval t
    let Snext : ℝ :=
      (Polynomial.Chebyshev.S ℝ (k : ℤ)).eval t
    have hSprevMul :
        Sprev * Real.sin θ =
          Real.sin ((k : ℝ) * θ) := by
      dsimp only [Sprev]
      rw [ht]
      simp
    have hSnextMul :
        Snext * Real.sin θ =
          Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
      dsimp only [Snext]
      rw [ht]
      simp
    have hSprevPos : 0 < Sprev := by
      apply pos_of_mul_pos_left
      · rw [hSprevMul]
        exact hsinKPos
      · exact hsinθPos.le
    have hSnextNeg : Snext < 0 := by
      rcases mul_neg_iff.mp
          (show Snext * Real.sin θ < 0 by
            rw [hSnextMul]
            exact hsinSuccNeg) with
        h | h
      · exact False.elim (not_lt_of_ge hsinθPos.le h.2)
      · exact h.1
    have hform :=
      Module.reflection_mul_reflection_pow_apply_self
        hf hg k t (by rfl)
    have hformJ :=
      Module.reflection_mul_reflection_mul_reflection_pow_apply_self
        hf hg k t (by rfl)
    have hroots :=
      alternatingRoots_haveSign
        P hP hdiamond F i j k
    change
      ((∀ r : Fin d,
          0 ≤
            (panelNormalBasis P hP hdiamond F).repr
              ((u ^ k) x) r) ∨
        (∀ r : Fin d,
          (panelNormalBasis P hP hdiamond F).repr
              ((u ^ k) x) r ≤ 0)) ∧
      ((∀ r : Fin d,
          0 ≤
            (panelNormalBasis P hP hdiamond F).repr
              ((Module.reflection hg * u ^ k) x) r) ∨
        (∀ r : Fin d,
          (panelNormalBasis P hP hdiamond F).repr
              ((Module.reflection hg * u ^ k) x) r ≤ 0))
        at hroots
    have hsumNonneg : 0 ≤ Snext + Sprev := by
      rcases hroots.1 with hnonneg | hnonpos
      · have hi := hnonneg i
        rw [hform] at hi
        simpa [Snext, Sprev, x, y, hijne,
          ← panelNormalBasis_apply] using hi
      · have hj := hnonpos j
        rw [hform] at hj
        have hcoefficient :
            0 <
              Sprev * -g x := mul_pos hSprevPos (neg_pos.mpr hgxNeg)
        have :
            Sprev * -g x ≤ 0 := by
          simpa [Snext, Sprev, x, y, hijne,
            ← panelNormalBasis_apply] using hj
        exact False.elim (not_lt_of_ge this hcoefficient)
    have hsumNonpos : Snext + Sprev ≤ 0 := by
      rcases hroots.2 with hnonneg | hnonpos
      · have hj := hnonneg j
        rw [hformJ] at hj
        have hcoefficient :
            Snext * -g x < 0 :=
          mul_neg_of_neg_of_pos hSnextNeg (neg_pos.mpr hgxNeg)
        have :
            0 ≤ Snext * -g x := by
          simpa [Snext, Sprev, x, y, hijne,
            ← panelNormalBasis_apply] using hj
        exact False.elim (not_lt_of_ge this hcoefficient)
      · have hi := hnonpos i
        rw [hformJ] at hi
        simpa [Snext, Sprev, x, y, hijne,
          ← panelNormalBasis_apply] using hi
    have hsumZero : Snext + Sprev = 0 :=
      le_antisymm hsumNonpos hsumNonneg
    have hsinSum :
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) +
            Real.sin ((k : ℝ) * θ) =
          0 := by
      calc
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) +
              Real.sin ((k : ℝ) * θ) =
            Snext * Real.sin θ +
              Sprev * Real.sin θ := by
          rw [hSnextMul, hSprevMul]
        _ = 0 := by rw [← add_mul, hsumZero, zero_mul]
    rw [Real.sin_add_sin] at hsinSum
    have hcosHalfPos :
        0 < Real.cos
          ((((k + 1 : ℕ) : ℝ) * θ -
            (k : ℝ) * θ) / 2) := by
      apply Real.cos_pos_of_mem_Ioo
      have hhalf :
          (((k + 1 : ℕ) : ℝ) * θ -
              (k : ℝ) * θ) / 2 =
            θ / 2 := by
        push_cast
        ring
      rw [hhalf]
      constructor <;> linarith [Real.pi_pos]
    have hsinMid :
        Real.sin
            ((((k + 1 : ℕ) : ℝ) * θ +
              (k : ℝ) * θ) / 2) =
          0 := by
      have hleft :
          2 * Real.sin
              ((((k + 1 : ℕ) : ℝ) * θ +
                (k : ℝ) * θ) / 2) = 0 :=
        (mul_eq_zero.mp hsinSum).resolve_right hcosHalfPos.ne'
      nlinarith
    let mid : ℝ :=
      (((k + 1 : ℕ) : ℝ) * θ +
        (k : ℝ) * θ) / 2
    have hmidPos : 0 < mid := by
      dsimp only [mid]
      positivity
    have hmidLt : mid < 2 * Real.pi := by
      dsimp only [mid]
      linarith
    rcases Real.sin_eq_zero_iff.mp
        (by simpa only [mid] using hsinMid) with
      ⟨z, hz⟩
    have hzPosReal : (0 : ℝ) < z := by
      have hzMulPos :
          0 < (z : ℝ) * Real.pi := by
        rw [hz]
        exact hmidPos
      nlinarith [Real.pi_pos]
    have hzLtReal : (z : ℝ) < 2 := by
      have hzMulLt :
          (z : ℝ) * Real.pi < 2 * Real.pi := by
        rw [hz]
        exact hmidLt
      nlinarith [hzMulLt, Real.pi_pos]
    have hzEq : z = 1 := by
      have hzPos : (0 : ℤ) < z := by exact_mod_cast hzPosReal
      have hzLt : z < (2 : ℤ) := by exact_mod_cast hzLtReal
      omega
    subst z
    have hmidEq : mid = Real.pi := by
      dsimp only [mid]
      simpa using hz.symm
    have hscaled :
        (((2 * k + 1) * q : ℕ) : ℝ) * Real.pi =
          (m : ℝ) * Real.pi := by
      calc
        (((2 * k + 1) * q : ℕ) : ℝ) * Real.pi =
            (m : ℝ) * mid := by
          dsimp only [mid, θ]
          push_cast
          field_simp [hmReal.ne']
          ring
        _ = (m : ℝ) * Real.pi := by rw [hmidEq]
    have hcast :
        (((2 * k + 1) * q : ℕ) : ℝ) = (m : ℝ) :=
      (mul_right_cancel₀ Real.pi_ne_zero hscaled)
    have hnat : (2 * k + 1) * q = m := by
      exact_mod_cast hcast
    refine ⟨2 * k + 1, ?_⟩
    simpa [Nat.mul_comm] using hnat.symm
  rcases hqDvdM with ⟨p, hpEq⟩
  have hpEq' : m = q * p := hpEq
  have hpThree : 3 ≤ p := by
    by_contra hp
    have hpLe : p ≤ 2 := by omega
    have hqBoundProduct : 2 * q < q * p := by
      simpa only [hpEq'] using hqbound
    have hqBoundReal :
        (2 : ℝ) * (q : ℝ) < (q : ℝ) * (p : ℝ) := by
      exact_mod_cast hqBoundProduct
    have hqPosReal' : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast hqpos
    have hpLeReal : (p : ℝ) ≤ 2 := by
      exact_mod_cast hpLe
    nlinarith
  have hpReal : (0 : ℝ) < p := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hpThree)
  have hangleP :
      (q : ℝ) * Real.pi / m =
        Real.pi / p := by
    rw [hpEq']
    push_cast
    field_simp [hqReal.ne', hpReal.ne']
  have htP :
      t = 2 * Real.cos (2 * Real.pi / p) := by
    dsimp only [t]
    rw [hfy, hgx, hproduct, hangleP]
    rw [show
      2 * Real.pi / (p : ℝ) =
        2 * (Real.pi / p) by ring,
      Real.cos_two_mul]
    ring
  let θp : ℝ := 2 * Real.pi / p
  have hθpPos : 0 < θp := by
    dsimp only [θp]
    positivity
  have hθpLt : θp < Real.pi := by
    dsimp only [θp]
    rw [div_lt_iff₀ hpReal]
    have hpThreeReal : (3 : ℝ) ≤ p := by
      exact_mod_cast hpThree
    nlinarith [Real.pi_pos]
  have hsinθp : Real.sin θp ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθpPos hθpLt).ne'
  have hSpred :
      (Polynomial.Chebyshev.S ℝ ((p : ℤ) - 1)).eval t =
        0 := by
    apply (mul_right_cancel₀ hsinθp)
    rw [htP]
    have htrig :=
      Polynomial.Chebyshev.S_two_mul_real_cos
        θp ((p : ℤ) - 1)
    rw [show 2 * Real.cos (2 * Real.pi / p) =
        2 * Real.cos θp by rfl]
    rw [htrig]
    have hangle :
        (((((p : ℤ) - 1 : ℤ) : ℝ) + 1) * θp) =
          2 * Real.pi := by
      dsimp only [θp]
      push_cast
      field_simp [hpReal.ne']
      ring
    rw [hangle, Real.sin_two_pi]
    simp
  have hSp :
      (Polynomial.Chebyshev.S ℝ (p : ℤ)).eval t =
        1 := by
    apply (mul_right_cancel₀ hsinθp)
    rw [htP]
    have htrig :=
      Polynomial.Chebyshev.S_two_mul_real_cos
        θp (p : ℤ)
    rw [show 2 * Real.cos (2 * Real.pi / p) =
        2 * Real.cos θp by rfl]
    rw [htrig]
    have hangle :
        ((((p : ℤ) : ℝ) + 1) * θp) =
          θp + 2 * Real.pi := by
      dsimp only [θp]
      push_cast
      field_simp [hpReal.ne']
      ring
    rw [hangle, Real.sin_add_two_pi]
    simp
  have hfix : (u ^ p) x = x := by
    have hformula :=
      Module.reflection_mul_reflection_pow_apply_self
        hf hg p t (by rfl)
    rw [hSp, hSpred] at hformula
    simpa only [u, add_zero, one_smul, zero_mul,
      zero_smul] using hformula
  have hcartanProductLt :
      f y * g x < 4 := by
    rw [hfy, hgx]
    exact panelCartan_mul_swap_lt_four
      P hP hdiamond F hijne
  have hpow :
      u ^ p = 1 :=
    reflectionProduct_pow_eq_one_of_fix_root
      f g hf hg hcartanProductLt hgxNe p hfix
  have huOrder : orderOf u = m := by
    exact modulePanelReflections_orderOf
      P hP hdiamond F i j
  have hmLeP : m ≤ p := by
    rw [← huOrder]
    exact orderOf_le_of_pow_eq_one
      (lt_of_lt_of_le (by norm_num : 0 < 3) hpThree)
      hpow
  have hpLtM : p < m := by
    rw [hpEq']
    have hqOneLt : 1 < q := by omega
    have hpPos : 0 < p := by omega
    simpa using (Nat.mul_lt_mul_right hpPos).2 hqOneLt
  omega

end Submission.FundamentalAngle
