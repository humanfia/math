import Mathlib

namespace Submission.Obl.P5s__shift_constant.Core

open Real

/-- The IMO 2026 P5 condition, squared, for a function `F : ℝ → ℝ` that is positive on
    `x > 0`: for all `x, y > 0`,
    `4 x (F y) ≤ (F x + y)^2 ≤ 2 x^2 + 2 (F y)^2`. -/
def AdmF (F : ℝ → ℝ) : Prop :=
  (∀ x, 0 < x → 0 < F x) ∧
  (∀ x y, 0 < x → 0 < y → 4 * x * F y ≤ (F x + y) ^ 2 ∧ (F x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * (F y) ^ 2)

/-- The difference `F x - x`. -/
def dF (G : ℝ → ℝ) (x : ℝ) : ℝ := G x - x

variable {F : ℝ → ℝ}

/-- Positivity of F on the positive reals. -/
theorem hFpos (hF : AdmF F) (x : ℝ) (hx : 0 < x) : 0 < F x := hF.1 x hx

/-- The two squared inequalities. -/
theorem hL (hF : AdmF F) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 4 * x * F y ≤ (F x + y) ^ 2 :=
  (hF.2 x y hx hy).1
theorem hU (hF : AdmF F) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (F x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * (F y) ^ 2 := (hF.2 x y hx hy).2

/-- Functional equation: `F (F y) = 2 F y - y` for `y > 0`.
    At `(x, y) = (F y, y)` the two bounds coincide:
    `4 (F y)^2 ≤ (F (F y) + y)^2 ≤ 4 (F y)^2`. -/
theorem hFE (hF : AdmF F) (y : ℝ) (hy : 0 < y) : F (F y) = 2 * F y - y := by
  have hyF : 0 < F y := hFpos hF y hy
  have hyFF : 0 < F (F y) := hFpos hF (F y) hyF
  have hA : (2 * F y) ^ 2 ≤ (F (F y) + y) ^ 2 := by
    calc (2 * F y) ^ 2 = 4 * (F y) * (F y) := by ring
      _ ≤ (F (F y) + y) ^ 2 := hL hF (F y) y hyF hy
  have hB : (F (F y) + y) ^ 2 ≤ (2 * F y) ^ 2 := by
    calc (F (F y) + y) ^ 2 ≤ 2 * (F y) ^ 2 + 2 * (F y) ^ 2 := hU hF (F y) y hyF hy
      _ = (2 * F y) ^ 2 := by ring
  have hsum : 0 < (F (F y) + y) + 2 * F y := by linarith [hyFF, hy]
  have hdiff : (F (F y) + y) - 2 * F y = 0 := by
    have hprod : ((F (F y) + y) - 2 * F y) * ((F (F y) + y) + 2 * F y) = 0 := by
      nlinarith [hA, hB]
    rcases mul_eq_zero.mp hprod with (hX | hY)
    · exact hX
    · exact False.elim (ne_of_gt hsum hY)
  linarith

/-- `dF F ∘ F = dF F` (on the positive reals). -/
theorem hdF_F (hF : AdmF F) (y : ℝ) (hy : 0 < y) : dF F (F y) = dF F y := by
  have hFEy : F (F y) = 2 * F y - y := hFE hF y hy
  calc dF F (F y) = F (F y) - F y := by simp [dF]
    _ = 2 * F y - y - F y := by rw [hFEy]
    _ = F y - y := by ring
    _ = dF F y := by simp [dF]

/-- The k-th forward iterate stays positive. -/
theorem hIter_pos (hF : AdmF F) (y : ℝ) (hy : 0 < y) (k : ℕ) : 0 < F^[k] y := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    simp [Function.iterate_succ_apply']
    exact hFpos hF (F^[k] y) ih

/-- `dF F` is constant along forward orbits. -/
theorem hdF_iter (hF : AdmF F) (y : ℝ) (hy : 0 < y) (k : ℕ) : dF F (F^[k] y) = dF F y := by
  induction k with
  | zero => simp [Function.iterate_zero]
  | succ k ih =>
    calc dF F (F^[k.succ] y) = dF F (F (F^[k] y)) := by simp [Function.iterate_succ_apply']
      _ = dF F (F^[k] y) := hdF_F hF (F^[k] y) (hIter_pos hF y hy k)
      _ = dF F y := ih

/-- The k-th forward iterate: `F^[k] y = y + k * dF F y`. -/
theorem hIter (hF : AdmF F) (y : ℝ) (hy : 0 < y) (k : ℕ) : F^[k] y = y + (k : ℝ) * dF F y := by
  induction k with
  | zero => simp [Function.iterate_zero]
  | succ k ih =>
    calc F^[k.succ] y = F (F^[k] y) := by simp [Function.iterate_succ_apply']
      _ = F^[k] y + dF F (F^[k] y) := by simp [dF]
      _ = F^[k] y + dF F y := by rw [hdF_iter hF y hy k]
      _ = (y + (k : ℝ) * dF F y) + dF F y := by rw [ih]
      _ = y + ((k.succ : ℝ)) * dF F y := by rw [Nat.cast_succ]; ring

/-- `dF F y ≥ 0` for `y > 0`: the forward orbit `y + k dF F y` must stay positive for all `k`. -/
theorem hdF_nonneg (hF : AdmF F) (y : ℝ) (hy : 0 < y) : 0 ≤ dF F y := by
  by_contra h
  push Not at h
  have hneg : dF F y < 0 := h
  have habs_pos : 0 < |dF F y| := by
    rw [abs_of_neg hneg]
    linarith
  have habs_nz : |dF F y| ≠ 0 := ne_of_gt habs_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (y / |dF F y|)
  have hka : (k : ℝ) * |dF F y| > y := by
    calc (k : ℝ) * |dF F y| > (y / |dF F y|) * |dF F y| := by gcongr
      _ = y := by field_simp [habs_nz]
  have hneg_orbit : y + (k : ℝ) * dF F y < 0 := by
    have : dF F y = -|dF F y| := by
      rw [abs_of_neg hneg]
      ring
    rw [this]
    linarith [hka]
  have hpos_orbit : 0 < F^[k] y := hIter_pos hF y hy k
  have hFE_orbit : F^[k] y = y + (k : ℝ) * dF F y := hIter hF y hy k
  rw [hFE_orbit] at hpos_orbit
  linarith [hneg_orbit]

/-- Key bound: `|dF F x - dF F y| ≤ (x - F y)^2 / (x + y + F x + F y)`.
    `(F x + y)^2` is squeezed between `4 x (F y)` and `2 x^2 + 2 (F y)^2`, whose average is
    `(x + F y)^2`; and `(F x + y)^2 - (x + F y)^2 = (dF F x - dF F y) * (x + y + F x + F y)`. -/
theorem hbound (hF : AdmF F) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    |dF F x - dF F y| ≤ (x - F y) ^ 2 / (x + y + F x + F y) := by
  have hxpos : 0 < F x := hFpos hF x hx
  have hypos : 0 < F y := hFpos hF y hy
  -- (x + F y)^2 is the average of the two bounds on (F x + y)^2
  have havg : (x + F y) ^ 2 = (4 * x * F y + 2 * x ^ 2 + 2 * (F y) ^ 2) / 2 := by ring
  have hSlo : 4 * x * F y ≤ (F x + y) ^ 2 := hL hF x y hx hy
  have hShi : (F x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * (F y) ^ 2 := hU hF x y hx hy
  -- |(F x + y)^2 - (x + F y)^2| ≤ (x - F y)^2
  have hdiff_sq : |(F x + y) ^ 2 - (x + F y) ^ 2| ≤ (x - F y) ^ 2 := by
    have hU_L : (F x + y) ^ 2 - (x + F y) ^ 2 ≤ (2 * x ^ 2 + 2 * (F y) ^ 2 - 4 * x * F y) / 2 := by
      calc (F x + y) ^ 2 - (x + F y) ^ 2 ≤ (2 * x ^ 2 + 2 * (F y) ^ 2) - (x + F y) ^ 2 := by
            gcongr
          _ = (2 * x ^ 2 + 2 * (F y) ^ 2 - 4 * x * F y) / 2 := by
            rw [havg]; ring
    have hL_U : (x + F y) ^ 2 - (F x + y) ^ 2 ≤ (2 * x ^ 2 + 2 * (F y) ^ 2 - 4 * x * F y) / 2 := by
      calc (x + F y) ^ 2 - (F x + y) ^ 2 ≤ (x + F y) ^ 2 - 4 * x * F y := by gcongr
        _ = (2 * x ^ 2 + 2 * (F y) ^ 2 - 4 * x * F y) / 2 := by
          rw [havg]; ring
    have hgap' : (2 * x ^ 2 + 2 * (F y) ^ 2 - 4 * x * F y) / 2 = (x - F y) ^ 2 := by
      have : 2 * x ^ 2 + 2 * (F y) ^ 2 - 4 * x * F y = 2 * (x - F y) ^ 2 := by ring
      rw [this]; ring
    have h1 : (F x + y) ^ 2 - (x + F y) ^ 2 ≤ (x - F y) ^ 2 := by
      calc (F x + y) ^ 2 - (x + F y) ^ 2 ≤ (2 * x ^ 2 + 2 * (F y) ^ 2 - 4 * x * F y) / 2 := hU_L
        _ = (x - F y) ^ 2 := hgap'
    have h2 : (x + F y) ^ 2 - (F x + y) ^ 2 ≤ (x - F y) ^ 2 := by
      calc (x + F y) ^ 2 - (F x + y) ^ 2 ≤ (2 * x ^ 2 + 2 * (F y) ^ 2 - 4 * x * F y) / 2 := hL_U
        _ = (x - F y) ^ 2 := hgap'
    rw [abs_le]
    constructor <;> nlinarith [h1, h2]
  -- factor the difference of squares
  have hfactor : (F x + y) ^ 2 - (x + F y) ^ 2 = (dF F x - dF F y) * (x + y + F x + F y) := by
    calc (F x + y) ^ 2 - (x + F y) ^ 2 =
          ((F x + y) - (x + F y)) * ((F x + y) + (x + F y)) := by ring
      _ = (dF F x - dF F y) * (x + y + F x + F y) := by
        have h1 : (F x + y) - (x + F y) = dF F x - dF F y := by
          simp [dF]; ring
        have h2 : (F x + y) + (x + F y) = x + y + F x + F y := by ring
        rw [h1, h2]
  have hden : 0 < x + y + F x + F y := by linarith [hx, hy, hxpos, hypos]
  have habs : |(dF F x - dF F y) * (x + y + F x + F y)| ≤ (x - F y) ^ 2 := by
    calc |(dF F x - dF F y) * (x + y + F x + F y)| = |(F x + y) ^ 2 - (x + F y) ^ 2| := by
          rw [← hfactor]
      _ ≤ (x - F y) ^ 2 := hdiff_sq
  have habs_mul : |dF F x - dF F y| * (x + y + F x + F y) ≤ (x - F y) ^ 2 := by
    calc |dF F x - dF F y| * (x + y + F x + F y) = |(dF F x - dF F y) * (x + y + F x + F y)| := by
          rw [abs_mul, abs_of_pos hden]
      _ ≤ (x - F y) ^ 2 := habs
  have hdiv : |dF F x - dF F y| ≤ (x - F y) ^ 2 / (x + y + F x + F y) := by
    calc |dF F x - dF F y| = (|dF F x - dF F y| * (x + y + F x + F y)) / (x + y + F x + F y) := by
          field_simp [hden.ne']
      _ ≤ (x - F y) ^ 2 / (x + y + F x + F y) := by gcongr
  exact hdiv

/-- All positive `dF F`-values are equal to a common value. -/
theorem hcommon_step (hF : AdmF F) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hcx : 0 < dF F x) (hcy : 0 < dF F y) : dF F x = dF F y := by
  by_contra hne
  have hne' : dF F x ≠ dF F y := hne
  let c := dF F x
  let c' := dF F y
  have hcc : 0 < c := hcx
  have hcc' : 0 < c' := hcy
  have hnecc : c ≠ c' := by
    intro heq
    exact hne' heq
  have habs : 0 < |c - c'| := by
    rw [abs_pos]
    intro heq
    have : c = c' := by linarith
    exact hnecc this
  -- choose n so that v := y + n c' satisfies v + c' > x and 2 v + c + c' > c^2 / |c - c'|
  let M1 := (x - y - c') / c'
  let M2 := (c ^ 2 / |c - c'| - 2 * y - c - c') / (2 * c')
  have hM1 : M1 = (x - y - c') / c' := rfl
  have hM2 : M2 = (c ^ 2 / |c - c'| - 2 * y - c - c') / (2 * c') := rfl
  let M := max M1 (max M2 0)
  obtain ⟨n, hn⟩ := exists_nat_gt M
  let v := y + (n : ℝ) * c'
  have hv : 0 < v := by
    have : 0 ≤ y := by linarith [hy]
    have : 0 ≤ (n : ℝ) * c' := by apply mul_nonneg; norm_num; exact le_of_lt hcc'
    linarith
  -- v + c' > x
  have hvx : v + c' > x := by
    have hnc' : (n : ℝ) * c' > x - y - c' := by
      have hn1 : (n : ℝ) > M1 := by
        calc (n : ℝ) > M := hn
          _ = max M1 (max M2 0) := by rfl
          _ ≥ M1 := le_max_left M1 _
      calc (n : ℝ) * c' > M1 * c' := by gcongr
        _ = ((x - y - c') / c') * c' := by rw [hM1]
        _ = x - y - c' := by field_simp [hcc']
    calc v + c' = y + (n : ℝ) * c' + c' := by rfl
      _ > y + (x - y - c') + c' := by linarith [hnc']
      _ = x := by ring
  -- 2 v + c + c' > c^2 / |c - c'|
  have hbig : 2 * v + c + c' > c ^ 2 / |c - c'| := by
    have hnc'2 : (n : ℝ) * (2 * c') > c ^ 2 / |c - c'| - 2 * y - c - c' := by
      have hn2 : (n : ℝ) > M2 := by
        calc (n : ℝ) > M := hn
          _ = max M1 (max M2 0) := by rfl
          _ ≥ M2 := by
            calc max M1 (max M2 0) ≥ max M2 0 := le_max_right M1 (max M2 0)
              _ ≥ M2 := le_max_left M2 0
      calc (n : ℝ) * (2 * c') > M2 * (2 * c') := by gcongr
        _ = ((c ^ 2 / |c - c'| - 2 * y - c - c') / (2 * c')) * (2 * c') := by rw [hM2]
        _ = c ^ 2 / |c - c'| - 2 * y - c - c' := by
          field_simp [show 0 < 2 * c' from by linarith [hcc']]
    calc 2 * v + c + c' = 2 * (y + (n : ℝ) * c') + c + c' := by rfl
      _ = 2 * y + (n : ℝ) * (2 * c') + c + c' := by ring
      _ > 2 * y + (c ^ 2 / |c - c'| - 2 * y - c - c') + c + c' := by linarith [hnc'2]
      _ = c ^ 2 / |c - c'| := by ring
  -- pick u = x + j c (j = ceil((v + c' - x)/c)) so that v + c' ≤ u < v + c' + c
  let t := (v + c' - x) / c
  have ht : t = (v + c' - x) / c := rfl
  have htnonneg : 0 ≤ t := le_of_lt (div_pos (by linarith [hvx]) hcc)
  let j := Nat.ceil t
  let u := x + (j : ℝ) * c
  have hu : 0 < u := by
    have : 0 ≤ (j : ℝ) * c := by apply mul_nonneg; exact Nat.cast_nonneg j; exact le_of_lt hcc
    linarith [hx]
  -- |u - (v + c')| < c
  have hugap : |u - (v + c')| < c := by
    have h1 : t ≤ (j : ℝ) := Nat.le_ceil t
    have h2 : (j : ℝ) < t + 1 := Nat.ceil_lt_add_one htnonneg
    have hu1 : u ≥ v + c' := by
      calc u = x + (j : ℝ) * c := by rfl
        _ ≥ x + t * c := by gcongr
        _ = x + ((v + c' - x) / c) * c := by rw [ht]
        _ = x + (v + c' - x) := by field_simp [hcc]
        _ = v + c' := by ring
    have hu2 : u < v + c' + c := by
      calc u = x + (j : ℝ) * c := by rfl
        _ < x + (t + 1) * c := by gcongr
        _ = x + t * c + c := by ring
        _ = x + (v + c' - x) + c := by rw [ht]; field_simp [hcc]
        _ = v + c' + c := by ring
    rw [abs_lt]
    constructor
    · linarith [hu2]
    · linarith [hu1]
  -- u = F^[j] x (orbit of x), v = F^[n] y (orbit of y)
  have hu_orb : u = F^[j] x := by
    calc u = x + (j : ℝ) * c := by rfl
      _ = x + (j : ℝ) * dF F x := by rw [show c = dF F x from rfl]
      _ = F^[j] x := (hIter hF x hx j).symm
  have hdu : dF F u = c := by
    calc dF F u = dF F (F^[j] x) := by rw [hu_orb]
      _ = dF F x := hdF_iter hF x hx j
      _ = c := by rfl
  have hv_orb : v = F^[n] y := by
    calc v = y + (n : ℝ) * c' := by rfl
      _ = y + (n : ℝ) * dF F y := by rw [show c' = dF F y from rfl]
      _ = F^[n] y := (hIter hF y hy n).symm
  have hdv : dF F v = c' := by
    calc dF F v = dF F (F^[n] y) := by rw [hv_orb]
      _ = dF F y := hdF_iter hF y hy n
      _ = c' := by rfl
  have hFv : F v = v + c' := by
    have hdv_def : dF F v = F v - v := by simp [dF]
    linarith [hdv, hdv_def]
  have hFu : F u = u + c := by
    have hdu_def : dF F u = F u - u := by simp [dF]
    linarith [hdu, hdu_def]
  have hden : u + v + F u + F v = 2 * u + 2 * v + c + c' := by
    rw [hFu, hFv]
    ring
  have hpos_den : 0 < 2 * v + c + c' := by linarith [hv, hcc, hcc']
  have hpos_den2 : 0 < 2 * u + 2 * v + c + c' := by linarith [hu, hv, hcc, hcc']
  let D1 := 2 * u + 2 * v + c + c'
  let D2 := 2 * v + c + c'
  -- |c - c'| ≤ (u - F v)^2 / D1
  have hstep1 : |c - c'| ≤ (u - F v) ^ 2 / D1 := by
    calc |c - c'| = |dF F u - dF F v| := by rw [hdu, hdv]
      _ ≤ (u - F v) ^ 2 / (u + v + F u + F v) := hbound hF u v hu hv
      _ = (u - F v) ^ 2 / D1 := by rw [hden]
  have hnum : (u - F v) ^ 2 < c ^ 2 := by
    rw [hFv]
    let a := u - (v + c')
    have hA : a < c := (abs_lt.mp hugap).2
    have hB : -c < a := (abs_lt.mp hugap).1
    have hfac : a ^ 2 - c ^ 2 = (a - c) * (a + c) := by ring
    have hneg : a - c < 0 := by linarith [hA]
    have hpos : a + c > 0 := by linarith [hB]
    have hprod : a ^ 2 - c ^ 2 < 0 := by
      rw [hfac]
      exact mul_neg_of_neg_of_pos hneg hpos
    linarith [hprod]
  -- (u - F v)^2 / D1 < c^2 / D1
  have hstep2 : (u - F v) ^ 2 / D1 < c ^ 2 / D1 := by
    have hinv : 0 < 1 / D1 := div_pos zero_lt_one hpos_den2
    calc (u - F v) ^ 2 / D1 = (1 / D1) * (u - F v) ^ 2 := by field_simp [hpos_den2.ne']
      _ < (1 / D1) * c ^ 2 := mul_lt_mul_of_pos_left hnum hinv
      _ = c ^ 2 / D1 := by field_simp [hpos_den2.ne']
  -- c^2 / D1 < c^2 / D2
  have hstep3 : c ^ 2 / D1 < c ^ 2 / D2 := by
    have hD1 : 0 < D1 := hpos_den2
    have hD2 : 0 < D2 := hpos_den
    have hD1D2 : D2 < D1 := by linarith [hu]
    have hc2 : 0 < c ^ 2 := by nlinarith [hcc]
    have h1div : 1 / D1 < 1 / D2 := by
      have hprod : 0 < D1 * D2 := mul_pos hD1 hD2
      have hinv : 0 < 1 / (D1 * D2) := div_pos zero_lt_one hprod
      calc 1 / D1 = D2 * (1 / (D1 * D2)) := by field_simp [hD1.ne', hD2.ne']
        _ < D1 * (1 / (D1 * D2)) := mul_lt_mul_of_pos_right hD1D2 hinv
        _ = 1 / D2 := by field_simp [hD1.ne', hD2.ne']
    calc c ^ 2 / D1 = c ^ 2 * (1 / D1) := by field_simp [hD1.ne']
      _ < c ^ 2 * (1 / D2) := mul_lt_mul_of_pos_left h1div hc2
      _ = c ^ 2 / D2 := by field_simp [hD2.ne']
  -- c^2 / D2 < |c - c'|   (from hbig)
  have hstep4 : c ^ 2 / D2 < |c - c'| := by
    have hD2 : 0 < D2 := hpos_den
    have hc2 : c ^ 2 < |c - c'| * D2 := by
      calc c ^ 2 = |c - c'| * (c ^ 2 / |c - c'|) := by field_simp [habs.ne']
        _ = (c ^ 2 / |c - c'|) * |c - c'| := by ring
        _ < D2 * |c - c'| := mul_lt_mul_of_pos_right hbig habs
        _ = |c - c'| * D2 := by ring
    calc c ^ 2 / D2 = c ^ 2 * (1 / D2) := by field_simp [hD2.ne']
      _ < |c - c'| * D2 * (1 / D2) := mul_lt_mul_of_pos_right hc2 (div_pos zero_lt_one hD2)
      _ = |c - c'| := by field_simp [hD2.ne']
  linarith

/-- Separation: a fixed point of `F` (on the positives) lies strictly below every point whose
    `dF F`-value is positive.
    Idea: `x_k = b + k s` (the forward orbit of `b`, `s = dF F b > 0`) satisfies, by `hbound`
    at `(x_k, a)`, that `(x_k - (a + s))^2 ≥ 2 s (2 a + s)`. If `b ≤ a + s`, some `x_k` lands in
    `[a + s, a + 2 s)`, within `s` of `a + s`, so its square is `< s^2`; but
    `2 s (2 a + s) < s^2` is impossible since `a, s > 0`. Hence `b > a + s > a`. -/
theorem hseparation (hF : AdmF F) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ha0 : dF F a = 0) (hbs : 0 < dF F b) : a < b := by
  let s := dF F b
  have hs : 0 < s := hbs
  have ha0' : F a = a := by
    have h : dF F a = F a - a := by simp [dF]
    linarith [ha0, h]
  -- `b + k s` is the k-th forward iterate of `b`, so `dF F (b + k s) = s`.
  have hstep : ∀ k : ℕ, dF F (b + (k : ℝ) * s) = s := by
    intro k
    rw [← hIter hF b hb k]
    exact hdF_iter hF b hb k
  -- For every `k`, `(b + k s - (a + s))^2 ≥ 2 s (2 a + s)`.
  have hkey : ∀ k : ℕ, (b + (k : ℝ) * s - (a + s)) ^ 2 ≥ 2 * s * (2 * a + s) := by
    intro k
    let x := b + (k : ℝ) * s
    have hxpos : 0 < x := by
      have h : 0 ≤ (k : ℝ) * s := by
        apply mul_nonneg
        · exact Nat.cast_nonneg k
        · exact le_of_lt hs
      linarith [hb, h]
    have hdx : dF F x = s := hstep k
    have hFxFa : F x = x + s := by
      have h : dF F x = F x - x := by simp [dF]
      linarith [hdx, h]
    have hbound : |dF F x - dF F a| ≤ (x - F a) ^ 2 / (x + a + F x + F a) :=
      hbound hF x a hxpos ha
    have hLHS : |dF F x - dF F a| = s := by
      rw [hdx, ha0, sub_zero, abs_of_nonneg (le_of_lt hs)]
    have hden : x + a + F x + F a = 2 * x + 2 * a + s := by
      rw [hFxFa, ha0']
      ring
    have hposden : 0 < 2 * x + 2 * a + s := by linarith [hxpos, ha, hs]
    have hsden : s ≤ (x - a) ^ 2 / (2 * x + 2 * a + s) := by
      calc s = |dF F x - dF F a| := by rw [hLHS]
        _ ≤ (x - F a) ^ 2 / (x + a + F x + F a) := hbound
        _ = (x - a) ^ 2 / (2 * x + 2 * a + s) := by rw [hden, ha0']
    have hq : s * (2 * x + 2 * a + s) ≤ (x - a) ^ 2 := by
      calc s * (2 * x + 2 * a + s)
          ≤ ((x - a) ^ 2 / (2 * x + 2 * a + s)) * (2 * x + 2 * a + s) :=
            mul_le_mul_of_nonneg_right hsden (le_of_lt hposden)
        _ = (x - a) ^ 2 := by field_simp [hposden.ne']
    have hq2 : (x - a) ^ 2 - s * (2 * x + 2 * a + s) ≥ 0 := by linarith [hq]
    have hsq : (x - a) ^ 2 - s * (2 * x + 2 * a + s) = (x - (a + s)) ^ 2 - 2 * s * (2 * a + s) := by ring
    rw [hsq] at hq2
    have h : x = b + (k : ℝ) * s := rfl
    rw [h] at hq2
    linarith [hq2]
  by_cases hb' : a + s < b
  · have : a + s > a := by linarith [hs]
    linarith [hb', this]
  · push Not at hb'
    -- hb' : b ≤ a + s. Some orbit point lands in [a + s, a + 2 s): within s of a + s.
    have htnonneg : 0 ≤ (a + s - b) / s := by
      apply div_nonneg
      · linarith [hb']
      · linarith [hs]
    let t := (a + s - b) / s
    have ht : t = (a + s - b) / s := rfl
    let j := Nat.ceil t
    have hj1 : t ≤ (j : ℝ) := Nat.le_ceil t
    have hj2 : (j : ℝ) < t + 1 := Nat.ceil_lt_add_one htnonneg
    let x := b + (j : ℝ) * s
    have hx1 : x ≥ a + s := by
      calc x = b + (j : ℝ) * s := by rfl
        _ ≥ b + t * s := by gcongr
        _ = b + ((a + s - b) / s) * s := by rw [ht]
        _ = b + (a + s - b) := by field_simp [hs.ne']
        _ = a + s := by ring
    have hx2 : x < a + s + s := by
      calc x = b + (j : ℝ) * s := by rfl
        _ < b + (t + 1) * s := by gcongr
        _ = b + t * s + s := by ring
        _ = b + ((a + s - b) / s) * s + s := by rw [ht]
        _ = b + (a + s - b) + s := by field_simp [hs.ne']
        _ = a + s + s := by ring
    have hA : 0 ≤ x - (a + s) := by linarith [hx1]
    have hB : x - (a + s) < s := by linarith [hx2]
    have hgap3 : (x - (a + s)) ^ 2 < s ^ 2 := by
      calc (x - (a + s)) ^ 2 = (x - (a + s)) * (x - (a + s)) := by ring
        _ ≤ s * (x - (a + s)) := mul_le_mul_of_nonneg_right (le_of_lt hB) hA
        _ = (x - (a + s)) * s := by ring
        _ < s * s := mul_lt_mul_of_pos_right hB hs
        _ = s ^ 2 := by ring
    have hkeyj : (x - (a + s)) ^ 2 ≥ 2 * s * (2 * a + s) := hkey j
    have hcontra : 2 * s * (2 * a + s) < s ^ 2 := by
      calc 2 * s * (2 * a + s) ≤ (x - (a + s)) ^ 2 := hkeyj
        _ < s ^ 2 := hgap3
    nlinarith [hcontra, hs, ha]

/-- Classification: an admissible `F` is a translation of the identity on the positives:
    `F x = x + c` for all `x > 0`, for some `c ≥ 0`. Either `dF F ≡ 0` (`c = 0`) or
    `dF F ≡ b*` for a common `b* > 0` (`c = b*`); a fixed point and a `b*`-point cannot
    coexist (separation + the `hU` squeeze at `(y + b*, y)`). -/
theorem hclassify (hF : AdmF F) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, 0 < x → F x = x + c := by
  by_cases hB : ∃ x, 0 < x ∧ 0 < dF F x
  · -- some positive `dF F`-value exists; all positive values are a common `b* > 0`
    obtain ⟨b, hbp, hbb⟩ := hB
    let bstar := dF F b
    have hbstar : 0 < bstar := hbb
    have hcommon : ∀ x, 0 < x → 0 < dF F x → dF F x = bstar := by
      intro x hx hdx
      exact hcommon_step hF x b hx hbp hdx hbb
    have hdichotomy : ∀ x, 0 < x → dF F x = 0 ∨ dF F x = bstar := by
      intro x hx
      by_cases hpos : 0 < dF F x
      · exact Or.inr (hcommon x hx hpos)
      · have hzero : dF F x = 0 := by
          by_contra hne
          have hpos' : 0 < dF F x := lt_of_le_of_ne (hdF_nonneg hF x hx) (Ne.symm hne)
          exact hpos hpos'
        exact Or.inl hzero
    by_cases hA : ∃ y, 0 < y ∧ dF F y = 0
    · -- a fixed point exists: contradiction
      let A : Set ℝ := { x | 0 < x ∧ dF F x = 0 }
      have hA_ne : A.Nonempty := by
        obtain ⟨y, hy0, hyd⟩ := hA
        exact ⟨y, ⟨hy0, hyd⟩⟩
      have hA_bdd : BddAbove A := ⟨b, by
        intro a ha
        have ha0 : dF F a = 0 := ha.2
        have hposb : 0 < dF F b := by rw [show dF F b = bstar from rfl]; exact hbstar
        have hab : a < b := hseparation hF a b ha.1 hbp ha0 hposb
        linarith [hab]⟩
      let t := sSup A
      -- a point of `A` strictly above `t - bstar` (else `t - bstar` would be an upper bound)
      have hyst : ∃ y ∈ A, t - bstar < y := by
        by_contra hno
        have hupper : ∀ y ∈ A, y ≤ t - bstar := by
          intro y hyA
          by_contra h
          push Not at h
          exact hno (Exists.intro y ⟨hyA, h⟩)
        have hsup : sSup A ≤ t - bstar := csSup_le hA_ne hupper
        have hlt : t - bstar < t := by linarith [hbstar]
        rw [show sSup A = t from rfl] at hsup
        linarith [hsup, hlt]
      obtain ⟨y, hyA, hyt⟩ := hyst
      have hypos : 0 < y := hyA.1
      have hy0 : dF F y = 0 := hyA.2
      let x := y + bstar
      have hxpos : 0 < x := by linarith [hypos, hbstar]
      have hx : x = y + bstar := rfl
      -- x is above `sup A`, hence not in `A`, so `dF F x = bstar`
      have hxnotA : x ∉ A := by
        intro hxA
        have hxub : x ≤ sSup A := le_csSup hA_bdd hxA
        have hxgt : x > sSup A := by
          rw [show sSup A = t from rfl]
          linarith [hyt, hx]
        linarith [hxub, hxgt]
      have hxbstar : dF F x = bstar := by
        rcases hdichotomy x hxpos with (hd0 | hdbs)
        · exfalso
          exact hxnotA ⟨hxpos, hd0⟩
        · exact hdbs
      have hFx : F x = x + bstar := by
        have hd : dF F x = F x - x := by simp [dF]
        linarith [hxbstar, hd]
      have hFy : F y = y := by
        have hd : dF F y = F y - y := by simp [dF]
        linarith [hy0, hd]
      -- `hU` at `(x, y)`: `(F x + y)^2 ≤ 2 x^2 + 2 (F y)^2` becomes `(y + b*)^2 ≤ y^2`
      have hUx : (F x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * (F y) ^ 2 := hU hF x y hxpos hypos
      have hL : (F x + y) ^ 2 = 4 * (y + bstar) ^ 2 := by
        rw [hFx, hx]
        ring
      have hR : 2 * x ^ 2 + 2 * (F y) ^ 2 = 2 * (y + bstar) ^ 2 + 2 * y ^ 2 := by
        rw [hx, hFy]
      have hcontra2 : 4 * (y + bstar) ^ 2 ≤ 2 * (y + bstar) ^ 2 + 2 * y ^ 2 := by
        calc 4 * (y + bstar) ^ 2 = (F x + y) ^ 2 := by rw [hL]
          _ ≤ 2 * x ^ 2 + 2 * (F y) ^ 2 := hUx
          _ = 2 * (y + bstar) ^ 2 + 2 * y ^ 2 := by rw [hR]
      have hcontra3 : (y + bstar) ^ 2 ≤ y ^ 2 := by
        have h2 : 2 * (y + bstar) ^ 2 ≤ 2 * y ^ 2 := by nlinarith [hcontra2]
        nlinarith [h2]
      have hcontra4 : bstar * (2 * y + bstar) ≤ 0 := by
        have h2 : y ^ 2 + 2 * y * bstar + bstar ^ 2 ≤ y ^ 2 := by
          calc y ^ 2 + 2 * y * bstar + bstar ^ 2 = (y + bstar) ^ 2 := by ring
            _ ≤ y ^ 2 := hcontra3
        have h3 : 2 * y * bstar + bstar ^ 2 ≤ 0 := by linarith [h2]
        have h4 : bstar * (2 * y + bstar) = 2 * y * bstar + bstar ^ 2 := by ring
        rw [h4]
        exact h3
      have hcontra5 : 0 < bstar * (2 * y + bstar) := by
        apply mul_pos
        · exact hbstar
        · nlinarith [hypos, hbstar]
      linarith [hcontra5, hcontra4]
    · -- no fixed point: `dF F x = bstar` everywhere
      refine ⟨bstar, le_of_lt hbstar, ?_⟩
      intro x hx
      rcases hdichotomy x hx with (hd0 | hdbs)
      · exfalso
        exact hA ⟨x, hx, hd0⟩
      · have hFx : F x = x + bstar := by
          have hd : dF F x = F x - x := by simp [dF]
          linarith [hdbs, hd]
        exact hFx
  · -- no positive `dF F`-value: `dF F ≡ 0`, so `F = id`
    refine ⟨(0 : ℝ), by norm_num, ?_⟩
    intro x hx
    have hd0 : dF F x = 0 := by
      have hnn : 0 ≤ dF F x := hdF_nonneg hF x hx
      by_contra hne
      have hpos : 0 < dF F x := lt_of_le_of_ne hnn (Ne.symm hne)
      exact hB ⟨x, hx, hpos⟩
    have hd : dF F x = F x - x := by simp [dF]
    linarith [hd0, hd]

end Submission.Obl.P5s__shift_constant.Core
