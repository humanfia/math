/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3SecondMoment.D_lattice_geom
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_parallelepiped_Kn
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma median3_eq_mid {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    median3 x y z = y := by
  unfold median3
  rw [min_eq_left hxy, max_eq_right hxy, min_eq_left hyz, max_eq_right hxy]

private lemma realCbrt_pow_three (x : ℝ) : (realCbrt x) ^ 3 = x := by
  unfold realCbrt
  have hexp : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hexp, Real.rpow_one]
  · have hnx : 0 ≤ -x := by linarith
    have h1 : ((-x) ^ (1 / 3 : ℝ)) ^ 3 = -x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnx, hexp, Real.rpow_one]
    calc (-((-x) ^ (1 / 3 : ℝ))) ^ 3 = -(((-x) ^ (1 / 3 : ℝ)) ^ 3) := by ring
      _ = -(-x) := by rw [h1]
      _ = x := by ring

private def stdBox (a b c : ℝ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi ![Set.Icc (-a) a, Set.Icc (-b) b, Set.Icc (-c) c]

private def shearedBox (a b c s1 s2 : ℝ) : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | |x 0| ≤ a ∧ |x 1 - s1 * x 0| ≤ b ∧ |x 2 - s2 * x 0| ≤ c}

private def shearMat (s1 s2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![s1, 1, 0], ![s2, 0, 1]]

private lemma shearMat_det (s1 s2 : ℝ) : (shearMat s1 s2).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [shearMat]

private lemma shearedBox_eq_image (a b c s1 s2 : ℝ) :
    shearedBox a b c s1 s2 = (Matrix.toLin' (shearMat s1 s2)) '' stdBox a b c := by
  ext x
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨![x 0, x 1 - s1 * x 0, x 2 - s2 * x 0], ?_, ?_⟩
    · intro i _
      fin_cases i
      · simpa [abs_le] using h0
      · simpa [abs_le] using h1
      · simpa [abs_le] using h2
    · ext i
      fin_cases i <;>
        simp [shearMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rintro ⟨u, hu, rfl⟩
    have hu0 : u 0 ∈ Set.Icc (-a) a := hu 0 (Set.mem_univ _)
    have hu1 : u 1 ∈ Set.Icc (-b) b := hu 1 (Set.mem_univ _)
    have hu2 : u 2 ∈ Set.Icc (-c) c := hu 2 (Set.mem_univ _)
    have h0 : (Matrix.toLin' (shearMat s1 s2) u) 0 = u 0 := by
      simp [shearMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : (Matrix.toLin' (shearMat s1 s2) u) 1 = s1 * u 0 + u 1 := by
      simp [shearMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : (Matrix.toLin' (shearMat s1 s2) u) 2 = s2 * u 0 + u 2 := by
      simp [shearMat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, abs_le]; exact hu0
    · rw [h0, h1]
      have : s1 * u 0 + u 1 - s1 * u 0 = u 1 := by ring
      rw [this, abs_le]; exact hu1
    · rw [h0, h2]
      have : s2 * u 0 + u 2 - s2 * u 0 = u 2 := by ring
      rw [this, abs_le]; exact hu2

private lemma shearedBox_isSymmConvexBody {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (s1 s2 : ℝ) :
    IsSymmConvexBody (shearedBox a b c s1 s2) where
  isCompact := by
    rw [shearedBox_eq_image]
    have hcomp : IsCompact (stdBox a b c) :=
      isCompact_univ_pi (fun i => by fin_cases i <;> exact isCompact_Icc)
    exact hcomp.image (LinearMap.continuous_of_finiteDimensional _)
  convex := by
    rw [shearedBox_eq_image]
    have hconv : Convex ℝ (stdBox a b c) :=
      convex_pi (fun i _ => by fin_cases i <;> exact convex_Icc _ _)
    exact hconv.linear_image _
  symm := by
    rintro x ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [abs_neg] using h0
    · have h : (-x) 1 - s1 * (-x) 0 = -(x 1 - s1 * x 0) := by
        simp only [Pi.neg_apply]; ring
      rw [h, abs_neg]; exact h1
    · have h : (-x) 2 - s2 * (-x) 0 = -(x 2 - s2 * x 0) := by
        simp only [Pi.neg_apply]; ring
      rw [h, abs_neg]; exact h2
  interior_nonempty := by
    let U : Set (Fin 3 → ℝ) :=
      {x : Fin 3 → ℝ | |x 0| < a ∧ |x 1 - s1 * x 0| < b ∧ |x 2 - s2 * x 0| < c}
    have hU_open : IsOpen U := by
      have h0 : IsOpen {x : Fin 3 → ℝ | |x 0| < a} :=
        isOpen_lt (by fun_prop) continuous_const
      have h1 : IsOpen {x : Fin 3 → ℝ | |x 1 - s1 * x 0| < b} :=
        isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : Fin 3 → ℝ | |x 2 - s2 * x 0| < c} :=
        isOpen_lt (by fun_prop) continuous_const
      exact h0.inter (h1.inter h2)
    have hU_sub : U ⊆ shearedBox a b c s1 s2 := by
      rintro x ⟨h0, h1, h2⟩
      exact ⟨le_of_lt h0, le_of_lt h1, le_of_lt h2⟩
    have h0U : (0 : Fin 3 → ℝ) ∈ U := by
      simp [U, ha, hb, hc]
    exact ⟨0, mem_interior.mpr ⟨U, hU_sub, hU_open, h0U⟩⟩

private lemma shearedBox_volume {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (s1 s2 : ℝ) :
    MeasureTheory.volume (shearedBox a b c s1 s2) = ENNReal.ofReal (8 * a * b * c) := by
  rw [shearedBox_eq_image, MeasureTheory.Measure.addHaar_image_linearMap]
  rw [LinearMap.det_toLin', shearMat_det, abs_one, ENNReal.ofReal_one, one_mul]
  rw [stdBox, MeasureTheory.volume_pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.volume_Icc]
  have h1 : a - -a = 2 * a := by ring
  have h2 : b - -b = 2 * b := by ring
  have h3 : c - -c = 2 * c := by ring
  rw [h1, h2, h3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma abs_dotProduct_le_of_dualNorm_le {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    {y : Fin 3 → ℝ} {t : ℝ} (h : dualNorm K y ≤ t) {x : Fin 3 → ℝ} (hx : x ∈ K) :
    |dotProduct y x| ≤ t := by
  have hcont : Continuous (fun z : Fin 3 → ℝ => |dotProduct y z|) := by
    unfold dotProduct
    fun_prop
  have hbdd : BddAbove ((fun z : Fin 3 → ℝ => |dotProduct y z|) '' K) :=
    (hK.image hcont).bddAbove
  exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans h

private lemma abs_R_sub_one_lt
    {Y V M H v1 q na nb nc M1 y : ℝ}
    (hY : 0 < Y) (hV : 0 < V) (hM : 0 < M) (hH : 0 < H)
    (hv1 : V ≤ v1) (hna : H ≤ |na|)
    (hy_lo : Y ≤ y) (hy_hi : y < 2 * Y) (hM1_hi : |M1| < 2 * M)
    (heq : q * nb * nc - v1 * na ^ 2 = y * M1) :
    |(q * nb * nc) / (v1 * na ^ 2) - 1| < 4 * boxDelta Y V M H := by
  have hv1_pos : 0 < v1 := lt_of_lt_of_le hV hv1
  have hy_pos : 0 < y := lt_of_lt_of_le hY hy_lo
  have hna_ne : na ≠ 0 := by
    intro h; rw [h, abs_zero] at hna; linarith
  have hden_pos : 0 < v1 * na ^ 2 := by positivity
  rw [div_sub_one (ne_of_gt hden_pos), heq, abs_div, abs_mul,
      abs_of_pos hy_pos, abs_of_pos hden_pos]
  have hnum : y * |M1| < 4 * (Y * M) := by
    have h1 : y * |M1| < y * (2 * M) := mul_lt_mul_of_pos_left hM1_hi hy_pos
    have h2 : y * (2 * M) < (2 * Y) * (2 * M) := mul_lt_mul_of_pos_right hy_hi (by positivity)
    linarith
  have hden_le : V * H ^ 2 ≤ v1 * na ^ 2 := by
    have hsq : H ^ 2 ≤ na ^ 2 := by
      rw [← sq_abs na]
      exact pow_le_pow_left₀ (le_of_lt hH) hna 2
    exact mul_le_mul hv1 hsq (sq_nonneg H) (le_of_lt hv1_pos)
  have hstep1 : y * |M1| / (v1 * na ^ 2) ≤ y * |M1| / (V * H ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  have hstep2 : y * |M1| / (V * H ^ 2) < 4 * (Y * M) / (V * H ^ 2) :=
    div_lt_div_of_pos_right hnum (by positivity)
  have hstep3 : 4 * (Y * M) / (V * H ^ 2) = 4 * boxDelta Y V M H := by
    unfold boxDelta; ring
  linarith

private lemma small_delta_point_bounds
    {Y2 Y3 V M H2 H3 H4 v1 q2 q3 M1 n2 n3 n4 y2 y3 : ℝ}
    (hY2 : 0 < Y2) (hY3 : 0 < Y3) (hV : 0 < V) (hM : 0 < M)
    (hH2 : 0 < H2) (hH3 : 0 < H3) (hH4 : 0 < H4)
    (hδ23 : boxDelta Y2 V M H2 ≤ boxDelta Y3 V M H3)
    (hδ3_lt : boxDelta Y3 V M H3 < (1 : ℝ) / 1000)
    (hv1 : V ≤ v1) (hq2_ne : q2 ≠ 0) (hq3_ne : q3 ≠ 0)
    (hM1_hi : |M1| < 2 * M)
    (hn2 : |n2| ∈ Set.Ico H2 (2 * H2))
    (hn3 : |n3| ∈ Set.Ico H3 (2 * H3))
    (hn4 : |n4| ∈ Set.Ico H4 (2 * H4))
    (hy2 : y2 ∈ Set.Ico Y2 (2 * Y2)) (hy3 : y3 ∈ Set.Ico Y3 (2 * Y3))
    (heq2 : q2 * n3 * n4 - v1 * n2 ^ 2 = y2 * M1)
    (heq3 : q3 * n2 * n4 - v1 * n3 ^ 2 = y3 * M1) :
    let δ3 := boxDelta Y3 V M H3
    let ρ3 := realCbrt (q3 / q2)
    let ρ4 := v1 / (q2 * ρ3)
    |ρ3| ≤ 3 * H3 / H2 ∧ |ρ4| ≤ 3 * H4 / H2 ∧
    |n3 - ρ3 * n2| ≤ 60 * δ3 * H3 ∧ |n4 - ρ4 * n2| ≤ 120 * δ3 * H4 := by
  intro δ3 ρ3 ρ4
  have hδ3_pos : 0 < δ3 := by dsimp [δ3, boxDelta]; positivity
  have hv1_pos : 0 < v1 := lt_of_lt_of_le hV hv1
  have hn2_ne : n2 ≠ 0 := by intro h; rw [h, abs_zero] at hn2; linarith [hn2.1]
  have hn3_ne : n3 ≠ 0 := by intro h; rw [h, abs_zero] at hn3; linarith [hn3.1]
  have hn4_ne : n4 ≠ 0 := by intro h; rw [h, abs_zero] at hn4; linarith [hn4.1]
  have hρ3_cube : ρ3 ^ 3 = q3 / q2 := realCbrt_pow_three _
  have hρ3_ne : ρ3 ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at hρ3_cube
    exact div_ne_zero hq3_ne hq2_ne hρ3_cube.symm
  have hρ4_ne : ρ4 ≠ 0 := div_ne_zero (ne_of_gt hv1_pos) (mul_ne_zero hq2_ne hρ3_ne)
  set R2 : ℝ := (q2 * n3 * n4) / (v1 * n2 ^ 2)
  set R3 : ℝ := (q3 * n2 * n4) / (v1 * n3 ^ 2)
  have hR2_abs : |R2 - 1| < 4 * δ3 := by
    have h := abs_R_sub_one_lt hY2 hV hM hH2 hv1 hn2.1 hy2.1 hy2.2 hM1_hi heq2
    linarith
  have hR3_abs : |R3 - 1| < 4 * δ3 :=
    abs_R_sub_one_lt hY3 hV hM hH3 hv1 hn3.1 hy3.1 hy3.2 hM1_hi heq3
  have hR2_lo : (249 : ℝ) / 250 < R2 := by
    have := (abs_sub_lt_iff.mp hR2_abs).2; linarith
  have hR3_lo : (249 : ℝ) / 250 < R3 := by
    have := (abs_sub_lt_iff.mp hR3_abs).2; linarith
  have hR2_pos : 0 < R2 := by linarith
  have hR3_pos : 0 < R3 := by linarith
  set r : ℝ := n3 / (ρ3 * n2)
  have hr_cube : r ^ 3 = R2 / R3 := by
    dsimp [r, R2, R3]
    rw [div_pow, mul_pow, hρ3_cube]
    field_simp
  have hr_cube_pos : 0 < r ^ 3 := by rw [hr_cube]; positivity
  have hr_pos : 0 < r := by
    by_contra h
    have hle : r ≤ 0 := le_of_not_gt h
    have : r ^ 3 ≤ 0 := by
      have hsq : 0 ≤ r ^ 2 := sq_nonneg r
      calc r ^ 3 = r * r ^ 2 := by ring
        _ ≤ 0 * r ^ 2 := mul_le_mul_of_nonneg_right hle hsq
        _ = 0 := zero_mul _
    linarith
  have hr_cube_abs : |r ^ 3 - 1| < 10 * δ3 := by
    rw [hr_cube, div_sub_one (ne_of_gt hR3_pos), abs_div, abs_of_pos hR3_pos]
    have hdiff : |R2 - R3| < 8 * δ3 := by
      have htri := abs_sub_le R2 1 R3
      rw [abs_sub_comm 1 R3] at htri
      linarith
    have h1 : |R2 - R3| / R3 ≤ |R2 - R3| / ((249 : ℝ) / 250) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (le_of_lt hR3_lo)
    linarith
  have hr_abs : |r - 1| < 10 * δ3 := by
    have hfac : r ^ 3 - 1 = (r - 1) * (r ^ 2 + r + 1) := by ring
    have hq : 1 ≤ r ^ 2 + r + 1 := by linarith [sq_nonneg r]
    have habs : |r ^ 3 - 1| = |r - 1| * (r ^ 2 + r + 1) := by
      rw [hfac, abs_mul, abs_of_pos (show 0 < r ^ 2 + r + 1 by linarith)]
    have hle : |r - 1| ≤ |r - 1| * (r ^ 2 + r + 1) :=
      le_mul_of_one_le_right (abs_nonneg _) hq
    linarith
  have hr_lo : (99 : ℝ) / 100 < r := by
    have := (abs_sub_lt_iff.mp hr_abs).2; linarith
  have hρ3_eq : |n3| = r * |ρ3| * |n2| := by
    have : n3 = r * ρ3 * n2 := by dsimp [r]; field_simp
    rw [this, abs_mul, abs_mul, abs_of_pos hr_pos]
  have hρ3_le : |ρ3| ≤ 3 * H3 / H2 := by
    rw [le_div_iff₀ hH2]
    have hmul1 : (99 : ℝ) / 100 * H2 ≤ r * |n2| :=
      mul_le_mul (le_of_lt hr_lo) hn2.1 (le_of_lt hH2) (le_of_lt hr_pos)
    have hmul2 : |ρ3| * ((99 : ℝ) / 100 * H2) ≤ |ρ3| * (r * |n2|) :=
      mul_le_mul_of_nonneg_left hmul1 (abs_nonneg _)
    have heq : |ρ3| * (r * |n2|) = |n3| := by rw [hρ3_eq]; ring
    have hn3_lt : |n3| < 2 * H3 := hn3.2
    linarith
  have hn3_bound : |n3 - ρ3 * n2| ≤ 60 * δ3 * H3 := by
    have hdiff : n3 - ρ3 * n2 = (r - 1) * ρ3 * n2 := by dsimp [r]; field_simp
    rw [hdiff, abs_mul, abs_mul]
    have h1 : |r - 1| * |ρ3| ≤ (10 * δ3) * (3 * H3 / H2) :=
      mul_le_mul (le_of_lt hr_abs) hρ3_le (abs_nonneg _) (by positivity)
    have h2 : |r - 1| * |ρ3| * |n2| ≤ (10 * δ3) * (3 * H3 / H2) * (2 * H2) :=
      mul_le_mul h1 (le_of_lt hn2.2) (abs_nonneg _) (by positivity)
    have h3 : (10 * δ3) * (3 * H3 / H2) * (2 * H2) = 60 * δ3 * H3 := by
      field_simp; ring
    linarith
  set s : ℝ := n4 / (ρ4 * n2)
  have hs_eq : s = R2 / r := by
    dsimp [s, R2, r, ρ4]
    field_simp
  have hs_abs : |s - 1| < 20 * δ3 := by
    rw [hs_eq, div_sub_one (ne_of_gt hr_pos), abs_div, abs_of_pos hr_pos]
    have hdiff : |R2 - r| < 14 * δ3 := by
      have htri := abs_sub_le R2 1 r
      rw [abs_sub_comm 1 r] at htri
      linarith
    have h1 : |R2 - r| / r ≤ |R2 - r| / ((99 : ℝ) / 100) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (le_of_lt hr_lo)
    linarith
  have hs_lo : (49 : ℝ) / 50 < s := by
    have := (abs_sub_lt_iff.mp hs_abs).2; linarith
  have hs_pos : 0 < s := by linarith
  have hρ4_eq : |n4| = s * |ρ4| * |n2| := by
    have : n4 = s * ρ4 * n2 := by dsimp [s]; field_simp
    rw [this, abs_mul, abs_mul, abs_of_pos hs_pos]
  have hρ4_le : |ρ4| ≤ 3 * H4 / H2 := by
    rw [le_div_iff₀ hH2]
    have hmul1 : (49 : ℝ) / 50 * H2 ≤ s * |n2| :=
      mul_le_mul (le_of_lt hs_lo) hn2.1 (le_of_lt hH2) (le_of_lt hs_pos)
    have hmul2 : |ρ4| * ((49 : ℝ) / 50 * H2) ≤ |ρ4| * (s * |n2|) :=
      mul_le_mul_of_nonneg_left hmul1 (abs_nonneg _)
    have heq : |ρ4| * (s * |n2|) = |n4| := by rw [hρ4_eq]; ring
    have hn4_lt : |n4| < 2 * H4 := hn4.2
    linarith
  have hn4_bound : |n4 - ρ4 * n2| ≤ 120 * δ3 * H4 := by
    have hdiff : n4 - ρ4 * n2 = (s - 1) * ρ4 * n2 := by dsimp [s]; field_simp
    rw [hdiff, abs_mul, abs_mul]
    have h1 : |s - 1| * |ρ4| ≤ (20 * δ3) * (3 * H4 / H2) :=
      mul_le_mul (le_of_lt hs_abs) hρ4_le (abs_nonneg _) (by positivity)
    have h2 : |s - 1| * |ρ4| * |n2| ≤ (20 * δ3) * (3 * H4 / H2) * (2 * H2) :=
      mul_le_mul h1 (le_of_lt hn2.2) (abs_nonneg _) (by positivity)
    have h3 : (20 * δ3) * (3 * H4 / H2) * (2 * H2) = 120 * δ3 * H4 := by
      field_simp; ring
    linarith
  exact ⟨hρ3_le, hρ4_le, hn3_bound, hn4_bound⟩

private lemma large_delta_dualNorm_bounds
    {H2 H3 H4 t : ℝ} (hH2 : 0 < H2) (hH3 : 0 < H3) (hH4 : 0 < H4)
    {y : Fin 3 → ℝ}
    (hy : dualNorm (shearedBox (2 * H2) (2 * H3) (2 * H4) 0 0) y ≤ t) :
    |y 0| ≤ t * 1 / H2 ∧ |y 1| ≤ t * 1 / H3 ∧ |y 2| ≤ t * 1 / H4 := by
  have hcomp : IsCompact (shearedBox (2 * H2) (2 * H3) (2 * H4) 0 0) :=
    (shearedBox_isSymmConvexBody (by positivity) (by positivity) (by positivity) 0 0).isCompact
  have hx0 : (![2 * H2, 0, 0] : Fin 3 → ℝ) ∈ shearedBox (2 * H2) (2 * H3) (2 * H4) 0 0 := by
    simp [shearedBox, abs_of_pos hH2, le_of_lt hH3, le_of_lt hH4]
  have hx1 : (![0, 2 * H3, 0] : Fin 3 → ℝ) ∈ shearedBox (2 * H2) (2 * H3) (2 * H4) 0 0 := by
    simp [shearedBox, abs_of_pos hH3, le_of_lt hH2, le_of_lt hH4]
  have hx2 : (![0, 0, 2 * H4] : Fin 3 → ℝ) ∈ shearedBox (2 * H2) (2 * H3) (2 * H4) 0 0 := by
    simp [shearedBox, abs_of_pos hH4, le_of_lt hH2, le_of_lt hH3]
  have h0 := abs_dotProduct_le_of_dualNorm_le hcomp hy hx0
  have h1 := abs_dotProduct_le_of_dualNorm_le hcomp hy hx1
  have h2 := abs_dotProduct_le_of_dualNorm_le hcomp hy hx2
  have hdot0 : dotProduct y ![2 * H2, 0, 0] = y 0 * (2 * H2) := by
    simp [dotProduct, Fin.sum_univ_three]
  have hdot1 : dotProduct y ![0, 2 * H3, 0] = y 1 * (2 * H3) := by
    simp [dotProduct, Fin.sum_univ_three]
  have hdot2 : dotProduct y ![0, 0, 2 * H4] = y 2 * (2 * H4) := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdot0, abs_mul, abs_of_pos (by positivity : 0 < 2 * H2)] at h0
  rw [hdot1, abs_mul, abs_of_pos (by positivity : 0 < 2 * H3)] at h1
  rw [hdot2, abs_mul, abs_of_pos (by positivity : 0 < 2 * H4)] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hH2]; linarith [mul_nonneg (abs_nonneg (y 0)) (le_of_lt hH2)]
  · rw [le_div_iff₀ hH3]; linarith [mul_nonneg (abs_nonneg (y 1)) (le_of_lt hH3)]
  · rw [le_div_iff₀ hH4]; linarith [mul_nonneg (abs_nonneg (y 2)) (le_of_lt hH4)]

private lemma small_delta_dualNorm_bounds
    {H2 H3 H4 δ3 t s1 s2 : ℝ}
    (hH2 : 0 < H2) (hH3 : 0 < H3) (hH4 : 0 < H4)
    (hδ3_pos : 0 < δ3) (hδ3_lt : δ3 < (1 : ℝ) / 1000) (ht : 0 < t)
    (hs1 : |s1| ≤ 3 * H3 / H2) (hs2 : |s2| ≤ 3 * H4 / H2)
    {y : Fin 3 → ℝ}
    (hy : dualNorm (shearedBox (2 * H2) (60 * δ3 * H3) (120 * δ3 * H4) s1 s2) y ≤ t) :
    |y 0| ≤ t * δ3⁻¹ / H2 ∧ |y 1| ≤ t * δ3⁻¹ / H3 ∧ |y 2| ≤ t * δ3⁻¹ / H4 := by
  have ha : 0 < 2 * H2 := by positivity
  have hb : 0 < 60 * δ3 * H3 := by positivity
  have hc : 0 < 120 * δ3 * H4 := by positivity
  have hcomp : IsCompact (shearedBox (2 * H2) (60 * δ3 * H3) (120 * δ3 * H4) s1 s2) :=
    (shearedBox_isSymmConvexBody ha hb hc s1 s2).isCompact
  have hx1 : (![0, 60 * δ3 * H3, 0] : Fin 3 → ℝ) ∈
      shearedBox (2 * H2) (60 * δ3 * H3) (120 * δ3 * H4) s1 s2 := by
    simp [shearedBox, abs_of_pos hb, le_of_lt ha, le_of_lt hc]
  have hx2 : (![0, 0, 120 * δ3 * H4] : Fin 3 → ℝ) ∈
      shearedBox (2 * H2) (60 * δ3 * H3) (120 * δ3 * H4) s1 s2 := by
    simp [shearedBox, abs_of_pos hc, le_of_lt ha, le_of_lt hb]
  have hx0 : (![2 * H2, s1 * (2 * H2), s2 * (2 * H2)] : Fin 3 → ℝ) ∈
      shearedBox (2 * H2) (60 * δ3 * H3) (120 * δ3 * H4) s1 s2 := by
    simp [shearedBox, abs_of_pos ha, le_of_lt hb, le_of_lt hc]
  have h1 := abs_dotProduct_le_of_dualNorm_le hcomp hy hx1
  have h2 := abs_dotProduct_le_of_dualNorm_le hcomp hy hx2
  have h0 := abs_dotProduct_le_of_dualNorm_le hcomp hy hx0
  have hdot1 : dotProduct y ![0, 60 * δ3 * H3, 0] = y 1 * (60 * δ3 * H3) := by
    simp [dotProduct, Fin.sum_univ_three]
  have hdot2 : dotProduct y ![0, 0, 120 * δ3 * H4] = y 2 * (120 * δ3 * H4) := by
    simp [dotProduct, Fin.sum_univ_three]
  have hdot0 : dotProduct y ![2 * H2, s1 * (2 * H2), s2 * (2 * H2)] =
      (y 0 + s1 * y 1 + s2 * y 2) * (2 * H2) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hdot1, abs_mul, abs_of_pos hb] at h1
  rw [hdot2, abs_mul, abs_of_pos hc] at h2
  rw [hdot0, abs_mul, abs_of_pos ha] at h0
  have hy1_60 : |y 1| * (60 * H3) ≤ t * δ3⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hδ3_pos]
    linarith
  have hy2_120 : |y 2| * (120 * H4) ≤ t * δ3⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hδ3_pos]
    linarith
  have hy1_le : |y 1| ≤ t * δ3⁻¹ / H3 := by
    rw [le_div_iff₀ hH3]
    linarith [mul_nonneg (abs_nonneg (y 1)) (le_of_lt hH3)]
  have hy2_le : |y 2| ≤ t * δ3⁻¹ / H4 := by
    rw [le_div_iff₀ hH4]
    linarith [mul_nonneg (abs_nonneg (y 2)) (le_of_lt hH4)]
  have hy0_le : |y 0| ≤ t * δ3⁻¹ / H2 := by
    rw [le_div_iff₀ hH2]
    have htri : |y 0| ≤ |y 0 + s1 * y 1 + s2 * y 2| + |s1| * |y 1| + |s2| * |y 2| := by
      calc |y 0|
          = |(y 0 + s1 * y 1 + s2 * y 2) + (-(s1 * y 1) + -(s2 * y 2))| := by ring_nf
        _ ≤ |y 0 + s1 * y 1 + s2 * y 2| + |-(s1 * y 1) + -(s2 * y 2)| := abs_add_le _ _
        _ ≤ |y 0 + s1 * y 1 + s2 * y 2| + (|-(s1 * y 1)| + |-(s2 * y 2)|) := by
            gcongr; exact abs_add_le _ _
        _ = |y 0 + s1 * y 1 + s2 * y 2| + |s1| * |y 1| + |s2| * |y 2| := by
            simp [abs_neg, abs_mul, add_assoc]
    have hmul_tri : |y 0| * H2 ≤ |y 0 + s1 * y 1 + s2 * y 2| * H2 +
        |s1| * |y 1| * H2 + |s2| * |y 2| * H2 := by
      have h := mul_le_mul_of_nonneg_right htri (le_of_lt hH2)
      linarith
    have hterm0 : |y 0 + s1 * y 1 + s2 * y 2| * H2 ≤ t / 2 := by linarith
    have hterm1 : |s1| * |y 1| * H2 ≤ t * δ3⁻¹ / 20 := by
      have hmul : |s1| * H2 ≤ 3 * H3 := (le_div_iff₀ hH2).mp hs1
      have hstep : |s1| * H2 * |y 1| ≤ 3 * H3 * |y 1| :=
        mul_le_mul_of_nonneg_right hmul (abs_nonneg (y 1))
      linarith
    have hterm2 : |s2| * |y 2| * H2 ≤ t * δ3⁻¹ / 40 := by
      have hmul : |s2| * H2 ≤ 3 * H4 := (le_div_iff₀ hH2).mp hs2
      have hstep : |s2| * H2 * |y 2| ≤ 3 * H4 * |y 2| :=
        mul_le_mul_of_nonneg_right hmul (abs_nonneg (y 2))
      linarith
    have hinv_gt : 1 < δ3⁻¹ := by
      rw [one_lt_inv₀ hδ3_pos]
      linarith
    have ht_le : t ≤ t * δ3⁻¹ := le_mul_of_one_le_right (le_of_lt ht) (le_of_lt hinv_gt)
    linarith
  exact ⟨hy0_le, hy1_le, hy2_le⟩

theorem shrunk_parallelepiped_spec
    (Y2 Y3 Y4 V Q2' Q3' Q4' M H2 H3 H4 : ℝ)
    (hY2 : 0 < Y2) (hY3 : 0 < Y3) (hY4 : 0 < Y4)
    (hV : 0 < V)
    (hQ2' : 0 < Q2') (hQ3' : 0 < Q3') (hQ4' : 0 < Q4')
    (hM : 0 < M)
    (hH2 : 0 < H2) (hH3 : 0 < H3) (hH4 : 0 < H4)
    (hδ23 : boxDelta Y2 V M H2 ≤ boxDelta Y3 V M H3)
    (hδ34 : boxDelta Y3 V M H3 ≤ boxDelta Y4 V M H4)
    (v1 q2 q3 q4 : ℤ)
    (hv1 : (v1 : ℝ) ∈ Set.Ico V (2 * V))
    (hq2 : |(q2 : ℝ)| ∈ Set.Ico Q2' (2 * Q2'))
    (hq3 : |(q3 : ℝ)| ∈ Set.Ico Q3' (2 * Q3'))
    (hq4 : |(q4 : ℝ)| ∈ Set.Ico Q4' (2 * Q4'))
    (hM1 : |((q2 * q3 * q4 - v1 ^ 3 : ℤ) : ℝ)| ∈ Set.Ico M (2 * M)) :
    IsSymmConvexBody (shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4) ∧
    (∀ n : Fin 3 → ℤ,
      |(n 0 : ℝ)| ∈ Set.Ico H2 (2 * H2) →
      |(n 1 : ℝ)| ∈ Set.Ico H3 (2 * H3) →
      |(n 2 : ℝ)| ∈ Set.Ico H4 (2 * H4) →
      (∃ y2 ∈ Set.Ico Y2 (2 * Y2),
        (q2 : ℝ) * (n 1 : ℝ) * (n 2 : ℝ) - (v1 : ℝ) * (n 0 : ℝ) ^ 2 =
          y2 * ((q2 * q3 * q4 - v1 ^ 3 : ℤ) : ℝ)) →
      (∃ y3 ∈ Set.Ico Y3 (2 * Y3),
        (q3 : ℝ) * (n 0 : ℝ) * (n 2 : ℝ) - (v1 : ℝ) * (n 1 : ℝ) ^ 2 =
          y3 * ((q2 * q3 * q4 - v1 ^ 3 : ℤ) : ℝ)) →
      (∃ y4 ∈ Set.Ico Y4 (2 * Y4),
        (q4 : ℝ) * (n 0 : ℝ) * (n 1 : ℝ) - (v1 : ℝ) * (n 2 : ℝ) ^ 2 =
          y4 * ((q2 * q3 * q4 - v1 ^ 3 : ℤ) : ℝ)) →
      (fun i : Fin 3 => (n i : ℝ)) ∈
        shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4) ∧
    (MeasureTheory.volume (shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4) ≤
      ENNReal.ofReal
        (115200 * (H2 * H3 * H4 / (boxDmid Y2 Y3 Y4 V M H2 H3 H4) ^ 2))) ∧
    (∀ t : ℝ, 0 < t → ∀ y : Fin 3 → ℝ,
      dualNorm (shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4) y ≤ t →
      |y 0| ≤ t * boxDmid Y2 Y3 Y4 V M H2 H3 H4 / H2 ∧
      |y 1| ≤ t * boxDmid Y2 Y3 Y4 V M H2 H3 H4 / H3 ∧
      |y 2| ≤ t * boxDmid Y2 Y3 Y4 V M H2 H3 H4 / H4) := by
  set δ3 := boxDelta Y3 V M H3
  have hδ3_pos : 0 < δ3 := by dsimp [δ3, boxDelta]; positivity
  have hδmid : boxDeltaMid Y2 Y3 Y4 V M H2 H3 H4 = δ3 :=
    median3_eq_mid hδ23 hδ34
  by_cases hδ3 : (1 : ℝ) / 1000 ≤ δ3
  · have hDmid : boxDmid Y2 Y3 Y4 V M H2 H3 H4 = 1 := by
      unfold boxDmid; rw [hδmid, if_pos hδ3]
    have hKn : shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4 =
        shearedBox (2 * H2) (2 * H3) (2 * H4) 0 0 := by
      ext x
      dsimp only [shrunkParallelepipedKn]
      rw [if_pos (show (1 : ℝ) / 1000 ≤ boxDelta Y3 V M H3 from hδ3)]
      simp [shearedBox, abs_le]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hKn]
      exact shearedBox_isSymmConvexBody (by positivity) (by positivity) (by positivity) 0 0
    · intro n hn0 hn1 hn2 _ _ _
      rw [hKn]
      refine ⟨le_of_lt hn0.2, ?_, ?_⟩
      · simpa using le_of_lt hn1.2
      · simpa using le_of_lt hn2.2
    · rw [hKn, hDmid, shearedBox_volume (by positivity) (by positivity) 0 0]
      apply ENNReal.ofReal_le_ofReal
      rw [one_pow, div_one]
      have hpos : 0 < H2 * H3 * H4 := by positivity
      linarith
    · intro t _ y hy
      rw [hKn] at hy
      rw [hDmid]
      exact large_delta_dualNorm_bounds hH2 hH3 hH4 hy
  · have hδ3_lt : δ3 < (1 : ℝ) / 1000 := lt_of_not_ge hδ3
    have hDmid : boxDmid Y2 Y3 Y4 V M H2 H3 H4 = δ3⁻¹ := by
      unfold boxDmid; rw [hδmid, if_neg hδ3]
    set ρ3 : ℝ := realCbrt ((q3 : ℝ) / (q2 : ℝ))
    set ρ4 : ℝ := (v1 : ℝ) / ((q2 : ℝ) * ρ3)
    set ρTilde : ℝ × ℝ :=
      if |ρ3| ≤ 3 * H3 / H2 ∧ |ρ4| ≤ 3 * H4 / H2 then (ρ3, ρ4) else (0, 0)
    have hKn : shrunkParallelepipedKn Y2 Y3 Y4 V M H2 H3 H4 v1 q2 q3 q4 =
        shearedBox (2 * H2) (60 * δ3 * H3) (120 * δ3 * H4) ρTilde.1 ρTilde.2 := by
      ext x
      dsimp only [shrunkParallelepipedKn]
      rw [if_neg (show ¬((1 : ℝ) / 1000 ≤ boxDelta Y3 V M H3) from hδ3)]
      rfl
    have ha : 0 < 2 * H2 := by positivity
    have hb : 0 < 60 * δ3 * H3 := by positivity
    have hc : 0 < 120 * δ3 * H4 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hKn]
      exact shearedBox_isSymmConvexBody ha hb hc ρTilde.1 ρTilde.2
    · intro n hn0 hn1 hn2 ⟨y2, hy2_mem, hy2_eq⟩ ⟨y3, hy3_mem, hy3_eq⟩ _
      have hq2_ne : (q2 : ℝ) ≠ 0 := by
        intro h; rw [h, abs_zero] at hq2; linarith [hq2.1]
      have hq3_ne : (q3 : ℝ) ≠ 0 := by
        intro h; rw [h, abs_zero] at hq3; linarith [hq3.1]
      obtain ⟨hρ3_le, hρ4_le, hn3_bd, hn4_bd⟩ :=
        small_delta_point_bounds hY2 hY3 hV hM hH2 hH3 hH4 hδ23 hδ3_lt
          hv1.1 hq2_ne hq3_ne hM1.2 hn0 hn1 hn2 hy2_mem hy3_mem hy2_eq hy3_eq
      have hρTilde_eq : ρTilde = (ρ3, ρ4) := if_pos ⟨hρ3_le, hρ4_le⟩
      rw [hKn, hρTilde_eq]
      exact ⟨le_of_lt hn0.2, hn3_bd, hn4_bd⟩
    · rw [hKn, hDmid, shearedBox_volume ha hb ρTilde.1 ρTilde.2]
      have heq : 8 * (2 * H2) * (60 * δ3 * H3) * (120 * δ3 * H4) =
          115200 * (H2 * H3 * H4 / δ3⁻¹ ^ 2) := by
        rw [inv_pow, div_inv_eq_mul]
        ring
      rw [heq]
    · intro t ht y hy
      rw [hKn] at hy
      rw [hDmid]
      have hs1 : |ρTilde.1| ≤ 3 * H3 / H2 := by
        dsimp [ρTilde]; split_ifs with h
        · exact h.1
        · simp; positivity
      have hs2 : |ρTilde.2| ≤ 3 * H4 / H2 := by
        dsimp [ρTilde]; split_ifs with h
        · exact h.2
        · simp; positivity
      exact small_delta_dualNorm_bounds hH2 hH3 hH4 hδ3_pos hδ3_lt ht hs1 hs2 hy

end Cl3SecondMoment
end
