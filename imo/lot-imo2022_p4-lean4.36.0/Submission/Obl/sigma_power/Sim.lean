import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.Obl.sigma_power.Sim`

Vector-level machinery for `Submission.sigma_power`: in a 2-dimensional oriented real inner
product space, the indirect similarity `L` with `L b = e` and `L c = k ^ 2 • d`, its basic
properties (it scales inner products by `k ^ 2` and reverses the area form), the resulting
reversal of oriented angles, and the core power relation `core_power`.

All statements are for vectors from `T`; the point-level glue lives in the parent file.
-/

noncomputable section
open scoped EuclideanGeometry RealInnerProductSpace
open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]

namespace Submission.Obl.sigma_power
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (Module.finrank ℝ V = 2)]
variable [Module.Oriented ℝ V (Fin 2)]
abbrev ori : Orientation ℝ V (Fin 2) := Module.Oriented.positiveOrientation

lemma areaForm_eq_zero_smul {z c : V} (hc : c ≠ 0) (h : ori.areaForm z c = 0) :
    ∃ t : ℝ, z = t • c := by
  by_cases hz : z = 0
  · exact ⟨0, by rw [hz, zero_smul]⟩
  · have hk : ori.kahler z c = (⟪z, c⟫ : ℂ) := by
      rw [ori.kahler_apply_apply, h, zero_smul, add_zero]
    have hne : (⟪z, c⟫ : ℝ) ≠ 0 := by
      intro h0
      apply ori.kahler_ne_zero hz hc
      rw [hk, h0]; simp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hang : ori.oangle z c = Real.pi := by
        change Complex.arg (ori.kahler z c) = (Real.pi : Real.Angle)
        rw [hk]
        rw [Complex.arg_ofReal_of_neg hlt]
      have hs : SameRay ℝ z (-c) :=
        ((Orientation.oangle_eq_pi_iff_sameRay_neg ori).mp hang).2.2
      obtain ⟨r, hr, hrz⟩ := hs.exists_nonneg_right (neg_ne_zero.mpr hc)
      exact ⟨-r, by rw [hrz, neg_smul, smul_neg]⟩
    · have hang : ori.oangle z c = 0 := by
        change Complex.arg (ori.kahler z c) = (0 : Real.Angle)
        rw [hk]
        rw [Complex.arg_ofReal_of_nonneg hgt.le]
        simp
      have hs : SameRay ℝ z c := ((Orientation.oangle_eq_zero_iff_sameRay ori).mp hang)
      obtain ⟨r, hr, hrz⟩ := hs.exists_nonneg_right hc
      exact ⟨r, hrz⟩

lemma eq_smul_add_smul {b c x : V} (hbc : ori.areaForm b c ≠ 0) :
    x = (ori.areaForm x c / ori.areaForm b c) • b + (ori.areaForm b x / ori.areaForm b c) • c := by
  have hc : c ≠ 0 := by rintro rfl; simp at hbc
  set α : ℝ := ori.areaForm x c / ori.areaForm b c with hα
  set β : ℝ := ori.areaForm b x / ori.areaForm b c with hβ
  have hz1 : ori.areaForm (x - α • b - β • c) c = 0 := by
    rw [map_sub, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, ori.areaForm_apply_self]
    simp only [smul_eq_mul, sub_zero, mul_zero]
    rw [hα]; field_simp; ring
  have hz2 : ori.areaForm b (x - α • b - β • c) = 0 := by
    rw [map_sub, map_sub, map_smul, map_smul, ori.areaForm_apply_self]
    simp only [smul_eq_mul, sub_zero, mul_zero]
    rw [hβ]; field_simp; ring
  obtain ⟨t, ht⟩ := areaForm_eq_zero_smul hc hz1
  have hz3 : t * ori.areaForm b c = 0 := by
    rw [ht, map_smul, smul_eq_mul] at hz2
    exact hz2
  have ht0 : t = 0 := by
    rcases mul_eq_zero.mp hz3 with h | h
    · exact h
    · exact absurd h hbc
  have h : x - α • b - β • c = 0 := by rw [ht, ht0, zero_smul]
  have h1 : x - α • b = β • c := sub_eq_zero.mp h
  calc x = (x - α • b) + α • b := by rw [sub_add_cancel]
    _ = β • c + α • b := by rw [h1]
    _ = α • b + β • c := by rw [add_comm]

def L (k : ℝ) (b c d e : V) : V →ₗ[ℝ] V :=
  (1 / ori.areaForm b c) •
    ((ori.areaForm.flip c).smulRight e + (ori.areaForm b).smulRight (k ^ 2 • d))

lemma L_apply (k : ℝ) (b c d e x : V) :
    L k b c d e x
      = (ori.areaForm x c / ori.areaForm b c) • e
        + (ori.areaForm b x / ori.areaForm b c) • (k ^ 2 • d) := by
  simp only [L, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    LinearMap.flip_apply]
  rw [div_eq_inv_mul, div_eq_inv_mul]
  module

lemma L_b (k : ℝ) (b c d e : V) (hbc : ori.areaForm b c ≠ 0) : L k b c d e b = e := by
  rw [L_apply, ori.areaForm_apply_self, zero_div, zero_smul, add_zero]
  field_simp
  simp

lemma L_c (k : ℝ) (b c d e : V) (hbc : ori.areaForm b c ≠ 0) :
    L k b c d e c = k ^ 2 • d := by
  rw [L_apply, ori.areaForm_apply_self, zero_div, zero_smul, zero_add]
  field_simp
  simp

lemma L_inner (k : ℝ) (b c d e : V) (hbc : ori.areaForm b c ≠ 0)
    (hb0 : b ≠ 0) (hd : ‖d‖ = ‖b‖) (he : ‖e‖ = ‖c‖) (hdot : ⟪b, c⟫ = ⟪d, e⟫)
    (hk : k = ‖c‖ / ‖b‖) (x y : V) :
    ⟪L k b c d e x, L k b c d e y⟫ = k ^ 2 * ⟪x, y⟫ := by
  obtain ⟨αx, βx, hx⟩ : ∃ α β : ℝ, x = α • b + β • c := ⟨_, _, eq_smul_add_smul hbc⟩
  obtain ⟨αy, βy, hy⟩ : ∃ α β : ℝ, y = α • b + β • c := ⟨_, _, eq_smul_add_smul hbc⟩
  have hbnorm : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb0
  have hLb : L k b c d e b = e := L_b k b c d e hbc
  have hLc : L k b c d e c = k ^ 2 • d := L_c k b c d e hbc
  rw [hx, hy, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hLb, hLc, hk]
  have hed : (⟪e, d⟫ : ℝ) = ⟪b, c⟫ := by rw [real_inner_comm d e]; exact hdot.symm
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hed]
  rw [← hdot, real_inner_comm b c, hd, he]
  field_simp

lemma L_area (k : ℝ) (b c d e : V) (hbc : ori.areaForm b c ≠ 0)
    (harea : ori.areaForm b c = ori.areaForm d e) (x y : V) :
    ori.areaForm (L k b c d e x) (L k b c d e y) = -(k ^ 2) * ori.areaForm x y := by
  obtain ⟨αx, βx, hx⟩ : ∃ α β : ℝ, x = α • b + β • c := ⟨_, _, eq_smul_add_smul hbc⟩
  obtain ⟨αy, βy, hy⟩ : ∃ α β : ℝ, y = α • b + β • c := ⟨_, _, eq_smul_add_smul hbc⟩
  have hLb : L k b c d e b = e := L_b k b c d e hbc
  have hLc : L k b c d e c = k ^ 2 • d := L_c k b c d e hbc
  have hed : (ori.areaForm e d : ℝ) = -(ori.areaForm d e) := by
    rw [ori.areaForm_swap]
  have hcb : (ori.areaForm c b : ℝ) = -(ori.areaForm d e) := by
    rw [ori.areaForm_swap, harea]
  rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hLb, hLc,
    ori.areaForm_apply_self, smul_zero, zero_add, smul_eq_mul, hed, hcb, harea]
  field_simp
  ring

lemma L_oangle (k : ℝ) (b c d e : V) (hbc : ori.areaForm b c ≠ 0)
    (hb0 : b ≠ 0) (hd : ‖d‖ = ‖b‖) (he : ‖e‖ = ‖c‖) (hdot : ⟪b, c⟫ = ⟪d, e⟫)
    (harea : ori.areaForm b c = ori.areaForm d e) (hk : k = ‖c‖ / ‖b‖)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ori.oangle (L k b c d e x) (L k b c d e y) = -ori.oangle x y := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hbc
  have hkpos : (0:ℝ) < k := by
    rw [hk]; exact div_pos (norm_pos_iff.mpr hc0) (norm_pos_iff.mpr hb0)
  have hk2 : (0:ℝ) < k^2 := by positivity
  have hin := L_inner k b c d e hbc hb0 hd he hdot hk x y
  have har := L_area k b c d e hbc harea x y
  have hkah : ori.kahler (L k b c d e x) (L k b c d e y)
      = (↑(k^2) : ℂ) * star (ori.kahler x y) := by
    rw [ori.kahler_apply_apply, ori.kahler_apply_apply, hin, har]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.conj_re]
    · simp [Complex.mul_im, Complex.conj_im]; ring
  have harg : ((Complex.arg (ori.kahler (L k b c d e x) (L k b c d e y)) : ℝ) : Real.Angle)
      = -((Complex.arg (ori.kahler x y) : ℝ) : Real.Angle) := by
    rw [hkah, Complex.arg_real_mul _ hk2, ← starRingEnd_apply, Complex.arg_conj]
    split_ifs with h
    · rw [h, Real.Angle.neg_coe_pi]
    · rw [Real.Angle.coe_neg]
  exact harg

lemma L_inj (k : ℝ) (b c d e : V) (hbc : ori.areaForm b c ≠ 0)
    (hb0 : b ≠ 0) (hd : ‖d‖ = ‖b‖) (he : ‖e‖ = ‖c‖) (hdot : ⟪b, c⟫ = ⟪d, e⟫)
    (hk : k = ‖c‖ / ‖b‖) : Function.Injective (L k b c d e) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hbc
  have hk0 : k ≠ 0 := by
    rw [hk]; exact div_ne_zero (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hb0)
  intro x y hxy
  have h1 : ⟪L k b c d e (x - y), L k b c d e (x - y)⟫ = k^2 * ⟪x - y, x - y⟫ :=
    L_inner k b c d e hbc hb0 hd he hdot hk (x - y) (x - y)
  have h2 : L k b c d e (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [h2, inner_zero_left, real_inner_self_eq_norm_sq] at h1
  have h3 : ‖x - y‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h (pow_ne_zero 2 hk0)
    · exact h
  have h4 : x - y = 0 := by
    have := sq_eq_zero_iff.mp h3
    rwa [norm_eq_zero] at this
  exact sub_eq_zero.mp h4

/-- Core vector lemma: the power relation. -/
theorem core_power (k : ℝ) {a b c d e q s : V} {μ ρ : ℝ}
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hbc : ori.areaForm b c ≠ 0)
    (hd : ‖d‖ = ‖b‖) (he : ‖e‖ = ‖c‖) (hdot : ⟪b, c⟫ = ⟪d, e⟫)
    (harea : ori.areaForm b c = ori.areaForm d e) (hk : k = ‖c‖ / ‖b‖)
    (hang : ori.oangle (a - b) (-b) = ori.oangle (-e) (a - e))
    (hab : a ≠ b) (hae : a ≠ e)
    (hq1 : ∃ lam0 : ℝ, q = a + lam0 • (b - a)) (hq2 : q = μ • c)
    (hs1 : ∃ ν : ℝ, s = a + ν • (e - a)) (hs2 : s = ρ • d)
    (h0 : ∀ ν : ℝ, a ≠ ν • (e - a)) :
    ‖c‖ * ‖q‖ = ‖d‖ * ‖s‖ ∧ ρ = μ * k ^ 2 := by
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [norm_zero] at he
    exact hc0 (norm_eq_zero.mp he.symm)
  have hinj := L_inj k b c d e hbc hb0 hd he hdot hk
  -- Step 1: `L a` lies on the line through `a` and `e`
  have hLa : ∃ t : ℝ, L k b c d e a = a + t • (e - a) := by
    have hane : a - e ≠ 0 := sub_ne_zero.mpr hae
    have hLane : L k b c d e a - e ≠ 0 := by
      intro h
      apply hab
      apply hinj
      rw [L_b k b c d e hbc]
      exact sub_eq_zero.mp h
    have hang' : ori.oangle (L k b c d e a - e) (-e) = ori.oangle (a - e) (-e) := by
      have h1 : ori.oangle (L k b c d e a - e) (-e) = -ori.oangle (a - b) (-b) := by
        have e1 : L k b c d e a - e = L k b c d e (a - b) := by
          rw [map_sub, L_b k b c d e hbc]
        have e2 : (-e : V) = L k b c d e (-b) := by
          rw [map_neg, L_b k b c d e hbc]
        rw [e1, e2, L_oangle k b c d e hbc hb0 hd he hdot harea hk
          (sub_ne_zero.mpr hab) (neg_ne_zero.mpr hb0)]
      rw [h1, hang, ← Orientation.oangle_rev]
    have hadd : ori.oangle (L k b c d e a - e) (a - e) + ori.oangle (a - e) (-e)
        = ori.oangle (L k b c d e a - e) (-e) :=
      ori.oangle_add hLane hane (neg_ne_zero.mpr he0)
    have hzero : ori.oangle (L k b c d e a - e) (a - e) = 0 := by
      rw [hang'] at hadd
      have h2 : ori.oangle (L k b c d e a - e) (a - e) + ori.oangle (a - e) (-e)
          = 0 + ori.oangle (a - e) (-e) := by rw [zero_add]; exact hadd
      exact add_right_cancel h2
    have hsr : SameRay ℝ (L k b c d e a - e) (a - e) :=
      (Orientation.oangle_eq_zero_iff_sameRay ori).mp hzero
    obtain ⟨t, -, ht⟩ := hsr.exists_nonneg_right hane
    refine ⟨1 - t, ?_⟩
    have h1 : L k b c d e a = e + t • (a - e) := by rw [← ht]; abel
    rw [h1]
    module
  -- Step 2: `L q` lies on the line through `a` and `e`
  obtain ⟨lam, hlam⟩ := hq1
  obtain ⟨nu, hnu⟩ := hLa
  have hLq : ∃ nu' : ℝ, L k b c d e q = a + nu' • (e - a) := by
    refine ⟨nu + lam * (1 - nu), ?_⟩
    rw [hlam, map_add, map_smul, map_sub, hnu, L_b k b c d e hbc]
    module
  -- Step 3: `ρ = μ * k^2`
  obtain ⟨nu1, hnu1⟩ := hLq
  obtain ⟨nu2, hnu2⟩ := hs1
  have hLq_d : L k b c d e q = (μ * k^2) • d := by
    rw [hq2, map_smul, L_c k b c d e hbc, smul_smul]
  have hρ : ρ = μ * k^2 := by
    by_contra hne
    have hne' : μ * k^2 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have h1 : (μ * k^2 - ρ) • d = (nu1 - nu2) • (e - a) := by
      have hA : (μ * k^2) • d = a + nu1 • (e - a) := by rw [← hLq_d]; exact hnu1
      have hB : ρ • d = a + nu2 • (e - a) := by rw [← hs2]; exact hnu2
      rw [sub_smul, hA, hB]
      module
    have hd_expr : d = ((μ * k^2 - ρ)⁻¹ * (nu1 - nu2)) • (e - a) := by
      have h2 : (μ * k^2 - ρ)⁻¹ • ((μ * k^2 - ρ) • d)
          = (μ * k^2 - ρ)⁻¹ • ((nu1 - nu2) • (e - a)) := by rw [h1]
      rwa [smul_smul, inv_mul_cancel₀ hne', one_smul, smul_smul] at h2
    set X : ℝ := (μ * k^2) * ((μ * k^2 - ρ)⁻¹ * (nu1 - nu2)) with hX
    have ha_smul : a = (X - nu1) • (e - a) := by
      have hXq : L k b c d e q = X • (e - a) := by
        rw [hLq_d, hd_expr, smul_smul, hX]
      have hEq : X • (e - a) = a + nu1 • (e - a) := by rw [← hXq, hnu1]
      have h2 : a = X • (e - a) - nu1 • (e - a) := by rw [hEq]; abel
      rwa [← sub_smul] at h2
    exact h0 (X - nu1) ha_smul
  -- Step 4: the power relation
  have hkpos : (0:ℝ) < k := by
    rw [hk]; exact div_pos (norm_pos_iff.mpr hc0) (norm_pos_iff.mpr hb0)
  refine ⟨?_, hρ⟩
  rw [hq2, hs2, hρ, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : (0:ℝ) < k^2)]
  rw [hd, hk]
  field_simp
  try ring


