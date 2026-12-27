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
import Formal.Cl3DhN2Lattice.L_angular_inner

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma hasDerivAt_sq_real (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  have h : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x :=
    (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hfn : (fun y : ℝ => y * y) = (fun y : ℝ => y ^ 2) := by
    ext y; exact (sq y).symm
  have hval : 1 * x + x * 1 = 2 * x := by ring
  rwa [hfn, hval] at h

private lemma lintegral_cov_1d {s : Set ℝ} {φ φ' : ℝ → ℝ}
    (hs : MeasurableSet s) (hφ' : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x)
    (hφ : Set.InjOn φ s) (g : ℝ → ENNReal) :
    MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (φ '' s)) g =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume s)
        (fun x => ENNReal.ofReal |φ' x| * g (φ x)) :=
  MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hs hφ' hφ g

private lemma lintegral_restrict_congr {s : Set ℝ} (hs : MeasurableSet s)
    {g₁ g₂ : ℝ → ENNReal} (h : ∀ x ∈ s, g₁ x = g₂ x) :
    MeasureTheory.lintegral (MeasureTheory.Measure.restrict MeasureTheory.volume s) g₁ =
      MeasureTheory.lintegral (MeasureTheory.Measure.restrict MeasureTheory.volume s) g₂ :=
  MeasureTheory.lintegral_congr_ae ((MeasureTheory.ae_restrict_mem hs).mono h)

private lemma lintegral_Ioi_sq (g : ℝ → ENNReal) :
    MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))) g =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun x => ENNReal.ofReal (2 * x) * g (x ^ 2)) := by
  have himg : (fun x : ℝ => x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      positivity
    · intro hy
      exact ⟨Real.sqrt y, Real.sqrt_pos.mpr hy, Real.sq_sqrt (le_of_lt hy)⟩
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * x) (Set.Ioi 0) x :=
    fun x _ => (hasDerivAt_sq_real x).hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ => x ^ 2) (Set.Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx' : 0 < x := Set.mem_Ioi.mp hx
    have hy' : 0 < y := Set.mem_Ioi.mp hy
    nlinarith
  conv_lhs => rw [← himg]
  rw [lintegral_cov_1d measurableSet_Ioi hderiv hinj g]
  refine lintegral_restrict_congr measurableSet_Ioi (fun x hx => ?_)
  have hx' : 0 < x := Set.mem_Ioi.mp hx
  rw [abs_of_pos (by positivity)]

private lemma step1_sq_sub (f : ℝ → ENNReal) :
    4 *
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun A =>
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun B =>
              Set.indicator (Set.Ioo (0 : ℝ) 4) f
                (4 - (1 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2)) *
                ENNReal.ofReal (1 / (A * B)))) =
    MeasureTheory.lintegral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
      (fun u =>
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun v =>
            Set.indicator (Set.Ioo (0 : ℝ) 4) f
              (4 - (1 - u - v) ^ 2 / (u * v)) *
              ENNReal.ofReal (1 / (u * v)))) := by
  symm
  rw [lintegral_Ioi_sq]
  have h4_ne : (4 : ENNReal) ≠ ⊤ := by simp
  rw [← MeasureTheory.lintegral_const_mul' 4 _ h4_ne]
  refine lintegral_restrict_congr measurableSet_Ioi (fun A hA => ?_)
  have hA_pos : 0 < A := Set.mem_Ioi.mp hA
  rw [lintegral_Ioi_sq]
  rw [← MeasureTheory.lintegral_const_mul' (ENNReal.ofReal (2 * A)) _ ENNReal.ofReal_ne_top]
  rw [← MeasureTheory.lintegral_const_mul' 4 _ h4_ne]
  refine lintegral_restrict_congr measurableSet_Ioi (fun B hB => ?_)
  have hB_pos : 0 < B := Set.mem_Ioi.mp hB
  have h_num : ENNReal.ofReal (2 * A) * ENNReal.ofReal (2 * B) *
      ENNReal.ofReal (1 / (A ^ 2 * B ^ 2)) = 4 * ENNReal.ofReal (1 / (A * B)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h_alg : 2 * A * (2 * B) * (1 / (A ^ 2 * B ^ 2)) = 4 * (1 / (A * B)) := by
      field_simp
      ring
    rw [h_alg, ENNReal.ofReal_mul (by positivity)]
    simp
  let X := Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (1 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2))
  calc ENNReal.ofReal (2 * A) *
        (ENNReal.ofReal (2 * B) * (X * ENNReal.ofReal (1 / (A ^ 2 * B ^ 2))))
      = X * (ENNReal.ofReal (2 * A) * ENNReal.ofReal (2 * B) *
          ENNReal.ofReal (1 / (A ^ 2 * B ^ 2))) := by ac_rfl
    _ = X * (4 * ENNReal.ofReal (1 / (A * B))) := by rw [h_num]
    _ = 4 * (X * ENNReal.ofReal (1 / (A * B))) := by ac_rfl

private lemma step2_v_sub (f : ℝ → ENNReal) {u : ℝ} (hu : 0 < u) :
    MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun v =>
          Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (1 - u - v) ^ 2 / (u * v)) *
            ENNReal.ofReal (1 / (u * v))) =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun ρ =>
          Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
            ENNReal.ofReal (2 / (u * ρ))) := by
  have himg : (fun ρ : ℝ => u / ρ ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      positivity
    · intro hv
      refine ⟨Real.sqrt (u / v), Real.sqrt_pos.mpr (by positivity), ?_⟩
      rw [Real.sq_sqrt (by positivity)]
      field_simp
  have hderiv : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun ρ : ℝ => u / ρ ^ 2) (-(2 * u / ρ ^ 3)) (Set.Ioi 0) ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := Set.mem_Ioi.mp hρ
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
    have hd : HasDerivAt (fun y : ℝ => u / y ^ 2)
        ((0 * ρ ^ 2 - u * (2 * ρ)) / (ρ ^ 2) ^ 2) ρ :=
      (hasDerivAt_const ρ u).div (hasDerivAt_sq_real ρ) (pow_ne_zero 2 hρ_ne)
    have hval : (0 * ρ ^ 2 - u * (2 * ρ)) / (ρ ^ 2) ^ 2 = -(2 * u / ρ ^ 3) := by
      rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hρ_ne)) (pow_ne_zero 3 hρ_ne)]
      ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn (fun ρ : ℝ => u / ρ ^ 2) (Set.Ioi (0 : ℝ)) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂ h_eq
    have h1 : 0 < ρ₁ := Set.mem_Ioi.mp hρ₁
    have h2 : 0 < ρ₂ := Set.mem_Ioi.mp hρ₂
    dsimp only at h_eq
    field_simp at h_eq
    nlinarith
  conv_lhs => rw [← himg]
  rw [lintegral_cov_1d measurableSet_Ioi hderiv hinj]
  refine lintegral_restrict_congr measurableSet_Ioi (fun ρ hρ => ?_)
  have hρ_pos : 0 < ρ := Set.mem_Ioi.mp hρ
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  rw [abs_neg, abs_of_pos (by positivity)]
  have h_arg : 4 - (1 - u - u / ρ ^ 2) ^ 2 / (u * (u / ρ ^ 2)) =
      4 - (ρ / u - ρ - ρ⁻¹) ^ 2 := by
    simp only [inv_eq_one_div]
    field_simp
  have h_wt : ENNReal.ofReal (2 * u / ρ ^ 3) * ENNReal.ofReal (1 / (u * (u / ρ ^ 2))) =
      ENNReal.ofReal (2 / (u * ρ)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [h_arg]
  calc ENNReal.ofReal (2 * u / ρ ^ 3) *
        (Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
          ENNReal.ofReal (1 / (u * (u / ρ ^ 2))))
      = Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
          (ENNReal.ofReal (2 * u / ρ ^ 3) * ENNReal.ofReal (1 / (u * (u / ρ ^ 2)))) := by ac_rfl
    _ = Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
          ENNReal.ofReal (2 / (u * ρ)) := by rw [h_wt]

private lemma step3_u_sub (f : ℝ → ENNReal) {ρ : ℝ} (hρ : 0 < ρ) :
    MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun u =>
          Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
            ENNReal.ofReal (2 / (u * ρ))) =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume
          (Set.Ioo (-2 : ℝ) 0 ∪ Set.Ioo 0 2))
        (fun w => f (4 - w ^ 2) * ENNReal.ofReal (2 / (ρ ^ 2 + w * ρ + 1))) := by
  have himg : (fun u : ℝ => ρ / u - ρ - ρ⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (-(ρ + ρ⁻¹)) := by
    ext w
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : 0 < ρ / u := div_pos hρ hu
      linarith
    · intro hw
      have hden : 0 < w + ρ + ρ⁻¹ := by linarith
      refine ⟨ρ / (w + ρ + ρ⁻¹), div_pos hρ hden, ?_⟩
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
      have hden_ne : w + ρ + ρ⁻¹ ≠ 0 := ne_of_gt hden
      field_simp
      ring
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ => ρ / u - ρ - ρ⁻¹) (-(ρ / u ^ 2)) (Set.Ioi 0) u := by
    intro u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hd1 : HasDerivAt (fun y : ℝ => ρ / y) ((0 * u - ρ * 1) / u ^ 2) u :=
      (hasDerivAt_const u ρ).div (hasDerivAt_id u) hu_ne
    have hd2 : HasDerivAt (fun y : ℝ => ρ / y - ρ) ((0 * u - ρ * 1) / u ^ 2 - 0) u :=
      hd1.sub (hasDerivAt_const u ρ)
    have hd3 : HasDerivAt (fun y : ℝ => ρ / y - ρ - ρ⁻¹)
        (((0 * u - ρ * 1) / u ^ 2 - 0) - 0) u :=
      hd2.sub (hasDerivAt_const u ρ⁻¹)
    have hval : ((0 * u - ρ * 1) / u ^ 2 - 0) - 0 = -(ρ / u ^ 2) := by ring
    rw [hval] at hd3
    exact hd3.hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ => ρ / u - ρ - ρ⁻¹) (Set.Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ h_eq
    have h1 : 0 < u₁ := Set.mem_Ioi.mp hu₁
    have h2 : 0 < u₂ := Set.mem_Ioi.mp hu₂
    have h_div : ρ / u₁ = ρ / u₂ := by linarith
    field_simp at h_div
    exact h_div.symm
  have h_cov :
      MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (-(ρ + ρ⁻¹))))
          (fun w => Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - w ^ 2) *
            ENNReal.ofReal (2 / (ρ ^ 2 + w * ρ + 1))) =
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun u => Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
            ENNReal.ofReal (2 / (u * ρ))) := by
    conv_lhs => rw [← himg]
    rw [lintegral_cov_1d measurableSet_Ioi hderiv hinj]
    refine lintegral_restrict_congr measurableSet_Ioi (fun u hu => ?_)
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    rw [abs_neg, abs_of_pos (by positivity)]
    have h_den : ρ ^ 2 + (ρ / u - ρ - ρ⁻¹) * ρ + 1 = ρ ^ 2 / u := by
      simp only [inv_eq_one_div]
      field_simp
      ring
    have h_wt : ENNReal.ofReal (ρ / u ^ 2) * ENNReal.ofReal (2 / (ρ ^ 2 / u)) =
        ENNReal.ofReal (2 / (u * ρ)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [h_den]
    calc ENNReal.ofReal (ρ / u ^ 2) *
          (Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
            ENNReal.ofReal (2 / (ρ ^ 2 / u)))
        = Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
            (ENNReal.ofReal (ρ / u ^ 2) * ENNReal.ofReal (2 / (ρ ^ 2 / u))) := by ac_rfl
      _ = Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
            ENNReal.ofReal (2 / (u * ρ)) := by rw [h_wt]
  rw [← h_cov]
  let S : Set ℝ := Set.Ioo (-2 : ℝ) 0 ∪ Set.Ioo 0 2
  have hS_meas : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
  have h_mem_iff : ∀ w : ℝ, 4 - w ^ 2 ∈ Set.Ioo (0 : ℝ) 4 ↔ w ∈ S := by
    intro w
    simp only [S, Set.mem_union, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      have hw_ne : w ≠ 0 := by
        intro hw0
        rw [hw0] at h2
        norm_num at h2
      rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
      · left; exact ⟨by nlinarith, hw_neg⟩
      · right; exact ⟨hw_pos, by nlinarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by nlinarith, by nlinarith⟩
  have h_amgm : 2 ≤ ρ + ρ⁻¹ := by
    have h1 : 0 ≤ (ρ - 1) ^ 2 / ρ := by positivity
    have h2 : (ρ - 1) ^ 2 / ρ = ρ + ρ⁻¹ - 2 := by
      rw [inv_eq_one_div]
      field_simp [ne_of_gt hρ]
      ring
    linarith
  have h_sub : S ⊆ Set.Ioi (-(ρ + ρ⁻¹)) := by
    intro w hw
    simp only [S, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi] at hw ⊢
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  rw [← MeasureTheory.lintegral_indicator, ← MeasureTheory.lintegral_indicator]
  · congr 1
    ext w
    dsimp only [Set.indicator]
    by_cases hw : w ∈ S
    · have hw1 : w ∈ Set.Ioi (-(ρ + ρ⁻¹)) := h_sub hw
      have hw2 : 4 - w ^ 2 ∈ Set.Ioo (0 : ℝ) 4 := (h_mem_iff w).mpr hw
      rw [if_pos hw1, if_pos hw2, if_pos hw]
    · have hw2 : 4 - w ^ 2 ∉ Set.Ioo (0 : ℝ) 4 := fun h => hw ((h_mem_iff w).mp h)
      rw [if_neg hw]
      by_cases hw1 : w ∈ Set.Ioi (-(ρ + ρ⁻¹))
      · rw [if_pos hw1, if_neg hw2, zero_mul]
      · rw [if_neg hw1]
  · exact hS_meas
  · exact measurableSet_Ioi

private lemma inner_val_pos {w : ℝ} (hw : w ∈ Set.Ioo (-2 : ℝ) 2) :
    0 < 4 / Real.sqrt (4 - w ^ 2) *
      (Real.pi / 2 - Real.arctan (w / Real.sqrt (4 - w ^ 2))) := by
  have hw1 : -2 < w := hw.1
  have hw2 : w < 2 := hw.2
  have h4w : 0 < 4 - w ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (4 - w ^ 2) := Real.sqrt_pos.mpr h4w
  have harctan : Real.arctan (w / Real.sqrt (4 - w ^ 2)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  exact mul_pos (div_pos (by positivity) hsqrt) (sub_pos.mpr harctan)

private lemma inner_lintegral_eq {w : ℝ} (hw : w ∈ Set.Ioo (-2 : ℝ) 2) :
    MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun ρ : ℝ => ENNReal.ofReal (2 / (ρ ^ 2 + w * ρ + 1))) =
      ENNReal.ofReal
        (4 / Real.sqrt (4 - w ^ 2) *
          (Real.pi / 2 - Real.arctan (w / Real.sqrt (4 - w ^ 2)))) := by
  let μ₀ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ))
  have hw1 : -2 < w := hw.1
  have hw2 : w < 2 := hw.2
  have hrhs_pos := inner_val_pos hw
  have h_int_eq := angular_inner_integral.1 w hw
  have h_int_ne : MeasureTheory.integral μ₀ (fun ρ : ℝ => 2 / (ρ ^ 2 + w * ρ + 1)) ≠ 0 := by
    rw [h_int_eq]
    exact ne_of_gt hrhs_pos
  have h_integrable : MeasureTheory.Integrable (fun ρ : ℝ => 2 / (ρ ^ 2 + w * ρ + 1)) μ₀ := by
    by_contra hni
    exact h_int_ne (MeasureTheory.integral_undef hni)
  have hnn : Filter.EventuallyLE (MeasureTheory.ae μ₀) 0
      (fun ρ : ℝ => 2 / (ρ ^ 2 + w * ρ + 1)) := by
    refine Filter.Eventually.of_forall (fun ρ => ?_)
    have hden : 0 < ρ ^ 2 + w * ρ + 1 := by nlinarith [sq_nonneg (2 * ρ + w)]
    exact div_nonneg (by positivity) (le_of_lt hden)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_integrable hnn, h_int_eq]

private lemma step5_lam_sub (f : ℝ → ENNReal) :
    MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 4))
        (fun lam => f lam * ENNReal.ofReal (2 * Real.pi / Real.sqrt (lam * (4 - lam)))) =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 2))
        (fun w => f (4 - w ^ 2) * ENNReal.ofReal (4 * Real.pi / Real.sqrt (4 - w ^ 2))) := by
  have himg : (fun w : ℝ => 4 - w ^ 2) '' Set.Ioo (0 : ℝ) 2 = Set.Ioo (0 : ℝ) 4 := by
    ext lam
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨hl1, hl2⟩
      have hpos : 0 < Real.sqrt (4 - lam) := Real.sqrt_pos.mpr (by linarith)
      have hsq : Real.sqrt (4 - lam) ^ 2 = 4 - lam := Real.sq_sqrt (by linarith)
      exact ⟨Real.sqrt (4 - lam), ⟨hpos, by nlinarith⟩, by linarith⟩
  have hderiv : ∀ w ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivWithinAt (fun w : ℝ => 4 - w ^ 2) (-(2 * w)) (Set.Ioo 0 2) w := by
    intro w _
    have hd : HasDerivAt (fun y : ℝ => 4 - y ^ 2) (0 - 2 * w) w :=
      (hasDerivAt_const w (4 : ℝ)).sub (hasDerivAt_sq_real w)
    have hval : 0 - 2 * w = -(2 * w) := by ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn (fun w : ℝ => 4 - w ^ 2) (Set.Ioo (0 : ℝ) 2) := by
    intro w₁ hw₁ w₂ hw₂ h_eq
    nlinarith [hw₁.1, hw₂.1]
  conv_lhs => rw [← himg]
  rw [lintegral_cov_1d measurableSet_Ioo hderiv hinj]
  refine lintegral_restrict_congr measurableSet_Ioo (fun w hw => ?_)
  have hw1 : 0 < w := hw.1
  have hw2 : w < 2 := hw.2
  have h4w : 0 < 4 - w ^ 2 := by nlinarith
  rw [abs_neg, abs_of_pos (by positivity)]
  have h_wt : ENNReal.ofReal (2 * w) *
      ENNReal.ofReal (2 * Real.pi / Real.sqrt ((4 - w ^ 2) * (4 - (4 - w ^ 2)))) =
      ENNReal.ofReal (4 * Real.pi / Real.sqrt (4 - w ^ 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h_sub : 4 - (4 - w ^ 2) = w ^ 2 := by ring
    rw [h_sub, Real.sqrt_mul (le_of_lt h4w), Real.sqrt_sq (le_of_lt hw1)]
    have hw_ne : w ≠ 0 := ne_of_gt hw1
    have hsqrt_ne : Real.sqrt (4 - w ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h4w)
    field_simp
    ring
  calc ENNReal.ofReal (2 * w) *
        (f (4 - w ^ 2) *
          ENNReal.ofReal (2 * Real.pi / Real.sqrt ((4 - w ^ 2) * (4 - (4 - w ^ 2)))))
      = f (4 - w ^ 2) * (ENNReal.ofReal (2 * w) *
          ENNReal.ofReal (2 * Real.pi / Real.sqrt ((4 - w ^ 2) * (4 - (4 - w ^ 2))))) := by ac_rfl
    _ = f (4 - w ^ 2) * ENNReal.ofReal (4 * Real.pi / Real.sqrt (4 - w ^ 2)) := by rw [h_wt]

theorem angular_pushforward_integral
    (f : ℝ → ENNReal) (hf : Measurable f) :
    4 *
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun A =>
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun B =>
              Set.indicator (Set.Ioo (0 : ℝ) 4) f
                (4 - (1 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2)) *
                ENNReal.ofReal (1 / (A * B)))) =
    MeasureTheory.lintegral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 4))
      (fun lam =>
        f lam * ENNReal.ofReal (2 * Real.pi / Real.sqrt (lam * (4 - lam)))) := by
  rw [step1_sq_sub f]
  have h_step2 :
      MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun u =>
            MeasureTheory.lintegral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
              (fun v =>
                Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (1 - u - v) ^ 2 / (u * v)) *
                  ENNReal.ofReal (1 / (u * v)))) =
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun u =>
            MeasureTheory.lintegral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
              (fun ρ =>
                Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
                  ENNReal.ofReal (2 / (u * ρ)))) :=
    lintegral_restrict_congr measurableSet_Ioi (fun u hu => step2_v_sub f (Set.mem_Ioi.mp hu))
  rw [h_step2]
  have hg1_meas : Measurable (Function.uncurry (fun u ρ : ℝ =>
      Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
        ENNReal.ofReal (2 / (u * ρ)))) := by
    change Measurable (fun p : ℝ × ℝ =>
      Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (p.2 / p.1 - p.2 - p.2⁻¹) ^ 2) *
        ENNReal.ofReal (2 / (p.1 * p.2)))
    refine Measurable.mul ?_ ?_
    · exact (hf.indicator measurableSet_Ioo).comp
        (measurable_const.sub
          ((((measurable_snd.div measurable_fst).sub measurable_snd).sub
            measurable_snd.inv).pow_const 2))
    · exact ENNReal.measurable_ofReal.comp
        (measurable_const.div (measurable_fst.mul measurable_snd))
  rw [MeasureTheory.lintegral_lintegral_swap hg1_meas.aemeasurable]
  let S : Set ℝ := Set.Ioo (-2 : ℝ) 0 ∪ Set.Ioo 0 2
  have h_step3 :
      MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun ρ =>
            MeasureTheory.lintegral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
              (fun u =>
                Set.indicator (Set.Ioo (0 : ℝ) 4) f (4 - (ρ / u - ρ - ρ⁻¹) ^ 2) *
                  ENNReal.ofReal (2 / (u * ρ)))) =
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun ρ =>
            MeasureTheory.lintegral
              (MeasureTheory.Measure.restrict MeasureTheory.volume S)
              (fun w => f (4 - w ^ 2) * ENNReal.ofReal (2 / (ρ ^ 2 + w * ρ + 1)))) :=
    lintegral_restrict_congr measurableSet_Ioi (fun ρ hρ => step3_u_sub f (Set.mem_Ioi.mp hρ))
  rw [h_step3]
  have hg2_meas : Measurable (Function.uncurry (fun ρ w : ℝ =>
      f (4 - w ^ 2) * ENNReal.ofReal (2 / (ρ ^ 2 + w * ρ + 1)))) := by
    change Measurable (fun p : ℝ × ℝ =>
      f (4 - p.2 ^ 2) * ENNReal.ofReal (2 / (p.1 ^ 2 + p.2 * p.1 + 1)))
    refine Measurable.mul ?_ ?_
    · exact hf.comp (measurable_const.sub (measurable_snd.pow_const 2))
    · exact ENNReal.measurable_ofReal.comp
        (measurable_const.div
          (((measurable_fst.pow_const 2).add (measurable_snd.mul measurable_fst)).add
            measurable_const))
  rw [MeasureTheory.lintegral_lintegral_swap hg2_meas.aemeasurable]
  let J : ℝ → ENNReal := fun w =>
    MeasureTheory.lintegral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
      (fun ρ => ENNReal.ofReal (2 / (ρ ^ 2 + w * ρ + 1)))
  have h_pull : ∀ w : ℝ,
      MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun ρ => f (4 - w ^ 2) * ENNReal.ofReal (2 / (ρ ^ 2 + w * ρ + 1))) =
        f (4 - w ^ 2) * J w := by
    intro w
    refine MeasureTheory.lintegral_const_mul (f (4 - w ^ 2)) ?_
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.div
        (((measurable_id.pow_const 2).add (measurable_const.mul measurable_id)).add
          measurable_const))
  simp_rw [h_pull]
  have hs1 : MeasurableSet (Set.Ioo (-2 : ℝ) 0) := measurableSet_Ioo
  have hs2 : MeasurableSet (Set.Ioo (0 : ℝ) 2) := measurableSet_Ioo
  have hdisj : Disjoint (Set.Ioo (-2 : ℝ) 0) (Set.Ioo (0 : ℝ) 2) :=
    Set.disjoint_left.mpr (fun x hx1 hx2 => by linarith [hx1.2, hx2.1])
  dsimp only [S]
  rw [MeasureTheory.lintegral_union] <;> try assumption
  have h_neg_sub :
      MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (-2 : ℝ) 0))
          (fun w => f (4 - w ^ 2) * J w) =
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 2))
          (fun w => f (4 - w ^ 2) * J (-w)) := by
    have himg : (fun w : ℝ => -w) '' Set.Ioo (0 : ℝ) 2 = Set.Ioo (-2 : ℝ) 0 := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩
    have hderiv : ∀ w ∈ Set.Ioo (0 : ℝ) 2,
        HasDerivWithinAt (fun w : ℝ => -w) (-1) (Set.Ioo 0 2) w := by
      intro w _
      exact (hasDerivAt_id w).neg.hasDerivWithinAt
    have hinj : Set.InjOn (fun w : ℝ => -w) (Set.Ioo (0 : ℝ) 2) :=
      fun _ _ _ _ h => neg_inj.mp h
    conv_lhs => rw [← himg]
    rw [lintegral_cov_1d measurableSet_Ioo hderiv hinj]
    refine lintegral_restrict_congr measurableSet_Ioo (fun w _ => ?_)
    have hsq : (-w) ^ 2 = w ^ 2 := by ring
    rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, hsq]
  rw [h_neg_sub]
  let K : ℝ → ℝ := fun w =>
    4 / Real.sqrt (4 - w ^ 2) * (Real.pi / 2 - Real.arctan (w / Real.sqrt (4 - w ^ 2)))
  have hJ_neg :
      MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 2))
          (fun w => f (4 - w ^ 2) * J (-w)) =
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 2))
          (fun w => f (4 - w ^ 2) * ENNReal.ofReal (K (-w))) := by
    refine lintegral_restrict_congr measurableSet_Ioo (fun w hw => ?_)
    have hnw : -w ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    exact congrArg (f (4 - w ^ 2) * ·) (inner_lintegral_eq hnw)
  have hJ_pos :
      MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 2))
          (fun w => f (4 - w ^ 2) * J w) =
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 2))
          (fun w => f (4 - w ^ 2) * ENNReal.ofReal (K w)) := by
    refine lintegral_restrict_congr measurableSet_Ioo (fun w hw => ?_)
    have hw' : w ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hw.1], hw.2⟩
    exact congrArg (f (4 - w ^ 2) * ·) (inner_lintegral_eq hw')
  rw [hJ_neg, hJ_pos]
  have hK_meas : Measurable K := by
    refine Measurable.mul ?_ ?_
    · exact measurable_const.div (Real.continuous_sqrt.measurable.comp
        (measurable_const.sub (measurable_id.pow_const 2)))
    · exact measurable_const.sub (Real.continuous_arctan.measurable.comp
        (measurable_id.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.sub (measurable_id.pow_const 2)))))
  have h_meas_neg : Measurable (fun w : ℝ => f (4 - w ^ 2) * ENNReal.ofReal (K (-w))) :=
    (hf.comp (measurable_const.sub (measurable_id.pow_const 2))).mul
      (ENNReal.measurable_ofReal.comp (hK_meas.comp measurable_id.neg))
  rw [← MeasureTheory.lintegral_add_left h_meas_neg]
  rw [step5_lam_sub f]
  refine lintegral_restrict_congr measurableSet_Ioo (fun w hw => ?_)
  have hw_pos_mem : w ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hw.1], hw.2⟩
  have hw_neg_mem : -w ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hK1 : 0 ≤ K (-w) := le_of_lt (inner_val_pos hw_neg_mem)
  have hK2 : 0 ≤ K w := le_of_lt (inner_val_pos hw_pos_mem)
  rw [← mul_add, ← ENNReal.ofReal_add hK1 hK2]
  congr 2
  dsimp only [K]
  have hsq : (-w) ^ 2 = w ^ 2 := by ring
  rw [hsq]
  have hneg_div : -w / Real.sqrt (4 - w ^ 2) = -(w / Real.sqrt (4 - w ^ 2)) := neg_div _ _
  rw [hneg_div, Real.arctan_neg]
  ring

end Cl3DhN2Lattice
end
