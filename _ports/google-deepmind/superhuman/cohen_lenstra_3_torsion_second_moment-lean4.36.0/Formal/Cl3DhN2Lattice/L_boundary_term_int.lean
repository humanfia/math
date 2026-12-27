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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma boundary_indicator_eq (T b : ℝ) :
    Set.indicator {a : ℝ | T / Real.sqrt (a * b) ∉ Set.range (Int.cast : ℤ → ℝ)}
      (fun a : ℝ =>
        (T / Real.sqrt (a * b)) ^ (1 / 2 : ℝ) /
          Real.sqrt (T / Real.sqrt (a * b) - (Int.floor (T / Real.sqrt (a * b)) : ℝ))) =
    fun a : ℝ =>
      (T / Real.sqrt (a * b)) ^ (1 / 2 : ℝ) /
        Real.sqrt (T / Real.sqrt (a * b) - (Int.floor (T / Real.sqrt (a * b)) : ℝ)) := by
  ext a
  by_cases ha : T / Real.sqrt (a * b) ∈ Set.range (Int.cast : ℤ → ℝ)
  · classical
    rw [Set.indicator_apply, if_neg (fun h => h ha)]
    rcases ha with ⟨k, hk⟩
    rw [← hk, Int.floor_intCast, sub_self, Real.sqrt_zero, div_zero]
  · exact Set.indicator_of_mem ha _

private lemma integrableOn_inv_sqrt_Ico_zero_one :
    MeasureTheory.IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Set.Ico 0 1) ∧
    ∫ t in Set.Ico (0 : ℝ) 1, (Real.sqrt t)⁻¹ = 2 := by
  have heq : Set.EqOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (fun t : ℝ => (Real.sqrt t)⁻¹)
      (Set.Ioc 0 1) := by
    intro t ht
    dsimp only
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
  have hint_rpow : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))
  have hint_Ioc : MeasureTheory.IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹) (Set.Ioc 0 1) :=
    hint_rpow.congr_fun heq measurableSet_Ioc
  refine ⟨hint_Ioc.congr_set_ae MeasureTheory.Ico_ae_eq_Ioc, ?_⟩
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hne : -(1 / 2 : ℝ) + 1 ≠ 0 := by norm_num
  rw [Real.one_rpow, Real.zero_rpow hne]
  norm_num

private lemma integrableOn_inv_sqrt_fract_unit (n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => (Real.sqrt (u - (Int.floor u : ℝ)))⁻¹) (Set.Ico (n : ℝ) ((n : ℝ) + 1)) ∧
    ∫ u in Set.Ico (n : ℝ) ((n : ℝ) + 1), (Real.sqrt (u - (Int.floor u : ℝ)))⁻¹ = 2 := by
  have h0 := integrableOn_inv_sqrt_Ico_zero_one
  let ψ : ℝ → ℝ := fun t => t + (n : ℝ)
  have hs : MeasurableSet (Set.Ico (0 : ℝ) 1) := measurableSet_Ico
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt ψ 1 (Set.Ico (0 : ℝ) 1) t :=
    fun t _ => ((hasDerivAt_id t).add_const (n : ℝ)).hasDerivWithinAt
  have hinj : Set.InjOn ψ (Set.Ico (0 : ℝ) 1) := (add_left_injective (n : ℝ)).injOn
  have himg : ψ '' Set.Ico (0 : ℝ) 1 = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ico, ψ]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hu0, hu1⟩
      exact ⟨u - (n : ℝ), ⟨by linarith, by linarith⟩, by ring⟩
  have heq : Set.EqOn
      (fun t : ℝ => |(1 : ℝ)| • (Real.sqrt (ψ t - (Int.floor (ψ t) : ℝ)))⁻¹)
      (fun t : ℝ => (Real.sqrt t)⁻¹) (Set.Ico (0 : ℝ) 1) := by
    intro t ht
    have hfl : Int.floor (t + (n : ℝ)) = (n : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [ψ, abs_one, one_smul, hfl, Int.cast_natCast, add_sub_cancel_right]
  refine ⟨?_, ?_⟩
  · rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul hs hderiv hinj]
    exact h0.1.congr_fun heq.symm hs
  · rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul hs hderiv hinj,
      MeasureTheory.setIntegral_congr_fun hs heq, h0.2]

private lemma integrableOn_inv_sqrt_fract_Ico (N : ℕ) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => (Real.sqrt (u - (Int.floor u : ℝ)))⁻¹) (Set.Ico 0 (N : ℝ)) ∧
    ∫ u in Set.Ico (0 : ℝ) (N : ℝ), (Real.sqrt (u - (Int.floor u : ℝ)))⁻¹ = 2 * (N : ℝ) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hstep := integrableOn_inv_sqrt_fract_unit N
    have hunion :
        Set.Ico (0 : ℝ) ((N + 1 : ℕ) : ℝ) =
          Set.Ico (0 : ℝ) (N : ℝ) ∪ Set.Ico (N : ℝ) ((N : ℝ) + 1) := by
      push_cast
      exact (Set.Ico_union_Ico_eq_Ico (Nat.cast_nonneg N) (by linarith)).symm
    have hdisj : Disjoint (Set.Ico (0 : ℝ) (N : ℝ)) (Set.Ico (N : ℝ) ((N : ℝ) + 1)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => by linarith [hx1.2, hx2.1]
    refine ⟨?_, ?_⟩
    · rw [hunion]
      exact ih.1.union hstep.1
    · rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ico ih.1 hstep.1,
        ih.2, hstep.2]
      push_cast
      ring

theorem boundary_frac_part_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ b : ℝ, b ∈ Set.Ioo (1 / 2 : ℝ) 2 →
      MeasureTheory.IntegrableOn
        (Set.indicator {a : ℝ | T / Real.sqrt (a * b) ∉ Set.range (Int.cast : ℤ → ℝ)}
          (fun a : ℝ =>
            (T / Real.sqrt (a * b)) ^ (1 / 2 : ℝ) /
              Real.sqrt (T / Real.sqrt (a * b) - (Int.floor (T / Real.sqrt (a * b)) : ℝ))))
        (Set.Ioo (1 / 2 : ℝ) 2) ∧
      (1 / T) *
        (∫ a in Set.Ioo (1 / 2 : ℝ) 2,
          Set.indicator {x : ℝ | T / Real.sqrt (x * b) ∉ Set.range (Int.cast : ℤ → ℝ)}
            (fun x : ℝ =>
              (T / Real.sqrt (x * b)) ^ (1 / 2 : ℝ) /
                Real.sqrt (T / Real.sqrt (x * b) - (Int.floor (T / Real.sqrt (x * b)) : ℝ)))
            a) ≤
        C * T ^ (-(1 / 2 : ℝ)) := by
  refine ⟨96 * Real.sqrt 2, by positivity, ?_⟩
  intro T hT b hb
  have hT_pos : 0 < T := by linarith
  have hb1 : (1 / 2 : ℝ) < b := hb.1
  have hb2 : b < 2 := hb.2
  have hb_pos : 0 < b := by linarith
  rw [boundary_indicator_eq T b]
  let g : ℝ → ℝ := fun a =>
    (T / Real.sqrt (a * b)) ^ (1 / 2 : ℝ) /
      Real.sqrt (T / Real.sqrt (a * b) - (Int.floor (T / Real.sqrt (a * b)) : ℝ))
  change MeasureTheory.IntegrableOn g (Set.Ioo (1 / 2 : ℝ) 2) ∧
    (1 / T) * (∫ a in Set.Ioo (1 / 2 : ℝ) 2, g a) ≤ 96 * Real.sqrt 2 * T ^ (-(1 / 2 : ℝ))
  let umin : ℝ := T / Real.sqrt (2 * b)
  let umax : ℝ := T / Real.sqrt ((1 / 2) * b)
  let s : Set ℝ := Set.Ioo umin umax
  let φ : ℝ → ℝ := fun u => T ^ 2 / (b * u ^ 2)
  let φ' : ℝ → ℝ := fun u => -(2 * T ^ 2) / (b * u ^ 3)
  have humin_gt : T / 2 < umin := by
    have hsq2b : Real.sqrt (2 * b) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    exact div_lt_div_of_pos_left hT_pos (by positivity) hsq2b
  have humax_lt : umax < 2 * T := by
    have hsqhb : (1 / 2 : ℝ) < Real.sqrt ((1 / 2) * b) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have h1 : T / Real.sqrt ((1 / 2) * b) < T / (1 / 2) :=
      div_lt_div_of_pos_left hT_pos (by norm_num) hsqhb
    linarith
  have hu_pos : ∀ u ∈ s, 0 < u := fun u hu => by linarith [hu.1, humin_gt]
  have hs : MeasurableSet s := measurableSet_Ioo
  have hderiv : ∀ u ∈ s, HasDerivWithinAt φ (φ' u) s u := by
    intro u hu
    have hup : 0 < u := hu_pos u hu
    have hden : HasDerivAt (fun x : ℝ => b * x ^ 2) (b * ((2 : ℕ) * u ^ (2 - 1))) u :=
      (hasDerivAt_pow 2 u).const_mul b
    have hdiv := (hasDerivAt_const u (T ^ 2)).div hden (by positivity)
    refine (hdiv.congr_deriv ?_).hasDerivWithinAt
    dsimp only [φ']
    push_cast
    field_simp
    ring
  have hinj : Set.InjOn φ s := by
    intro u hu v hv huv
    have hup : 0 < u := hu_pos u hu
    have hvp : 0 < v := hu_pos v hv
    dsimp only [φ] at huv
    have h1 : T ^ 2 * (b * v ^ 2) = T ^ 2 * (b * u ^ 2) := by
      rwa [div_eq_div_iff (by positivity) (by positivity)] at huv
    have hTb : 0 < T ^ 2 * b := by positivity
    have hsq : u ^ 2 = v ^ 2 := by nlinarith
    nlinarith
  have himg : φ '' s = Set.Ioo (1 / 2 : ℝ) 2 := by
    ext a
    simp only [Set.mem_image, Set.mem_Ioo, s, umin, umax, φ]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      have hup : 0 < u := by linarith [humin_gt]
      constructor
      · rw [lt_div_iff₀ (by positivity)]
        have h1 : u * Real.sqrt ((1 / 2) * b) < T := (lt_div_iff₀ (by positivity)).mp hu2
        have hnn : 0 ≤ u * Real.sqrt ((1 / 2) * b) := by positivity
        have h2 : (u * Real.sqrt ((1 / 2) * b)) ^ 2 < T ^ 2 := by nlinarith
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
        linarith
      · rw [div_lt_iff₀ (by positivity)]
        have h1 : T < u * Real.sqrt (2 * b) := (div_lt_iff₀ (by positivity)).mp hu1
        have h2 : T ^ 2 < (u * Real.sqrt (2 * b)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (2 * b)]
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
        linarith
    · rintro ⟨ha1, ha2⟩
      have ha_pos : 0 < a := by linarith
      refine ⟨T / Real.sqrt (a * b), ⟨?_, ?_⟩, ?_⟩
      · exact div_lt_div_of_pos_left hT_pos (by positivity)
          (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
      · exact div_lt_div_of_pos_left hT_pos (by positivity)
          (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
      · rw [div_pow, Real.sq_sqrt (by positivity)]
        field_simp
  have hcomp : ∀ u ∈ s, T / Real.sqrt (φ u * b) = u := by
    intro u hu
    have hup : 0 < u := hu_pos u hu
    have h1 : φ u * b = (T / u) ^ 2 := by
      dsimp only [φ]
      field_simp
    rw [h1, Real.sqrt_sq (by positivity)]
    field_simp
  let k : ℝ → ℝ := fun u =>
    (2 * T ^ 2 / (b * u ^ 3)) * (Real.sqrt u / Real.sqrt (u - (Int.floor u : ℝ)))
  have hkeq : Set.EqOn (fun u => |φ' u| • g (φ u)) k s := by
    intro u hu
    have hup : 0 < u := hu_pos u hu
    dsimp only [φ', g, k]
    rw [smul_eq_mul, hcomp u hu, ← Real.sqrt_eq_rpow, neg_div, abs_neg, abs_of_pos (by positivity)]
  let N : ℕ := Nat.ceil (2 * T)
  let C0 : ℝ := 16 * Real.sqrt 2 / Real.sqrt T
  let dom : ℝ → ℝ := fun u => C0 * (Real.sqrt (u - (Int.floor u : ℝ)))⁻¹
  have hs_sub : s ⊆ Set.Ico 0 (N : ℝ) := by
    intro u hu
    exact ⟨by linarith [hu.1, humin_gt], lt_of_lt_of_le (lt_trans hu.2 humax_lt) (Nat.le_ceil _)⟩
  have hN := integrableOn_inv_sqrt_fract_Ico N
  have hdom_int_N : MeasureTheory.IntegrableOn dom (Set.Ico 0 (N : ℝ)) := hN.1.const_mul C0
  have hdom_int_s : MeasureTheory.IntegrableOn dom s := hdom_int_N.mono_set hs_sub
  have hk_meas : Measurable k := by
    have hfl : Measurable (fun u : ℝ => (Int.floor u : ℝ)) :=
      measurable_from_top.comp Int.measurable_floor
    have h1 : Measurable (fun u : ℝ => 2 * T ^ 2 / (b * u ^ 3)) :=
      measurable_const.div (measurable_const.mul (measurable_id.pow_const 3))
    have h2 : Measurable (fun u : ℝ => Real.sqrt u / Real.sqrt (u - (Int.floor u : ℝ))) :=
      Real.continuous_sqrt.measurable.div
        (Real.continuous_sqrt.measurable.comp (measurable_id.sub hfl))
    exact h1.mul h2
  have hk_le : ∀ u ∈ s, k u ≤ dom u := by
    intro u hu
    have hup : 0 < u := hu_pos u hu
    have hu_gt : T / 2 < u := lt_trans humin_gt hu.1
    have hcoeff : (2 * T ^ 2 / (b * u ^ 3)) * Real.sqrt u ≤ C0 := by
      have hu3 : b * u ^ 3 = b * u ^ 2 * Real.sqrt u * Real.sqrt u := by
        have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hup.le
        calc b * u ^ 3 = b * u ^ 2 * u := by ring
          _ = b * u ^ 2 * (Real.sqrt u * Real.sqrt u) := by rw [hsq]
          _ = b * u ^ 2 * Real.sqrt u * Real.sqrt u := by ring
      have hrew : (2 * T ^ 2 / (b * u ^ 3)) * Real.sqrt u =
          2 * T ^ 2 / (b * u ^ 2 * Real.sqrt u) := by
        rw [hu3]
        field_simp
      rw [hrew]
      have hsqT : Real.sqrt T / Real.sqrt 2 ≤ Real.sqrt u := by
        rw [← Real.sqrt_div hT_pos.le]
        exact Real.sqrt_le_sqrt hu_gt.le
      have hsq_u : (T / 2) ^ 2 ≤ u ^ 2 := by nlinarith
      have hden_lb : (1 / 2) * (T / 2) ^ 2 * (Real.sqrt T / Real.sqrt 2) ≤
          b * u ^ 2 * Real.sqrt u := by
        have h1 : (1 / 2) * (T / 2) ^ 2 ≤ b * u ^ 2 := by nlinarith
        exact mul_le_mul h1 hsqT (by positivity) (by positivity)
      have hstep : 2 * T ^ 2 / (b * u ^ 2 * Real.sqrt u) ≤
          2 * T ^ 2 / ((1 / 2) * (T / 2) ^ 2 * (Real.sqrt T / Real.sqrt 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
      have hval : 2 * T ^ 2 / ((1 / 2) * (T / 2) ^ 2 * (Real.sqrt T / Real.sqrt 2)) = C0 := by
        dsimp only [C0]
        field_simp
        ring
      linarith
    dsimp only [k, dom]
    rw [div_eq_mul_inv (Real.sqrt u), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hk_int : MeasureTheory.IntegrableOn k s := by
    refine hdom_int_s.mono' hk_meas.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hs] with u hu
    have hup : 0 < u := hu_pos u hu
    have hkn : 0 ≤ k u := by
      dsimp only [k]
      positivity
    rw [Real.norm_of_nonneg hkn]
    exact hk_le u hu
  refine ⟨?_, ?_⟩
  · rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul hs hderiv hinj]
    exact hk_int.congr_fun hkeq.symm hs
  · have hint_eq : ∫ a in Set.Ioo (1 / 2 : ℝ) 2, g a = ∫ u in s, k u := by
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul hs hderiv hinj g]
      exact MeasureTheory.setIntegral_congr_fun hs hkeq
    have hint_le1 : ∫ u in s, k u ≤ ∫ u in s, dom u :=
      MeasureTheory.setIntegral_mono_on hk_int hdom_int_s hs hk_le
    have hint_le2 : ∫ u in s, dom u ≤ ∫ u in Set.Ico 0 (N : ℝ), dom u :=
      MeasureTheory.setIntegral_mono_set hdom_int_N
        (Filter.Eventually.of_forall fun _ => by dsimp only [dom, C0]; positivity)
        (Filter.Eventually.of_forall hs_sub)
    have hint_dom : ∫ u in Set.Ico 0 (N : ℝ), dom u = C0 * (2 * (N : ℝ)) := by
      dsimp only [dom]
      rw [MeasureTheory.integral_const_mul, hN.2]
    have hN_le : (N : ℝ) ≤ 3 * T := by
      have hlt : (N : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hrpow : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
      rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]
    rw [hint_eq, hrpow]
    calc (1 / T) * ∫ u in s, k u
        ≤ (1 / T) * (C0 * (2 * (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ ≤ (1 / T) * (C0 * (2 * (3 * T))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by dsimp only [C0]; positivity)
          linarith
      _ = 96 * Real.sqrt 2 * (Real.sqrt T)⁻¹ := by
          dsimp only [C0]
          field_simp
          ring

end Cl3DhN2Lattice
end
