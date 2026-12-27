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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.L_psi_props
import Formal.Cl3DhN2Lattice.L_compact_support
import Formal.Cl3DhN2Lattice.L_fiber_quadrant
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

open scoped MeasureTheory ENNReal in
private lemma lintegral_Ioo_scale {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Set.Ioo (0 : ℝ) 4, f x =
      ∫⁻ D in Set.Ioo (0 : ℝ) (4 * c), ENNReal.ofReal c⁻¹ * f (D / c) := by
  have himg : (fun x : ℝ => c * x) '' Set.Ioo (0 : ℝ) 4 = Set.Ioo (0 : ℝ) (4 * c) := by
    ext D
    constructor
    · rintro ⟨x, ⟨hx0, hx4⟩, rfl⟩
      exact ⟨mul_pos hc hx0, by nlinarith⟩
    · rintro ⟨hD0, hD4⟩
      refine ⟨D / c, ⟨div_pos hD0 hc, ?_⟩, mul_div_cancel₀ D hc.ne'⟩
      rw [div_lt_iff₀ hc]
      exact hD4
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 4,
      HasDerivWithinAt (fun x : ℝ => c * x) c (Set.Ioo (0 : ℝ) 4) x := by
    intro x _
    have h := ((hasDerivAt_id x).const_mul c).hasDerivWithinAt (s := Set.Ioo (0 : ℝ) 4)
    simpa only [id, mul_one] using h
  have hinj : Set.InjOn (fun x : ℝ => c * x) (Set.Ioo (0 : ℝ) 4) :=
    fun _ _ _ _ h => mul_left_cancel₀ hc.ne' h
  rw [← himg,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun x _ => ?_)
  rw [abs_of_pos hc, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul, mul_div_cancel_left₀ x hc.ne']

open scoped MeasureTheory ENNReal in
private lemma lintegral_Ioi_div {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ y in Set.Ioi (0 : ℝ), f y =
      ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (c / a ^ 2) * f (c / a) := by
  have himg : (fun a : ℝ => c / a) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact div_pos hc ha
    · intro hy
      exact ⟨c / y, div_pos hc hy, div_div_cancel₀ hc.ne'⟩
  have hderiv : ∀ a ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => c / x) (-c / a ^ 2) (Set.Ioi (0 : ℝ)) a := by
    intro a ha
    have ha' : a ≠ 0 := ne_of_gt ha
    have h := ((hasDerivAt_inv ha').const_mul c).hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    have hfn : (fun x : ℝ => c * x⁻¹) = fun x : ℝ => c / x := by
      funext x
      exact (div_eq_mul_inv c x).symm
    have hval : c * -(a ^ 2)⁻¹ = -c / a ^ 2 := by ring
    rwa [hfn, hval] at h
  have hinj : Set.InjOn (fun a : ℝ => c / a) (Set.Ioi (0 : ℝ)) := by
    intro a₁ _ a₂ _ h
    simp only [div_eq_mul_inv] at h
    exact inv_injective (mul_left_cancel₀ hc.ne' h)
  calc
    ∫⁻ y in Set.Ioi (0 : ℝ), f y
        = ∫⁻ y in (fun a : ℝ => c / a) '' Set.Ioi (0 : ℝ), f y := by rw [himg]
    _ = ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal |-c / a ^ 2| * f (c / a) :=
          MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
            measurableSet_Ioi hderiv hinj f
    _ = ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (c / a ^ 2) * f (c / a) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun a ha => ?_)
          rw [neg_div, abs_neg, abs_of_pos (div_pos hc (sq_pos_of_pos ha))]

private lemma kernel_eq_after_scale {y z D : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hD : 0 < D) (hDlt : D < 4 * y * z) :
    (y * z)⁻¹ * (2 * Real.pi / Real.sqrt ((D / (y * z)) * (4 - D / (y * z)))) =
      2 * Real.pi / Real.sqrt (D * (4 * y * z - D)) := by
  have hyz : 0 < y * z := mul_pos hy hz
  have hnum_pos : 0 < D * (4 * y * z - D) := mul_pos hD (sub_pos.mpr hDlt)
  have h1 : (D / (y * z)) * (4 - D / (y * z)) = D * (4 * y * z - D) / (y * z) ^ 2 := by
    field_simp
  rw [h1, Real.sqrt_div hnum_pos.le, Real.sqrt_sq hyz.le]
  have hsq : Real.sqrt (D * (4 * y * z - D)) ≠ 0 := (Real.sqrt_pos.mpr hnum_pos).ne'
  field_simp

private lemma cond_iff_after_inv {s T D a b : ℝ} (hs : 0 < s) (hT : 0 < T) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) :
    D < 4 * (T / s * Real.sqrt D / 2 / a) * (T / s * Real.sqrt D / 2 / b) ↔
      s * Real.sqrt (a * b) < T := by
  have hab : 0 < a * b := mul_pos ha hb
  have hlhs :
      4 * (T / s * Real.sqrt D / 2 / a) * (T / s * Real.sqrt D / 2 / b) =
        D * T ^ 2 / (s ^ 2 * (a * b)) := by
    have hDsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
    field_simp
    nlinarith [hDsq]
  rw [hlhs, lt_div_iff₀ (by positivity), mul_lt_mul_iff_right₀ hD]
  have hsq : s ^ 2 * (a * b) = (s * Real.sqrt (a * b)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hab.le]
  rw [hsq]
  exact sq_lt_sq₀ (by positivity) hT.le

private lemma kernel_eq_after_inv {s T D a b : ℝ} (hs : 0 < s) (hT : 0 < T) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hlt : s * Real.sqrt (a * b) < T) :
    let c := T / s * Real.sqrt D / 2
    (c / b ^ 2) * (c / a ^ 2) * (2 * Real.pi / Real.sqrt (D * (4 * (c / a) * (c / b) - D))) =
      Real.pi * T / (2 * s) *
        (1 / ((a * b) ^ (3 / 2 : ℝ) * Real.sqrt (1 - (s * Real.sqrt (a * b) / T) ^ 2))) := by
  intro c
  have hab : 0 < a * b := mul_pos ha hb
  have hsqrt_ab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab
  have hsq_ab : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  have hsq_D : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hc_sq : c ^ 2 = T ^ 2 * D / (4 * s ^ 2) := by
    dsimp only [c]
    rw [div_pow, mul_pow, div_pow, hsq_D]
    field_simp
    ring
  have hrad :
      D * (4 * (c / a) * (c / b) - D) =
        (D * T / (s * Real.sqrt (a * b))) ^ 2 * (1 - (s * Real.sqrt (a * b) / T) ^ 2) := by
    have h1 : 4 * (c / a) * (c / b) = 4 * c ^ 2 / (a * b) := by ring
    rw [h1, hc_sq]
    field_simp
    rw [hsq_ab]
    ring
  have hsqrt_rad :
      Real.sqrt (D * (4 * (c / a) * (c / b) - D)) =
        (D * T / (s * Real.sqrt (a * b))) * Real.sqrt (1 - (s * Real.sqrt (a * b) / T) ^ 2) := by
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h1sub : 0 < 1 - (s * Real.sqrt (a * b) / T) ^ 2 := by
    have hq_nonneg : 0 ≤ s * Real.sqrt (a * b) / T := by positivity
    have hq_lt : s * Real.sqrt (a * b) / T < 1 := (div_lt_one hT).mpr hlt
    nlinarith
  have hsqrt_1sub : 0 < Real.sqrt (1 - (s * Real.sqrt (a * b) / T) ^ 2) :=
    Real.sqrt_pos.mpr h1sub
  have hrpow : (a * b) ^ (3 / 2 : ℝ) = a * b * Real.sqrt (a * b) := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add hab, Real.rpow_one, Real.sqrt_eq_rpow]
  have hc_prod : (c / b ^ 2) * (c / a ^ 2) = c ^ 2 / (a ^ 2 * b ^ 2) := by ring
  rw [hc_prod, hc_sq, hsqrt_rad, hrpow]
  field_simp
  rw [hsq_ab]
  ring

private lemma psi_eq_zero_of_notMem_Ioo {u : ℝ} (hu : u ∉ Set.Ioo (1 / 2 : ℝ) 2) :
    psi u = 0 := by
  by_contra hne
  have hmem : u ∈ tsupport psi := subset_tsupport psi hne
  exact hu (psi_integral_eq.2.1.2.1.subset (psi_integral_eq.2.1.1 hmem))

private lemma measurable_archWeight (X T : ℝ) (s : ℕ) (η : ℝ → ℝ) (hη_meas : Measurable η) :
    Measurable (archWeight X T s η) := by
  have hY : Continuous (fun x : Fin 4 → ℝ => syzygyY x (s : ℝ)) := by
    unfold syzygyY
    fun_prop
  have hZ : Continuous (fun x : Fin 4 → ℝ => syzygyZ x (s : ℝ)) := by
    unfold syzygyZ
    fun_prop
  have hR : Continuous (fun x : Fin 4 → ℝ => syzygyR x (s : ℝ)) := by
    unfold syzygyR
    fun_prop
  have hD : Continuous (fun x : Fin 4 → ℝ => syzygyD x (s : ℝ)) := by
    unfold syzygyD
    fun_prop
  have hpsiT : Continuous (fun u : ℝ => psiT T u) := by
    unfold psiT
    exact continuous_const.mul (psi_integral_eq.1.1.continuous.comp (continuous_const.mul continuous_id))
  have hset : MeasurableSet
      {x : Fin 4 → ℝ | 0 < syzygyY x (s : ℝ) ∧ 0 < syzygyZ x (s : ℝ) ∧ 0 < syzygyD x (s : ℝ)} := by
    have hopen : IsOpen
        ({x : Fin 4 → ℝ | 0 < syzygyY x (s : ℝ)} ∩
          ({x : Fin 4 → ℝ | 0 < syzygyZ x (s : ℝ)} ∩
            {x : Fin 4 → ℝ | 0 < syzygyD x (s : ℝ)})) :=
      (isOpen_lt (continuous_const : Continuous (fun _ : Fin 4 → ℝ => (0 : ℝ))) hY).inter
        ((isOpen_lt (continuous_const : Continuous (fun _ : Fin 4 → ℝ => (0 : ℝ))) hZ).inter
          (isOpen_lt (continuous_const : Continuous (fun _ : Fin 4 → ℝ => (0 : ℝ))) hD))
    have hset_eq :
        ({x : Fin 4 → ℝ | 0 < syzygyY x (s : ℝ)} ∩
          ({x : Fin 4 → ℝ | 0 < syzygyZ x (s : ℝ)} ∩
            {x : Fin 4 → ℝ | 0 < syzygyD x (s : ℝ)})) =
        {x : Fin 4 → ℝ | 0 < syzygyY x (s : ℝ) ∧ 0 < syzygyZ x (s : ℝ) ∧
          0 < syzygyD x (s : ℝ)} := by
      ext x
      simp [Set.mem_inter_iff]
    rw [← hset_eq]
    exact hopen.measurableSet
  have hbody : Measurable (fun x : Fin 4 → ℝ =>
      η (syzygyD x (s : ℝ) / X) *
        psiT T (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyY x (s : ℝ))) *
        psiT T (Real.sqrt (syzygyD x (s : ℝ)) / (2 * syzygyZ x (s : ℝ)))) := by
    refine ((hη_meas.comp (hD.measurable.div_const X)).mul ?_).mul ?_
    · exact hpsiT.measurable.comp
        ((Real.continuous_sqrt.comp hD).measurable.div (continuous_const.mul hY).measurable)
    · exact hpsiT.measurable.comp
        ((Real.continuous_sqrt.comp hD).measurable.div (continuous_const.mul hZ).measurable)
  exact Measurable.ite hset hbody measurable_const

theorem fiberIntegral_eq (η : ℝ → ℝ) (hη_bdd : ∃ C : ℝ, ∀ u, |η u| ≤ C)
    (hη_nonneg : ∀ u, 0 ≤ η u) (hη_meas : Measurable η)
    (hη_supp : ∀ u, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0)
    (X T : ℝ) (hX : 0 < X) (hT : 4 ≤ T) (s : ℕ) (hs₁ : 1 ≤ s) (hs₂ : (s : ℝ) < 2 * T) :
    MeasureTheory.Integrable (archWeight X T s η) ∧
      fiberIntegral X T s η =
        (∫ D in Set.Ioi (0 : ℝ), η D) * (Real.pi * (s : ℝ) ^ 5 * X / (2 * T)) *
          (∫ p in {p : ℝ × ℝ | p.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ p.2 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧
              (s : ℝ) * Real.sqrt (p.1 * p.2) < T},
            psi p.1 * psi p.2 /
              ((p.1 * p.2) ^ (3 / 2 : ℝ) *
                Real.sqrt (1 - ((s : ℝ) * Real.sqrt (p.1 * p.2) / T) ^ 2))) := by
  have hTpos : 0 < T := by linarith
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hpsi_cont : Continuous psi := psi_integral_eq.1.1.continuous
  have hpsi_nonneg : ∀ u, 0 ≤ psi u := psi_integral_eq.1.2
  have harch_meas : Measurable (archWeight X T s η) := measurable_archWeight X T s η hη_meas
  have hpsiT_props := psi_integral_eq.2.2.2.2.2 T hTpos
  have harch_nonneg : ∀ x : Fin 4 → ℝ, 0 ≤ archWeight X T s η x := by
    intro x
    have haux : ∀ y z D : ℝ,
        0 ≤ if 0 < y ∧ 0 < z ∧ 0 < D then
          η (D / X) * psiT T (Real.sqrt D / (2 * y)) * psiT T (Real.sqrt D / (2 * z))
        else 0 := fun y z D => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (hη_nonneg _) (hpsiT_props.1 _).1) (hpsiT_props.1 _).1
      · exact le_rfl
    exact haux _ _ _
  obtain ⟨C, hC⟩ := hη_bdd
  have hC_nonneg : 0 ≤ C := (abs_nonneg (η 0)).trans (hC 0)
  have hM_nonneg : 0 ≤ sSup (Set.range psi) := psi_integral_eq.2.2.2.1.le
  -- Part 1: Bochner integrability of archWeight via boundedness + compact support
  have harch_int : MeasureTheory.Integrable (archWeight X T s η) := by
    set B : ℝ := 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
    set K : ℝ := C * (sSup (Set.range psi) / T) * (sSup (Set.range psi) / T)
    have hK_int : MeasureTheory.Integrable
        ((Metric.ball (0 : Fin 4 → ℝ) B).indicator (fun _ => K)) :=
      (MeasureTheory.integrableOn_const
        (by exact MeasureTheory.measure_ball_lt_top.ne)).integrable_indicator
        Metric.isOpen_ball.measurableSet
    have hsupp := (rescaledWeight_support_bound X T s η hX hTpos hs₁ hη_nonneg hη_supp).2.2.2
    refine hK_int.mono' harch_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (harch_nonneg x)]
    by_cases hx : archWeight X T s η x = 0
    · rw [hx]
      exact Set.indicator_nonneg (fun _ _ => by positivity) x
    · have hmem : x ∈ Metric.ball (0 : Fin 4 → ℝ) B := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hsupp x hx
      rw [Set.indicator_of_mem hmem]
      have haux : ∀ y z D : ℝ,
          (if 0 < y ∧ 0 < z ∧ 0 < D then
            η (D / X) * psiT T (Real.sqrt D / (2 * y)) * psiT T (Real.sqrt D / (2 * z))
          else 0) ≤ K := fun y z D => by
        split_ifs
        · refine mul_le_mul (mul_le_mul ((le_abs_self _).trans (hC _)) (hpsiT_props.1 _).2
              (hpsiT_props.1 _).1 hC_nonneg) (hpsiT_props.1 _).2 (hpsiT_props.1 _).1 ?_
          positivity
        · positivity
      exact haux _ _ _
  refine ⟨harch_int, ?_⟩
  -- Part 2: Closed-form evaluation via lintegral substitutions
  set R : ℝ := T / (s : ℝ)
  have hRpos : 0 < R := div_pos hTpos hspos
  set S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧ p.2 ∈ Set.Ioo (1 / 2 : ℝ) 2 ∧
      (s : ℝ) * Real.sqrt (p.1 * p.2) < T}
  set g : ℝ × ℝ → ℝ := fun p =>
    psi p.1 * psi p.2 /
      ((p.1 * p.2) ^ (3 / 2 : ℝ) *
        Real.sqrt (1 - ((s : ℝ) * Real.sqrt (p.1 * p.2) / T) ^ 2))
  set H : ℝ → ℝ → ℝ → ENNReal := fun z y D =>
    if D < 4 * y * z then
      ENNReal.ofReal
        (η D * psi (R * Real.sqrt D / (2 * y)) * psi (R * Real.sqrt D / (2 * z)) *
          (2 * Real.pi / Real.sqrt (D * (4 * y * z - D))))
    else 0
  set G : ℝ × ℝ → ENNReal := fun p =>
    if (s : ℝ) * Real.sqrt (p.1 * p.2) < T then ENNReal.ofReal (g p) else 0
  have hS_open : IsOpen S := by
    have h1 : IsOpen {p : ℝ × ℝ | p.1 ∈ Set.Ioo (1 / 2 : ℝ) 2} :=
      isOpen_Ioo.preimage continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ | p.2 ∈ Set.Ioo (1 / 2 : ℝ) 2} :=
      isOpen_Ioo.preimage continuous_snd
    have h3 : IsOpen {p : ℝ × ℝ | (s : ℝ) * Real.sqrt (p.1 * p.2) < T} :=
      isOpen_lt (continuous_const.mul (Real.continuous_sqrt.comp (continuous_fst.mul continuous_snd)))
        continuous_const
    exact h1.inter (h2.inter h3)
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hg_meas : Measurable g := by
    refine ((hpsi_cont.measurable.comp measurable_fst).mul
      (hpsi_cont.measurable.comp measurable_snd)).div ?_
    refine ((measurable_fst.mul measurable_snd).pow_const (3 / 2 : ℝ)).mul ?_
    exact Real.continuous_sqrt.measurable.comp
      (measurable_const.sub
        (((measurable_const.mul
          (Real.continuous_sqrt.measurable.comp (measurable_fst.mul measurable_snd))).div_const
          T).pow_const 2))
  have hH_meas : Measurable (fun t : ℝ × ℝ × ℝ => H t.1 t.2.1 t.2.2) := by
    have hcond : MeasurableSet {t : ℝ × ℝ × ℝ | t.2.2 < 4 * t.2.1 * t.1} :=
      (isOpen_lt (continuous_snd.comp continuous_snd)
        ((continuous_const.mul (continuous_fst.comp continuous_snd)).mul
          continuous_fst)).measurableSet
    refine Measurable.ite hcond (Measurable.ennreal_ofReal ?_) measurable_const
    have hfz : Measurable (fun t : ℝ × ℝ × ℝ => t.1) := measurable_fst
    have hfy : Measurable (fun t : ℝ × ℝ × ℝ => t.2.1) := measurable_fst.comp measurable_snd
    have hfD : Measurable (fun t : ℝ × ℝ × ℝ => t.2.2) := measurable_snd.comp measurable_snd
    have hsqrtD : Measurable (fun t : ℝ × ℝ × ℝ => Real.sqrt t.2.2) :=
      Real.continuous_sqrt.measurable.comp hfD
    refine (((hη_meas.comp hfD).mul
      (hpsi_cont.measurable.comp ((measurable_const.mul hsqrtD).div (measurable_const.mul hfy)))).mul
      (hpsi_cont.measurable.comp ((measurable_const.mul hsqrtD).div (measurable_const.mul hfz)))).mul
      (measurable_const.div (Real.continuous_sqrt.measurable.comp
        (hfD.mul (((measurable_const.mul hfy).mul hfz).sub hfD))))
  -- Step 0: Quadrant reduction
  have hquad := fiberIntegral_quadrant_reduction η hη_meas hη_nonneg
    ⟨C, fun u => (le_abs_self _).trans (hC u)⟩ hη_supp X T hX hTpos s hs₁ hs₂
  -- Step 1: Substitute D = y * z * lam in the inner integral
  have hstep1 :
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun z =>
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun y =>
              MeasureTheory.lintegral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) 4))
                (fun lam =>
                  ENNReal.ofReal
                    (η (y * z * lam) *
                      psi (R * Real.sqrt (y * z * lam) / (2 * y)) *
                      psi (R * Real.sqrt (y * z * lam) / (2 * z)) *
                      (2 * Real.pi / Real.sqrt (lam * (4 - lam))))))) =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun z =>
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun y =>
              MeasureTheory.lintegral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
                (fun D => H z y D))) := by
    refine MeasureTheory.setLIntegral_congr_fun
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) (fun z hz => ?_)
    refine MeasureTheory.setLIntegral_congr_fun
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) (fun y hy => ?_)
    have hyz : 0 < y * z := mul_pos hy hz
    rw [lintegral_Ioo_scale hyz]
    have hset_eq : Set.Ioo (0 : ℝ) (4 * (y * z)) = Set.Iio (4 * y * z) ∩ Set.Ioi (0 : ℝ) := by
      ext D
      simp only [Set.mem_Ioo, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, mul_assoc]
      exact and_comm
    rw [hset_eq, ← MeasureTheory.Measure.restrict_restrict
        (measurableSet_Iio : MeasurableSet (Set.Iio (4 * y * z))),
      ← MeasureTheory.lintegral_indicator
        (measurableSet_Iio : MeasurableSet (Set.Iio (4 * y * z)))]
    refine MeasureTheory.setLIntegral_congr_fun
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) (fun D hD => ?_)
    simp only [H, Set.indicator_apply, Set.mem_Iio]
    split_ifs with hDlt
    · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hyz.le)]
      congr 1
      rw [mul_div_cancel₀ D hyz.ne']
      have hk := kernel_eq_after_scale hy hz hD hDlt
      calc
        (y * z)⁻¹ *
            (η D * psi (R * Real.sqrt D / (2 * y)) * psi (R * Real.sqrt D / (2 * z)) *
              (2 * Real.pi / Real.sqrt (D / (y * z) * (4 - D / (y * z)))))
            = η D * psi (R * Real.sqrt D / (2 * y)) * psi (R * Real.sqrt D / (2 * z)) *
                ((y * z)⁻¹ *
                  (2 * Real.pi / Real.sqrt (D / (y * z) * (4 - D / (y * z))))) := by ring
        _ = η D * psi (R * Real.sqrt D / (2 * y)) * psi (R * Real.sqrt D / (2 * z)) *
              (2 * Real.pi / Real.sqrt (D * (4 * y * z - D))) := by rw [hk]
    · rfl
  -- Step 2: Swap D to the outside via Tonelli
  have hstep2 :
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun z =>
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun y =>
              MeasureTheory.lintegral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
                (fun D => H z y D))) =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun D =>
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun z =>
              MeasureTheory.lintegral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
                (fun y => H z y D))) := by
    have hinner : ∀ z : ℝ,
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun y =>
            MeasureTheory.lintegral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
              (fun D => H z y D)) =
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun D =>
            MeasureTheory.lintegral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
              (fun y => H z y D)) := fun z =>
      MeasureTheory.lintegral_lintegral_swap
        (hH_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp_rw [hinner]
    have houter_meas : Measurable (fun q : ℝ × ℝ =>
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun y => H q.1 y q.2)) :=
      (hH_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
    exact MeasureTheory.lintegral_lintegral_swap houter_meas.aemeasurable
  -- Step 3: For fixed D > 0, substitute y = c / a and z = c / b with c = R * sqrt D / 2
  have hstep3 :
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun D =>
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun z =>
              MeasureTheory.lintegral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
                (fun y => H z y D))) =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun D => ENNReal.ofReal (η D)) *
        (ENNReal.ofReal (Real.pi * T / (2 * (s : ℝ))) *
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun b =>
              MeasureTheory.lintegral
                (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
                (fun a => G (a, b)))) := by
    rw [← MeasureTheory.lintegral_mul_const _ hη_meas.ennreal_ofReal]
    refine MeasureTheory.setLIntegral_congr_fun
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) (fun D hD => ?_)
    have hDpos : 0 < D := hD
    set c : ℝ := R * Real.sqrt D / 2
    have hc : 0 < c := by positivity
    rw [lintegral_Ioi_div hc]
    have hconst_pull :
        ENNReal.ofReal (η D) *
          (ENNReal.ofReal (Real.pi * T / (2 * (s : ℝ))) *
            MeasureTheory.lintegral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
              (fun b =>
                MeasureTheory.lintegral
                  (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
                  (fun a => G (a, b)))) =
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun b =>
            MeasureTheory.lintegral
              (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
              (fun a =>
                ENNReal.ofReal (η D) * (ENNReal.ofReal (Real.pi * T / (2 * (s : ℝ))) * G (a, b)))) := by
      simp_rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hconst_pull]
    refine MeasureTheory.setLIntegral_congr_fun
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) (fun b hb => ?_)
    rw [lintegral_Ioi_div hc,
      ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_congr_fun
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) (fun a ha => ?_)
    simp only [H, G]
    have hiff : D < 4 * (c / a) * (c / b) ↔ (s : ℝ) * Real.sqrt (a * b) < T :=
      cond_iff_after_inv hspos hTpos hDpos ha hb
    by_cases hlt : (s : ℝ) * Real.sqrt (a * b) < T
    · rw [if_pos (hiff.mpr hlt), if_pos hlt]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hη_nonneg D)]
      congr 1
      have hca : R * Real.sqrt D / (2 * (c / a)) = a := by
        have h2c : 2 * c = R * Real.sqrt D := by dsimp only [c]; ring
        rw [← h2c]
        field_simp
      have hcb : R * Real.sqrt D / (2 * (c / b)) = b := by
        have h2c : 2 * c = R * Real.sqrt D := by dsimp only [c]; ring
        rw [← h2c]
        field_simp
      rw [hca, hcb]
      have hk := kernel_eq_after_inv hspos hTpos hDpos ha hb hlt
      dsimp only [g]
      calc
        c / b ^ 2 * (c / a ^ 2) *
            (η D * psi a * psi b *
              (2 * Real.pi / Real.sqrt (D * (4 * (c / a) * (c / b) - D))))
            = η D * (psi a * psi b) *
                (c / b ^ 2 * (c / a ^ 2) *
                  (2 * Real.pi / Real.sqrt (D * (4 * (c / a) * (c / b) - D)))) := by ring
        _ = η D * (psi a * psi b) *
              (Real.pi * T / (2 * (s : ℝ)) *
                (1 / ((a * b) ^ (3 / 2 : ℝ) *
                  Real.sqrt (1 - ((s : ℝ) * Real.sqrt (a * b) / T) ^ 2)))) := by rw [hk]
        _ = η D * (Real.pi * T / (2 * (s : ℝ)) *
              (psi a * psi b /
                ((a * b) ^ (3 / 2 : ℝ) *
                  Real.sqrt (1 - ((s : ℝ) * Real.sqrt (a * b) / T) ^ 2)))) := by ring
    · rw [if_neg (mt hiff.mp hlt), if_neg hlt]
      simp
  -- Step 4: Identify the iterated (b, a)-integral with the 2D set lintegral over S
  have hstep4 :
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun b =>
          MeasureTheory.lintegral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun a => G (a, b))) =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume S)
        (fun p => ENNReal.ofReal (g p)) := by
    symm
    rw [← MeasureTheory.lintegral_indicator hS_meas, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.lintegral_prod_symm _ (hg_meas.ennreal_ofReal.indicator hS_meas).aemeasurable,
      ← MeasureTheory.lintegral_indicator
        (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
    refine MeasureTheory.lintegral_congr (fun b => ?_)
    by_cases hb : b ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hb,
        ← MeasureTheory.lintegral_indicator
          (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
      refine MeasureTheory.lintegral_congr (fun a => ?_)
      by_cases hp : (a, b) ∈ S
      · have ha : a ∈ Set.Ioi (0 : ℝ) := by
          change 0 < a
          linarith [hp.1.1]
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem ha]
        simp only [G, if_pos hp.2.2]
      · rw [Set.indicator_of_notMem hp]
        by_cases ha : a ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem ha]
          simp only [G]
          split_ifs with hlt
          · by_cases ha' : a ∈ Set.Ioo (1 / 2 : ℝ) 2
            · have hb' : b ∉ Set.Ioo (1 / 2 : ℝ) 2 := fun hb' => hp ⟨ha', hb', hlt⟩
              simp [g, psi_eq_zero_of_notMem_Ioo hb']
            · simp [g, psi_eq_zero_of_notMem_Ioo ha']
          · rfl
        · rw [Set.indicator_of_notMem ha]
    · rw [Set.indicator_of_notMem hb]
      have hzero : ∀ a : ℝ, S.indicator (fun p => ENNReal.ofReal (g p)) (a, b) = 0 := by
        intro a
        apply Set.indicator_of_notMem
        intro hp
        apply hb
        change 0 < b
        linarith [hp.2.1.1]
      simp [hzero]
  -- Combine lintegral steps
  have hlintegral_eq :
      MeasureTheory.lintegral (MeasureTheory.volume : MeasureTheory.Measure (Fin 4 → ℝ))
        (fun x => ENNReal.ofReal (archWeight X T s η x)) =
      MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun D => ENNReal.ofReal (η D)) *
        ENNReal.ofReal (Real.pi * (s : ℝ) ^ 5 * X / (2 * T)) *
        MeasureTheory.lintegral
          (MeasureTheory.Measure.restrict MeasureTheory.volume S)
          (fun p => ENNReal.ofReal (g p)) := by
    rw [hquad, hstep1, hstep2, hstep3, hstep4]
    have hpref :
        ENNReal.ofReal ((s : ℝ) ^ 6 * X / T ^ 2) *
          ENNReal.ofReal (Real.pi * T / (2 * (s : ℝ))) =
        ENNReal.ofReal (Real.pi * (s : ℝ) ^ 5 * X / (2 * T)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    rw [← hpref]
    ring
  -- Convert ENNReal lintegral identity to Bochner integral identity
  have hL_arch : fiberIntegral X T s η =
      (MeasureTheory.lintegral (MeasureTheory.volume : MeasureTheory.Measure (Fin 4 → ℝ))
        (fun x => ENNReal.ofReal (archWeight X T s η x))).toReal :=
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall harch_nonneg) harch_meas.aestronglyMeasurable
  have hL_eta : (∫ D in Set.Ioi (0 : ℝ), η D) =
      (MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
        (fun D => ENNReal.ofReal (η D))).toReal :=
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hη_nonneg) hη_meas.aestronglyMeasurable
  have hg_nonneg_ae :
      0 ≤ᵐ[MeasureTheory.Measure.restrict MeasureTheory.volume S] g := by
    filter_upwards [MeasureTheory.ae_restrict_mem hS_meas] with p hp
    have hp1 : 0 < p.1 := by linarith [hp.1.1]
    have hp2 : 0 < p.2 := by linarith [hp.2.1.1]
    exact div_nonneg (mul_nonneg (hpsi_nonneg p.1) (hpsi_nonneg p.2))
      (mul_nonneg (Real.rpow_nonneg (mul_pos hp1 hp2).le _) (Real.sqrt_nonneg _))
  have hL_g : (∫ p in S, g p) =
      (MeasureTheory.lintegral
        (MeasureTheory.Measure.restrict MeasureTheory.volume S)
        (fun p => ENNReal.ofReal (g p))).toReal :=
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae hg_nonneg_ae hg_meas.aestronglyMeasurable
  change fiberIntegral X T s η =
    (∫ D in Set.Ioi (0 : ℝ), η D) * (Real.pi * (s : ℝ) ^ 5 * X / (2 * T)) * (∫ p in S, g p)
  rw [hL_arch, hL_eta, hL_g, hlintegral_eq, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

end Cl3DhN2Lattice
end
