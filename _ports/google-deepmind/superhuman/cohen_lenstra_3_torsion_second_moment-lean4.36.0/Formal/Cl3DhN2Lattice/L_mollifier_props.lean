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
import Formal.Cl3DhN2Lattice.D_mollifier

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma contDiff_iteratedDeriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j g)
  | 0 => by
    simpa only [iteratedDeriv_zero] using hg
  | j + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp (contDiff_iteratedDeriv_infty hg j)).2

private lemma hasCompactSupport_deriv_real {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (deriv f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf.isCompact ?_
  intro x hx
  by_contra h
  have h0 : Filter.EventuallyEq (nhds x) f 0 := notMem_tsupport_iff_eventuallyEq.mp h
  have hd : deriv f x = deriv (0 : ℝ → ℝ) x := h0.deriv_eq
  have hz : deriv (0 : ℝ → ℝ) x = 0 := deriv_const x (0 : ℝ)
  exact hx (hd.trans hz)

private lemma hasCompactSupport_iteratedDeriv_real {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∀ j : ℕ, HasCompactSupport (iteratedDeriv j f)
  | 0 => by
    simpa only [iteratedDeriv_zero] using hf
  | j + 1 => by
    rw [iteratedDeriv_succ]
    exact hasCompactSupport_deriv_real (hasCompactSupport_iteratedDeriv_real hf j)

private lemma hasDerivAt_integral_sub_const {g : ℝ → ℝ} (hg : Continuous g) (a u : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..(x - a), g t) (g (u - a)) u := by
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 (u - a))
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at h1 ⊢
  simpa only [sub_add_eq_add_sub, smul_eq_mul] using h1

private lemma hasDerivAt_integral_sub_interval {g : ℝ → ℝ} (hg : Continuous g) (a b u : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ t in (x - b)..(x - a), g t) (g (u - a) - g (u - b)) u := by
  have hsplit : (fun x : ℝ => ∫ t in (x - b)..(x - a), g t) =
      fun x => (∫ t in (0 : ℝ)..(x - a), g t) - (∫ t in (0 : ℝ)..(x - b), g t) := by
    ext x
    have h := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume)
      (hg.intervalIntegrable 0 (x - b)) (hg.intervalIntegrable (x - b) (x - a))
    linarith
  rw [hsplit]
  exact (hasDerivAt_integral_sub_const hg a u).sub (hasDerivAt_integral_sub_const hg b u)

private lemma contDiff_conv_interval {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => ∫ y in a..b, g (u - y)) := by
  have heq : (fun u : ℝ => ∫ y in a..b, g (u - y)) =
      fun u => ∫ t in (u - b)..(u - a), g t :=
    funext fun u => intervalIntegral.integral_comp_sub_left g u
  rw [heq, contDiff_infty_iff_deriv]
  refine ⟨fun u => (hasDerivAt_integral_sub_interval hg.continuous a b u).differentiableAt, ?_⟩
  have hderiv : deriv (fun u : ℝ => ∫ t in (u - b)..(u - a), g t) =
      fun u => g (u - a) - g (u - b) :=
    funext fun u => (hasDerivAt_integral_sub_interval hg.continuous a b u).deriv
  rw [hderiv]
  exact (hg.comp (contDiff_id.sub contDiff_const)).sub
    (hg.comp (contDiff_id.sub contDiff_const))

private lemma iteratedDeriv_conv_interval {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b : ℝ) :
    ∀ (j : ℕ) (u : ℝ),
      iteratedDeriv j (fun x : ℝ => ∫ y in a..b, g (x - y)) u =
        ∫ t in (u - b)..(u - a), iteratedDeriv j g t
  | 0, u => by
    rw [iteratedDeriv_zero, iteratedDeriv_zero]
    exact intervalIntegral.integral_comp_sub_left g u
  | j + 1, u => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun x : ℝ => ∫ y in a..b, g (x - y)) =
        fun x => ∫ t in (x - b)..(x - a), iteratedDeriv j g t :=
      funext (iteratedDeriv_conv_interval hg a b j)
    rw [hfun]
    have hgj := contDiff_iteratedDeriv_infty hg j
    rw [(hasDerivAt_integral_sub_interval hgj.continuous a b u).deriv]
    have hgj1 := contDiff_iteratedDeriv_infty hg (j + 1)
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      rw [iteratedDeriv_succ]
      exact ((contDiff_infty_iff_deriv.mp hgj).1 t).hasDerivAt
    · exact hgj1.continuous.intervalIntegrable _ _

private lemma abs_iteratedDeriv_conv_interval_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcs : HasCompactSupport g)
    {a b : ℝ} (hab : a ≤ b) (j : ℕ) (u : ℝ) :
    |iteratedDeriv j (fun x : ℝ => ∫ y in a..b, g (x - y)) u| ≤
      ∫ t : ℝ, |iteratedDeriv j g t| := by
  rw [iteratedDeriv_conv_interval hg a b j u, intervalIntegral.integral_of_le (by linarith)]
  have h1 : |∫ t in Set.Ioc (u - b) (u - a), iteratedDeriv j g t| ≤
      ∫ t in Set.Ioc (u - b) (u - a), |iteratedDeriv j g t| := by
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume.restrict (Set.Ioc (u - b) (u - a)))
        (iteratedDeriv j g)
  refine h1.trans ?_
  apply MeasureTheory.setIntegral_le_integral
  · exact (contDiff_iteratedDeriv_infty hg j).continuous.abs.integrable_of_hasCompactSupport
      ((hasCompactSupport_iteratedDeriv_real hcs j).comp_left abs_zero)
  · exact Filter.Eventually.of_forall fun _ => abs_nonneg _

private lemma rhoBump_integral_pos : 0 < ∫ w : ℝ, rhoBump w := by
  have h_rhoBump_int : MeasureTheory.Integrable rhoBump :=
    rhoBump.continuous.integrable_of_hasCompactSupport rhoBump.hasCompactSupport
  have h_one : ∀ w ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8), rhoBump w = 1 := by
    intro w hw
    apply rhoBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    change -(1 / 8 : ℝ) ≤ w ∧ w ≤ 1 / 8
    exact ⟨by linarith [hw.1], hw.2⟩
  have h_set : (∫ w in Set.Icc (-1 / 8 : ℝ) (1 / 8), rhoBump w) = 1 / 4 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc h_one,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      MeasureTheory.Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have h_le : (∫ w in Set.Icc (-1 / 8 : ℝ) (1 / 8), rhoBump w) ≤ ∫ w : ℝ, rhoBump w :=
    MeasureTheory.setIntegral_le_integral h_rhoBump_int
      (Filter.Eventually.of_forall fun _ => rhoBump.nonneg)
  linarith

private lemma dyadicMollifier_contDiff : ContDiff ℝ (⊤ : ℕ∞) dyadicMollifier :=
  contDiff_const.mul rhoBump.contDiff

private lemma dyadicMollifier_nonneg (t : ℝ) : 0 ≤ dyadicMollifier t :=
  mul_nonneg (inv_nonneg.mpr rhoBump_integral_pos.le) rhoBump.nonneg

private lemma dyadicMollifier_eq_zero_of_notMem {t : ℝ}
    (ht : t ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4)) : dyadicMollifier t = 0 := by
  simp only [dyadicMollifier]
  have hz : rhoBump t = 0 := by
    apply rhoBump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    change (1 / 4 : ℝ) ≤ |t|
    by_contra hlt
    have hlt' : |t| < 1 / 4 := lt_of_not_ge hlt
    rw [abs_lt] at hlt'
    exact ht ⟨by linarith, by linarith⟩
  rw [hz, mul_zero]

private lemma dyadicMollifier_hasCompactSupport : HasCompactSupport dyadicMollifier :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ ht => by_contra fun h => ht (dyadicMollifier_eq_zero_of_notMem h))

private lemma dyadicMollifier_integral : (∫ t : ℝ, dyadicMollifier t) = 1 := by
  simp only [dyadicMollifier]
  rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ rhoBump_integral_pos.ne']

private lemma iteratedDeriv_rhoScaled {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ (j : ℕ) (t : ℝ),
      iteratedDeriv j (rhoScaled ε₀) t =
        (ε₀ ^ (j + 1))⁻¹ * iteratedDeriv j dyadicMollifier (t / ε₀)
  | 0, t => by
    simp [iteratedDeriv_zero, rhoScaled]
  | j + 1, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (rhoScaled ε₀) =
        fun x => (ε₀ ^ (j + 1))⁻¹ * iteratedDeriv j dyadicMollifier (x / ε₀) :=
      funext (iteratedDeriv_rhoScaled hε₀ j)
    rw [hfun]
    have hd1 : HasDerivAt (fun x : ℝ => x / ε₀) ε₀⁻¹ t := by
      simpa [one_div] using (hasDerivAt_id t).div_const ε₀
    have hdj := contDiff_iteratedDeriv_infty dyadicMollifier_contDiff j
    have hd2 : HasDerivAt (iteratedDeriv j dyadicMollifier)
        (iteratedDeriv (j + 1) dyadicMollifier (t / ε₀)) (t / ε₀) := by
      rw [iteratedDeriv_succ]
      exact ((contDiff_infty_iff_deriv.mp hdj).1 (t / ε₀)).hasDerivAt
    have hd : HasDerivAt (fun x : ℝ => iteratedDeriv j dyadicMollifier (x / ε₀))
        (ε₀⁻¹ • iteratedDeriv (j + 1) dyadicMollifier (t / ε₀)) t := by
      simpa only [Function.comp_def] using hd2.scomp t hd1
    rw [deriv_const_mul _ hd.differentiableAt, hd.deriv, smul_eq_mul, pow_succ, mul_inv]
    ring

private lemma rhoScaled_contDiff (ε₀ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rhoScaled ε₀) :=
  contDiff_const.mul (dyadicMollifier_contDiff.comp (contDiff_id.div_const ε₀))

private lemma rhoScaled_nonneg {ε₀ : ℝ} (hε₀ : 0 < ε₀) (t : ℝ) : 0 ≤ rhoScaled ε₀ t :=
  mul_nonneg (inv_nonneg.mpr hε₀.le) (dyadicMollifier_nonneg _)

private lemma rhoScaled_eq_zero_of_notMem {ε₀ : ℝ} (hε₀ : 0 < ε₀) {t : ℝ}
    (ht : t ∉ Set.Icc (-ε₀ / 4) (ε₀ / 4)) : rhoScaled ε₀ t = 0 := by
  simp only [rhoScaled]
  have hnot : t / ε₀ ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
    intro hmem
    apply ht
    refine ⟨?_, ?_⟩
    · have h1 := (le_div_iff₀ hε₀).mp hmem.1
      linarith
    · have h2 := (div_le_iff₀ hε₀).mp hmem.2
      linarith
  rw [dyadicMollifier_eq_zero_of_notMem hnot, mul_zero]

private lemma rhoScaled_hasCompactSupport {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    HasCompactSupport (rhoScaled ε₀) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ ht => by_contra fun h => ht (rhoScaled_eq_zero_of_notMem hε₀ h))

private lemma rhoScaled_integrable {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    MeasureTheory.Integrable (rhoScaled ε₀) :=
  (rhoScaled_contDiff ε₀).continuous.integrable_of_hasCompactSupport
    (rhoScaled_hasCompactSupport hε₀)

private lemma rhoScaled_integral {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    (∫ t : ℝ, rhoScaled ε₀ t) = 1 := by
  simp only [rhoScaled]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.Measure.integral_comp_div,
    smul_eq_mul, abs_of_pos hε₀, dyadicMollifier_integral, mul_one,
    inv_mul_cancel₀ hε₀.ne']

private lemma integral_abs_iteratedDeriv_rhoScaled {ε₀ : ℝ} (hε₀ : 0 < ε₀) (j : ℕ) :
    (∫ t : ℝ, |iteratedDeriv j (rhoScaled ε₀) t|) = mollifierBound j * (ε₀ ^ j)⁻¹ := by
  have hpow_pos : 0 < (ε₀ ^ (j + 1))⁻¹ := by positivity
  simp_rw [iteratedDeriv_rhoScaled hε₀ j, abs_mul, abs_of_pos hpow_pos]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_div
      (g := fun w : ℝ => |iteratedDeriv j dyadicMollifier w|) (a := ε₀),
    smul_eq_mul, abs_of_pos hε₀]
  calc (ε₀ ^ (j + 1))⁻¹ * (ε₀ * ∫ w : ℝ, |iteratedDeriv j dyadicMollifier w|)
      = (ε₀ ^ j)⁻¹ * (ε₀⁻¹ * ε₀) * mollifierBound j := by
          rw [pow_succ, mul_inv, mollifierBound]; ring
    _ = mollifierBound j * (ε₀ ^ j)⁻¹ := by
          rw [inv_mul_cancel₀ hε₀.ne', mul_one, mul_comm]

private lemma conv_rhoScaled_eq_set {ε₀ a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    (∫ y in a..b, rhoScaled ε₀ (u - y)) =
      ∫ t in Set.Ioc (u - b) (u - a), rhoScaled ε₀ t := by
  rw [intervalIntegral.integral_comp_sub_left (rhoScaled ε₀) u,
    intervalIntegral.integral_of_le (by linarith)]

private lemma conv_rhoScaled_nonneg {ε₀ a b : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b) (u : ℝ) :
    0 ≤ ∫ y in a..b, rhoScaled ε₀ (u - y) := by
  rw [conv_rhoScaled_eq_set hab u]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t _ => rhoScaled_nonneg hε₀ t

private lemma conv_rhoScaled_le_one {ε₀ a b : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b) (u : ℝ) :
    (∫ y in a..b, rhoScaled ε₀ (u - y)) ≤ 1 := by
  rw [conv_rhoScaled_eq_set hab u, ← rhoScaled_integral hε₀]
  exact MeasureTheory.setIntegral_le_integral (rhoScaled_integrable hε₀)
    (Filter.Eventually.of_forall (rhoScaled_nonneg hε₀))

private lemma conv_rhoScaled_zero_of_lt {ε₀ a b : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b)
    {u : ℝ} (hu : u < a - ε₀ / 4) : (∫ y in a..b, rhoScaled ε₀ (u - y)) = 0 := by
  rw [conv_rhoScaled_eq_set hab u]
  have hz : ∀ t ∈ Set.Ioc (u - b) (u - a), rhoScaled ε₀ t = 0 := fun _ ht =>
    rhoScaled_eq_zero_of_notMem hε₀ fun hmem => by linarith [ht.2, hmem.1]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hz, MeasureTheory.integral_zero]

private lemma conv_rhoScaled_zero_of_gt {ε₀ a b : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b)
    {u : ℝ} (hu : b + ε₀ / 4 < u) : (∫ y in a..b, rhoScaled ε₀ (u - y)) = 0 := by
  rw [conv_rhoScaled_eq_set hab u]
  have hz : ∀ t ∈ Set.Ioc (u - b) (u - a), rhoScaled ε₀ t = 0 := fun _ ht =>
    rhoScaled_eq_zero_of_notMem hε₀ fun hmem => by linarith [ht.1, hmem.2]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hz, MeasureTheory.integral_zero]

private lemma conv_rhoScaled_tsupport {ε₀ a b : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b) :
    tsupport (fun u : ℝ => ∫ y in a..b, rhoScaled ε₀ (u - y)) ⊆
      Set.Icc (a - ε₀ / 4) (b + ε₀ / 4) := by
  refine closure_minimal ?_ isClosed_Icc
  intro u hu
  by_contra hnot
  simp only [Set.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact hu (conv_rhoScaled_zero_of_lt hε₀ hab hlt)
  · exact hu (conv_rhoScaled_zero_of_gt hε₀ hab hgt)

private lemma conv_rhoScaled_integral_Ioi {ε₀ a b : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b)
    (ha : 0 < a - ε₀ / 4) :
    (∫ u in Set.Ioi (0 : ℝ), ∫ y in a..b, rhoScaled ε₀ (u - y)) = b - a := by
  have h_to_univ :
      (∫ u in Set.Ioi (0 : ℝ), ∫ y in a..b, rhoScaled ε₀ (u - y)) =
        ∫ u : ℝ, ∫ y in a..b, rhoScaled ε₀ (u - y) := by
    apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    simp only [Set.mem_Ioi, not_lt] at hu
    exact conv_rhoScaled_zero_of_lt hε₀ hab (by linarith)
  rw [h_to_univ]
  simp_rw [intervalIntegral.integral_of_le hab]
  have h_prod_int : MeasureTheory.Integrable
      (Function.uncurry fun u y : ℝ => rhoScaled ε₀ (u - y))
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioc a b))) := by
    have haesm : MeasureTheory.AEStronglyMeasurable
        (Function.uncurry fun u y : ℝ => rhoScaled ε₀ (u - y))
        (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioc a b))) :=
      ((rhoScaled_contDiff ε₀).continuous.comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable
    rw [MeasureTheory.integrable_prod_iff' haesm]
    refine ⟨Filter.Eventually.of_forall fun y => (rhoScaled_integrable hε₀).comp_sub_right y, ?_⟩
    have hnorm_eq : (fun y : ℝ => ∫ u : ℝ, ‖rhoScaled ε₀ (u - y)‖) = fun _ => (1 : ℝ) := by
      ext y
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (rhoScaled_nonneg hε₀ _)]
      rw [MeasureTheory.integral_sub_right_eq_self, rhoScaled_integral hε₀]
    change MeasureTheory.Integrable (fun y : ℝ => ∫ u : ℝ, ‖rhoScaled ε₀ (u - y)‖)
      (MeasureTheory.volume.restrict (Set.Ioc a b))
    rw [hnorm_eq]
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    exact MeasureTheory.integrable_const (1 : ℝ)
  rw [MeasureTheory.integral_integral_swap h_prod_int]
  have h_inner : ∀ y : ℝ, (∫ u : ℝ, rhoScaled ε₀ (u - y)) = 1 := fun _ => by
    rw [MeasureTheory.integral_sub_right_eq_self, rhoScaled_integral hε₀]
  simp_rw [h_inner]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
    MeasureTheory.Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem dyadicMollifier_props (ε₀ : ℝ) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 8) :
    (ContDiff ℝ (⊤ : ℕ∞) dyadicMollifier ∧
      (∀ t : ℝ, 0 ≤ dyadicMollifier t) ∧
      tsupport dyadicMollifier ⊆ Set.Icc (-1 / 4 : ℝ) (1 / 4) ∧
      tsupport dyadicMollifier ⊂ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      (∫ t : ℝ, dyadicMollifier t) = 1 ∧
      (∀ j : ℕ, 0 ≤ mollifierBound j ∧
        MeasureTheory.Integrable (fun w : ℝ => |iteratedDeriv j dyadicMollifier w|))) ∧
    (ContDiff ℝ (⊤ : ℕ∞) (etaMinus ε₀) ∧
      ContDiff ℝ (⊤ : ℕ∞) (etaPlus ε₀) ∧
      (∀ u : ℝ,
        0 ≤ etaMinus ε₀ u ∧
        etaMinus ε₀ u ≤ Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (1 : ℝ → ℝ) u ∧
        Set.indicator (Set.Ioc (1 / 2 : ℝ) 1) (1 : ℝ → ℝ) u ≤ etaPlus ε₀ u ∧
        etaPlus ε₀ u ≤ 1)) ∧
    (tsupport (etaMinus ε₀) ⊆ Set.Icc (1 / 2 : ℝ) 1 ∧
      tsupport (etaMinus ε₀) ⊆ Set.Icc (1 / 4 : ℝ) 2 ∧
      tsupport (etaPlus ε₀) ⊆ Set.Icc (1 / 2 - ε₀) (1 + ε₀) ∧
      tsupport (etaPlus ε₀) ⊆ Set.Icc (3 / 8 : ℝ) (9 / 8) ∧
      tsupport (etaPlus ε₀) ⊆ Set.Icc (1 / 4 : ℝ) 2) ∧
    ((∫ u in Set.Ioi (0 : ℝ), etaMinus ε₀ u) = 1 / 2 - ε₀ ∧
      (∫ u in Set.Ioi (0 : ℝ), etaPlus ε₀ u) = 1 / 2 + ε₀) ∧
    (∀ (j : ℕ) (u : ℝ),
      |iteratedDeriv j (etaMinus ε₀) u| ≤ mollifierBound j * (ε₀ ^ j)⁻¹ ∧
      |iteratedDeriv j (etaPlus ε₀) u| ≤ mollifierBound j * (ε₀ ^ j)⁻¹) := by
  have hab_m : (1 / 2 + ε₀ / 2 : ℝ) ≤ 1 - ε₀ / 2 := by linarith
  have hab_p : (1 / 2 - ε₀ / 2 : ℝ) ≤ 1 + ε₀ / 2 := by linarith
  have h_rho_tsupp : tsupport dyadicMollifier ⊆ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
    closure_minimal (fun _ ht => by_contra fun h => ht (dyadicMollifier_eq_zero_of_notMem h))
      isClosed_Icc
  have h_tsupp_m : tsupport (etaMinus ε₀) ⊆ Set.Icc (1 / 2 + ε₀ / 4) (1 - ε₀ / 4) :=
    (conv_rhoScaled_tsupport hε₀_pos hab_m).trans (Set.Icc_subset_Icc (by linarith) (by linarith))
  have h_tsupp_p : tsupport (etaPlus ε₀) ⊆ Set.Icc (1 / 2 - 3 * ε₀ / 4) (1 + 3 * ε₀ / 4) :=
    (conv_rhoScaled_tsupport hε₀_pos hab_p).trans (Set.Icc_subset_Icc (by linarith) (by linarith))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part (1)
    refine ⟨dyadicMollifier_contDiff, dyadicMollifier_nonneg, h_rho_tsupp, ?_,
      dyadicMollifier_integral, ?_⟩
    · refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        have hmem := h_rho_tsupp hx
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      · intro heq
        have hmem : (3 / 8 : ℝ) ∈ tsupport dyadicMollifier := by
          rw [heq]; norm_num
        have hmem' := h_rho_tsupp hmem
        norm_num at hmem'
    · intro j
      refine ⟨MeasureTheory.integral_nonneg fun _ => abs_nonneg _, ?_⟩
      exact (contDiff_iteratedDeriv_infty dyadicMollifier_contDiff j).continuous.abs
        |>.integrable_of_hasCompactSupport
          ((hasCompactSupport_iteratedDeriv_real dyadicMollifier_hasCompactSupport j).comp_left
            abs_zero)
  · -- Part (2)
    refine ⟨contDiff_conv_interval (rhoScaled_contDiff ε₀) _ _,
      contDiff_conv_interval (rhoScaled_contDiff ε₀) _ _, ?_⟩
    intro u
    refine ⟨conv_rhoScaled_nonneg hε₀_pos hab_m u, ?_, ?_,
      conv_rhoScaled_le_one hε₀_pos hab_p u⟩
    · by_cases hu : u ∈ Set.Ioc (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_mem hu, Pi.one_apply]
        exact conv_rhoScaled_le_one hε₀_pos hab_m u
      · rw [Set.indicator_of_notMem hu]
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
        rcases hu with hle | hgt
        · exact (conv_rhoScaled_zero_of_lt hε₀_pos hab_m (by linarith)).le
        · exact (conv_rhoScaled_zero_of_gt hε₀_pos hab_m (by linarith)).le
    · by_cases hu : u ∈ Set.Ioc (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_mem hu, Pi.one_apply]
        have h_eq_one : etaPlus ε₀ u = 1 := by
          simp only [etaPlus]
          rw [conv_rhoScaled_eq_set hab_p u]
          refine Eq.trans ?_ (rhoScaled_integral hε₀_pos)
          apply MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
          intro t ht
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          apply rhoScaled_eq_zero_of_notMem hε₀_pos
          intro hmem
          rcases ht with hle | hgt
          · linarith [hu.2, hmem.1]
          · linarith [hu.1, hmem.2]
        exact h_eq_one.ge
      · rw [Set.indicator_of_notMem hu]
        exact conv_rhoScaled_nonneg hε₀_pos hab_p u
  · -- Part (3)
    exact ⟨
      h_tsupp_m.trans (Set.Icc_subset_Icc (by linarith) (by linarith)),
      h_tsupp_m.trans (Set.Icc_subset_Icc (by linarith) (by linarith)),
      h_tsupp_p.trans (Set.Icc_subset_Icc (by linarith) (by linarith)),
      h_tsupp_p.trans (Set.Icc_subset_Icc (by linarith) (by linarith)),
      h_tsupp_p.trans (Set.Icc_subset_Icc (by linarith) (by linarith))⟩
  · -- Part (4)
    refine ⟨?_, ?_⟩
    · simp only [etaMinus]
      exact (conv_rhoScaled_integral_Ioi hε₀_pos hab_m (by linarith)).trans (by ring)
    · simp only [etaPlus]
      exact (conv_rhoScaled_integral_Ioi hε₀_pos hab_p (by linarith)).trans (by ring)
  · -- Part (5)
    intro j u
    exact ⟨
      (abs_iteratedDeriv_conv_interval_le (rhoScaled_contDiff ε₀)
        (rhoScaled_hasCompactSupport hε₀_pos) hab_m j u).trans_eq
        (integral_abs_iteratedDeriv_rhoScaled hε₀_pos j),
      (abs_iteratedDeriv_conv_interval_le (rhoScaled_contDiff ε₀)
        (rhoScaled_hasCompactSupport hε₀_pos) hab_p j u).trans_eq
        (integral_abs_iteratedDeriv_rhoScaled hε₀_pos j)⟩

end Cl3DhN2Lattice
end
