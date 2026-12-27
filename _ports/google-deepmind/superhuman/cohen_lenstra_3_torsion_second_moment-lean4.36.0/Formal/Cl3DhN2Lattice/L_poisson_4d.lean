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
import Formal.Cl3DhN2Lattice.L_1d_ibp_fourier

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def fourierNd (d : ℕ) (h : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) : ℂ :=
  ∫ x : Fin d → ℝ,
    h x * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
      (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))

private def partialDeriv {d : ℕ} (i : Fin d) (h : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ h x (Pi.single i (1 : ℝ))

private def fourierMultOp {d : ℕ} (i : Fin d) (h : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  h x - ((1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2)) * partialDeriv i (partialDeriv i h) x

private def finSuccEquiv {α : Type*} (m : ℕ) : (Fin (m + 1) → α) ≃ α × (Fin m → α) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := Prod.ext (by simp) (by ext i; simp [Fin.tail])

private lemma norm_exp_fourier_phase {d : ℕ} (x ξ : Fin d → ℝ) :
    ‖Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
      (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))‖ = 1 := by
  have heq :
      (-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
        (((-2 * Real.pi * ∑ i : Fin d, x i * ξ i) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma exists_radius_of_hasCompactSupport {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hh_supp : HasCompactSupport h) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Fin d → ℝ, R < ‖x‖ → h x = 0 := by
  obtain ⟨R, hR⟩ := hh_supp.isBounded.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  by_contra hne
  have hmem : x ∈ Metric.closedBall (0 : Fin d → ℝ) R := hR (subset_tsupport h hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [le_max_left R 0]

private lemma hasCompactSupport_shift_mul {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : HasCompactSupport f) (c : Fin d → ℝ) (e : (Fin d → ℝ) → ℂ) :
    HasCompactSupport (fun v => f (c + v) * e (c + v)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hf
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin d → ℝ) (R + ‖c‖)) fun v hv => ?_
  rw [Function.mem_support] at hv
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have hnorm : R < ‖c + v‖ := by
    have htri : ‖v‖ ≤ ‖c + v‖ + ‖c‖ := by
      calc ‖v‖ = ‖(c + v) - c‖ := by simp
        _ ≤ ‖c + v‖ + ‖c‖ := norm_sub_le _ _
    linarith
  exact hv (by rw [hR _ hnorm, zero_mul])

private lemma abs_le_norm_insertNth {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    |t| ≤ ‖(i.insertNth t y : Fin (m + 1) → ℝ)‖ := by
  simpa [Fin.insertNth_apply_same, Real.norm_eq_abs] using
    norm_le_pi_norm (i.insertNth t y : Fin (m + 1) → ℝ) i

private lemma hasCompactSupport_insertNth_left {m : ℕ} (i : Fin (m + 1))
    {h : (Fin (m + 1) → ℝ) → ℂ} (hh_supp : HasCompactSupport h) (y : Fin m → ℝ) :
    HasCompactSupport (fun t : ℝ => h (i.insertNth t y)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hh_supp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  have hle : |t| ≤ R := by
    by_contra hgt
    push Not at hgt
    exact ht (hR _ (lt_of_lt_of_le hgt (abs_le_norm_insertNth i t y)))
  exact abs_le.mp hle

private lemma contDiff_insertNth_left {m : ℕ} (i : Fin (m + 1)) (y : Fin m → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (i.insertNth t y : Fin (m + 1) → ℝ)) := by
  rw [contDiff_pi]
  intro j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp only [Fin.insertNth_apply_same]
    exact contDiff_id
  · intro k
    simp only [Fin.insertNth_apply_succAbove]
    exact contDiff_const

private lemma contDiff_cons_right {m : ℕ} (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin m → ℝ => (Fin.cons t y : Fin (m + 1) → ℝ)) := by
  rw [contDiff_pi]
  intro j
  refine Fin.cases ?_ ?_ j
  · simp only [Fin.cons_zero]
    exact contDiff_const
  · intro k
    simp only [Fin.cons_succ]
    exact contDiff_apply ℝ (fun _ : Fin m => ℝ) k

private lemma contDiff_cons_left {m : ℕ} (y : Fin m → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (Fin.cons t y : Fin (m + 1) → ℝ)) := by
  rw [contDiff_pi]
  intro j
  refine Fin.cases ?_ ?_ j
  · simp only [Fin.cons_zero]
    exact contDiff_id
  · intro k
    simp only [Fin.cons_succ]
    exact contDiff_const

private lemma partialDeriv_contDiff {d : ℕ} (i : Fin d) {h : (Fin d → ℝ) → ℂ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i h) := by
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [show (1 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) from rfl, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top
  exact (hh.fderiv_right hle).clm_apply contDiff_const

private lemma partialDeriv_hasCompactSupport {d : ℕ} (i : Fin d) {h : (Fin d → ℝ) → ℂ}
    (hh_supp : HasCompactSupport h) :
    HasCompactSupport (partialDeriv i h) :=
  (hh_supp.fderiv ℝ).comp_left (g := fun L : (Fin d → ℝ) →L[ℝ] ℂ => L (Pi.single i (1 : ℝ))) rfl

private lemma hasDerivAt_insertNth {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    HasDerivAt (fun s : ℝ => (i.insertNth s y : Fin (m + 1) → ℝ))
      (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) t := by
  rw [hasDerivAt_pi]
  intro j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp only [Fin.insertNth_apply_same, Pi.single_eq_same]
    exact hasDerivAt_id t
  · intro k
    simp only [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne i k)]
    exact hasDerivAt_const t (y k)

private lemma partialDeriv_insertNth {m : ℕ} (i : Fin (m + 1))
    {h : (Fin (m + 1) → ℝ) → ℂ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (t : ℝ) (y : Fin m → ℝ) :
    partialDeriv i h (i.insertNth t y) = deriv (fun s : ℝ => h (i.insertNth s y)) t := by
  have hd : DifferentiableAt ℝ h (i.insertNth t y) :=
    (hh.differentiable (by simp)).differentiableAt
  exact (hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_insertNth i t y)).deriv.symm

private lemma integral_deriv_mul_exp_1d
    (f : ℝ → ℂ) (hf_diff : Differentiable ℝ f) (hf'_cont : Continuous (deriv f))
    (hf_supp : HasCompactSupport f) (ξ : ℝ) :
    (∫ t : ℝ, deriv f t *
        Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ))) =
      ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) *
        ∫ t : ℝ, f t *
          Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)) := by
  set c : ℂ := (-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)
  let E : ℝ → ℂ := fun t => Complex.exp (c * (t : ℂ))
  have hE_eq : ∀ t : ℝ,
      Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)) = E t := by
    intro t
    dsimp only [E, c]
    congr 1
    ring
  simp_rw [hE_eq]
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (c * E t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul c)
    simpa [E, mul_comm] using h1.cexp
  have hE_cont : Continuous E :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hprod_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => f s * E s) (deriv f t * E t + c * (f t * E t)) t := by
    intro t
    have h := (hf_diff t).hasDerivAt.mul (hE_deriv t)
    rwa [mul_left_comm (f t) c (E t)] at h
  have hint1 : MeasureTheory.Integrable (fun t : ℝ => deriv f t * E t) :=
    (hf'_cont.mul hE_cont).integrable_of_hasCompactSupport (hf_supp.deriv.mul_right)
  have hint2 : MeasureTheory.Integrable (fun t : ℝ => f t * E t) :=
    (hf_diff.continuous.mul hE_cont).integrable_of_hasCompactSupport (hf_supp.mul_right)
  obtain ⟨R, hR⟩ := hf_supp.isBounded.subset_closedBall (0 : ℝ)
  have htop : Filter.Tendsto (fun t : ℝ => f t * E t) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop R] with t ht
    have hft : f t = 0 := by
      by_contra hne
      have hmem := hR (subset_tsupport f hne)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      linarith [le_abs_self t]
    simp [hft]
  have hbot : Filter.Tendsto (fun t : ℝ => f t * E t) Filter.atBot (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_lt_atBot (-R)] with t ht
    have hft : f t = 0 := by
      by_contra hne
      have hmem := hR (subset_tsupport f hne)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
      linarith [neg_le_abs t]
    simp [hft]
  have hzero : ∫ t : ℝ, (deriv f t * E t + c * (f t * E t)) = 0 := by
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hprod_deriv
      (hint1.add (hint2.const_mul c)) hbot htop
  rw [MeasureTheory.integral_add hint1 (hint2.const_mul c),
      MeasureTheory.integral_const_mul] at hzero
  have hc : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) = -c := by
    dsimp only [c]
    ring
  rw [hc]
  exact eq_neg_of_add_eq_zero_left hzero |>.trans (by ring)

private lemma exp_phase_insertNth {m : ℕ} (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ)
    (ξ : Fin (m + 1) → ℝ) :
    Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (∑ j : Fin (m + 1), ((i.insertNth t y : Fin (m + 1) → ℝ) j : ℂ) * (ξ j : ℂ))) =
      Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ i : ℂ)) *
        Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
          (∑ j : Fin m, (y j : ℂ) * (i.removeNth ξ j : ℂ))) := by
  rw [← Complex.exp_add]
  congr 1
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth]
  ring

private lemma fourierNd_integrable {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hh_cont : Continuous h) (hh_supp : HasCompactSupport h) (ξ : Fin d → ℝ) :
    MeasureTheory.Integrable (fun x : Fin d → ℝ =>
      h x * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))) := by
  have hcont_exp : Continuous (fun x : Fin d → ℝ =>
      Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))) := by
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    refine continuous_finsetSum _ fun i _ => ?_
    exact (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const
  exact (hh_cont.mul hcont_exp).integrable_of_hasCompactSupport hh_supp.mul_right

private lemma fourierNd_fubini_inner_t {m : ℕ} (i : Fin (m + 1))
    {h : (Fin (m + 1) → ℝ) → ℂ} (hh_cont : Continuous h) (hh_supp : HasCompactSupport h)
    (ξ : Fin (m + 1) → ℝ) :
    fourierNd (m + 1) h ξ =
      ∫ y : Fin m → ℝ,
        (∫ t : ℝ, h (i.insertNth t y) *
          Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ i : ℂ))) *
        Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
          (∑ j : Fin m, (y j : ℂ) * (i.removeNth ξ j : ℂ))) := by
  let F : (Fin (m + 1) → ℝ) → ℂ := fun x =>
    h x * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
      (∑ j : Fin (m + 1), (x j : ℂ) * (ξ j : ℂ)))
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => ℝ) i).symm
  have hF_int : MeasureTheory.Integrable F := fourierNd_integrable hh_cont hh_supp ξ
  have hFp_int : MeasureTheory.Integrable (fun p : ℝ × (Fin m → ℝ) => F (i.insertNth p.1 p.2)) :=
    (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.measurableEmbedding).mpr
      hF_int
  change ∫ x, F x = _
  rw [← hmp.integral_comp' F]
  change ∫ p : ℝ × (Fin m → ℝ), F (i.insertNth p.1 p.2)
    ∂(MeasureTheory.volume.prod MeasureTheory.volume) = _
  rw [MeasureTheory.integral_prod_symm _ hFp_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [F]
  simp_rw [exp_phase_insertNth, ← mul_assoc]
  exact MeasureTheory.integral_mul_const _ _

private lemma fourierNd_fubini_inner_y {m : ℕ} (i : Fin (m + 1))
    {h : (Fin (m + 1) → ℝ) → ℂ} (hh_cont : Continuous h) (hh_supp : HasCompactSupport h)
    (ξ : Fin (m + 1) → ℝ) :
    fourierNd (m + 1) h ξ =
      ∫ t : ℝ,
        fourierNd m (fun y => h (i.insertNth t y)) (i.removeNth ξ) *
        Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ i : ℂ)) := by
  let F : (Fin (m + 1) → ℝ) → ℂ := fun x =>
    h x * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
      (∑ j : Fin (m + 1), (x j : ℂ) * (ξ j : ℂ)))
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => ℝ) i).symm
  have hF_int : MeasureTheory.Integrable F := fourierNd_integrable hh_cont hh_supp ξ
  have hFp_int : MeasureTheory.Integrable (fun p : ℝ × (Fin m → ℝ) => F (i.insertNth p.1 p.2)) :=
    (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.measurableEmbedding).mpr
      hF_int
  change ∫ x, F x = _
  rw [← hmp.integral_comp' F]
  change ∫ p : ℝ × (Fin m → ℝ), F (i.insertNth p.1 p.2)
    ∂(MeasureTheory.volume.prod MeasureTheory.volume) = _
  rw [MeasureTheory.integral_prod _ hFp_int]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [F, fourierNd]
  rw [← MeasureTheory.integral_mul_const]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [exp_phase_insertNth]
  ring

private lemma fourierNd_partialDeriv {d : ℕ} (i : Fin d) {h : (Fin d → ℝ) → ℂ}
    (hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h) (hh_supp : HasCompactSupport h)
    (ξ : Fin d → ℝ) :
    fourierNd d (partialDeriv i h) ξ =
      ((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (ξ i : ℂ)) * fourierNd d h ξ := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [fourierNd_fubini_inner_t i (partialDeriv_contDiff i hh_smooth).continuous
          (partialDeriv_hasCompactSupport i hh_supp) ξ,
        fourierNd_fubini_inner_t i hh_smooth.continuous hh_supp ξ,
        ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hslice_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => h (i.insertNth t y)) :=
      hh_smooth.comp (contDiff_insertNth_left i y)
    have hslice_diff : Differentiable ℝ (fun t : ℝ => h (i.insertNth t y)) :=
      hslice_smooth.differentiable (by simp)
    have hslice_deriv_cont : Continuous (deriv (fun t : ℝ => h (i.insertNth t y))) := by
      have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun t : ℝ => h (i.insertNth t y)) :=
        hslice_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
      exact h1.continuous_deriv le_rfl
    have hslice_supp : HasCompactSupport (fun t : ℝ => h (i.insertNth t y)) :=
      hasCompactSupport_insertNth_left i hh_supp y
    have hcongr : ∀ t : ℝ,
        partialDeriv i h (i.insertNth t y) *
          Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ i : ℂ)) =
        deriv (fun s : ℝ => h (i.insertNth s y)) t *
          Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ i : ℂ)) := by
      intro t
      rw [partialDeriv_insertNth i hh_smooth t y]
    simp_rw [hcongr]
    rw [integral_deriv_mul_exp_1d _ hslice_diff hslice_deriv_cont hslice_supp (ξ i)]
    ring

private lemma fourierMultOp_props {d : ℕ} (i : Fin d) {h : (Fin d → ℝ) → ℂ}
    (hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h) (hh_supp : HasCompactSupport h) :
    ContDiff ℝ (⊤ : ℕ∞) (fourierMultOp i h) ∧
      HasCompactSupport (fourierMultOp i h) ∧
      ∀ ξ : Fin d → ℝ,
        fourierNd d (fourierMultOp i h) ξ =
          ((1 : ℂ) + (ξ i : ℂ) ^ 2) * fourierNd d h ξ := by
  have h1_sm := partialDeriv_contDiff i hh_smooth
  have h2_sm := partialDeriv_contDiff i h1_sm
  have h1_sp := partialDeriv_hasCompactSupport i hh_supp
  have h2_sp := partialDeriv_hasCompactSupport i h1_sp
  refine ⟨hh_smooth.sub (contDiff_const.mul h2_sm), hh_supp.sub h2_sp.mul_left, fun ξ => ?_⟩
  let E : (Fin d → ℝ) → ℂ := fun x =>
    Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
      (∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)))
  have hint_h : MeasureTheory.Integrable (fun x => h x * E x) :=
    fourierNd_integrable hh_smooth.continuous hh_supp ξ
  have hint_h2 : MeasureTheory.Integrable (fun x => partialDeriv i (partialDeriv i h) x * E x) :=
    fourierNd_integrable h2_sm.continuous h2_sp ξ
  set c : ℂ := (1 : ℂ) / (4 * (Real.pi : ℂ) ^ 2)
  have hsub : fourierNd d (fourierMultOp i h) ξ =
      fourierNd d h ξ - c * fourierNd d (partialDeriv i (partialDeriv i h)) ξ := by
    dsimp only [fourierNd, fourierMultOp]
    have hfun : ∀ x, (h x - c * partialDeriv i (partialDeriv i h) x) * E x =
        h x * E x - c * (partialDeriv i (partialDeriv i h) x * E x) := fun x => by ring
    change ∫ x, (h x - c * partialDeriv i (partialDeriv i h) x) * E x = _
    simp_rw [hfun]
    rw [MeasureTheory.integral_sub hint_h (hint_h2.const_mul c),
        MeasureTheory.integral_const_mul]
  rw [hsub, fourierNd_partialDeriv i h1_sm h1_sp ξ, fourierNd_partialDeriv i hh_smooth hh_supp ξ]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only [c]
  field_simp [hpi]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma fourierNd_decay {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h) (hh_supp : HasCompactSupport h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Fin d → ℝ,
      ‖fourierNd d h ξ‖ ≤ C * ∏ i : Fin d, (1 + (ξ i) ^ 2)⁻¹ := by
  have hstep : ∀ s : Finset (Fin d),
      ∃ H : (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) H ∧ HasCompactSupport H ∧
        ∀ ξ : Fin d → ℝ,
          (∏ i ∈ s, ((1 : ℂ) + (ξ i : ℂ) ^ 2)) * fourierNd d h ξ = fourierNd d H ξ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨h, hh_smooth, hh_supp, fun ξ => by simp⟩
    | @insert i s hi ih =>
      obtain ⟨H, hH_sm, hH_sp, hH_eq⟩ := ih
      obtain ⟨hM_sm, hM_sp, hM_eq⟩ := fourierMultOp_props i hH_sm hH_sp
      refine ⟨fourierMultOp i H, hM_sm, hM_sp, fun ξ => ?_⟩
      rw [Finset.prod_insert hi, mul_assoc, hH_eq ξ, hM_eq ξ]
  obtain ⟨H, _, _, hH_eq⟩ := hstep Finset.univ
  refine ⟨∫ x : Fin d → ℝ, ‖H x‖,
    MeasureTheory.integral_nonneg (fun _ => norm_nonneg _), fun ξ => ?_⟩
  have hpos : 0 < ∏ i : Fin d, (1 + (ξ i) ^ 2) :=
    Finset.prod_pos fun i _ => by positivity
  have hnorm_prod : ‖∏ i : Fin d, ((1 : ℂ) + (ξ i : ℂ) ^ 2)‖ =
      ∏ i : Fin d, (1 + (ξ i) ^ 2) := by
    rw [norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have heq : (1 : ℂ) + (ξ i : ℂ) ^ 2 = ((1 + (ξ i) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hH_le : ‖fourierNd d H ξ‖ ≤ ∫ x : Fin d → ℝ, ‖H x‖ := by
    calc ‖fourierNd d H ξ‖
        ≤ ∫ x : Fin d → ℝ, ‖H x * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
            (∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ x : Fin d → ℝ, ‖H x‖ := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, norm_exp_fourier_phase, mul_one]
  have hmul : (∏ i : Fin d, (1 + (ξ i) ^ 2)) * ‖fourierNd d h ξ‖ ≤
      ∫ x : Fin d → ℝ, ‖H x‖ := by
    have := congrArg norm (hH_eq ξ)
    rw [norm_mul, hnorm_prod] at this
    linarith
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
  exact (le_div_iff₀' hpos).mpr hmul

private lemma summable_inv_one_add_sq_int :
    Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine Summable.of_norm_bounded_eventually_nat h2 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_anti₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2) (by linarith)
  refine summable_of_sum_le
    (c := (∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹) + (∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹))
    (fun _ => by positivity) fun s => ?_
  classical
  rw [(Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => 0 ≤ k) _).symm]
  have hle1 : ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), (1 + (k : ℝ) ^ 2)⁻¹ ≤
      ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ := by
    have heq : ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), (1 + (k : ℝ) ^ 2)⁻¹ =
        ∑ n ∈ (s.filter (fun k : ℤ => 0 ≤ k)).image Int.toNat, (1 + (n : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : 0 ≤ k := (Finset.mem_filter.mp hk).2
        have hcast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
        rw [hcast]
      · intro k1 hk1 k2 hk2 h12
        have h1 : 0 ≤ k1 := (Finset.mem_filter.mp hk1).2
        have h2 : 0 ≤ k2 := (Finset.mem_filter.mp hk2).2
        omega
    rw [heq]
    exact hnat.sum_le_tsum _ (fun _ _ => by positivity)
  have hle2 : ∑ k ∈ s.filter (fun k : ℤ => ¬ (0 ≤ k)), (1 + (k : ℝ) ^ 2)⁻¹ ≤
      ∑' n : ℕ, (1 + (n : ℝ) ^ 2)⁻¹ := by
    let negNat : ℤ → ℕ := fun k => (-k).toNat
    have heq : ∑ k ∈ s.filter (fun k : ℤ => ¬ (0 ≤ k)), (1 + (k : ℝ) ^ 2)⁻¹ =
        ∑ n ∈ (s.filter (fun k : ℤ => ¬ (0 ≤ k))).image negNat,
          (1 + (n : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : 0 ≤ -k := by have := (Finset.mem_filter.mp hk).2; omega
        have hcast : (negNat k : ℝ) = -(k : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hk0
        rw [hcast, neg_sq]
      · intro k1 hk1 k2 hk2 h12
        have h1 : ¬ (0 ≤ k1) := (Finset.mem_filter.mp hk1).2
        have h2 : ¬ (0 ≤ k2) := (Finset.mem_filter.mp hk2).2
        have e1 : (negNat k1 : ℤ) = -k1 := Int.toNat_of_nonneg (by omega)
        have e2 : (negNat k2 : ℤ) = -k2 := Int.toNat_of_nonneg (by omega)
        omega
    rw [heq]
    exact hnat.sum_le_tsum _ (fun _ _ => by positivity)
  exact add_le_add hle1 hle2

private lemma summable_prod_inv_one_add_sq (d : ℕ) :
    Summable (fun k : Fin d → ℤ => ∏ i : Fin d, (1 + (k i : ℝ) ^ 2)⁻¹) := by
  induction d with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ m ih =>
    let e : (Fin (m + 1) → ℤ) ≃ ℤ × (Fin m → ℤ) := finSuccEquiv m
    rw [← e.symm.summable_iff]
    have hprod : Summable (fun p : ℤ × (Fin m → ℤ) =>
        (1 + (p.1 : ℝ) ^ 2)⁻¹ * ∏ j : Fin m, (1 + (p.2 j : ℝ) ^ 2)⁻¹) := by
      refine summable_of_sum_le
        (c := (∑' k0 : ℤ, (1 + (k0 : ℝ) ^ 2)⁻¹) *
          (∑' k' : Fin m → ℤ, ∏ j : Fin m, (1 + (k' j : ℝ) ^ 2)⁻¹))
        (fun _ => by positivity) fun s => ?_
      classical
      calc ∑ p ∈ s, (1 + (p.1 : ℝ) ^ 2)⁻¹ * ∏ j : Fin m, (1 + (p.2 j : ℝ) ^ 2)⁻¹
          ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd,
              (1 + (p.1 : ℝ) ^ 2)⁻¹ * ∏ j : Fin m, (1 + (p.2 j : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
                Finset.mem_image_of_mem _ hp⟩)
              (fun _ _ _ => by positivity)
        _ = (∑ k0 ∈ s.image Prod.fst, (1 + (k0 : ℝ) ^ 2)⁻¹) *
              (∑ k' ∈ s.image Prod.snd, ∏ j : Fin m, (1 + (k' j : ℝ) ^ 2)⁻¹) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k0 _ => ?_
            simp only [Finset.mul_sum]
        _ ≤ (∑' k0 : ℤ, (1 + (k0 : ℝ) ^ 2)⁻¹) *
              (∑' k' : Fin m → ℤ, ∏ j : Fin m, (1 + (k' j : ℝ) ^ 2)⁻¹) :=
            mul_le_mul
              (summable_inv_one_add_sq_int.sum_le_tsum _ (fun _ _ => by positivity))
              (ih.sum_le_tsum _ (fun _ _ => by positivity))
              (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
              (tsum_nonneg fun _ => by positivity)
    refine hprod.congr fun p => ?_
    dsimp only [Function.comp_apply, e, finSuccEquiv, Equiv.coe_fn_symm_mk]
    rw [Fin.prod_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]

private lemma fourierNd_summable_norm {d : ℕ} {h : (Fin d → ℝ) → ℂ}
    (hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h) (hh_supp : HasCompactSupport h) :
    Summable (fun k : Fin d → ℤ => ‖fourierNd d h (fun i => (k i : ℝ))‖) := by
  obtain ⟨C, _, hC⟩ := fourierNd_decay hh_smooth hh_supp
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => hC (fun i => (k i : ℝ)))
    ((summable_prod_inv_one_add_sq d).mul_left C)

private lemma fourier_1d_eq (f : ℝ → ℂ) (ξ : ℝ) :
    FourierTransform.fourier f ξ =
      ∫ t : ℝ, f t * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)) := by
  rw [Real.fourier_eq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  rw [mul_comm]
  congr 2
  rw [RCLike.inner_apply]
  simp only [conj_trivial]
  push_cast
  ring

private lemma hasCompactSupport_cons_right {m : ℕ} {h : (Fin (m + 1) → ℝ) → ℂ}
    (hh_supp : HasCompactSupport h) (t : ℝ) :
    HasCompactSupport (fun y : Fin m → ℝ => h (Fin.cons t y)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hh_supp
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin m → ℝ) R) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  apply hy
  apply hR
  refine lt_of_lt_of_le hgt ?_
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  simpa [Fin.cons_succ] using norm_le_pi_norm (Fin.cons t y : Fin (m + 1) → ℝ) j.succ

private lemma hasCompactSupport_cons_left {m : ℕ} {h : (Fin (m + 1) → ℝ) → ℂ}
    (hh_supp : HasCompactSupport h) (y : Fin m → ℝ) :
    HasCompactSupport (fun t : ℝ => h (Fin.cons t y)) := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hh_supp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro t ht
  rw [Function.mem_support] at ht
  refine abs_le.mp ?_
  by_contra hgt
  push Not at hgt
  apply ht
  apply hR
  calc R < |t| := hgt
    _ = ‖(Fin.cons t y : Fin (m + 1) → ℝ) 0‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖(Fin.cons t y : Fin (m + 1) → ℝ)‖ := norm_le_pi_norm _ 0

private lemma partialFourier_continuous {m : ℕ} {h : (Fin (m + 1) → ℝ) → ℂ}
    (hh_cont : Continuous h) (hh_supp : HasCompactSupport h) (ξ' : Fin m → ℝ) :
    Continuous (fun t : ℝ => fourierNd m (fun y => h (Fin.cons t y)) ξ') := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hh_supp
  obtain ⟨B, hB⟩ := hh_cont.bounded_above_of_compact_support hh_supp
  let bound : (Fin m → ℝ) → ℝ :=
    (Metric.closedBall (0 : Fin m → ℝ) R).indicator (fun _ => max B 0)
  refine MeasureTheory.continuous_of_dominated (bound := bound) ?_ ?_ ?_ ?_
  · intro t
    exact (fourierNd_integrable
      (hh_cont.comp (contDiff_cons_right t).continuous)
      (hasCompactSupport_cons_right hh_supp t) ξ').aestronglyMeasurable
  · intro t
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only
    rw [norm_mul, norm_exp_fourier_phase, mul_one]
    by_cases hy : y ∈ Metric.closedBall (0 : Fin m → ℝ) R
    · simp only [bound, Set.indicator_of_mem hy]
      exact le_trans (hB _) (le_max_left _ _)
    · simp only [bound, Set.indicator_of_notMem hy]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have hzero : h (Fin.cons t y) = 0 := by
        apply hR
        refine lt_of_lt_of_le hy ?_
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro j
        simpa [Fin.cons_succ] using norm_le_pi_norm (Fin.cons t y : Fin (m + 1) → ℝ) j.succ
      rw [hzero, norm_zero]
  · exact (MeasureTheory.integrable_indicator_iff measurableSet_closedBall).mpr
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : Fin m → ℝ) R))
  · refine Filter.Eventually.of_forall fun y => ?_
    exact (hh_cont.comp (contDiff_cons_left y).continuous).mul continuous_const

private lemma partialFourier_fourier_eq {m : ℕ} {h : (Fin (m + 1) → ℝ) → ℂ}
    (hh_cont : Continuous h) (hh_supp : HasCompactSupport h)
    (ξ' : Fin m → ℝ) (ξ0 : ℝ) :
    FourierTransform.fourier (fun t : ℝ => fourierNd m (fun y => h (Fin.cons t y)) ξ') ξ0 =
      fourierNd (m + 1) h (Fin.cons ξ0 ξ') := by
  rw [fourier_1d_eq, fourierNd_fubini_inner_y 0 hh_cont hh_supp]
  have hrem : (0 : Fin (m + 1)).removeNth (Fin.cons ξ0 ξ' : Fin (m + 1) → ℝ) = ξ' := by
    ext j
    simp [Fin.removeNth, Fin.cons_succ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  simp only [Fin.insertNth_zero, hrem, Fin.cons_zero, cast_eq]

private lemma partialFourier_poisson_1d {m : ℕ} {h : (Fin (m + 1) → ℝ) → ℂ}
    (hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h) (hh_supp : HasCompactSupport h)
    (k' : Fin m → ℤ) :
    (∑' n0 : ℤ, fourierNd m (fun y => h (Fin.cons (n0 : ℝ) y)) (fun j => (k' j : ℝ))) =
      ∑' k0 : ℤ, fourierNd (m + 1) h (Fin.cons (k0 : ℝ) (fun j => (k' j : ℝ))) := by
  obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hh_supp
  obtain ⟨C, hC0, hC⟩ := fourierNd_decay hh_smooth hh_supp
  let ξ' : Fin m → ℝ := fun j => (k' j : ℝ)
  let F : ℝ → ℂ := fun t => fourierNd m (fun y => h (Fin.cons t y)) ξ'
  have hdecay1 : F =O[Filter.cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨0, ?_⟩
    filter_upwards [(isCompact_Icc (a := -R) (b := R)).compl_mem_cocompact] with t ht
    have hgt : R < |t| := by
      by_contra hle
      push Not at hle
      exact ht (abs_le.mp hle)
    have hzero : ∀ y : Fin m → ℝ, h (Fin.cons t y) = 0 := by
      intro y
      apply hR
      calc R < |t| := hgt
        _ = ‖(Fin.cons t y : Fin (m + 1) → ℝ) 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖(Fin.cons t y : Fin (m + 1) → ℝ)‖ := norm_le_pi_norm _ 0
    have hFt : F t = 0 := by
      dsimp only [F, fourierNd]
      have h0 : ∀ y : Fin m → ℝ,
          h (Fin.cons t y) * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
            (∑ j : Fin m, (y j : ℂ) * (ξ' j : ℂ))) = 0 := fun y => by
        rw [hzero y, zero_mul]
      simp_rw [h0]
      exact MeasureTheory.integral_zero _ _
    simp [hFt]
  have hdecay2 : (FourierTransform.fourier F) =O[Filter.cocompact ℝ]
      fun x : ℝ => |x| ^ (-2 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [isCompact_singleton (x := (0 : ℝ)).compl_mem_cocompact] with ξ0 hξ0
    have hne : ξ0 ≠ 0 := hξ0
    rw [partialFourier_fourier_eq hh_smooth.continuous hh_supp ξ' ξ0]
    calc ‖fourierNd (m + 1) h (Fin.cons ξ0 ξ')‖
        ≤ C * ∏ i : Fin (m + 1),
            (1 + ((Fin.cons ξ0 ξ' : Fin (m + 1) → ℝ) i) ^ 2)⁻¹ := hC _
      _ = C * ((1 + ξ0 ^ 2)⁻¹ * ∏ j : Fin m, (1 + (ξ' j) ^ 2)⁻¹) := by
          rw [Fin.prod_univ_succ]
          simp [Fin.cons_zero, Fin.cons_succ]
      _ ≤ C * ((1 + ξ0 ^ 2)⁻¹ * 1) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC0
          have hfac : ∀ j : Fin m, (1 + (ξ' j) ^ 2)⁻¹ ≤ 1 :=
            fun j => inv_le_one_of_one_le₀ (by linarith [sq_nonneg (ξ' j)])
          have hgen : ∀ s : Finset (Fin m), (∏ j ∈ s, (1 + (ξ' j) ^ 2)⁻¹) ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using (le_refl (1 : ℝ))
            | @insert j s hj ih =>
              rw [Finset.prod_insert hj]
              calc (1 + (ξ' j) ^ 2)⁻¹ * ∏ i ∈ s, (1 + (ξ' i) ^ 2)⁻¹
                  ≤ 1 * 1 :=
                    mul_le_mul (hfac j) ih (Finset.prod_nonneg fun i _ => by positivity)
                      zero_le_one
                _ = 1 := by ring
          simpa using hgen Finset.univ
      _ = C * (1 + ξ0 ^ 2)⁻¹ := by rw [mul_one]
      _ ≤ C * (ξ0 ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ (sq_pos_of_ne_zero hne) (by linarith : ξ0 ^ 2 ≤ 1 + ξ0 ^ 2)) hC0
      _ = C * ‖|ξ0| ^ (-2 : ℝ)‖ := by
          congr 1
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ0) _),
              Real.rpow_neg (abs_nonneg ξ0), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, sq_abs]
  have h1d := Real.tsum_eq_tsum_fourier_of_rpow_decay
    (partialFourier_continuous hh_smooth.continuous hh_supp ξ')
    (by norm_num : (1 : ℝ) < 2) hdecay1 hdecay2 0
  simp only [zero_add] at h1d
  refine h1d.trans ?_
  congr 1
  funext k0
  rw [partialFourier_fourier_eq hh_smooth.continuous hh_supp ξ' (k0 : ℝ)]
  simp [ξ']

private lemma poisson_summation_nd (d : ℕ) :
    ∀ (h : (Fin d → ℝ) → ℂ),
      ContDiff ℝ (⊤ : ℕ∞) h → HasCompactSupport h →
      Summable (fun k : Fin d → ℤ => ‖fourierNd d h (fun i => (k i : ℝ))‖) ∧
        (∑' n : Fin d → ℤ, h (fun i => (n i : ℝ))) =
          ∑' k : Fin d → ℤ, fourierNd d h (fun i => (k i : ℝ)) := by
  induction d with
  | zero =>
    intro h _ _
    refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
    rw [tsum_eq_single (0 : Fin 0 → ℤ) (fun x hx => (hx (Subsingleton.elim _ _)).elim),
        tsum_eq_single (0 : Fin 0 → ℤ) (fun x hx => (hx (Subsingleton.elim _ _)).elim)]
    dsimp only [fourierNd]
    trans ∫ _ : Fin 0 → ℝ, h (fun i => ((0 : Fin 0 → ℤ) i : ℝ))
    · rw [MeasureTheory.integral_const]
      have hvol : MeasureTheory.volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 => Set.univ) := by
          ext; simp
        rw [huniv]
        change MeasureTheory.Measure.pi
          (fun _ : Fin 0 => (MeasureTheory.volume : MeasureTheory.Measure ℝ))
          (Set.univ.pi fun _ : Fin 0 => Set.univ) = 1
        rw [MeasureTheory.Measure.pi_pi]
        simp
      have hvol_real : MeasureTheory.volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        rw [show MeasureTheory.volume.real (Set.univ : Set (Fin 0 → ℝ)) =
            (MeasureTheory.volume (Set.univ : Set (Fin 0 → ℝ))).toReal from rfl,
          hvol, ENNReal.toReal_one]
      rw [hvol_real, one_smul]
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Complex.exp_zero, mul_one]
      exact congrArg h (Subsingleton.elim _ _)
  | succ m ih =>
    intro h hh_smooth hh_supp
    have hsum_norm : Summable (fun k : Fin (m + 1) → ℤ =>
        ‖fourierNd (m + 1) h (fun i => (k i : ℝ))‖) :=
      fourierNd_summable_norm hh_smooth hh_supp
    refine ⟨hsum_norm, ?_⟩
    obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hh_supp
    let M : ℤ := Int.ceil R
    let S : Finset ℤ := Finset.Icc (-M) M
    have hmem_S_of_abs_le : ∀ z : ℤ, |(z : ℝ)| ≤ R → z ∈ S := by
      intro z hz
      have h1 : (z : ℝ) ≤ (M : ℝ) := le_trans (le_abs_self _) (le_trans hz (Int.le_ceil R))
      have h2 : (-M : ℝ) ≤ (z : ℝ) := by
        have := le_trans (neg_le_abs (z : ℝ)) (le_trans hz (Int.le_ceil R))
        linarith
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
    have houtside_n0 : ∀ (n0 : ℤ) (y : Fin m → ℝ), n0 ∉ S →
        h (Fin.cons (n0 : ℝ) y) = 0 := by
      intro n0 y hn0
      apply hR
      have hgt : R < |(n0 : ℝ)| := by
        by_contra hle
        push Not at hle
        exact hn0 (hmem_S_of_abs_le n0 hle)
      calc R < |(n0 : ℝ)| := hgt
        _ = ‖(Fin.cons (n0 : ℝ) y : Fin (m + 1) → ℝ) 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖(Fin.cons (n0 : ℝ) y : Fin (m + 1) → ℝ)‖ := norm_le_pi_norm _ 0
    let F : (Fin m → ℤ) → ℝ → ℂ := fun k' t =>
      fourierNd m (fun y => h (Fin.cons t y)) (fun j => (k' j : ℝ))
    have hF_zero : ∀ (k' : Fin m → ℤ) (n0 : ℤ), n0 ∉ S → F k' (n0 : ℝ) = 0 := by
      intro k' n0 hn0
      dsimp only [F, fourierNd]
      have h0 : ∀ y : Fin m → ℝ,
          h (Fin.cons (n0 : ℝ) y) * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
            (∑ j : Fin m, (y j : ℂ) * ((k' j : ℝ) : ℂ))) = 0 := fun y => by
        rw [houtside_n0 n0 y hn0, zero_mul]
      simp_rw [h0]
      exact MeasureTheory.integral_zero _ _
    have hlat_fin : (Function.support (fun p : ℤ × (Fin m → ℤ) =>
        h (Fin.cons (p.1 : ℝ) (fun j => (p.2 j : ℝ))))).Finite := by
      refine (S ×ˢ Fintype.piFinset (fun _ : Fin m => S)).finite_toSet.subset ?_
      intro ⟨n0, n'⟩ hp
      rw [Function.mem_support] at hp
      rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨?_, fun j => ?_⟩
      · by_contra hn0
        exact hp (houtside_n0 n0 _ hn0)
      · by_contra hnj
        apply hp
        apply hR
        have hgt : R < |(n' j : ℝ)| := by
          by_contra hle
          push Not at hle
          exact hnj (hmem_S_of_abs_le (n' j) hle)
        calc R < |(n' j : ℝ)| := hgt
          _ = ‖(Fin.cons (n0 : ℝ) (fun l => (n' l : ℝ)) : Fin (m + 1) → ℝ) j.succ‖ := by
              simp [Fin.cons_succ, Real.norm_eq_abs]
          _ ≤ ‖(Fin.cons (n0 : ℝ) (fun l => (n' l : ℝ)) : Fin (m + 1) → ℝ)‖ :=
              norm_le_pi_norm _ j.succ
    have hlat_sum : Summable (fun p : ℤ × (Fin m → ℤ) =>
        h (Fin.cons (p.1 : ℝ) (fun j => (p.2 j : ℝ)))) :=
      summable_of_hasFiniteSupport hlat_fin
    have hcast_cons : ∀ (a0 : ℤ) (a' : Fin m → ℤ),
        (fun i : Fin (m + 1) => ((Fin.cons a0 a' : Fin (m + 1) → ℤ) i : ℝ)) =
          Fin.cons (a0 : ℝ) (fun j => (a' j : ℝ)) := by
      intro a0 a'
      ext i
      exact Fin.cases (by simp) (fun j => by simp) i
    let e : (Fin (m + 1) → ℤ) ≃ ℤ × (Fin m → ℤ) := finSuccEquiv m
    let e2 : (Fin (m + 1) → ℤ) ≃ (Fin m → ℤ) × ℤ := e.trans (Equiv.prodComm _ _)
    have hih : ∀ n0 : ℤ,
        Summable (fun k' : Fin m → ℤ => F k' (n0 : ℝ)) ∧
        (∑' n' : Fin m → ℤ, h (Fin.cons (n0 : ℝ) (fun j => (n' j : ℝ)))) =
          ∑' k' : Fin m → ℤ, F k' (n0 : ℝ) := by
      intro n0
      have hres := ih (fun y => h (Fin.cons (n0 : ℝ) y))
        (hh_smooth.comp (contDiff_cons_right (n0 : ℝ)))
        (hasCompactSupport_cons_right hh_supp (n0 : ℝ))
      exact ⟨hres.1.of_norm, hres.2⟩
    have hfreq_sum : Summable (fun p : (Fin m → ℤ) × ℤ =>
        fourierNd (m + 1) h (Fin.cons (p.2 : ℝ) (fun j => (p.1 j : ℝ)))) := by
      have hs := (e2.symm.summable_iff).mpr hsum_norm.of_norm
      refine hs.congr fun p => ?_
      dsimp only [Function.comp_apply, e2, e, Equiv.symm_trans_apply, Equiv.prodComm_symm,
        Equiv.prodComm_apply, finSuccEquiv, Equiv.coe_fn_symm_mk]
      rw [hcast_cons]
      rfl
    calc
      (∑' n : Fin (m + 1) → ℤ, h (fun i => (n i : ℝ)))
          = ∑' p : ℤ × (Fin m → ℤ),
              h (Fin.cons (p.1 : ℝ) (fun j => (p.2 j : ℝ))) := by
            rw [← e.symm.tsum_eq]
            congr 1
            funext ⟨n0, n'⟩
            dsimp only [e, finSuccEquiv, Equiv.coe_fn_symm_mk]
            rw [hcast_cons]
      _ = ∑' n0 : ℤ, ∑' n' : Fin m → ℤ,
              h (Fin.cons (n0 : ℝ) (fun j => (n' j : ℝ))) :=
            hlat_sum.tsum_prod' (fun n0 => by
              have hinj : Function.Injective (fun n' : Fin m → ℤ => (n0, n')) :=
                fun _ _ heq => (Prod.mk.inj heq).2
              exact hlat_sum.comp_injective hinj)
      _ = ∑ n0 ∈ S, ∑' n' : Fin m → ℤ,
              h (Fin.cons (n0 : ℝ) (fun j => (n' j : ℝ))) := by
            refine tsum_eq_sum fun n0 hn0 => ?_
            simp [houtside_n0 n0 _ hn0]
      _ = ∑ n0 ∈ S, ∑' k' : Fin m → ℤ, F k' (n0 : ℝ) :=
            Finset.sum_congr rfl fun n0 _ => (hih n0).2
      _ = ∑' k' : Fin m → ℤ, ∑ n0 ∈ S, F k' (n0 : ℝ) :=
            (Summable.tsum_finsetSum fun n0 _ => (hih n0).1).symm
      _ = ∑' k' : Fin m → ℤ, ∑' n0 : ℤ, F k' (n0 : ℝ) := by
            congr 1
            funext k'
            exact (tsum_eq_sum fun n0 hn0 => hF_zero k' n0 hn0).symm
      _ = ∑' k' : Fin m → ℤ, ∑' k0 : ℤ,
              fourierNd (m + 1) h (Fin.cons (k0 : ℝ) (fun j => (k' j : ℝ))) := by
            congr 1
            funext k'
            exact partialFourier_poisson_1d hh_smooth hh_supp k'
      _ = ∑' p : (Fin m → ℤ) × ℤ,
              fourierNd (m + 1) h (Fin.cons (p.2 : ℝ) (fun j => (p.1 j : ℝ))) :=
            (hfreq_sum.tsum_prod' (fun k' => by
              have hinj : Function.Injective (fun k0 : ℤ => (k', k0)) :=
                fun _ _ heq => (Prod.mk.inj heq).2
              exact hfreq_sum.comp_injective hinj)).symm
      _ = ∑' k : Fin (m + 1) → ℤ, fourierNd (m + 1) h (fun i => (k i : ℝ)) := by
            rw [← e2.symm.tsum_eq]
            refine tsum_congr fun p => ?_
            dsimp only [Function.comp_apply, e2, e, Equiv.symm_trans_apply, Equiv.prodComm_symm,
              Equiv.prodComm_apply, finSuccEquiv, Equiv.coe_fn_symm_mk]
            rw [hcast_cons]
            rfl

private lemma volume_preserving_cons {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℂ) :
    (∫ x : Fin (m + 1) → ℝ, f x) =
      ∫ p : ℝ × (Fin m → ℝ), f (Fin.cons p.1 p.2)
        ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => ℝ) 0).symm
  rw [← hmp.integral_comp' f]
  change ∫ p : ℝ × (Fin m → ℝ), f ((0 : Fin (m + 1)).insertNth p.1 p.2)
    ∂(MeasureTheory.volume.prod MeasureTheory.volume) = _
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  simp only [Fin.insertNth_zero, cast_eq]

private lemma integral_comp_mul_smooth {f : ℝ → ℂ}
    (hf_sm : ContDiff ℝ (⊤ : ℕ∞) f) (hf_sp : HasCompactSupport f)
    {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ, f (c * t)) = (c : ℂ)⁻¹ * ∫ t : ℝ, f t := by
  have h := (fourierIntegral_1d_decay f hf_sm hf_sp).1 c⁻¹ (inv_pos.mpr hc) 0
  have hdiv : (fun u : ℝ => f (u / c⁻¹)) = (fun u : ℝ => f (c * u)) := by
    ext u
    rw [div_inv_eq_mul, mul_comm]
  rw [hdiv, mul_zero, fourier_1d_eq, fourier_1d_eq] at h
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_inv] at h
  exact h

private lemma integral_comp_smul_smooth (d : ℕ) :
    ∀ (f : (Fin d → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∀ {c : ℝ}, 0 < c →
      (∫ u : Fin d → ℝ, f (c • u)) = ((c : ℂ) ^ d)⁻¹ * ∫ v : Fin d → ℝ, f v := by
  induction d with
  | zero =>
    intro f _ _ c _
    simp only [pow_zero, inv_one, one_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    exact congrArg f (Subsingleton.elim _ _)
  | succ m ih =>
    intro f hf_sm hf_sp c hc
    obtain ⟨R, _, hR⟩ := exists_radius_of_hasCompactSupport hf_sp
    have hsmul_cons : ∀ (t : ℝ) (y : Fin m → ℝ),
        c • (Fin.cons t y : Fin (m + 1) → ℝ) = Fin.cons (c * t) (c • y) := by
      intro t y
      ext j
      refine Fin.cases ?_ ?_ j <;> simp [Pi.smul_apply, smul_eq_mul]
    have hbox_int : ∀ (a b : ℝ), 0 < a → 0 < b →
        MeasureTheory.Integrable
          (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons (a * p.1) (b • p.2)))
          (MeasureTheory.volume.prod MeasureTheory.volume) := by
      intro a b ha hb
      have hcont : Continuous (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons (a * p.1) (b • p.2))) := by
        refine hf_sm.continuous.comp (continuous_pi fun j => Fin.cases ?_ ?_ j)
        · simp only [Fin.cons_zero]
          exact continuous_const.mul continuous_fst
        · intro k
          simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
          exact continuous_const.mul ((continuous_apply k).comp continuous_snd)
      have hsupp : HasCompactSupport
          (fun p : ℝ × (Fin m → ℝ) => f (Fin.cons (a * p.1) (b • p.2))) := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := -(R / a)) (b := R / a)).prod
            (isCompact_closedBall (0 : Fin m → ℝ) (R / b))) ?_
        intro ⟨t, y⟩ hp
        rw [Function.mem_support] at hp
        refine ⟨abs_le.mp ?_, ?_⟩
        · by_contra hgt
          push Not at hgt
          apply hp; apply hR
          have h1 : R < a * |t| := (div_lt_iff₀' ha).mp hgt
          calc R < a * |t| := h1
            _ = |a * t| := by rw [abs_mul, abs_of_pos ha]
            _ = ‖(Fin.cons (a * t) (b • y) : Fin (m + 1) → ℝ) 0‖ := by simp [Real.norm_eq_abs]
            _ ≤ ‖(Fin.cons (a * t) (b • y) : Fin (m + 1) → ℝ)‖ := norm_le_pi_norm _ 0
        · rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt
          push Not at hgt
          apply hp; apply hR
          have h1 : R < b * ‖y‖ := (div_lt_iff₀' hb).mp hgt
          have h2 : ‖b • y‖ ≤ ‖(Fin.cons (a * t) (b • y) : Fin (m + 1) → ℝ)‖ := by
            rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            intro j
            simpa only [Fin.cons_succ] using
              norm_le_pi_norm (Fin.cons (a * t) (b • y) : Fin (m + 1) → ℝ) j.succ
          calc R < b * ‖y‖ := h1
            _ = ‖b • y‖ := by rw [norm_smul, Real.norm_of_nonneg hb.le]
            _ ≤ ‖(Fin.cons (a * t) (b • y) : Fin (m + 1) → ℝ)‖ := h2
      exact (hcont.integrable_of_hasCompactSupport hsupp :
        MeasureTheory.Integrable _ MeasureTheory.volume)
    have h1 := hbox_int c c hc hc
    have h2 := hbox_int c 1 hc one_pos
    have h3 := hbox_int 1 1 one_pos one_pos
    rw [volume_preserving_cons (fun u => f (c • u)), volume_preserving_cons f]
    have hlhs : (∫ p : ℝ × (Fin m → ℝ), f (c • Fin.cons p.1 p.2)
          ∂(MeasureTheory.volume.prod MeasureTheory.volume)) =
        ∫ p : ℝ × (Fin m → ℝ), f (Fin.cons (c * p.1) (c • p.2))
          ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [hsmul_cons]
    have hrhs : (∫ p : ℝ × (Fin m → ℝ), f (Fin.cons p.1 p.2)
          ∂(MeasureTheory.volume.prod MeasureTheory.volume)) =
        ∫ p : ℝ × (Fin m → ℝ), f (Fin.cons ((1 : ℝ) * p.1) ((1 : ℝ) • p.2))
          ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      simp only [one_mul, one_smul]
    rw [hlhs, hrhs, MeasureTheory.integral_prod _ h1, MeasureTheory.integral_prod_symm _ h3]
    have hstep_m : (∫ t : ℝ, ∫ y : Fin m → ℝ, f (Fin.cons (c * t) (c • y))) =
        ((c : ℂ) ^ m)⁻¹ * ∫ t : ℝ, ∫ y : Fin m → ℝ, f (Fin.cons (c * t) ((1 : ℝ) • y)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      simp only [one_smul]
      exact ih (fun y => f (Fin.cons (c * t) y))
        (hf_sm.comp (contDiff_cons_right (c * t)))
        (hasCompactSupport_cons_right hf_sp (c * t)) hc
    rw [hstep_m, ← MeasureTheory.integral_prod _ h2, MeasureTheory.integral_prod_symm _ h2]
    have hstep_1 : (∫ y : Fin m → ℝ, ∫ t : ℝ, f (Fin.cons (c * t) ((1 : ℝ) • y))) =
        (c : ℂ)⁻¹ * ∫ y : Fin m → ℝ, ∫ t : ℝ, f (Fin.cons ((1 : ℝ) * t) ((1 : ℝ) • y)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      simp only [one_smul, one_mul]
      exact integral_comp_mul_smooth
        (hf_sm.comp (contDiff_cons_left y))
        (hasCompactSupport_cons_left hf_sp y) hc
    rw [hstep_1, ← mul_assoc]
    congr 1
    rw [pow_succ, mul_inv_rev, mul_comm]

theorem poisson_summation_4d_coset
    (g : (Fin 4 → ℝ) → ℂ)
    (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_supp : HasCompactSupport g)
    (Q : ℕ) (hQ : 1 ≤ Q)
    (a : Fin 4 → ℤ)
    (ghat : (Fin 4 → ℝ) → ℂ)
    (hghat : ∀ ξ : Fin 4 → ℝ, ghat ξ =
      ∫ x : Fin 4 → ℝ,
        g x * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
          (∑ i : Fin 4, (x i : ℂ) * (ξ i : ℂ)))) :
    Summable (fun k : Fin 4 → ℤ => ‖ghat (fun i => (k i : ℝ) / (Q : ℝ))‖) ∧
      (∑' n : Fin 4 → ℤ, g (fun i => (a i : ℝ) + (Q : ℝ) * (n i : ℝ))) =
        ((1 : ℂ) / (Q : ℂ) ^ 4) *
          (∑' k : Fin 4 → ℤ,
            Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I *
              (∑ i : Fin 4, (a i : ℂ) * (k i : ℂ)) / (Q : ℂ)) *
              ghat (fun i => (k i : ℝ) / (Q : ℝ))) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQ_ne : (Q : ℝ) ≠ 0 := hQ_pos.ne'
  let aR : Fin 4 → ℝ := fun i => (a i : ℝ)
  let h : (Fin 4 → ℝ) → ℂ := fun u => g (fun i => (a i : ℝ) + (Q : ℝ) * u i)
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
    refine hg_smooth.comp ?_
    rw [contDiff_pi]
    intro i
    exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i))
  have hh_supp : HasCompactSupport h := by
    let φ : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) :=
      Homeomorph.piCongrRight fun i =>
        (Homeomorph.mulLeft₀ (Q : ℝ) hQ_ne).trans (Homeomorph.addLeft (a i : ℝ))
    exact hg_supp.comp_homeomorph φ
  have hhat_eq : ∀ k : Fin 4 → ℤ,
      fourierNd 4 h (fun i => (k i : ℝ)) =
        ((1 : ℂ) / (Q : ℂ) ^ 4) *
          (Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I *
            (∑ i : Fin 4, (a i : ℂ) * (k i : ℂ)) / (Q : ℂ)) *
            ghat (fun i => (k i : ℝ) / (Q : ℝ))) := by
    intro k
    let Ek : (Fin 4 → ℝ) → ℂ := fun x =>
      Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (∑ i : Fin 4, (((x i - (a i : ℝ)) / (Q : ℝ) : ℝ) : ℂ) * (k i : ℂ)))
    let Ψ : (Fin 4 → ℝ) → ℂ := fun x => g x * Ek x
    have hΨ_sm : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
      have hphase_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ =>
          (-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
            (∑ i : Fin 4, (((x i - (a i : ℝ)) / (Q : ℝ) : ℝ) : ℂ) * (k i : ℂ))) := by
        refine contDiff_const.mul (ContDiff.sum fun i _ => ?_)
        have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ => (x i - (a i : ℝ)) / (Q : ℝ)) :=
          ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).sub contDiff_const).div_const (Q : ℝ)
        exact (Complex.ofRealCLM.contDiff.comp hcoord).mul contDiff_const
      exact hg_smooth.mul hphase_sm.cexp
    have hΨ_shift_sm : ContDiff ℝ (⊤ : ℕ∞) (fun v : Fin 4 → ℝ => Ψ (aR + v)) :=
      hΨ_sm.comp (contDiff_const.add contDiff_id)
    have hΨ_shift_sp : HasCompactSupport (fun v : Fin 4 → ℝ => Ψ (aR + v)) :=
      hasCompactSupport_shift_mul hg_supp aR Ek
    have hstep1 : fourierNd 4 h (fun i => (k i : ℝ)) =
        ∫ u : Fin 4 → ℝ, (fun v => Ψ (aR + v)) ((Q : ℝ) • u) := by
      dsimp only [fourierNd, h, Ψ, Ek, aR]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      have harg : (fun i : Fin 4 => (a i : ℝ) + (Q : ℝ) * u i) =
          (fun i => (a i : ℝ)) + (Q : ℝ) • u := by
        ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [harg]
      congr 3
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left,
            mul_div_cancel_left₀ _ hQ_ne]
    rw [hstep1,
        integral_comp_smul_smooth 4 (fun v => Ψ (aR + v)) hΨ_shift_sm hΨ_shift_sp hQ_pos]
    rw [MeasureTheory.integral_add_left_eq_self Ψ aR,
        Complex.ofReal_natCast, ← one_div]
    rw [← sub_eq_zero, ← mul_sub, mul_eq_zero]
    refine Or.inr (sub_eq_zero.mpr ?_)
    rw [hghat (fun i => (k i : ℝ) / (Q : ℝ)), ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Ψ, Ek]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    have hsum1 : ∑ i : Fin 4, ((x i : ℂ) - (a i : ℂ)) / (Q : ℂ) * (k i : ℂ) =
        ((∑ i : Fin 4, (x i : ℂ) * (k i : ℂ)) - ∑ i : Fin 4, (a i : ℂ) * (k i : ℂ)) / (Q : ℂ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hsum2 : ∑ i : Fin 4, (x i : ℂ) * ((k i : ℂ) / (Q : ℂ)) =
        (∑ i : Fin 4, (x i : ℂ) * (k i : ℂ)) / (Q : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    push_cast
    rw [hsum1, hsum2]
    ring
  obtain ⟨hsum, htsum⟩ := poisson_summation_nd 4 h hh_smooth hh_supp
  refine ⟨?_, ?_⟩
  · have hnorm_eq : ∀ k : Fin 4 → ℤ,
        ‖ghat (fun i => (k i : ℝ) / (Q : ℝ))‖ =
          (Q : ℝ) ^ 4 * ‖fourierNd 4 h (fun i => (k i : ℝ))‖ := by
      intro k
      rw [hhat_eq k, norm_mul, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
      have hexp_norm : ‖Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I *
          (∑ i : Fin 4, (a i : ℂ) * (k i : ℂ)) / (Q : ℂ))‖ = 1 := by
        have heq :
            (2 : ℂ) * (Real.pi : ℂ) * Complex.I *
              (∑ i : Fin 4, (a i : ℂ) * (k i : ℂ)) / (Q : ℂ) =
              (((2 * Real.pi * (∑ i : Fin 4, (a i : ℝ) * (k i : ℝ)) / (Q : ℝ)) : ℝ) : ℂ) *
                Complex.I := by
          push_cast
          ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hexp_norm, one_mul]
      field_simp [hQ_ne]
    simp_rw [hnorm_eq]
    exact hsum.mul_left ((Q : ℝ) ^ 4)
  · change (∑' n : Fin 4 → ℤ, h (fun i => (n i : ℝ))) = _
    rw [htsum]
    simp_rw [hhat_eq]
    rw [tsum_mul_left]

end Cl3DhN2Lattice
end
