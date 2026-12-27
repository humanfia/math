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

private lemma fourier_eq_integral_exp (f : ℝ → ℂ) (ξ : ℝ) :
    FourierTransform.fourier f ξ =
      ∫ u : ℝ, Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ξ : ℂ)) * f u := by
  rw [Real.fourier_real_eq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

private lemma tsupport_deriv_subset_of_subset_Icc {f : ℝ → ℂ} {a b : ℝ}
    (hsupp : tsupport f ⊆ Set.Icc a b) :
    tsupport (deriv f) ⊆ Set.Icc a b := by
  refine closure_minimal ?_ isClosed_Icc
  intro u hu
  by_contra hnot
  have hev : f =ᶠ[nhds u] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with t ht
    exact image_eq_zero_of_notMem_tsupport fun h => ht (hsupp h)
  have hd : deriv f u = 0 := by
    simpa using hev.deriv_eq
  exact hu hd

private lemma contDiff_deriv_infty {f : ℝ → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv f) := by
  have heq : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    change (((⊤ : ℕ∞) + (1 : ℕ∞) : ℕ∞) : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞)
    simp
  rw [← heq] at hf
  exact (contDiff_succ_iff_deriv.mp hf).2.2

private lemma fourier_eq_div_deriv
    (f : ℝ → ℂ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (a b : ℝ) (hab : a ≤ b) (hsupp : tsupport f ⊆ Set.Icc a b)
    (ξ : ℝ) (hξ : ξ ≠ 0) :
    FourierTransform.fourier f ξ =
      (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))⁻¹ *
        FourierTransform.fourier (deriv f) ξ := by
  let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)
  let e : ℝ → ℂ := fun u => Complex.exp (c * (u : ℂ))
  have he_deriv : ∀ u : ℝ, HasDerivAt e (e u * c) u := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
    exact h1.cexp
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hcont_f : Continuous f := hf.continuous
  have hcont_df : Continuous (deriv f) := (contDiff_deriv_infty hf).continuous
  have hcont_e : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hprod_deriv : ∀ u ∈ Set.uIcc (a - 1) (b + 1),
      HasDerivAt (fun t => e t * f t) (c * (e u * f u) + e u * deriv f u) u := by
    intro u _
    exact ((he_deriv u).mul (hdiff u).hasDerivAt).congr_deriv (by ring)
  have hii1 : IntervalIntegrable (fun u => c * (e u * f u))
      MeasureTheory.volume (a - 1) (b + 1) :=
    (continuous_const.mul (hcont_e.mul hcont_f)).intervalIntegrable _ _
  have hii2 : IntervalIntegrable (fun u => e u * deriv f u)
      MeasureTheory.volume (a - 1) (b + 1) :=
    (hcont_e.mul hcont_df).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hii1.add hii2)
  have hfb : f (b + 1) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => by linarith [(hsupp h).2]
  have hfa : f (a - 1) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => by linarith [(hsupp h).1]
  rw [hfb, hfa, mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add hii1 hii2,
      intervalIntegral.integral_const_mul] at hftc
  have hsupp_df : tsupport (deriv f) ⊆ Set.Icc a b := tsupport_deriv_subset_of_subset_Icc hsupp
  have hI1 : ∫ u in (a - 1)..(b + 1), e u * f u = FourierTransform.fourier f ξ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [fourier_eq_integral_exp]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [e, c]
      congr 2
      ring
    · intro u hu
      have hnot : u ∉ Set.Icc a b := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
      have : f u = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (hsupp h)
      simp [this]
  have hI2 : ∫ u in (a - 1)..(b + 1), e u * deriv f u =
      FourierTransform.fourier (deriv f) ξ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [fourier_eq_integral_exp]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [e, c]
      congr 2
      ring
    · intro u hu
      have hnot : u ∉ Set.Icc a b := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
      have : deriv f u = 0 := image_eq_zero_of_notMem_tsupport fun h => hnot (hsupp_df h)
      simp [this]
  rw [hI1, hI2] at hftc
  have hne : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.ofReal_ne_zero.mpr hξ
  have hmul : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * FourierTransform.fourier f ξ =
      FourierTransform.fourier (deriv f) ξ := by
    have hc : c = -(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) := by simp only [c]; ring
    rw [hc] at hftc
    linear_combination -hftc
  rw [← hmul, inv_mul_cancel_left₀ hne]

private lemma fourier_norm_le_ibp :
    ∀ (m : ℕ) (f : ℝ → ℂ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      ∀ (a b : ℝ), a ≤ b → tsupport f ⊆ Set.Icc a b → ∀ ξ : ℝ, ξ ≠ 0 →
        ‖FourierTransform.fourier f ξ‖ ≤
          ((b - a) / (2 * Real.pi * |ξ|) ^ m) *
            sSup ((fun u : ℝ => ‖iteratedDeriv m f u‖) '' Set.Icc a b)
  | 0, f, hf, a, b, hab, hsupp, ξ, _ => by
    simp only [pow_zero, div_one, iteratedDeriv_zero]
    rw [fourier_eq_integral_exp]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a b)]
    · set M := sSup ((fun u : ℝ => ‖f u‖) '' Set.Icc a b)
      have hbdd : BddAbove ((fun u : ℝ => ‖f u‖) '' Set.Icc a b) :=
        (isCompact_Icc.image hf.continuous.norm).bddAbove
      have hbound : ∀ u ∈ Set.Icc a b,
          ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ξ : ℂ)) * f u‖ ≤ M := by
        intro u hu
        rw [norm_mul]
        have hexp : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ξ : ℂ))‖ = 1 := by
          have : -2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ξ : ℂ) =
              ((-2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, one_mul]
        exact le_csSup hbdd ⟨u, hu, rfl⟩
      have hfin : MeasureTheory.volume (Set.Icc a b) < ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top
      have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin hbound
      simpa [MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm] using hle
    · intro u hu
      have : f u = 0 := image_eq_zero_of_notMem_tsupport fun h => hu (hsupp h)
      simp [this]
  | m + 1, f, hf, a, b, hab, hsupp, ξ, hξ => by
    rw [fourier_eq_div_deriv f hf a b hab hsupp ξ hξ, norm_mul, norm_inv]
    have hnorm_c : ‖2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
    rw [hnorm_c]
    have hih := fourier_norm_le_ibp m (deriv f) (contDiff_deriv_infty hf) a b hab
      (tsupport_deriv_subset_of_subset_Icc hsupp) ξ hξ
    have hpos : 0 < 2 * Real.pi * |ξ| :=
      mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hξ)
    calc (2 * Real.pi * |ξ|)⁻¹ * ‖FourierTransform.fourier (deriv f) ξ‖
        ≤ (2 * Real.pi * |ξ|)⁻¹ *
            (((b - a) / (2 * Real.pi * |ξ|) ^ m) *
              sSup ((fun u : ℝ => ‖iteratedDeriv m (deriv f) u‖) '' Set.Icc a b)) :=
          mul_le_mul_of_nonneg_left hih (inv_nonneg.mpr hpos.le)
      _ = ((b - a) / (2 * Real.pi * |ξ|) ^ (m + 1)) *
            sSup ((fun u : ℝ => ‖iteratedDeriv (m + 1) f u‖) '' Set.Icc a b) := by
          have hseq : (fun u : ℝ => ‖iteratedDeriv (m + 1) f u‖) =
              (fun u : ℝ => ‖iteratedDeriv m (deriv f) u‖) := by
            ext u
            rw [iteratedDeriv_succ']
          rw [hseq, pow_succ]
          have hne : 2 * Real.pi * |ξ| ≠ 0 := hpos.ne'
          field_simp [hne]

private lemma exists_Icc_superset_tsupport {f : ℝ → ℂ} (hsupp : HasCompactSupport f) :
    ∃ a b : ℝ, a ≤ b ∧ tsupport f ⊆ Set.Icc a b := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨-(max R 0), max R 0, by linarith [le_max_right R 0], fun u hu => ?_⟩
  have h1 : u ∈ Metric.closedBall (0 : ℝ) R := hR hu
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at h1
  exact ⟨by linarith [h1.1, le_max_left R 0], by linarith [h1.2, le_max_left R 0]⟩

theorem fourierIntegral_1d_decay
    (f : ℝ → ℂ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hsupp : HasCompactSupport f) :
    (∀ L : ℝ, 0 < L → ∀ ξ : ℝ,
      FourierTransform.fourier (fun u : ℝ => f (u / L)) ξ =
        (L : ℂ) * FourierTransform.fourier f (L * ξ)) ∧
    (∀ (m : ℕ) (a b : ℝ), a ≤ b → tsupport f ⊆ Set.Icc a b → ∀ ξ : ℝ, ξ ≠ 0 →
      ‖FourierTransform.fourier f ξ‖ ≤
        ((b - a) / (2 * Real.pi * |ξ|) ^ m) *
          sSup ((fun u : ℝ => ‖iteratedDeriv m f u‖) '' Set.Icc a b)) ∧
    (∀ x : ℝ,
      Summable (fun n : ℤ => ‖f (x + (n : ℝ))‖) ∧
      Summable (fun k : ℤ =>
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
          FourierTransform.fourier f (k : ℝ)‖) ∧
      (∑' n : ℤ, f (x + (n : ℝ))) =
        (∑' k : ℤ,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
            FourierTransform.fourier f (k : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hL ξ
    rw [fourier_eq_integral_exp, fourier_eq_integral_exp]
    let F : ℝ → ℂ := fun w =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * ((L * ξ : ℝ) : ℂ)) * f w
    have hrew :
        (fun u : ℝ =>
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (ξ : ℂ)) * f (u / L)) =
        (fun u : ℝ => F (u / L)) := by
      ext u
      dsimp only [F]
      congr 2
      have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      push_cast
      field_simp [hLne]
    rw [hrew, MeasureTheory.Measure.integral_comp_div F L, abs_of_pos hL, Complex.real_smul]
  · intro m a b hab hsub ξ hξ
    exact fourier_norm_le_ibp m f hf a b hab hsub ξ hξ
  · intro x
    obtain ⟨a, b, hab, hsub⟩ := exists_Icc_superset_tsupport hsupp
    have hnorm_exp : ∀ (r : ℝ),
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (x : ℂ))‖ = 1 := fun r => by
      have : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (x : ℂ) =
          ((2 * Real.pi * r * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    set S : ℝ := sSup ((fun u : ℝ => ‖iteratedDeriv 2 f u‖) '' Set.Icc a b)
    set C : ℝ := ((b - a) / (2 * Real.pi) ^ 2) * S
    have hdecay : ∀ ξ : ℝ, ξ ≠ 0 →
        ‖FourierTransform.fourier f ξ‖ ≤ C * (|ξ| ^ 2)⁻¹ := by
      intro ξ hξ
      have h := fourier_norm_le_ibp 2 f hf a b hab hsub ξ hξ
      have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hxa : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
      have heq : ((b - a) / (2 * Real.pi * |ξ|) ^ 2) * S = C * (|ξ| ^ 2)⁻¹ := by
        simp only [C]
        field_simp [hpi, hxa]
      rwa [heq] at h
    have hsum1 : Summable (fun n : ℤ => ‖f (x + (n : ℝ))‖) := by
      refine summable_of_ne_finset_zero (s := Finset.Icc ⌊a - x⌋ ⌈b - x⌉) fun n hn => ?_
      rw [norm_eq_zero]
      refine image_eq_zero_of_notMem_tsupport fun h => hn ?_
      have hI := hsub h
      rw [Finset.mem_Icc]
      exact ⟨Int.floor_le_iff.mpr (by linarith [hI.1]),
             Int.le_ceil_iff.mpr (by linarith [hI.2])⟩
    have hsum_f : Summable (fun k : ℤ => ‖FourierTransform.fourier f (k : ℝ)‖) := by
      have hnat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have h1 : Summable (fun k : ℤ => if 0 ≤ k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) := by
        have hcomp : Summable ((fun k : ℤ => if 0 ≤ k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ∘
            Int.ofNat) := by
          convert hnat using 1
          ext n
          simp
        refine (Function.Injective.summable_iff (f := fun k : ℤ =>
            if 0 ≤ k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) (g := Int.ofNat)
            (fun _ _ h => Int.ofNat.inj h) ?_).mp hcomp
        intro k hk
        split_ifs with h
        · exfalso
          cases k with
          | ofNat n => exact hk ⟨n, rfl⟩
          | negSucc n => simp at h
        · rfl
      have h2 : Summable (fun k : ℤ => if k < 0 then (1 : ℝ) / (k : ℝ) ^ 2 else 0) := by
        have hns : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
          (summable_nat_add_iff 1).mpr hnat
        have hcomp : Summable ((fun k : ℤ => if k < 0 then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ∘
            Int.negSucc) := by
          convert hns using 1
          ext n
          simp only [Function.comp_apply, Int.negSucc_lt_zero, ↓reduceIte, Int.cast_negSucc]
          push_cast
          ring
        refine (Function.Injective.summable_iff (f := fun k : ℤ =>
            if k < 0 then (1 : ℝ) / (k : ℝ) ^ 2 else 0) (g := Int.negSucc)
            (fun _ _ h => Int.negSucc.inj h) ?_).mp hcomp
        intro k hk
        split_ifs with h
        · exfalso
          cases k with
          | ofNat n => exact not_lt.mpr (Int.natCast_nonneg n) h
          | negSucc n => exact hk ⟨n, rfl⟩
        · rfl
      have hsum_inv_sq : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) := by
        convert h1.add h2 using 1
        ext k
        by_cases hk : 0 ≤ k
        · simp [hk, not_lt.mpr hk]
        · simp [hk, lt_of_not_ge hk]
      have hmaj : Summable (fun k : ℤ =>
          C * (1 / (k : ℝ) ^ 2) + if k = 0 then ‖FourierTransform.fourier f 0‖ else 0) :=
        (hsum_inv_sq.mul_left C).add (summable_of_ne_finset_zero (s := {0}) fun k hk => by
          simp only [Finset.mem_singleton] at hk
          simp [hk])
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj
      by_cases hk : k = 0
      · subst hk
        simp
      · simp only [hk, ↓reduceIte, add_zero]
        have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have h := hdecay (k : ℝ) hkr
        simpa [one_div, sq_abs] using h
    have hsum2 : Summable (fun k : ℤ =>
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) *
          FourierTransform.fourier f (k : ℝ)‖) := by
      convert hsum_f using 1
      ext k
      rw [norm_mul]
      have : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
        simpa using hnorm_exp (k : ℝ)
      rw [this, one_mul]
    refine ⟨hsum1, hsum2, ?_⟩
    have hf_decay : Asymptotics.IsBigO (Filter.cocompact ℝ) f
        (fun u : ℝ => |u| ^ (-2 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨0, ?_⟩
      filter_upwards [Filter.mem_cocompact.mpr
        ⟨Set.Icc a b, isCompact_Icc, subset_rfl⟩] with u hu
      have h0 : f u = 0 := image_eq_zero_of_notMem_tsupport fun h => hu (hsub h)
      simp [h0]
    have hFf_decay : Asymptotics.IsBigO (Filter.cocompact ℝ) (FourierTransform.fourier f)
        (fun ξ : ℝ => |ξ| ^ (-2 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨C, ?_⟩
      filter_upwards [Filter.mem_cocompact.mpr
        ⟨{0}, isCompact_singleton, subset_rfl⟩] with ξ hξ
      have hξne : ξ ≠ 0 := by simpa using hξ
      have hrpow : ‖|ξ| ^ (-2 : ℝ)‖ = (|ξ| ^ 2)⁻¹ := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _),
            show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (abs_nonneg ξ), Real.rpow_natCast]
      rw [hrpow]
      exact hdecay ξ hξne
    rw [Real.tsum_eq_tsum_fourier_of_rpow_decay hf.continuous (by norm_num) hf_decay hFf_decay x]
    refine tsum_congr fun k => ?_
    rw [mul_comm, fourier_coe_apply]
    congr 2
    push_cast
    ring

end Cl3DhN2Lattice
end
