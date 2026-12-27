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
import Formal.Cl3DhN2Lattice.L_compact_support
import Formal.Cl3DhN2Lattice.L_FR_smooth_deriv
import Formal.Cl3DhN2Lattice.L_FR_fourier_decay
import Formal.Cl3DhN2Lattice.L_poisson_4d
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma exists_finset_support_of_norm_lt
    (W : (Fin 4 → ℝ) → ℝ) (B₀ : ℝ)
    (hB₀ : ∀ x : Fin 4 → ℝ, W x ≠ 0 → ‖x‖ < B₀) :
    ∃ S : Finset (Fin 4 → ℤ), ∀ x ∉ S, W (fun i => (x i : ℝ)) = 0 := by
  let N : ℤ := max 0 ⌈B₀⌉
  refine ⟨Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-N) N), fun x hx => ?_⟩
  by_contra hne
  have hlt : ‖(fun i : Fin 4 => (x i : ℝ))‖ < B₀ := hB₀ _ hne
  apply hx
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hnorm_i : |(x i : ℝ)| ≤ ‖(fun j : Fin 4 => (x j : ℝ))‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin 4 => (x j : ℝ)) i
  have hBN : B₀ ≤ (N : ℝ) :=
    (Int.le_ceil B₀).trans (by exact_mod_cast le_max_right (0 : ℤ) ⌈B₀⌉)
  have hi : |(x i : ℝ)| ≤ (N : ℝ) := (hnorm_i.trans_lt hlt).le.trans hBN
  rw [abs_le] at hi
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

private lemma tsum_mod_eq_sum_cosets
    (Q : ℕ) (hQ : 1 ≤ Q) (A : Finset (Fin 4 → ZMod Q))
    (f : (Fin 4 → ℤ) → ℝ) (S : Finset (Fin 4 → ℤ)) (hS : ∀ x ∉ S, f x = 0) :
    (∑' x : Fin 4 → ℤ, if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then f x else 0) =
      ∑ r ∈ A, ∑' n : Fin 4 → ℤ, f (fun i => ((r i).val : ℤ) + (Q : ℤ) * n i) := by
  have : NeZero Q := ⟨by omega⟩
  have hpoint : ∀ x : Fin 4 → ℤ,
      (if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then f x else 0) =
        ∑ r ∈ A, (if (fun i : Fin 4 => (x i : ZMod Q)) = r then f x else 0) := by
    intro x
    rw [Finset.sum_ite_eq]
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    let φ : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun n i => ((r i).val : ℤ) + (Q : ℤ) * n i
    have hφ_inj : Function.Injective φ := by
      intro n₁ n₂ h
      ext i
      have hi : ((r i).val : ℤ) + (Q : ℤ) * n₁ i = ((r i).val : ℤ) + (Q : ℤ) * n₂ i :=
        congr_fun h i
      have hQ0 : (Q : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hQ0 (add_left_cancel hi)
    have hφ_mod : ∀ n : Fin 4 → ℤ, (fun i : Fin 4 => (φ n i : ZMod Q)) = r := by
      intro n
      ext i
      simp [φ]
    have hφ_supp : Function.support
        (fun x : Fin 4 → ℤ => if (fun i : Fin 4 => (x i : ZMod Q)) = r then f x else 0) ⊆
        Set.range φ := by
      intro x hx
      rw [Function.mem_support] at hx
      have hmod : (fun i : Fin 4 => (x i : ZMod Q)) = r := by
        by_contra hne
        exact hx (if_neg hne)
      refine ⟨fun i => (x i - ((r i).val : ℤ)) / (Q : ℤ), ?_⟩
      ext i
      have hi : ((x i - ((r i).val : ℤ) : ℤ) : ZMod Q) = 0 := by
        have hmi : (x i : ZMod Q) = r i := congr_fun hmod i
        simp [hmi]
      have hdvd : (Q : ℤ) ∣ x i - ((r i).val : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
      have hmul : (Q : ℤ) * ((x i - ((r i).val : ℤ)) / (Q : ℤ)) = x i - ((r i).val : ℤ) :=
        Int.mul_ediv_cancel' hdvd
      dsimp only [φ]
      linarith
    rw [← hφ_inj.tsum_eq hφ_supp]
    refine tsum_congr fun n => ?_
    rw [if_pos (hφ_mod n)]
  · intro r _
    refine summable_of_ne_finset_zero (s := S) fun x hx => ?_
    simp [hS x hx]

private lemma poisson_coset_error_le
    (W : (Fin 4 → ℝ) → ℝ)
    (hW_smooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hW_supp : HasCompactSupport (fun x : Fin 4 → ℝ => (W x : ℂ)))
    (Q : ℕ) (hQ : 1 ≤ Q)
    (ghat : (Fin 4 → ℝ) → ℂ)
    (hghat : ∀ ξ : Fin 4 → ℝ, ghat ξ =
      ∫ x : Fin 4 → ℝ,
        (W x : ℂ) * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
          (∑ i : Fin 4, (x i : ℂ) * (ξ i : ℂ))))
    (a : Fin 4 → ℤ) :
    |(∑' n : Fin 4 → ℤ, W (fun i => ((a i + (Q : ℤ) * n i : ℤ) : ℝ))) -
        (1 / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x)| ≤
      (1 / (Q : ℝ) ^ 4) *
        (∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖) := by
  let g : (Fin 4 → ℝ) → ℂ := fun x => (W x : ℂ)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp hW_smooth
  obtain ⟨hnorm_sum, hpois⟩ :=
    poisson_summation_4d_coset g hg_smooth hW_supp Q hQ a ghat hghat
  let term : (Fin 4 → ℤ) → ℂ := fun k =>
    Complex.exp ((2 : ℂ) * (Real.pi : ℂ) * Complex.I *
      (∑ i : Fin 4, (a i : ℂ) * (k i : ℂ)) / (Q : ℂ)) *
      ghat (fun i => (k i : ℝ) / (Q : ℝ))
  have hterm_norm : ∀ k : Fin 4 → ℤ, ‖term k‖ = ‖ghat (fun i => (k i : ℝ) / (Q : ℝ))‖ := by
    intro k
    dsimp only [term]
    rw [norm_mul]
    have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (∑ i : Fin 4, (a i : ℂ) * (k i : ℂ)) / (Q : ℂ) =
        (((2 * Real.pi * (∑ i : Fin 4, (a i : ℝ) * (k i : ℝ)) / (Q : ℝ) : ℝ) : ℂ)) *
          Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hterm_norm_sum : Summable (fun k => ‖term k‖) := by
    simp_rw [hterm_norm]
    exact hnorm_sum
  have hterm_sum : Summable term := hterm_norm_sum.of_norm
  have hzero_sum : Summable (fun k : Fin 4 → ℤ => if k = 0 then term 0 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => if_neg (by simpa using hk)
  have htail_eq :
      (fun k : Fin 4 → ℤ => if k = 0 then (0 : ℂ) else term k) =
        fun k => term k - (if k = 0 then term 0 else 0) := by
    ext k
    by_cases hk : k = 0 <;> simp [hk]
  have htail_sum : Summable (fun k : Fin 4 → ℤ => if k = 0 then (0 : ℂ) else term k) := by
    rw [htail_eq]
    exact hterm_sum.sub hzero_sum
  have hsplit :
      (∑' k : Fin 4 → ℤ, term k) =
        term 0 + ∑' k : Fin 4 → ℤ, if k = 0 then (0 : ℂ) else term k := by
    have hadd : term = fun k =>
        (if k = 0 then term 0 else 0) + (if k = 0 then (0 : ℂ) else term k) := by
      ext k
      by_cases hk : k = 0 <;> simp [hk]
    conv_lhs => rw [hadd]
    rw [hzero_sum.tsum_add htail_sum, tsum_ite_eq]
  have hterm0 : term 0 = ghat 0 := by
    simp [term]
    rfl
  have hghat0 : ghat 0 = ((∫ x : Fin 4 → ℝ, W x : ℝ) : ℂ) := by
    simp [hghat 0]
    exact integral_ofReal
  have hdiff :
      (((∑' n : Fin 4 → ℤ, W (fun i => ((a i + (Q : ℤ) * n i : ℤ) : ℝ))) -
          (1 / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x) : ℝ) : ℂ) =
        ((1 : ℂ) / (Q : ℂ) ^ 4) * (∑' k : Fin 4 → ℤ, if k = 0 then (0 : ℂ) else term k) := by
    push_cast
    change (∑' n : Fin 4 → ℤ, g (fun i => (a i : ℝ) + (Q : ℝ) * (n i : ℝ))) - _ = _
    rw [hpois]
    change ((1 : ℂ) / (Q : ℂ) ^ 4) * (∑' k : Fin 4 → ℤ, term k) - _ = _
    rw [hsplit, hterm0, hghat0]
    ring
  have htail_norm_sum :
      Summable (fun k : Fin 4 → ℤ => ‖if k = 0 then (0 : ℂ) else term k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hnorm_sum
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, hterm_norm]
  have hsub_eq :
      (∑' k : Fin 4 → ℤ, ‖if k = 0 then (0 : ℂ) else term k‖) =
        ∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖ := by
    have hsupp : Function.support (fun k : Fin 4 → ℤ => ‖if k = 0 then (0 : ℂ) else term k‖) ⊆
        Set.range (Subtype.val : {k : Fin 4 → ℤ // k ≠ 0} → Fin 4 → ℤ) := by
      intro k hk
      rw [Function.mem_support] at hk
      have hne : k ≠ 0 := fun h0 => hk (by simp [h0])
      exact ⟨⟨k, hne⟩, rfl⟩
    rw [← Subtype.val_injective.tsum_eq hsupp]
    refine tsum_congr fun k => ?_
    rw [if_neg k.property, hterm_norm]
  calc |(∑' n : Fin 4 → ℤ, W (fun i => ((a i + (Q : ℤ) * n i : ℤ) : ℝ))) -
          (1 / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x)|
      = ‖(((∑' n : Fin 4 → ℤ, W (fun i => ((a i + (Q : ℤ) * n i : ℤ) : ℝ))) -
          (1 / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖((1 : ℂ) / (Q : ℂ) ^ 4) *
          (∑' k : Fin 4 → ℤ, if k = 0 then (0 : ℂ) else term k)‖ := by rw [hdiff]
    _ = (1 / (Q : ℝ) ^ 4) * ‖∑' k : Fin 4 → ℤ, if k = 0 then (0 : ℂ) else term k‖ := by
        rw [norm_mul]
        simp
    _ ≤ (1 / (Q : ℝ) ^ 4) * ∑' k : Fin 4 → ℤ, ‖if k = 0 then (0 : ℂ) else term k‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm htail_norm_sum) (by positivity)
    _ = (1 / (Q : ℝ) ^ 4) *
          ∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖ := by
        rw [hsub_eq]

private lemma poisson_congruence_error_le
    (W : (Fin 4 → ℝ) → ℝ)
    (hW_smooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (B₀ : ℝ) (hB₀ : ∀ x : Fin 4 → ℝ, W x ≠ 0 → ‖x‖ < B₀)
    (Q : ℕ) (hQ : 1 ≤ Q)
    (A : Finset (Fin 4 → ZMod Q))
    (ghat : (Fin 4 → ℝ) → ℂ)
    (hghat : ∀ ξ : Fin 4 → ℝ, ghat ξ =
      ∫ x : Fin 4 → ℝ,
        (W x : ℂ) * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
          (∑ i : Fin 4, (x i : ℂ) * (ξ i : ℂ)))) :
    Summable (fun k : {k : Fin 4 → ℤ // k ≠ 0} =>
      ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖) ∧
      |(∑' x : Fin 4 → ℤ,
          if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then W (fun i => (x i : ℝ)) else 0) -
        ((A.card : ℝ) / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x)| ≤
        ∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖ := by
  have : NeZero Q := ⟨by omega⟩
  have hW_supp : HasCompactSupport (fun x : Fin 4 → ℝ => (W x : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 B₀) ?_
    intro x hx
    rw [Function.mem_support, Complex.ofReal_ne_zero] at hx
    exact mem_closedBall_zero_iff.mpr (hB₀ x hx).le
  have hnorm_sum :
      Summable (fun k : Fin 4 → ℤ => ‖ghat (fun i => (k i : ℝ) / (Q : ℝ))‖) :=
    (poisson_summation_4d_coset (fun x => (W x : ℂ))
      (Complex.ofRealCLM.contDiff.comp hW_smooth) hW_supp Q hQ 0 ghat hghat).1
  refine ⟨hnorm_sum.subtype _, ?_⟩
  obtain ⟨S, hS⟩ := exists_finset_support_of_norm_lt W B₀ hB₀
  have hsum_A :
      (∑' x : Fin 4 → ℤ,
          if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then W (fun i => (x i : ℝ)) else 0) -
        ((A.card : ℝ) / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x) =
      ∑ r ∈ A,
        ((∑' n : Fin 4 → ℤ, W (fun i => ((((r i).val : ℤ) + (Q : ℤ) * n i : ℤ) : ℝ))) -
          (1 / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x)) := by
    rw [tsum_mod_eq_sum_cosets Q hQ A (fun x => W (fun i => (x i : ℝ))) S hS,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hA_card_nat : A.card ≤ Q ^ 4 := by
    calc A.card ≤ Fintype.card (Fin 4 → ZMod Q) := Finset.card_le_univ A
      _ = Q ^ 4 := by simp [ZMod.card]
  have hA_card : (A.card : ℝ) ≤ (Q : ℝ) ^ 4 := by exact_mod_cast hA_card_nat
  calc |(∑' x : Fin 4 → ℤ,
          if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then W (fun i => (x i : ℝ)) else 0) -
        ((A.card : ℝ) / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x)|
      = |∑ r ∈ A,
          ((∑' n : Fin 4 → ℤ, W (fun i => ((((r i).val : ℤ) + (Q : ℤ) * n i : ℤ) : ℝ))) -
            (1 / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x))| := by rw [hsum_A]
    _ ≤ ∑ r ∈ A,
          |(∑' n : Fin 4 → ℤ, W (fun i => ((((r i).val : ℤ) + (Q : ℤ) * n i : ℤ) : ℝ))) -
            (1 / (Q : ℝ) ^ 4) * (∫ x : Fin 4 → ℝ, W x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ A,
          (1 / (Q : ℝ) ^ 4) *
            (∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖) :=
        Finset.sum_le_sum fun r _ =>
          poisson_coset_error_le W hW_smooth hW_supp Q hQ ghat hghat (fun i => ((r i).val : ℤ))
    _ = ((A.card : ℝ) / (Q : ℝ) ^ 4) *
          (∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 1 * (∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hA_card (by positivity))
          (tsum_nonneg fun _ => norm_nonneg _)
    _ = ∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖ :=
        one_mul _

private lemma integral_comp_smul_fin4
    (L : ℝ) (hL : 0 < L) (h : (Fin 4 → ℝ) → ℂ) :
    (∫ x : Fin 4 → ℝ, h x) = (L ^ 4 : ℝ) • ∫ V : Fin 4 → ℝ, h (L • V) := by
  let e : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) := Homeomorph.smulOfNeZero L hL.ne'
  have hmeas :
      ENNReal.ofReal (L ^ 4) • MeasureTheory.Measure.map e MeasureTheory.volume =
        MeasureTheory.volume := by
    symm
    change MeasureTheory.Measure.pi
        (fun _ : Fin 4 => (MeasureTheory.volume : MeasureTheory.Measure ℝ)) =
      ENNReal.ofReal (L ^ 4) • MeasureTheory.Measure.map e MeasureTheory.volume
    apply MeasureTheory.Measure.pi_eq
    intro s hs
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.map_apply e.continuous.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i : Fin 4 => (L * ·) ⁻¹' (s i)) := by
      ext V
      rw [Set.mem_preimage, Set.mem_univ_pi, Set.mem_univ_pi]
      refine forall_congr' fun i => ?_
      change (L • V) i ∈ s i ↔ L * V i ∈ s i
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hpre, MeasureTheory.volume_pi_pi]
    have h1d : ∀ i : Fin 4,
        MeasureTheory.volume ((L * ·) ⁻¹' (s i)) =
          ENNReal.ofReal L⁻¹ * MeasureTheory.volume (s i) := by
      intro i
      rw [Real.volume_preimage_mul_left hL.ne', abs_of_pos (inv_pos.mpr hL)]
    simp_rw [h1d, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_assoc, ← ENNReal.ofReal_pow (inv_nonneg.mpr hL.le),
      ← ENNReal.ofReal_mul (by positivity)]
    have hmul : L ^ 4 * (L⁻¹) ^ 4 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hL.ne', one_pow]
    rw [hmul, ENNReal.ofReal_one, one_mul]
  calc ∫ x : Fin 4 → ℝ, h x
      = ∫ x : Fin 4 → ℝ, h x ∂(ENNReal.ofReal (L ^ 4) •
          MeasureTheory.Measure.map e MeasureTheory.volume) := by rw [hmeas]
    _ = (ENNReal.ofReal (L ^ 4)).toReal •
          ∫ x : Fin 4 → ℝ, h x ∂(MeasureTheory.Measure.map e MeasureTheory.volume) :=
        MeasureTheory.integral_smul_measure _ _
    _ = (L ^ 4 : ℝ) • ∫ V : Fin 4 → ℝ, h (L • V) := by
        rw [ENNReal.toReal_ofReal (by positivity), e.measurableEmbedding.integral_map]
        rfl

private lemma fourier_scaling_rescaledWeight
    (R T L : ℝ) (hT : 0 < T) (hL : 0 < L)
    (η : ℝ → ℝ) (W : (Fin 4 → ℝ) → ℝ)
    (hscale : ∀ V : Fin 4 → ℝ, rescaledWeight R η V = T ^ 2 * W (L • V))
    (ξ : Fin 4 → ℝ) :
    ‖∫ x : Fin 4 → ℝ,
        (W x : ℂ) * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
          (∑ i : Fin 4, (x i : ℂ) * (ξ i : ℂ)))‖ =
      (T ^ 2)⁻¹ * L ^ 4 *
        ‖∫ V : Fin 4 → ℝ,
          (rescaledWeight R η V : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((∑ i : Fin 4, V i * (L • ξ) i : ℝ) : ℂ))‖ := by
  rw [integral_comp_smul_fin4 L hL]
  have hfun :
      (fun V : Fin 4 → ℝ =>
        (W (L • V) : ℂ) * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
          (∑ i : Fin 4, ((L • V) i : ℂ) * (ξ i : ℂ)))) =
      (fun V : Fin 4 → ℝ =>
        (((T ^ 2)⁻¹ : ℝ) : ℂ) *
          ((rescaledWeight R η V : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((∑ i : Fin 4, V i * (L • ξ) i : ℝ) : ℂ)))) := by
    ext V
    have hW : W (L • V) = (T ^ 2)⁻¹ * rescaledWeight R η V := by
      rw [hscale V, inv_mul_cancel_left₀ (pow_ne_zero 2 hT.ne')]
    have hsum :
        (∑ i : Fin 4, ((L • V) i : ℂ) * (ξ i : ℂ)) =
          ((∑ i : Fin 4, V i * (L • ξ) i : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Pi.smul_apply]
      ring
    rw [hW, hsum, Complex.ofReal_mul]
    ring
  rw [hfun, MeasureTheory.integral_const_mul, norm_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ 4),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (T ^ 2)⁻¹)]
  ring

private lemma poisson_congruence_bound_part1
    (B : ℕ → ℝ) (hB : ∀ j : ℕ, 0 ≤ B j) (m : ℕ) (hm : 5 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ε₀ : ℝ) (η : ℝ → ℝ) (X T : ℝ) (s Q : ℕ) (A : Finset (Fin 4 → ZMod Q)),
        0 < ε₀ →
        ε₀ ≤ 1 / 4 →
        (∀ u : ℝ, 0 ≤ η u) →
        ContDiff ℝ (⊤ : ℕ∞) η →
        tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
        (∀ j : ℕ, ∀ u : ℝ, |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
        1 ≤ X →
        4 ≤ T →
        1 ≤ s →
        (s : ℝ) < 2 * T →
        1 ≤ Q →
        |(∑' x : Fin 4 → ℤ,
            if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then
              archWeight X T s η (fun i => (x i : ℝ))
            else 0) -
          ((A.card : ℝ) / (Q : ℝ) ^ 4) * fiberIntegral X T s η| ≤
          C * T ^ 4 * X *
            (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ m := by
  obtain ⟨K', hK'_pos, hK'_bound⟩ := rescaledWeight_fourier_decay.1 B hB m
  have hlat_sum : Summable (fun k : {k : Fin 4 → ℤ // k ≠ 0} =>
      ‖(fun i : Fin 4 => (k.val i : ℝ))‖ ^ (-(m : ℤ))) :=
    rescaledWeight_fourier_decay.2 m hm
  let Sm : ℝ := ∑' k : {k : Fin 4 → ℤ // k ≠ 0},
    ‖(fun i : Fin 4 => (k.val i : ℝ))‖ ^ (-(m : ℤ))
  have hSm_nonneg : 0 ≤ Sm := tsum_nonneg fun _ => zpow_nonneg (norm_nonneg _) _
  refine ⟨K' * (Sm + 1), by positivity, ?_⟩
  intro ε₀ η X T s Q A hε₀_pos hε₀_le hη_nonneg hη_smooth hη_supp hη_deriv
    hX hT hs hsT hQ
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  let R : ℝ := T / (s : ℝ)
  let L : ℝ := (s : ℝ) ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
  have hR_gt : 1 / 2 < R := by
    dsimp only [R]
    rw [lt_div_iff₀ hs_pos]
    linarith
  have hR_pos : 0 < R := by linarith
  have hR_le : R ≤ T := div_le_self hT_pos.le (by exact_mod_cast hs)
  have hL_pos : 0 < L := by positivity
  have hL_ge : X ^ (1 / 4 : ℝ) ≤ L := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hspow : (1 : ℝ) ≤ (s : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
    calc X ^ (1 / 4 : ℝ) = 1 * X ^ (1 / 4 : ℝ) := (one_mul _).symm
      _ ≤ (s : ℝ) ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) := by gcongr
  have hη_supp_ioc : ∀ u : ℝ, u ∉ Set.Ioc (0 : ℝ) 2 → η u = 0 := by
    intro u hu
    by_contra hne
    have hmem : u ∈ Set.Icc (1 / 4 : ℝ) 2 := hη_supp (subset_tsupport η hne)
    exact hu ⟨by linarith [hmem.1], hmem.2⟩
  obtain ⟨hscale, _, _, hW_supp⟩ :=
    rescaledWeight_support_bound X T s η hX_pos hT_pos hs hη_nonneg hη_supp_ioc
  obtain ⟨_, _, hslice⟩ := rescaledWeight_slice_deriv_bound B hB 0
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (rescaledWeight R η) :=
    (hslice ε₀ hε₀_pos hε₀_le η hη_smooth hη_nonneg hη_supp hη_deriv R hR_gt).1
  have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) (archWeight X T s η) := by
    have heq : archWeight X T s η = fun x => (T ^ 2)⁻¹ * rescaledWeight R η (L⁻¹ • x) := by
      ext x
      have h := hscale (L⁻¹ • x)
      change rescaledWeight R η (L⁻¹ • x) = T ^ 2 * archWeight X T s η (L • (L⁻¹ • x)) at h
      rw [smul_inv_smul₀ hL_pos.ne'] at h
      rw [h, inv_mul_cancel_left₀ (pow_ne_zero 2 hT_pos.ne')]
    rw [heq]
    have hsmul : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 4 → ℝ => L⁻¹ • x) :=
      contDiff_id.const_smul L⁻¹
    exact contDiff_const.mul (hF_smooth.comp hsmul)
  let ghat : (Fin 4 → ℝ) → ℂ := fun ξ =>
    ∫ x : Fin 4 → ℝ,
      (archWeight X T s η x : ℂ) * Complex.exp ((-2 : ℂ) * (Real.pi : ℂ) * Complex.I *
        (∑ i : Fin 4, (x i : ℂ) * (ξ i : ℂ)))
  obtain ⟨hghat_sum, hdiff_le⟩ :=
    poisson_congruence_error_le (archWeight X T s η) hW_smooth
      (3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) hW_supp Q hQ A ghat (fun _ => rfl)
  have hL4 : L ^ 4 = (s : ℝ) ^ 6 * X := by
    dsimp only [L]
    rw [mul_pow]
    have hs4 : ((s : ℝ) ^ (3 / 2 : ℝ)) ^ 4 = (s : ℝ) ^ 6 := by
      rw [← Real.rpow_natCast ((s : ℝ) ^ (3 / 2 : ℝ)) 4, ← Real.rpow_mul hs_pos.le]
      have hexp : (3 / 2 : ℝ) * (4 : ℕ) = (6 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have hX4 : (X ^ (1 / 4 : ℝ)) ^ 4 = X := by
      rw [← Real.rpow_natCast (X ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hX_pos.le]
      norm_num
    rw [hs4, hX4]
  have hpref : (T ^ 2)⁻¹ * L ^ 4 * R ^ 6 = T ^ 4 * X := by
    rw [hL4]
    dsimp only [R]
    rw [div_pow]
    have hrearr : (T ^ 2)⁻¹ * ((s : ℝ) ^ 6 * X) * (T ^ 6 / (s : ℝ) ^ 6) =
        ((T ^ 2)⁻¹ * T ^ 2) * ((s : ℝ) ^ 6 / (s : ℝ) ^ 6) * (T ^ 4 * X) := by ring
    rw [hrearr, inv_mul_cancel₀ (pow_ne_zero 2 hT_pos.ne'),
      div_self (pow_ne_zero 6 hs_pos.ne'), one_mul, one_mul]
  let M : ℝ := K' * T ^ 4 * X * (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ m
  have hterm_le : ∀ k : {k : Fin 4 → ℤ // k ≠ 0},
      ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖ ≤
        M * ‖(fun i : Fin 4 => (k.val i : ℝ))‖ ^ (-(m : ℤ)) := by
    intro k
    let kR : Fin 4 → ℝ := fun i => (k.val i : ℝ)
    let ξ : Fin 4 → ℝ := fun i => (k.val i : ℝ) / (Q : ℝ)
    have hkR_ne : kR ≠ 0 := by
      intro h0
      apply k.property
      ext i
      have hi : (k.val i : ℝ) = 0 := congr_fun h0 i
      exact_mod_cast hi
    have hLξ_eq : L • ξ = (L / (Q : ℝ)) • kR := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, ξ, kR]
      ring
    have hLξ_ne : L • ξ ≠ 0 := by
      rw [hLξ_eq]
      exact smul_ne_zero (div_pos hL_pos hQ_pos).ne' hkR_ne
    have hLξ_norm : ‖L • ξ‖ = (L / (Q : ℝ)) * ‖kR‖ := by
      rw [hLξ_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hdec := hK'_bound ε₀ hε₀_pos hε₀_le η hη_nonneg hη_smooth hη_supp hη_deriv
      R hR_gt (L • ξ) hLξ_ne
    have hsc := fourier_scaling_rescaledWeight R T L hT_pos hL_pos η (archWeight X T s η)
      hscale ξ
    have hfrac_eq :
        ε₀⁻¹ * R ^ (9 / 2 : ℝ) / ((L / (Q : ℝ)) * ‖kR‖) =
          (((Q : ℝ) * ε₀⁻¹ * R ^ (9 / 2 : ℝ)) / L) * ‖kR‖⁻¹ := by
      rw [div_mul_eq_div_div, div_div_eq_mul_div, div_eq_mul_inv _ ‖kR‖]
      ring
    have hpow_le :
        (((Q : ℝ) * ε₀⁻¹ * R ^ (9 / 2 : ℝ)) / L) ^ m ≤
          (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ m := by
      gcongr
    calc ‖ghat ξ‖
        = (T ^ 2)⁻¹ * L ^ 4 *
            ‖∫ V : Fin 4 → ℝ,
              (rescaledWeight R η V : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                ((∑ i : Fin 4, V i * (L • ξ) i : ℝ) : ℂ))‖ := hsc
      _ ≤ (T ^ 2)⁻¹ * L ^ 4 *
            (K' * R ^ 6 * (ε₀⁻¹ * R ^ (9 / 2 : ℝ) / ‖L • ξ‖) ^ m) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = K' * ((T ^ 2)⁻¹ * L ^ 4 * R ^ 6) *
            (ε₀⁻¹ * R ^ (9 / 2 : ℝ) / ((L / (Q : ℝ)) * ‖kR‖)) ^ m := by
          rw [hLξ_norm]
          ring
      _ = K' * T ^ 4 * X *
            (((Q : ℝ) * ε₀⁻¹ * R ^ (9 / 2 : ℝ)) / L) ^ m * ‖kR‖ ^ (-(m : ℤ)) := by
          rw [hpref, hfrac_eq, mul_pow, inv_pow, ← zpow_natCast ‖kR‖ m, ← zpow_neg]
          ring
      _ ≤ M * ‖kR‖ ^ (-(m : ℤ)) := by
          dsimp only [M]
          have hnorm_nn : 0 ≤ ‖kR‖ ^ (-(m : ℤ)) := zpow_nonneg (norm_nonneg _) _
          gcongr
  have htsum_le :
      (∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖) ≤ M * Sm := by
    calc (∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖)
        ≤ ∑' k : {k : Fin 4 → ℤ // k ≠ 0},
            M * ‖(fun i : Fin 4 => (k.val i : ℝ))‖ ^ (-(m : ℤ)) :=
          hghat_sum.tsum_le_tsum hterm_le (hlat_sum.mul_left M)
      _ = M * Sm := tsum_mul_left
  have hM_nn : 0 ≤ M := by positivity
  calc |(∑' x : Fin 4 → ℤ,
          if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then
            archWeight X T s η (fun i => (x i : ℝ))
          else 0) -
        ((A.card : ℝ) / (Q : ℝ) ^ 4) * fiberIntegral X T s η|
      ≤ ∑' k : {k : Fin 4 → ℤ // k ≠ 0}, ‖ghat (fun i => (k.val i : ℝ) / (Q : ℝ))‖ := hdiff_le
    _ ≤ M * Sm := htsum_le
    _ ≤ M * (Sm + 1) := by nlinarith
    _ = K' * (Sm + 1) * T ^ 4 * X *
          (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ m := by
        dsimp only [M]
        ring

theorem poisson_congruence_bound (B : ℕ → ℝ) (hB : ∀ j : ℕ, 0 ≤ B j) :
    (∀ m : ℕ, 5 ≤ m →
      ∃ C : ℝ, 0 < C ∧
        ∀ (ε₀ : ℝ) (η : ℝ → ℝ) (X T : ℝ) (s Q : ℕ) (A : Finset (Fin 4 → ZMod Q)),
          0 < ε₀ →
          ε₀ ≤ 1 / 4 →
          (∀ u : ℝ, 0 ≤ η u) →
          ContDiff ℝ (⊤ : ℕ∞) η →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          (∀ j : ℕ, ∀ u : ℝ, |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
          1 ≤ X →
          4 ≤ T →
          1 ≤ s →
          (s : ℝ) < 2 * T →
          1 ≤ Q →
          |(∑' x : Fin 4 → ℤ,
              if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then
                archWeight X T s η (fun i => (x i : ℝ))
              else 0) -
            ((A.card : ℝ) / (Q : ℝ) ^ 4) * fiberIntegral X T s η| ≤
            C * T ^ 4 * X *
              (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ m) ∧
    (∃ C' : ℝ, 0 < C' ∧
      ∀ (ε₀ : ℝ) (η : ℝ → ℝ) (X T : ℝ) (s Q : ℕ) (A : Finset (Fin 4 → ZMod Q)),
        X ^ (-(1 / 400 : ℝ)) ≤ ε₀ →
        ε₀ ≤ 1 / 4 →
        (∀ u : ℝ, 0 ≤ η u) →
        ContDiff ℝ (⊤ : ℕ∞) η →
        tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
        (∀ j : ℕ, ∀ u : ℝ, |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ))) →
        1 ≤ X →
        T = X ^ (1 / 400 : ℝ) →
        4 ≤ T →
        1 ≤ s →
        (s : ℝ) < 2 * T →
        1 ≤ Q →
        (Q : ℝ) ≤ X ^ (1 / 6 : ℝ) →
        |(∑' x : Fin 4 → ℤ,
            if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then
              archWeight X T s η (fun i => (x i : ℝ))
            else 0) -
          ((A.card : ℝ) / (Q : ℝ) ^ 4) * fiberIntegral X T s η| ≤
          C' * X⁻¹) := by
  refine ⟨fun m hm => poisson_congruence_bound_part1 B hB m hm, ?_⟩
  obtain ⟨C, hC_pos, hbound⟩ := poisson_congruence_bound_part1 B hB 45 (by norm_num)
  refine ⟨C, hC_pos, ?_⟩
  intro ε₀ η X T s Q A hε₀_ge hε₀_le hη_nonneg hη_smooth hη_supp hη_deriv
    hX hT_eq hT hs hsT hQ hQ_le
  have hX_pos : 0 < X := by linarith
  have hε₀_pos : 0 < ε₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hε₀_ge
  have hmain := hbound ε₀ η X T s Q A hε₀_pos hε₀_le hη_nonneg hη_smooth hη_supp hη_deriv
    hX hT hs hsT hQ
  have hε₀_inv : ε₀⁻¹ ≤ X ^ (1 / 400 : ℝ) := by
    calc ε₀⁻¹ ≤ (X ^ (-(1 / 400 : ℝ)))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hX_pos _) hε₀_ge
      _ = X ^ (1 / 400 : ℝ) := by rw [Real.rpow_neg hX_pos.le, inv_inv]
  have hT_pow : T ^ (9 / 2 : ℝ) = X ^ (9 / 800 : ℝ) := by
    rw [hT_eq, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hbase : ((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ) ≤ X ^ (-(1 / 15 : ℝ)) := by
    calc ((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)
        ≤ (X ^ (1 / 6 : ℝ) * X ^ (1 / 400 : ℝ) * X ^ (9 / 800 : ℝ)) / X ^ (1 / 4 : ℝ) := by
          rw [hT_pow]
          gcongr
      _ = X ^ (-(167 / 2400 : ℝ)) := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos, ← Real.rpow_sub hX_pos]
          norm_num
      _ ≤ X ^ (-(1 / 15 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hpow45 :
      (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ 45 ≤ X ^ (-(3 : ℝ)) := by
    calc (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ 45
        ≤ (X ^ (-(1 / 15 : ℝ))) ^ 45 := by gcongr
      _ = X ^ (-(3 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
          norm_num
  have hT4 : T ^ 4 = X ^ (1 / 100 : ℝ) := by
    rw [hT_eq, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hprod :
      T ^ 4 * X * (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ 45 ≤ X⁻¹ := by
    calc T ^ 4 * X * (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ 45
        ≤ X ^ (1 / 100 : ℝ) * X * X ^ (-(3 : ℝ)) := by
          rw [hT4]
          gcongr
      _ = X ^ (-(199 / 100 : ℝ)) := by
          nth_rw 2 [← Real.rpow_one X]
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
          norm_num
      _ ≤ X ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
      _ = X⁻¹ := Real.rpow_neg_one X
  calc |(∑' x : Fin 4 → ℤ,
          if (fun i : Fin 4 => (x i : ZMod Q)) ∈ A then
            archWeight X T s η (fun i => (x i : ℝ))
          else 0) -
        ((A.card : ℝ) / (Q : ℝ) ^ 4) * fiberIntegral X T s η|
      ≤ C * T ^ 4 * X * (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ 45 := hmain
    _ = C * (T ^ 4 * X * (((Q : ℝ) * ε₀⁻¹ * T ^ (9 / 2 : ℝ)) / X ^ (1 / 4 : ℝ)) ^ 45) := by ring
    _ ≤ C * X⁻¹ := by gcongr

end Cl3DhN2Lattice
end
