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
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_padic_poly_taylor
import Formal.Cl3DhN2Lattice.L_padic_perturbation_bij

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma padicInt_norm_smul_pi {p d : ℕ} [Fact p.Prime]
    (a : PadicInt p) (v : Fin d → PadicInt p) :
    ‖a • v‖ = ‖a‖ * ‖v‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg ha_pos.le (norm_nonneg v))).mpr fun i => ?_
      rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) ha_pos.le
    · rw [mul_comm, ← le_div_iff₀ ha_pos]
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) ha_pos.le)).mpr fun i => ?_
      rw [le_div_iff₀ ha_pos, mul_comm, ← norm_mul]
      simpa [Pi.smul_apply, smul_eq_mul] using norm_le_pi_norm (a • v) i

private lemma padicInt_norm_pi_le_one {p d : ℕ} [Fact p.Prime] (v : Fin d → PadicInt p) :
    ‖v‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => PadicInt.norm_le_one (v i)

private lemma padicInt_norm_finset_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → PadicInt p) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    have ha : ‖f a‖ ≤ C := hf a (Finset.mem_insert_self a s)
    have hs : ‖∑ i ∈ s, f i‖ ≤ C := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (PadicInt.nonarchimedean (f a) (∑ i ∈ s, f i)).trans (max_le ha hs)

private lemma padicInt_norm_mulVec_le {p d : ℕ} [Fact p.Prime]
    (M : Matrix (Fin d) (Fin d) (PadicInt p)) (v : Fin d → PadicInt p) :
    ‖M.mulVec v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => ?_
  change ‖∑ j : Fin d, M i j * v j‖ ≤ ‖v‖
  refine padicInt_norm_finset_sum_le Finset.univ _ ‖v‖ (norm_nonneg v) fun j _ => ?_
  rw [norm_mul]
  calc ‖M i j‖ * ‖v j‖
      ≤ 1 * ‖v‖ :=
        mul_le_mul (PadicInt.norm_le_one (M i j)) (norm_le_pi_norm v j) (norm_nonneg _) zero_le_one
    _ = ‖v‖ := one_mul _

private lemma padicInt_norm_add_eq_right_of_lt {p : ℕ} [Fact p.Prime]
    {a b : PadicInt p} (h : ‖a‖ < ‖b‖) :
    ‖a + b‖ = ‖b‖ := by
  refine le_antisymm ((PadicInt.nonarchimedean a b).trans (max_le h.le le_rfl)) ?_
  refine le_of_not_gt fun hlt => ?_
  have hb : ‖b‖ = ‖(a + b) + (-a)‖ := congrArg norm (by abel)
  have hle : ‖(a + b) + (-a)‖ ≤ max ‖a + b‖ ‖-a‖ := PadicInt.nonarchimedean (a + b) (-a)
  rw [norm_neg] at hle
  linarith [max_lt hlt h]

private lemma padicInt_norm_unit {p : ℕ} [Fact p.Prime] (u : (PadicInt p)ˣ) :
    ‖(u : PadicInt p)‖ = 1 := by
  refine le_antisymm (PadicInt.norm_le_one _) ?_
  have h1 : (1 : ℝ) = ‖(u : PadicInt p)‖ * ‖((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)‖ := by
    rw [← norm_mul, Units.mul_inv, norm_one]
  have h2 : ‖(u : PadicInt p)‖ * ‖((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)‖ ≤
      ‖(u : PadicInt p)‖ * 1 :=
    mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
  linarith

private lemma padicInt_norm_p_pow {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖(p : PadicInt p) ^ n‖ = ((p : ℝ) ^ n)⁻¹ := by
  rw [norm_pow, PadicInt.norm_p, inv_pow]

private lemma padicInt_norm_eq_inv_pow_val {p : ℕ} [Fact p.Prime]
    {z : PadicInt p} (hz : z ≠ 0) :
    ‖z‖ = ((p : ℝ) ^ z.valuation)⁻¹ := by
  have hspec : z = (PadicInt.unitCoeff hz : PadicInt p) * (p : PadicInt p) ^ z.valuation :=
    PadicInt.unitCoeff_spec hz
  conv_lhs => rw [hspec]
  rw [norm_mul, padicInt_norm_unit, one_mul, padicInt_norm_p_pow]

private lemma padicInt_norm_le_of_pow_dvd {p : ℕ} [Fact p.Prime]
    {z : PadicInt p} {n : ℕ} (h : (p : PadicInt p) ^ n ∣ z) :
    ‖z‖ ≤ ((p : ℝ) ^ n)⁻¹ := by
  rcases h with ⟨w, rfl⟩
  rw [norm_mul, padicInt_norm_p_pow]
  calc ((p : ℝ) ^ n)⁻¹ * ‖w‖
      ≤ ((p : ℝ) ^ n)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (by positivity)
    _ = ((p : ℝ) ^ n)⁻¹ := mul_one _

private lemma padicInt_pow_dvd_of_norm_le {p : ℕ} [Fact p.Prime]
    {z : PadicInt p} {n : ℕ} (h : ‖z‖ ≤ ((p : ℝ) ^ n)⁻¹) :
    (p : PadicInt p) ^ n ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hp_prime : p.Prime := Fact.out
    have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
    have hp_pos : (0 : ℝ) < p := by linarith
    rw [padicInt_norm_eq_inv_pow_val hz, inv_le_inv₀ (by positivity) (by positivity)] at h
    have hn : n ≤ z.valuation := (pow_le_pow_iff_right₀ hp_gt).mp h
    refine ⟨(PadicInt.unitCoeff hz : PadicInt p) * (p : PadicInt p) ^ (z.valuation - n), ?_⟩
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hn]
    exact PadicInt.unitCoeff_spec hz

private lemma padicInt_mvPolynomial_eval_continuous {p d : ℕ} [Fact p.Prime]
    (q : MvPolynomial (Fin d) (PadicInt p)) :
    Continuous (fun x : Fin d → PadicInt p => MvPolynomial.eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add f g hf hg =>
    have heq : (fun x : Fin d → PadicInt p => MvPolynomial.eval x (f + g)) =
        fun x => MvPolynomial.eval x f + MvPolynomial.eval x g := by
      ext x
      rw [map_add]
    rw [heq]
    exact hf.add hg
  | mul_X f i hf =>
    have heq : (fun x : Fin d → PadicInt p => MvPolynomial.eval x (f * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x f * x i := by
      ext x
      rw [map_mul, MvPolynomial.eval_X]
    rw [heq]
    exact hf.mul (continuous_apply i)

private lemma padicMeasPi_image_add_left {p d : ℕ} [Fact p.Prime]
    (a : Fin d → PadicInt p) {E : Set (Fin d → PadicInt p)} (hE : MeasurableSet E) :
    MeasurableSet ((fun x => a + x) '' E) ∧
    padicMeasPi p d ((fun x => a + x) '' E) = padicMeasPi p d E := by
  have hset : (fun x => a + x) '' E = (fun x => -a + x) ⁻¹' E := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Set.mem_preimage] using hx
    · intro hy
      exact ⟨-a + y, hy, by simp⟩
  have hmp : MeasureTheory.MeasurePreserving (fun x : Fin d → PadicInt p => -a + x)
      (padicMeasPi p d) (padicMeasPi p d) := by
    change MeasureTheory.MeasurePreserving (fun (x : Fin d → PadicInt p) (i : Fin d) => -a i + x i)
      (MeasureTheory.Measure.pi fun _ : Fin d => padicMeas p)
      (MeasureTheory.Measure.pi fun _ : Fin d => padicMeas p)
    exact MeasureTheory.measurePreserving_pi _ _ fun i =>
      MeasureTheory.measurePreserving_add_left (padicMeas p) (-a i)
  rw [hset]
  exact ⟨hmp.measurable hE, hmp.measure_preimage hE.nullMeasurableSet⟩

theorem padic_poly_local_cov
    (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d)
    (P : Fin d → MvPolynomial (Fin d) (PadicInt p))
    (U : Set (Fin d → PadicInt p)) (hU : IsOpen U)
    (x₀ : Fin d → PadicInt p) (hx₀ : x₀ ∈ U)
    (hdet :
      Matrix.det
        (Matrix.of (fun i j : Fin d =>
          MvPolynomial.eval x₀ (MvPolynomial.pderiv j (P i)))) ≠ 0) :
    ∃ (r : ℕ) (B : Set (Fin d → PadicInt p)),
      B = Set.range (fun h : Fin d → PadicInt p => x₀ + (p : PadicInt p) ^ r • h) ∧
      IsCompact B ∧
      IsOpen B ∧
      B ⊆ U ∧
      (∀ x ∈ B,
        ‖Matrix.det
            (Matrix.of (fun i j : Fin d =>
              MvPolynomial.eval x (MvPolynomial.pderiv j (P i))))‖ =
          ‖Matrix.det
            (Matrix.of (fun i j : Fin d =>
              MvPolynomial.eval x₀ (MvPolynomial.pderiv j (P i))))‖) ∧
      IsCompact ((fun (x : Fin d → PadicInt p) i => MvPolynomial.eval x (P i)) '' B) ∧
      IsOpen ((fun (x : Fin d → PadicInt p) i => MvPolynomial.eval x (P i)) '' B) ∧
      (∃ e : Homeomorph B ((fun (x : Fin d → PadicInt p) i => MvPolynomial.eval x (P i)) '' B),
        ∀ x : B, (e x).1 = (fun i => MvPolynomial.eval x.1 (P i))) ∧
      (∀ E : Set (Fin d → PadicInt p), MeasurableSet E → E ⊆ B →
        MeasurableSet ((fun (x : Fin d → PadicInt p) i => MvPolynomial.eval x (P i)) '' E) ∧
        padicMeasPi p d ((fun (x : Fin d → PadicInt p) i => MvPolynomial.eval x (P i)) '' E) =
          ENNReal.ofReal
            ‖Matrix.det
              (Matrix.of (fun i j : Fin d =>
                MvPolynomial.eval x₀ (MvPolynomial.pderiv j (P i))))‖ *
            padicMeasPi p d E) ∧
      (∀ h : (Fin d → PadicInt p) → ENNReal, Measurable h →
        MeasureTheory.lintegral ((padicMeasPi p d).restrict B) h =
          MeasureTheory.lintegral
            ((padicMeasPi p d).restrict
              ((fun (x : Fin d → PadicInt p) i => MvPolynomial.eval x (P i)) '' B))
            (fun y =>
              h (Function.invFunOn
                  (fun (x : Fin d → PadicInt p) i => MvPolynomial.eval x (P i)) B y) /
                ENNReal.ofReal
                  ‖Matrix.det
                    (Matrix.of (fun i j : Fin d =>
                      MvPolynomial.eval
                        (Function.invFunOn
                          (fun (x : Fin d → PadicInt p) i => MvPolynomial.eval x (P i)) B y)
                        (MvPolynomial.pderiv j (P i))))‖)) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_gt_one : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  let evalP : (Fin d → PadicInt p) → (Fin d → PadicInt p) :=
    fun x i => MvPolynomial.eval x (P i)
  let DP : (Fin d → PadicInt p) → Matrix (Fin d) (Fin d) (PadicInt p) :=
    fun x => Matrix.of (fun i j : Fin d => MvPolynomial.eval x (MvPolynomial.pderiv j (P i)))
  let A : Matrix (Fin d) (Fin d) (PadicInt p) := DP x₀
  let δ : PadicInt p := A.det
  let c : ℕ := δ.valuation
  have hδ_norm : ‖δ‖ = ((p : ℝ) ^ c)⁻¹ := padicInt_norm_eq_inv_pow_val hdet
  have hδ_dvd_of_norm : ∀ {z : PadicInt p}, ‖z‖ ≤ ((p : ℝ) ^ c)⁻¹ → δ ∣ z := by
    intro z hz
    obtain ⟨w, rfl⟩ := padicInt_pow_dvd_of_norm_le hz
    let u : (PadicInt p)ˣ := PadicInt.unitCoeff hdet
    refine ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * w, ?_⟩
    have hspec : δ = (u : PadicInt p) * (p : PadicInt p) ^ c := PadicInt.unitCoeff_spec hdet
    rw [hspec]
    calc (p : PadicInt p) ^ c * w
        = ((u : PadicInt p) * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)) *
            ((p : PadicInt p) ^ c * w) := by rw [Units.mul_inv, one_mul]
      _ = ((u : PadicInt p) * (p : PadicInt p) ^ c) *
            (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * w) := by ring
  -- Choose r ≥ c + 1 so that B = x₀ + p^r ℤ_p^d ⊆ U
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  let r : ℕ := max (c + 1) k
  have hr_ge : c + 1 ≤ r := le_max_left _ _
  have hr_ge_k : k ≤ r := le_max_right _ _
  let B₀ : Set (Fin d → PadicInt p) :=
    Set.range (fun h : Fin d → PadicInt p => (p : PadicInt p) ^ r • h)
  let B : Set (Fin d → PadicInt p) :=
    Set.range (fun h : Fin d → PadicInt p => x₀ + (p : PadicInt p) ^ r • h)
  have hB_eq_img : B = (fun h => x₀ + h) '' B₀ := by
    ext y
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨(p : PadicInt p) ^ r • h, ⟨h, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
      exact ⟨h, rfl⟩
  have hB_props := (padicMeas_linear_image p d hd).1.1 x₀ r
  have hB_compact : IsCompact B := hB_props.1
  have hB_open : IsOpen B := hB_props.2.1
  have hB₀_props := (padicMeas_linear_image p d hd).1.1 0 r
  have hB₀_compact : IsCompact B₀ := by
    simpa only [zero_add] using hB₀_props.1
  have hB₀_open : IsOpen B₀ := by
    simpa only [zero_add] using hB₀_props.2.1
  have hB₀_norm : ∀ h ∈ B₀, ‖h‖ ≤ ((p : ℝ) ^ r)⁻¹ := by
    rintro h ⟨x, rfl⟩
    rw [padicInt_norm_smul_pi, padicInt_norm_p_pow]
    calc ((p : ℝ) ^ r)⁻¹ * ‖x‖
        ≤ ((p : ℝ) ^ r)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (padicInt_norm_pi_le_one x) (by positivity)
      _ = ((p : ℝ) ^ r)⁻¹ := mul_one _
  have hB_sub_U : B ⊆ U := by
    rintro x ⟨h, rfl⟩
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hpow_gt : ε⁻¹ < (p : ℝ) ^ r := by
      have h1 : (r : ℝ) < (p : ℝ) ^ r := by exact_mod_cast Nat.lt_pow_self hp_prime.one_lt
      have h2 : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge_k
      linarith
    have hinv_lt : ((p : ℝ) ^ r)⁻¹ < ε := by
      have := (inv_lt_inv₀ (by positivity) (inv_pos.mpr hε_pos)).mpr hpow_gt
      rwa [inv_inv] at this
    exact (hB₀_norm _ ⟨h, rfl⟩).trans_lt hinv_lt
  -- Taylor expansion and constant determinant norm on B
  obtain ⟨⟨R, hR_eq, hR0, hR_lip⟩, htaylor_det⟩ := padic_mvPolynomial_taylor p d hd P x₀
  have hdet_const : ∀ x ∈ B, ‖(DP x).det‖ = ‖A.det‖ := by
    rintro x ⟨h, rfl⟩
    have hdvd_coords : ∀ i : Fin d,
        (p : PadicInt p) ^ r ∣ (x₀ + (p : PadicInt p) ^ r • h) i - x₀ i := by
      intro i
      refine ⟨h i, ?_⟩
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdvd_det : (p : PadicInt p) ^ r ∣ (DP (x₀ + (p : PadicInt p) ^ r • h)).det - A.det :=
      htaylor_det r (x₀ + (p : PadicInt p) ^ r • h) hdvd_coords
    have hdiff_le : ‖(DP (x₀ + (p : PadicInt p) ^ r • h)).det - A.det‖ ≤ ((p : ℝ) ^ r)⁻¹ :=
      padicInt_norm_le_of_pow_dvd hdvd_det
    have hpow_lt : ((p : ℝ) ^ r)⁻¹ < ‖A.det‖ := by
      change ((p : ℝ) ^ r)⁻¹ < ‖δ‖
      rw [hδ_norm, inv_lt_inv₀ (by positivity) (by positivity)]
      exact pow_lt_pow_right₀ hp_gt_one (by omega)
    have heq : (DP (x₀ + (p : PadicInt p) ^ r • h)).det =
        ((DP (x₀ + (p : PadicInt p) ^ r • h)).det - A.det) + A.det := (sub_add_cancel _ _).symm
    rw [heq]
    exact padicInt_norm_add_eq_right_of_lt (hdiff_le.trans_lt hpow_lt)
  -- Define perturbation g(h) = A⁻¹ R(h) on B₀ using adjugate and division by δ = det A
  let g : (Fin d → PadicInt p) → (Fin d → PadicInt p) :=
    fun h i => if hdvd : δ ∣ (A.adjugate.mulVec (R h)) i then hdvd.choose else 0
  have hδ_smul_g : ∀ h ∈ B₀, δ • g h = A.adjugate.mulVec (R h) := by
    intro h hh
    have hh_norm : ‖h‖ ≤ ((p : ℝ) ^ r)⁻¹ := hB₀_norm h hh
    have hRh_norm : ‖R h‖ ≤ ((p : ℝ) ^ c)⁻¹ := by
      have h1 : ‖R h‖ ≤ ((p : ℝ) ^ r)⁻¹ * ((p : ℝ) ^ r)⁻¹ := by
        have hlip := hR_lip h 0
        rw [hR0, sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg h)] at hlip
        exact hlip.trans (mul_le_mul hh_norm hh_norm (norm_nonneg h) (by positivity))
      have h2 : ((p : ℝ) ^ r)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ hp_gt_one.le)
      have h3 : ((p : ℝ) ^ r)⁻¹ ≤ ((p : ℝ) ^ c)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact pow_le_pow_right₀ hp_gt_one.le (by omega)
      calc ‖R h‖
          ≤ ((p : ℝ) ^ r)⁻¹ * ((p : ℝ) ^ r)⁻¹ := h1
        _ ≤ ((p : ℝ) ^ r)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((p : ℝ) ^ r)⁻¹ := mul_one _
        _ ≤ ((p : ℝ) ^ c)⁻¹ := h3
    ext i
    have hi_norm : ‖(A.adjugate.mulVec (R h)) i‖ ≤ ((p : ℝ) ^ c)⁻¹ :=
      (norm_le_pi_norm _ i).trans ((padicInt_norm_mulVec_le A.adjugate (R h)).trans hRh_norm)
    have hdvd : δ ∣ (A.adjugate.mulVec (R h)) i := hδ_dvd_of_norm hi_norm
    simp only [Pi.smul_apply, smul_eq_mul, g, dif_pos hdvd]
    rw [hdvd.choose_spec.symm]
  have hg0 : g 0 = 0 := by
    have h0_mem : (0 : Fin d → PadicInt p) ∈ B₀ := ⟨0, by simp⟩
    have hδg0 : δ • g 0 = 0 := by
      rw [hδ_smul_g 0 h0_mem, hR0, Matrix.mulVec_zero]
    apply funext
    intro i
    have hi : δ * g 0 i = 0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hδg0 i
    exact (mul_eq_zero.mp hi).resolve_left hdet
  have hglip : ∀ h₁ ∈ B₀, ∀ h₂ ∈ B₀, ‖g h₁ - g h₂‖ ≤ (p : ℝ)⁻¹ * ‖h₁ - h₂‖ := by
    intro h₁ hh₁ h₂ hh₂
    have hδ_pos : (0 : ℝ) < ‖δ‖ := norm_pos_iff.mpr hdet
    have hmul : ‖δ‖ * ‖g h₁ - g h₂‖ ≤ ((p : ℝ) ^ r)⁻¹ * ‖h₁ - h₂‖ := by
      calc ‖δ‖ * ‖g h₁ - g h₂‖
          = ‖δ • (g h₁ - g h₂)‖ := (padicInt_norm_smul_pi δ _).symm
        _ = ‖δ • g h₁ - δ • g h₂‖ := by rw [smul_sub]
        _ = ‖A.adjugate.mulVec (R h₁) - A.adjugate.mulVec (R h₂)‖ := by
            rw [hδ_smul_g h₁ hh₁, hδ_smul_g h₂ hh₂]
        _ = ‖A.adjugate.mulVec (R h₁ - R h₂)‖ := by rw [Matrix.mulVec_sub]
        _ ≤ ‖R h₁ - R h₂‖ := padicInt_norm_mulVec_le A.adjugate _
        _ ≤ max ‖h₁‖ ‖h₂‖ * ‖h₁ - h₂‖ := hR_lip h₁ h₂
        _ ≤ ((p : ℝ) ^ r)⁻¹ * ‖h₁ - h₂‖ :=
            mul_le_mul_of_nonneg_right
              (max_le (hB₀_norm h₁ hh₁) (hB₀_norm h₂ hh₂)) (norm_nonneg _)
    have hpow : ((p : ℝ) ^ r)⁻¹ ≤ ‖δ‖ * (p : ℝ)⁻¹ := by
      calc ((p : ℝ) ^ r)⁻¹
          ≤ ((p : ℝ) ^ (c + 1))⁻¹ := by
            rw [inv_le_inv₀ (by positivity) (by positivity)]
            exact pow_le_pow_right₀ hp_gt_one.le hr_ge
        _ = ((p : ℝ) ^ c * (p : ℝ))⁻¹ := by rw [pow_succ]
        _ = ((p : ℝ) ^ c)⁻¹ * (p : ℝ)⁻¹ := mul_inv _ _
        _ = ‖δ‖ * (p : ℝ)⁻¹ := by rw [hδ_norm]
    have hmul' : ‖δ‖ * ‖g h₁ - g h₂‖ ≤ ‖δ‖ * ((p : ℝ)⁻¹ * ‖h₁ - h₂‖) := by
      calc ‖δ‖ * ‖g h₁ - g h₂‖
          ≤ ((p : ℝ) ^ r)⁻¹ * ‖h₁ - h₂‖ := hmul
        _ ≤ (‖δ‖ * (p : ℝ)⁻¹) * ‖h₁ - h₂‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
        _ = ‖δ‖ * ((p : ℝ)⁻¹ * ‖h₁ - h₂‖) := mul_assoc _ _ _
    exact le_of_mul_le_mul_left hmul' hδ_pos
  have hAg : ∀ h ∈ B₀, A.mulVec (g h) = R h := by
    intro h hh
    have hδeq : δ • A.mulVec (g h) = δ • R h := by
      calc δ • A.mulVec (g h)
          = A.mulVec (δ • g h) := (Matrix.mulVec_smul A δ (g h)).symm
        _ = A.mulVec (A.adjugate.mulVec (R h)) := by rw [hδ_smul_g h hh]
        _ = (A * A.adjugate).mulVec (R h) := Matrix.mulVec_mulVec (R h) A A.adjugate
        _ = (δ • (1 : Matrix (Fin d) (Fin d) (PadicInt p))).mulVec (R h) := by
            rw [Matrix.mul_adjugate]
        _ = δ • ((1 : Matrix (Fin d) (Fin d) (PadicInt p)).mulVec (R h)) :=
            Matrix.smul_mulVec δ 1 (R h)
        _ = δ • R h := by rw [Matrix.one_mulVec]
    ext i
    have hP : (δ * A.mulVec (g h) i : PadicInt p) = (δ * R h i : PadicInt p) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hδeq i
    have hxy : (A.mulVec (g h) i : PadicInt p) = (R h i : PadicInt p) :=
      mul_left_cancel₀ hdet hP
    rw [hxy]
  have hA_inj : Function.Injective A.mulVec := by
    intro v₁ v₂ h12
    have h := congrArg A.adjugate.mulVec h12
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h
    ext i
    have hP : (A.det * v₁ i : PadicInt p) = (A.det * v₂ i : PadicInt p) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun h i
    have hxy : (v₁ i : PadicInt p) = (v₂ i : PadicInt p) := mul_left_cancel₀ hdet hP
    rw [hxy]
  -- Apply perturbation bijection theorem to f(h) = h + g(h) on B₀
  let f : (Fin d → PadicInt p) → (Fin d → PadicInt p) := fun h => h + g h
  obtain ⟨hf_bij, hf_iso, hf_meas⟩ :=
    padic_perturbation_measurePreserving p d r hd g hg0 hglip
  have hevalP_add : ∀ h ∈ B₀, evalP (x₀ + h) = evalP x₀ + A.mulVec (f h) := by
    intro h hh
    change (fun i => MvPolynomial.eval (x₀ + h) (P i)) = evalP x₀ + A.mulVec (h + g h)
    rw [hR_eq h, ← hAg h hh, add_assoc, ← Matrix.mulVec_add]
  have hevalP_img : ∀ S ⊆ B₀,
      evalP '' ((fun h => x₀ + h) '' S) =
        (fun y => evalP x₀ + y) '' (A.mulVec '' (f '' S)) := by
    intro S hS_sub
    ext y
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨A.mulVec (f h), ⟨f h, ⟨h, hh, rfl⟩, rfl⟩, (hevalP_add h (hS_sub hh)).symm⟩
    · rintro ⟨_, ⟨_, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x₀ + h, ⟨h, hh, rfl⟩, hevalP_add h (hS_sub hh)⟩
  -- Image P(B) = P(x₀) + A(B₀) is compact and open
  have hPB_eq : evalP '' B = (fun y => evalP x₀ + y) '' (A.mulVec '' B₀) := by
    rw [hB_eq_img, hevalP_img B₀ Set.Subset.rfl, hf_bij.image_eq]
  have hAB₀_props := (padicMeas_linear_image p d hd).2.2.2 A hdet r
  have hPB_compact : IsCompact (evalP '' B) := by
    rw [hPB_eq]
    exact hAB₀_props.1.image (continuous_const.add continuous_id)
  have hPB_open : IsOpen (evalP '' B) := by
    rw [hPB_eq]
    exact (Homeomorph.addLeft (evalP x₀)).isOpenMap _ hAB₀_props.2
  -- Homeomorphism e : B ≃ₜ P(B)
  have hevalP_cont : Continuous evalP :=
    continuous_pi fun i => padicInt_mvPolynomial_eval_continuous (P i)
  have hevalP_injOn : Set.InjOn evalP B := by
    intro x₁ hx₁ x₂ hx₂ h12
    rw [hB_eq_img] at hx₁ hx₂
    obtain ⟨h₁, hh₁, rfl⟩ := hx₁
    obtain ⟨h₂, hh₂, rfl⟩ := hx₂
    rw [hevalP_add h₁ hh₁, hevalP_add h₂ hh₂] at h12
    have hfh : f h₁ = f h₂ := hA_inj (add_left_cancel h12)
    have hh : h₁ = h₂ := hf_bij.injOn hh₁ hh₂ hfh
    rw [hh]
  let evalP_sub : B → (evalP '' B) := fun x => ⟨evalP x.1, ⟨x.1, x.2, rfl⟩⟩
  have hevalP_sub_cont : Continuous evalP_sub :=
    (hevalP_cont.comp continuous_subtype_val).subtype_mk _
  have hevalP_sub_bij : Function.Bijective evalP_sub := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hevalP_injOn x.2 y.2 (congrArg Subtype.val hxy))
    · rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB_compact
  let eEquiv : B ≃ (evalP '' B) := Equiv.ofBijective evalP_sub hevalP_sub_bij
  have heEquiv_cont : Continuous eEquiv := hevalP_sub_cont
  let e : Homeomorph B (evalP '' B) := heEquiv_cont.homeoOfEquivCompactToT2
  -- Homeomorphism ef : B₀ ≃ₜ B₀ to transfer measurability of f '' S
  let f_sub : B₀ → B₀ := fun x => ⟨f x.1, hf_bij.mapsTo x.2⟩
  have hf_sub_iso : Isometry f_sub := by
    refine Isometry.of_dist_eq fun x y => ?_
    change dist (f x.1) (f y.1) = dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hf_iso x.1 x.2 y.1 y.2
  have hf_sub_bij : Function.Bijective f_sub := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hf_bij.injOn x.2 y.2 (congrArg Subtype.val hxy))
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := hf_bij.surjOn hy
      exact ⟨⟨x, hx⟩, rfl⟩
  have : CompactSpace B₀ := isCompact_iff_compactSpace.mp hB₀_compact
  let efEquiv : B₀ ≃ B₀ := Equiv.ofBijective f_sub hf_sub_bij
  have hefEquiv_cont : Continuous efEquiv := hf_sub_iso.continuous
  let ef : Homeomorph B₀ B₀ := hefEquiv_cont.homeoOfEquivCompactToT2
  have hf_img_meas : ∀ S : Set (Fin d → PadicInt p), MeasurableSet S → S ⊆ B₀ →
      MeasurableSet (f '' S) := by
    intro S hS hS_sub
    have hpre : MeasurableSet (ef.symm ⁻¹' ((Subtype.val : B₀ → _) ⁻¹' S)) :=
      ef.symm.continuous.measurable (continuous_subtype_val.measurable hS)
    have himg : MeasurableSet
        ((Subtype.val : B₀ → _) '' (ef.symm ⁻¹' ((Subtype.val : B₀ → _) ⁻¹' S))) :=
      (MeasurableEmbedding.subtype_coe hB₀_open.measurableSet).measurableSet_image.mpr hpre
    have heq : (Subtype.val : B₀ → _) '' (ef.symm ⁻¹' ((Subtype.val : B₀ → _) ⁻¹' S)) =
        f '' S := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(ef.symm z).1, hz, ?_⟩
        change (ef (ef.symm z)).1 = z.1
        rw [ef.apply_symm_apply]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨ef ⟨x, hS_sub hx⟩, ?_, rfl⟩
        simp only [Set.mem_preimage, Homeomorph.symm_apply_apply]
        exact hx
    rwa [heq] at himg
  -- Measurability and Haar measure scaling for measurable E ⊆ B
  have hmeas_scaling : ∀ E : Set (Fin d → PadicInt p), MeasurableSet E → E ⊆ B →
      MeasurableSet (evalP '' E) ∧
      padicMeasPi p d (evalP '' E) = ENNReal.ofReal ‖A.det‖ * padicMeasPi p d E := by
    intro E hE hE_sub
    let S : Set (Fin d → PadicInt p) := (fun h => x₀ + h) ⁻¹' E
    have hS_meas : MeasurableSet S := (continuous_const.add continuous_id).measurable hE
    have hS_sub : S ⊆ B₀ := by
      intro h hh
      have hx : x₀ + h ∈ B := hE_sub hh
      rw [hB_eq_img] at hx
      obtain ⟨h', hh', heq⟩ := hx
      rwa [← add_left_cancel heq]
    have hS_img : (fun h => x₀ + h) '' S = E := by
      ext y
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact hh
      · intro hy
        exact ⟨-x₀ + y, by simpa [S, Set.mem_preimage] using hy, by simp⟩
    have hfS_meas : MeasurableSet (f '' S) := hf_img_meas S hS_meas hS_sub
    have hAfS := (padicMeas_linear_image p d hd).2.1 A hdet (f '' S) hfS_meas
    have htr := padicMeasPi_image_add_left (evalP x₀) hAfS.1
    have htrS := (padicMeasPi_image_add_left x₀ hS_meas).2
    rw [hS_img] at htrS
    have hE_img : evalP '' E = (fun y => evalP x₀ + y) '' (A.mulVec '' (f '' S)) := by
      rw [← hS_img]
      exact hevalP_img S hS_sub
    rw [hE_img]
    refine ⟨htr.1, ?_⟩
    rw [htr.2, hAfS.2, hf_meas S hS_sub hS_meas, htrS]
  -- Pushforward measure identity and lintegral change of variables
  let c_det : ENNReal := ENNReal.ofReal ‖A.det‖
  have hc_det_ne_zero : c_det ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hdet)).ne'
  have hc_det_ne_top : c_det ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap_eq : (padicMeasPi p d).restrict (evalP '' B) =
      c_det • MeasureTheory.Measure.map evalP ((padicMeasPi p d).restrict B) := by
    refine MeasureTheory.Measure.ext fun T hT => ?_
    rw [MeasureTheory.Measure.restrict_apply hT, MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.map_apply hevalP_cont.measurable hT,
      MeasureTheory.Measure.restrict_apply (hevalP_cont.measurable hT)]
    have himg : evalP '' (evalP ⁻¹' T ∩ B) = T ∩ evalP '' B := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxT, hxB⟩, rfl⟩
        exact ⟨hxT, x, hxB, rfl⟩
      · rintro ⟨hyT, x, hxB, rfl⟩
        exact ⟨x, ⟨hyT, hxB⟩, rfl⟩
    rw [← himg]
    exact (hmeas_scaling _ ((hevalP_cont.measurable hT).inter hB_open.measurableSet)
      Set.inter_subset_right).2
  let invP : (Fin d → PadicInt p) → (Fin d → PadicInt p) :=
    fun y => if hy : y ∈ evalP '' B then (e.symm ⟨y, hy⟩).1 else x₀
  have hinvP_meas : Measurable invP := by
    intro S hS
    have hpre : invP ⁻¹' S =
        ((Subtype.val : (evalP '' B) → _) ''
          (e.symm ⁻¹' ((Subtype.val : B → _) ⁻¹' S))) ∪
        (if x₀ ∈ S then (evalP '' B)ᶜ else ∅) := by
      ext y
      by_cases hy : y ∈ evalP '' B
      · have hinv : invP y = (e.symm ⟨y, hy⟩).1 := dif_pos hy
        simp only [Set.mem_preimage, hinv, Set.mem_union, Set.mem_image,
          Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · intro h
          exact Or.inl ⟨hy, h⟩
        · rintro (⟨_, h⟩ | h)
          · exact h
          · split_ifs at h
            · exact (h hy).elim
            · exact h.elim
      · have hinv : invP y = x₀ := dif_neg hy
        simp only [Set.mem_preimage, hinv, Set.mem_union, Set.mem_image,
          Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · intro hx₀S
          right
          rw [if_pos hx₀S]
          exact hy
        · rintro (⟨hy', _⟩ | h)
          · exact (hy hy').elim
          · split_ifs at h with hx₀S
            · exact hx₀S
            · exact h.elim
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · exact (MeasurableEmbedding.subtype_coe hPB_open.measurableSet).measurableSet_image.mpr
        (e.symm.continuous.measurable (continuous_subtype_val.measurable hS))
    · split_ifs
      · exact hPB_open.measurableSet.compl
      · exact MeasurableSet.empty
  have hinvP_eq_invFunOn : ∀ y ∈ evalP '' B, invP y = Function.invFunOn evalP B y := by
    intro y hy
    have hmem1 : invP y ∈ B := by
      simp only [invP, dif_pos hy]
      exact (e.symm ⟨y, hy⟩).2
    have hmem2 : Function.invFunOn evalP B y ∈ B := Function.invFunOn_mem hy
    have heq1 : evalP (invP y) = y := by
      simp only [invP, dif_pos hy]
      change (e (e.symm ⟨y, hy⟩)).1 = y
      rw [e.apply_symm_apply]
    have heq2 : evalP (Function.invFunOn evalP B y) = y := Function.invFunOn_eq hy
    exact hevalP_injOn hmem1 hmem2 (heq1.trans heq2.symm)
  have hinvP_left : ∀ x ∈ B, invP (evalP x) = x := by
    intro x hx
    have hy : evalP x ∈ evalP '' B := ⟨x, hx, rfl⟩
    simp only [invP, dif_pos hy]
    change (e.symm (e ⟨x, hx⟩)).1 = x
    rw [e.symm_apply_apply]
  have hlintegral_cov : ∀ h : (Fin d → PadicInt p) → ENNReal, Measurable h →
      MeasureTheory.lintegral ((padicMeasPi p d).restrict B) h =
        MeasureTheory.lintegral ((padicMeasPi p d).restrict (evalP '' B))
          (fun y =>
            h (Function.invFunOn evalP B y) /
              ENNReal.ofReal ‖(DP (Function.invFunOn evalP B y)).det‖) := by
    intro h hh
    have hcongr1 :
        MeasureTheory.lintegral ((padicMeasPi p d).restrict (evalP '' B))
          (fun y =>
            h (Function.invFunOn evalP B y) /
              ENNReal.ofReal ‖(DP (Function.invFunOn evalP B y)).det‖) =
        MeasureTheory.lintegral ((padicMeasPi p d).restrict (evalP '' B))
          (fun y => h (invP y) / c_det) := by
      refine MeasureTheory.setLIntegral_congr_fun hPB_open.measurableSet fun y hy => ?_
      rw [← hinvP_eq_invFunOn y hy]
      have hmem : invP y ∈ B := by
        simp only [invP, dif_pos hy]
        exact (e.symm ⟨y, hy⟩).2
      rw [hdet_const (invP y) hmem]
    have hfun_meas : Measurable (fun y => h (invP y) / c_det) :=
      (hh.comp hinvP_meas).div_const c_det
    have hfun_comp_meas : Measurable (fun x => h (invP (evalP x)) / c_det) :=
      hfun_meas.comp hevalP_cont.measurable
    rw [hcongr1, hmap_eq, MeasureTheory.lintegral_smul_measure, smul_eq_mul,
      MeasureTheory.lintegral_map hfun_meas hevalP_cont.measurable,
      ← MeasureTheory.lintegral_const_mul c_det hfun_comp_meas]
    refine (MeasureTheory.setLIntegral_congr_fun hB_open.measurableSet fun x hx => ?_).symm
    rw [hinvP_left x hx, div_eq_mul_inv, mul_left_comm,
      ENNReal.mul_inv_cancel hc_det_ne_zero hc_det_ne_top, mul_one]
  exact ⟨r, B, rfl, hB_compact, hB_open, hB_sub_U, hdet_const,
    hPB_compact, hPB_open, ⟨e, fun _ => rfl⟩, hmeas_scaling, hlintegral_cov⟩

end Cl3DhN2Lattice
end
