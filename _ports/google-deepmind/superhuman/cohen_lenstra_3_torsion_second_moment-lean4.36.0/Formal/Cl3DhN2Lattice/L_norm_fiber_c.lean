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
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_norm_fiber_general
import Formal.Cl3DhN2Lattice.L_norm_fiber_c_index

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma ramified_mem_localFundDisc (p : ℕ) [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) : D ∈ localFundDisc p := by
  unfold IsLocalQuadRamified at hD
  unfold localFundDisc
  split_ifs at hD ⊢ with hp
  · exact Or.inr hD
  · exact hD.2

private lemma ramified_orderCoeffs (p : ℕ) [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) :
    localOrderTraceCoeff p D = 0 ∧
    (localOrderNormCoeff p D : Padic p) =
      if p = 2 then (D : Padic p) / 4 else (D : Padic p) := by
  by_cases hp2 : p = 2
  · have hD2 : (∃ k : PadicInt p, D = 4 + 16 * k) ∨ (∃ k : PadicInt p, D = 8 + 16 * k) := by
      simpa [IsLocalQuadRamified, hp2] using hD
    have hnot3 : ¬ ∃ k : PadicInt p, D = 3 + 4 * k := by
      rintro ⟨k₂, hk₂⟩
      have hp2_coe : (p : PadicInt p) = 2 := by
        simpa using congrArg (Nat.cast : ℕ → PadicInt p) hp2
      have hunit_p : IsUnit (p : PadicInt p) := by
        rw [isUnit_iff_exists_inv]
        rcases hD2 with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩
        · refine ⟨2 * (k₂ - 4 * k₁), ?_⟩
          have h1 : (4 : PadicInt p) * (k₂ - 4 * k₁) = 1 := by
            have := hk₂.symm.trans hk₁
            linear_combination this
          rw [hp2_coe]
          linear_combination h1
        · refine ⟨2 * (k₂ - 4 * k₁ - 1), ?_⟩
          have h1 : (4 : PadicInt p) * (k₂ - 4 * k₁ - 1) = 1 := by
            have := hk₂.symm.trans hk₁
            linear_combination this
          rw [hp2_coe]
          linear_combination h1
      have hnp : ‖(p : PadicInt p)‖ = 1 := PadicInt.isUnit_iff.mp hunit_p
      rw [PadicInt.norm_p, hp2] at hnp
      norm_num at hnp
    have h4 : ∃ k : PadicInt p, D = 4 * k := by
      rcases hD2 with ⟨k₁, hk₁⟩ | ⟨k₁, hk₁⟩
      · exact ⟨1 + 4 * k₁, by rw [hk₁]; ring⟩
      · exact ⟨2 + 4 * k₁, by rw [hk₁]; ring⟩
    constructor
    · unfold localOrderTraceCoeff
      rw [if_pos hp2, if_neg hnot3]
    · unfold localOrderNormCoeff
      rw [if_pos hp2, dif_neg hnot3, dif_pos h4, if_pos hp2]
      have hspec : D = 4 * Classical.choose h4 := Classical.choose_spec h4
      have hspec_coe : (D : Padic p) = 4 * ((Classical.choose h4 : PadicInt p) : Padic p) := by
        have h := congrArg ((↑) : PadicInt p → Padic p) hspec
        push_cast at h
        exact h
      have h4ne : (4 : Padic p) ≠ 0 := by norm_num
      rw [hspec_coe, mul_div_cancel_left₀ _ h4ne]
  · constructor
    · unfold localOrderTraceCoeff
      rw [if_neg hp2]
    · unfold localOrderNormCoeff
      rw [if_neg hp2, if_neg hp2]

private lemma ramified_norm_coe_eq (p : ℕ) [Fact p.Prime] {D : PadicInt p}
    (hD : IsLocalQuadRamified p D) (α : localMaxOrder p D) :
    ((QuadraticAlgebra.norm α : PadicInt p) : Padic p) =
      localQuadNorm (localOrderToAlg p D α) := by
  obtain ⟨htr, hnm⟩ := ramified_orderCoeffs p hD
  have hq : QuadraticAlgebra.norm α = α.re ^ 2 + localOrderNormCoeff p D * α.im ^ 2 := by
    simp only [QuadraticAlgebra.norm, MonoidHom.coe_mk, OneHom.coe_mk, htr]
    ring
  rw [hq]
  push_cast
  rw [hnm]
  exact ((ramified_norm_index_two p D hD).1.1 (α.re : Padic p) (α.im : Padic p)).symm

private lemma localQuadNorm_mul {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z w : localQuadAlg p D) :
    localQuadNorm (z * w) = localQuadNorm z * localQuadNorm w := by
  simp [localQuadNorm]
  ring

private lemma localQuadNorm_one {p : ℕ} [Fact p.Prime] {D : PadicInt p} :
    localQuadNorm (1 : localQuadAlg p D) = 1 := by
  simp [localQuadNorm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma localQuadNorm_pow {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) (m : ℕ) :
    localQuadNorm (z ^ m) = localQuadNorm z ^ m := by
  induction m with
  | zero => simp [localQuadNorm_one]
  | succ k ih => rw [pow_succ, pow_succ, localQuadNorm_mul, ih]

private lemma localQuadAlg_exists_unit_of_norm_ne_zero {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (z : localQuadAlg p D) (hz : localQuadNorm z ≠ 0) :
    ∃ ξ : (localQuadAlg p D)ˣ, (ξ : localQuadAlg p D) = z := by
  refine ⟨⟨z, ⟨z.re * (localQuadNorm z)⁻¹, -z.im * (localQuadNorm z)⁻¹⟩, ?_, ?_⟩, rfl⟩
  · ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, neg_mul]
      field_simp [hz]
      unfold localQuadNorm
      ring
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, zero_mul, add_zero]
      ring
  · ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, neg_mul]
      field_simp [hz]
      unfold localQuadNorm
      ring
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, zero_mul, add_zero]
      ring

private lemma padicInt_exists_pow_mul_unit_iff_norm {p : ℕ} [Fact p.Prime]
    (m : ℕ) (x : PadicInt p) :
    (∃ u : (PadicInt p)ˣ, x = (p : PadicInt p) ^ m * (u : PadicInt p)) ↔
      ‖x‖ = ((p : ℝ) ^ m)⁻¹ := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  constructor
  · rintro ⟨u, rfl⟩
    rw [norm_mul, norm_pow, PadicInt.norm_p, PadicInt.isUnit_iff.mp u.isUnit, mul_one, inv_pow]
  · intro hx
    have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx
      exact (inv_pos.mpr (pow_pos hp_pos m)).ne hx
    have hspec : x = (PadicInt.unitCoeff hx_ne : PadicInt p) * (p : PadicInt p) ^ x.valuation :=
      PadicInt.unitCoeff_spec hx_ne
    have hnorm_val : ‖x‖ = ((p : ℝ) ^ x.valuation)⁻¹ := by
      conv_lhs => rw [hspec]
      rw [norm_mul, norm_pow, PadicInt.norm_p,
        PadicInt.isUnit_iff.mp (PadicInt.unitCoeff hx_ne).isUnit, one_mul, inv_pow]
    have hpow_real : (p : ℝ) ^ x.valuation = (p : ℝ) ^ m := by
      have : ((p : ℝ) ^ x.valuation)⁻¹ = ((p : ℝ) ^ m)⁻¹ := by rw [← hnorm_val, hx]
      exact inv_injective this
    have hpow_nat : p ^ x.valuation = p ^ m := by exact_mod_cast hpow_real
    have hveq : x.valuation = m := Nat.pow_right_injective hp_prime.two_le hpow_nat
    refine ⟨PadicInt.unitCoeff hx_ne, ?_⟩
    rw [← hveq, mul_comm]
    exact hspec

private lemma isOpen_units_val_image_padicInt {p : ℕ} [Fact p.Prime]
    {U : Set (PadicInt p)ˣ} (hU : IsOpen U) :
    IsOpen ((Units.val : (PadicInt p)ˣ → PadicInt p) '' U) := by
  rcases isOpen_induced_iff.mp hU with ⟨W, hW_open, hW_eq⟩
  rw [Metric.isOpen_iff]
  rintro x ⟨u, huU, rfl⟩
  have huW : (u.val, MulOpposite.op u.inv) ∈ W := by
    have : u ∈ Units.embedProduct (PadicInt p) ⁻¹' W := by rwa [hW_eq]
    exact this
  rcases isOpen_prod_iff.mp hW_open u.val (MulOpposite.op u.inv) huW with
    ⟨U₁, U₂, hU₁_open, hU₂_open, hu₁, hu₂, hprod_sub⟩
  have hU₂'_open : IsOpen (MulOpposite.op ⁻¹' U₂) :=
    MulOpposite.continuous_op.isOpen_preimage U₂ hU₂_open
  rcases Metric.isOpen_iff.mp hU₁_open u.val hu₁ with ⟨ε₁, hε₁_pos, hball₁⟩
  rcases Metric.isOpen_iff.mp hU₂'_open u.inv hu₂ with ⟨ε₂, hε₂_pos, hball₂⟩
  refine ⟨min (min ε₁ ε₂) 1, lt_min (lt_min hε₁_pos hε₂_pos) zero_lt_one, ?_⟩
  intro y hy
  have hy_dist : ‖y - u.val‖ < min (min ε₁ ε₂) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hy_lt_ε₁ : ‖y - u.val‖ < ε₁ :=
    lt_of_lt_of_le hy_dist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hy_lt_ε₂ : ‖y - u.val‖ < ε₂ :=
    lt_of_lt_of_le hy_dist (le_trans (min_le_left _ _) (min_le_right _ _))
  have hy_lt_1 : ‖y - u.val‖ < 1 := lt_of_lt_of_le hy_dist (min_le_right _ _)
  have hu_norm : ‖u.val‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
  have hu_inv_norm : ‖u.inv‖ = 1 := PadicInt.isUnit_iff.mp u⁻¹.isUnit
  have hy_norm : ‖y‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one y)
    by_contra hlt
    push Not at hlt
    have h1 := PadicInt.nonarchimedean (u.val - y) y
    rw [sub_add_cancel, norm_sub_rev] at h1
    have hmax : max ‖y - u.val‖ ‖y‖ < 1 := max_lt hy_lt_1 hlt
    linarith
  obtain ⟨v, hv⟩ := PadicInt.isUnit_iff.mpr hy_norm
  have hv_inv_norm : ‖v.inv‖ = 1 := PadicInt.isUnit_iff.mp v⁻¹.isUnit
  have hinv_dist : ‖v.inv - u.inv‖ < ε₂ := by
    have hdiff : v.inv - u.inv = -(v.inv * (v.val - u.val) * u.inv) := by
      calc v.inv - u.inv
          = v.inv * (u.val * u.inv) - (v.inv * v.val) * u.inv := by
              rw [u.val_inv, v.inv_val, mul_one, one_mul]
        _ = -(v.inv * (v.val - u.val) * u.inv) := by ring
    rw [hdiff, norm_neg, norm_mul, norm_mul, hv_inv_norm, hu_inv_norm, one_mul, mul_one, hv]
    exact hy_lt_ε₂
  have hv₁ : v.val ∈ U₁ := by
    apply hball₁
    rw [Metric.mem_ball, dist_eq_norm, hv]
    exact hy_lt_ε₁
  have hv₂ : MulOpposite.op v.inv ∈ U₂ := by
    apply hball₂
    rw [Metric.mem_ball, dist_eq_norm]
    exact hinv_dist
  have hvW : (v.val, MulOpposite.op v.inv) ∈ W := hprod_sub ⟨hv₁, hv₂⟩
  have hvU : v ∈ U := by
    rw [← hW_eq]
    exact hvW
  exact ⟨v, hvU, hv⟩

private lemma padicMeas_mul_image (p : ℕ) [Fact p.Prime] {c : PadicInt p} (hc : c ≠ 0)
    {S : Set (PadicInt p)} (hS : MeasurableSet S) :
    MeasurableSet ((fun y : PadicInt p => c * y) '' S) ∧
    padicMeas p ((fun y : PadicInt p => c * y) '' S) = ENNReal.ofReal ‖c‖ * padicMeas p S := by
  let lift : Set (PadicInt p) → Set (Fin 1 → PadicInt p) := fun T => Set.univ.pi (fun _ : Fin 1 => T)
  have hlift_iff : ∀ (T : Set (PadicInt p)) (v : Fin 1 → PadicInt p), v ∈ lift T ↔ v 0 ∈ T := by
    intro T v
    simp [lift, Fin.forall_fin_one]
  have hlift_meas : MeasurableSet (lift S) := by
    have : lift S = (fun v : Fin 1 → PadicInt p => v 0) ⁻¹' S := by
      ext v; exact hlift_iff S v
    rw [this]
    exact measurable_pi_apply 0 hS
  have hlift_vol : ∀ T : Set (PadicInt p), padicMeasPi p 1 (lift T) = padicMeas p T := by
    intro T
    rw [padicMeasPi, MeasureTheory.Measure.pi_pi]
    simp
  let A : Matrix (Fin 1) (Fin 1) (PadicInt p) := Matrix.of (fun _ _ => c)
  have hAdet : A.det = c := by simp [A]
  have hA_ne : A.det ≠ 0 := by rwa [hAdet]
  have himg : A.mulVec '' lift S = lift ((fun y : PadicInt p => c * y) '' S) := by
    ext w
    rw [hlift_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hlift_iff] at hv
      refine ⟨v 0, hv, ?_⟩
      simp [A, Matrix.mulVec, dotProduct]
    · rintro ⟨y, hy, hyw⟩
      refine ⟨fun _ => y, ?_, ?_⟩
      · rw [hlift_iff]; exact hy
      · ext i
        fin_cases i
        simpa [A, Matrix.mulVec, dotProduct] using congrArg (fun z : PadicInt p => (z : Padic p)) hyw
  obtain ⟨hmeas_img, hvol_img⟩ := (padicMeas_linear_image p 1 le_rfl).2.1 A hA_ne (lift S) hlift_meas
  rw [himg] at hmeas_img
  rw [himg, hAdet, hlift_vol, hlift_vol] at hvol_img
  constructor
  · have hpre : (fun y : PadicInt p => c * y) '' S =
        (fun x : PadicInt p => fun _ : Fin 1 => x) ⁻¹'
          lift ((fun y : PadicInt p => c * y) '' S) := by
      ext x
      simp [hlift_iff]
    rw [hpre]
    first
      | exact measurable_pi_lambda (fun _ => measurable_id) hmeas_img
      | exact measurable_pi_lambda
          (by fun_prop : Measurable (fun x : PadicInt p => fun _ : Fin 1 => x)) hmeas_img
      | exact MeasurableSet.preimage (measurable_pi_lambda (fun _ => measurable_id)) hmeas_img
      | exact MeasurableSet.preimage
          (by fun_prop : Measurable (fun x : PadicInt p => fun _ : Fin 1 => x)) hmeas_img
      | exact MeasurableSet.preimage
          (measurable_pi_iff.mpr fun i => by fin_cases i; exact measurable_id) hmeas_img
  · exact hvol_img

theorem normFiberMeas_ramified (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : IsLocalQuadRamified p D) :
    (Units.map (QuadraticAlgebra.norm : localMaxOrder p D →* PadicInt p)).range.index = 2 ∧
    (∀ m : ℕ,
      padicMeas p
        ({x : PadicInt p | ∃ u : (PadicInt p)ˣ, x = (p : PadicInt p) ^ m * (u : PadicInt p)} ∩
         {x : PadicInt p | ∃ ξ : (localQuadAlg p D)ˣ,
            localQuadNorm (ξ : localQuadAlg p D) = (x : Padic p)}) =
        (2 : ENNReal)⁻¹ * ((p : ENNReal) ^ m)⁻¹ * (1 - (p : ENNReal)⁻¹)) ∧
    (∀ M : PadicInt p, M ≠ 0 →
      ((∃ ξ : (localQuadAlg p D)ˣ, localQuadNorm (ξ : localQuadAlg p D) = (M : Padic p)) →
        normFiberMeas p D M Set.univ = 2) ∧
      (¬ (∃ ξ : (localQuadAlg p D)ˣ, localQuadNorm (ξ : localQuadAlg p D) = (M : Padic p)) →
        normFiberMeas p D M Set.univ = 0)) := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hD_fund : D ∈ localFundDisc p := ramified_mem_localFundDisc p hD
  obtain ⟨hstruct, ⟨ϖ, hϖ_norm, hϖ_shells⟩, hunit_inter,
      ⟨H, hH_mem, hH_open, hH_index, hH_meas⟩⟩ := ramified_norm_index_two p D hD
  -- Part 1: index of N(O_{K_p}^×) in Z_p^× is 2
  have hrange_eq :
      (Units.map (QuadraticAlgebra.norm : localMaxOrder p D →* PadicInt p)).range = H := by
    ext u
    change u ∈ (Units.map (QuadraticAlgebra.norm : localMaxOrder p D →* PadicInt p)).range ↔
      u ∈ (H : Set (PadicInt p)ˣ)
    rw [hH_mem]
    simp only [MonoidHom.mem_range, Set.mem_ofPred_eq, Units.ext_iff, Units.coe_map]
    constructor
    · rintro ⟨α, hα⟩
      refine ⟨α, ?_⟩
      rw [← ramified_norm_coe_eq p hD α.val, hα]
    · rintro ⟨α, hα⟩
      refine ⟨α, ?_⟩
      rw [← ramified_norm_coe_eq p hD α.val] at hα
      exact Subtype.ext hα
  have hpart1 :
      (Units.map (QuadraticAlgebra.norm : localMaxOrder p D →* PadicInt p)).range.index = 2 := by
    rw [hrange_eq, hH_index]
  -- Prepare uniformizer norm πN ∈ Z_p and unit ϖ_alg ∈ K_p^×
  let πN : PadicInt p := QuadraticAlgebra.norm ϖ
  have hπN_coe : (πN : Padic p) = localQuadNorm (localOrderToAlg p D ϖ) :=
    ramified_norm_coe_eq p hD ϖ
  have hπN_norm : ‖πN‖ = (p : ℝ)⁻¹ := by
    have : ‖(πN : Padic p)‖ = (p : ℝ)⁻¹ := by rw [hπN_coe, hϖ_norm]
    exact this
  have hπN_pow_norm : ∀ m : ℕ, ‖πN ^ m‖ = ((p : ℝ) ^ m)⁻¹ := by
    intro m
    rw [norm_pow, hπN_norm, inv_pow]
  have hπN_pow_ne : ∀ m : ℕ, πN ^ m ≠ 0 := by
    intro m h0
    have h1 := hπN_pow_norm m
    rw [h0, norm_zero] at h1
    exact (inv_pos.mpr (pow_pos hp_pos m)).ne h1
  have hϖ_alg_norm_ne : localQuadNorm (localOrderToAlg p D ϖ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hϖ_norm
    exact (inv_pos.mpr hp_pos).ne hϖ_norm
  obtain ⟨ϖ_alg, hϖ_alg⟩ :=
    localQuadAlg_exists_unit_of_norm_ne_zero (localOrderToAlg p D ϖ) hϖ_alg_norm_ne
  let H_set : Set (PadicInt p) := (Units.val : (PadicInt p)ˣ → PadicInt p) '' (H : Set (PadicInt p)ˣ)
  have hH_set_meas : MeasurableSet H_set := (isOpen_units_val_image_padicInt hH_open).measurableSet
  have hH_set_iff : ∀ y : PadicInt p,
      y ∈ H_set ↔ ∃ α : (localMaxOrder p D)ˣ, QuadraticAlgebra.norm α.val = y := by
    intro y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ (H : Set (PadicInt p)ˣ) := hu
      rw [hH_mem] at hu'
      rcases hu' with ⟨α, hα⟩
      rw [← ramified_norm_coe_eq p hD α.val] at hα
      exact ⟨α, Subtype.ext hα⟩
    · rintro ⟨α, rfl⟩
      refine ⟨Units.map QuadraticAlgebra.norm α, ?_, rfl⟩
      rw [← hrange_eq]
      exact ⟨α, rfl⟩
  let E : ℕ → Set (PadicInt p) := fun m =>
    {x : PadicInt p | ∃ u : (PadicInt p)ˣ, x = (p : PadicInt p) ^ m * (u : PadicInt p)} ∩
    {x : PadicInt p | ∃ ξ : (localQuadAlg p D)ˣ,
      localQuadNorm (ξ : localQuadAlg p D) = (x : Padic p)}
  have hE_eq : ∀ m : ℕ, E m = (fun y : PadicInt p => πN ^ m * y) '' H_set := by
    intro m
    ext x
    constructor
    · rintro ⟨hx_shell, ⟨ξ, hξ⟩⟩
      have hx_norm : ‖x‖ = ((p : ℝ) ^ m)⁻¹ :=
        (padicInt_exists_pow_mul_unit_iff_norm m x).mp hx_shell
      let η : (localQuadAlg p D)ˣ := (ϖ_alg ^ m)⁻¹ * ξ
      have hmul_eq : ((πN ^ m : PadicInt p) : Padic p) * localQuadNorm η.val = (x : Padic p) := by
        have h1 : localQuadNorm (ϖ_alg ^ m).val = ((πN ^ m : PadicInt p) : Padic p) := by
          rw [Units.val_pow_eq_pow_val, localQuadNorm_pow, hϖ_alg, ← hπN_coe]
          push_cast
          rfl
        rw [← h1, ← localQuadNorm_mul, ← Units.val_mul]
        have h2 : ϖ_alg ^ m * η = ξ := mul_inv_cancel_left (ϖ_alg ^ m) ξ
        rw [h2, hξ]
      have hη_norm : ‖localQuadNorm η.val‖ = 1 := by
        have h1 := congrArg norm hmul_eq
        rw [norm_mul] at h1
        have h2 : ‖((πN ^ m : PadicInt p) : Padic p)‖ = ((p : ℝ) ^ m)⁻¹ := hπN_pow_norm m
        have h3 : ‖(x : Padic p)‖ = ((p : ℝ) ^ m)⁻¹ := hx_norm
        rw [h2, h3] at h1
        have hpos : ((p : ℝ) ^ m)⁻¹ ≠ 0 := (inv_pos.mpr (pow_pos hp_pos m)).ne'
        exact mul_left_cancel₀ hpos (by rw [h1, mul_one])
      let y : PadicInt p := ⟨localQuadNorm η.val, hη_norm.le⟩
      have hy_unit : IsUnit y := PadicInt.isUnit_iff.mpr hη_norm
      obtain ⟨u, hu⟩ := hy_unit
      have hu_inter : (u.val : Padic p) ∈
          Set.range (fun ζ : (localQuadAlg p D)ˣ => localQuadNorm ζ.val) ∩
          Set.range (fun v : (PadicInt p)ˣ => (v.val : Padic p)) :=
        ⟨⟨η, by rw [hu]⟩, ⟨u, rfl⟩⟩
      rw [hunit_inter] at hu_inter
      rcases hu_inter with ⟨α, hα⟩
      have huH : u ∈ (H : Set (PadicInt p)ˣ) := by
        rw [hH_mem]
        exact ⟨α, hα⟩
      refine ⟨y, ⟨u, huH, hu⟩, ?_⟩
      apply Subtype.ext
      push_cast
      exact hmul_eq
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨u, huH, rfl⟩
      constructor
      · exact (padicInt_exists_pow_mul_unit_iff_norm m (πN ^ m * u.val)).mpr
          (by rw [norm_mul, hπN_pow_norm, PadicInt.isUnit_iff.mp u.isUnit, mul_one])
      · have hu' : u ∈ (H : Set (PadicInt p)ˣ) := huH
        rw [hH_mem] at hu'
        rcases hu' with ⟨α, hα⟩
        have hα_ne : localQuadNorm (localOrderToAlg p D α.val) ≠ 0 := by
          rw [hα]
          intro h0
          exact u.ne_zero (Subtype.ext h0)
        obtain ⟨α_alg, hα_alg⟩ :=
          localQuadAlg_exists_unit_of_norm_ne_zero (localOrderToAlg p D α.val) hα_ne
        refine ⟨ϖ_alg ^ m * α_alg, ?_⟩
        rw [Units.val_mul, localQuadNorm_mul, Units.val_pow_eq_pow_val, localQuadNorm_pow,
          hϖ_alg, hα_alg, ← hπN_coe, hα]
        push_cast
        rfl
  -- Part 2: measurability and measure of E m
  have hE_meas_and_vol : ∀ m : ℕ,
      MeasurableSet (E m) ∧
      padicMeas p (E m) =
        (2 : ENNReal)⁻¹ * ((p : ENNReal) ^ m)⁻¹ * (1 - (p : ENNReal)⁻¹) := by
    intro m
    rw [hE_eq m]
    obtain ⟨hm, hv⟩ := padicMeas_mul_image p (hπN_pow_ne m) hH_set_meas
    refine ⟨hm, ?_⟩
    rw [hv, hπN_pow_norm m, hH_meas,
      ENNReal.ofReal_inv_of_pos (pow_pos hp_pos m),
      ENNReal.ofReal_pow (Nat.cast_nonneg p) m,
      ENNReal.ofReal_natCast]
    ring
  -- Part 3: evaluation of normFiberMeas p D M Set.univ for M ≠ 0
  have hS_compact : IsCompact ((localOrderEquiv p D) ⁻¹' (Set.univ : Set (localMaxOrder p D))) := by
    rw [Set.preimage_univ]
    exact isCompact_univ
  have hS_open : IsOpen ((localOrderEquiv p D) ⁻¹' (Set.univ : Set (localMaxOrder p D))) := by
    rw [Set.preimage_univ]
    exact isOpen_univ
  have hS_unit : ∀ u : (PadicInt p)ˣ,
      (fun α : localMaxOrder p D => (u : PadicInt p) • α) '' Set.univ = Set.univ := by
    intro u
    ext α
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨u.inv • α, by rw [smul_smul, u.val_inv, one_smul]⟩
  obtain ⟨hfib_int, _, hfib_inv, _, _⟩ :=
    normFiberMeas_eq_congruence p D hD_fund Set.univ hS_compact hS_open hS_unit
  have hpart3 : ∀ M : PadicInt p, M ≠ 0 →
      ((∃ ξ : (localQuadAlg p D)ˣ, localQuadNorm (ξ : localQuadAlg p D) = (M : Padic p)) →
        normFiberMeas p D M Set.univ = 2) ∧
      (¬ (∃ ξ : (localQuadAlg p D)ˣ, localQuadNorm (ξ : localQuadAlg p D) = (M : Padic p)) →
        normFiberMeas p D M Set.univ = 0) := by
    intro M hM_ne
    constructor
    · rintro ⟨ξM, hξM⟩
      let m : ℕ := M.valuation
      have hM_mem : M ∈ E m := by
        refine ⟨⟨PadicInt.unitCoeff hM_ne,
          (PadicInt.unitCoeff_spec hM_ne).trans (mul_comm _ _)⟩, ⟨ξM, hξM⟩⟩
      have h0_not_mem : (0 : PadicInt p) ∉ E m := by
        rintro ⟨h0_shell, _⟩
        have h1 := (padicInt_exists_pow_mul_unit_iff_norm m 0).mp h0_shell
        rw [norm_zero] at h1
        exact (inv_pos.mpr (pow_pos hp_pos m)).ne h1
      have hconst_π : ∀ x ∈ E m,
          normFiberMeas p D x Set.univ = normFiberMeas p D (πN ^ m) Set.univ := by
        intro x hx
        rw [hE_eq m] at hx
        rcases hx with ⟨y, hy, rfl⟩
        rcases (hH_set_iff y).mp hy with ⟨α, rfl⟩
        have hS_α : (fun β : localMaxOrder p D => (α : localMaxOrder p D) * β) '' Set.univ =
            Set.univ := by
          ext β
          simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
          exact ⟨α.inv * β, by rw [← mul_assoc, α.val_inv, one_mul]⟩
        dsimp only
        rw [mul_comm]
        exact hfib_inv α hS_α (πN ^ m) (hπN_pow_ne m)
      have hconst : ∀ x ∈ E m,
          normFiberMeas p D x Set.univ = normFiberMeas p D M Set.univ := by
        intro x hx
        rw [hconst_π x hx, hconst_π M hM_mem]
      have hpre_eq :
          {α₁ ∈ (Set.univ : Set (localMaxOrder p D)) | QuadraticAlgebra.norm α₁ ∈ E m} =
          {ξ : localMaxOrder p D |
            ‖localQuadNorm (localOrderToAlg p D ξ)‖ = ((p : ℝ) ^ m)⁻¹} := by
        ext α₁
        simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hα_shell, _⟩
          have h1 := (padicInt_exists_pow_mul_unit_iff_norm m (QuadraticAlgebra.norm α₁)).mp hα_shell
          rw [← ramified_norm_coe_eq p hD α₁]
          exact h1
        · intro hα_norm
          have h1 : ‖QuadraticAlgebra.norm α₁‖ = ((p : ℝ) ^ m)⁻¹ := by
            have : ‖((QuadraticAlgebra.norm α₁ : PadicInt p) : Padic p)‖ = ((p : ℝ) ^ m)⁻¹ := by
              rw [ramified_norm_coe_eq p hD α₁, hα_norm]
            exact this
          refine ⟨(padicInt_exists_pow_mul_unit_iff_norm m _).mpr h1, ?_⟩
          have hne : localQuadNorm (localOrderToAlg p D α₁) ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at hα_norm
            exact (inv_pos.mpr (pow_pos hp_pos m)).ne hα_norm
          obtain ⟨ξ, hξ⟩ := localQuadAlg_exists_unit_of_norm_ne_zero _ hne
          exact ⟨ξ, by rw [hξ, ramified_norm_coe_eq p hD α₁]⟩
      have hintegral := hfib_int (E m) (hE_meas_and_vol m).1 h0_not_mem
      rw [hpre_eq, (hϖ_shells m).2] at hintegral
      have hrhs :
          MeasureTheory.lintegral ((padicMeas p).restrict (E m))
            (fun x : PadicInt p => normFiberMeas p D x Set.univ) =
          normFiberMeas p D M Set.univ * padicMeas p (E m) := by
        calc MeasureTheory.lintegral ((padicMeas p).restrict (E m))
              (fun x : PadicInt p => normFiberMeas p D x Set.univ)
            = MeasureTheory.lintegral ((padicMeas p).restrict (E m))
                (fun _ : PadicInt p => normFiberMeas p D M Set.univ) :=
              MeasureTheory.setLIntegral_congr_fun (hE_meas_and_vol m).1
                (fun x hx => hconst x hx)
          _ = normFiberMeas p D M Set.univ * padicMeas p (E m) :=
              MeasureTheory.setLIntegral_const (E m) (normFiberMeas p D M Set.univ)
      rw [hrhs, (hE_meas_and_vol m).2] at hintegral
      let c : ENNReal := ((p : ENNReal) ^ m)⁻¹ * (1 - (p : ENNReal)⁻¹)
      have hp_gt_one : 1 < (p : ENNReal) := by exact_mod_cast hp_prime.one_lt
      have hp_ne_zero : (p : ENNReal) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      have hp_ne_top : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
      have hc_ne_zero : c ≠ 0 :=
        mul_ne_zero
          (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top hp_ne_top))
          (ne_of_gt (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hp_gt_one)))
      have hc_ne_top : c ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.mpr (pow_ne_zero m hp_ne_zero))
          (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
      have hmul : normFiberMeas p D M Set.univ * (2 : ENNReal)⁻¹ * c = 1 * c := by
        rw [one_mul, mul_assoc]
        simpa [c, mul_assoc] using hintegral.symm
      have hhalf : normFiberMeas p D M Set.univ * (2 : ENNReal)⁻¹ = 1 :=
        (ENNReal.mul_left_inj hc_ne_zero hc_ne_top).mp hmul
      calc normFiberMeas p D M Set.univ
          = normFiberMeas p D M Set.univ * ((2 : ENNReal)⁻¹ * 2) := by
              rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
        _ = normFiberMeas p D M Set.univ * (2 : ENNReal)⁻¹ * 2 := by rw [mul_assoc]
        _ = 1 * 2 := by rw [hhalf]
        _ = 2 := one_mul 2
    · intro hnot
      unfold normFiberMeas
      have hM_coe_ne : (M : Padic p) ≠ 0 := fun h0 => hM_ne (Subtype.ext h0)
      refine (MeasureTheory.lintegral_congr (fun y₁ =>
        (tsum_congr (fun x₁ => ?_)).trans tsum_zero)).trans MeasureTheory.lintegral_zero
      dsimp only
      split_ifs with hcond
      · exfalso
        have hnz : localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 := by
          rw [hcond.2.2]; exact hM_coe_ne
        obtain ⟨ξ, hξ⟩ := localQuadAlg_exists_unit_of_norm_ne_zero _ hnz
        exact hnot ⟨ξ, by rw [hξ, hcond.2.2]⟩
      · rfl
  exact ⟨hpart1, fun m => (hE_meas_and_vol m).2, hpart3⟩

end Cl3DhN2Lattice
end
