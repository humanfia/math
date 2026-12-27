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
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_norm_fiber_general
import Formal.Cl3DhN2Lattice.L_norm_fiber_a
import Formal.Cl3DhN2Lattice.L_sigma_fiber_bij
import Formal.Cl3DhN2Lattice.L_sigma_integral_red
import Formal.Cl3DhN2Lattice.D_syzygy

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma localOrderNorm_mul (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (α β : localMaxOrder p D) :
    localOrderNorm p D (α * β) = localOrderNorm p D α * localOrderNorm p D β := by
  simp [localOrderNorm]
  ring

private lemma localOrderNorm_conj (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (α : localMaxOrder p D) :
    localOrderNorm p D (localOrderConj p D α) = localOrderNorm p D α := by
  simp [localOrderNorm, localOrderConj]
  ring

private lemma localOrderNorm_smul (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (c : PadicInt p) (α : localMaxOrder p D) :
    localOrderNorm p D (c • α) = c ^ 2 * localOrderNorm p D α := by
  simp [localOrderNorm]
  ring

private lemma localOrderNorm_natCast (p : ℕ) [Fact p.Prime] (D : PadicInt p) (n : ℕ) :
    localOrderNorm p D (n : localMaxOrder p D) = (n : PadicInt p) ^ 2 := by
  simp [localOrderNorm]

private lemma localOrderNorm_pow (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (α : localMaxOrder p D) (n : ℕ) :
    localOrderNorm p D (α ^ n) = localOrderNorm p D α ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change localOrderNorm p D ⟨1, 0⟩ = 1
    simp [localOrderNorm]
  | succ n ih => rw [pow_succ, localOrderNorm_mul, ih, pow_succ]

private lemma padicInt_not_isUnit_p (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsUnit (p : PadicInt p) := by
  intro h
  have h1 : ‖(p : PadicInt p)‖ = 1 := PadicInt.isUnit_iff.mp h
  rw [PadicInt.norm_p] at h1
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  linarith

private lemma padicInt_dvd_p_iff_not_isUnit (p : ℕ) [Fact p.Prime] (x : PadicInt p) :
    (p : PadicInt p) ∣ x ↔ ¬ IsUnit x := by
  constructor
  · intro hdvd hu
    exact padicInt_not_isUnit_p p (isUnit_of_dvd_unit hdvd hu)
  · intro hnu
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hspec := PadicInt.unitCoeff_spec hx0
      have hval : x.valuation ≠ 0 := by
        intro hv
        apply hnu
        rw [hspec, hv, pow_zero, mul_one]
        exact Units.isUnit _
      rw [hspec]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hval) _

private lemma padicInt_isUnit_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    IsUnit (2 : PadicInt p) := by
  by_contra hnu
  have hdvd : (p : PadicInt p) ∣ 2 := (padicInt_dvd_p_iff_not_isUnit p 2).mpr hnu
  have hcop : Nat.Coprime p 2 := by
    rw [hp.out.coprime_iff_not_dvd]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  have hbez : (1 : ℤ) = (p : ℤ) * p.gcdA 2 + (2 : ℤ) * p.gcdB 2 := by
    simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p 2
  have hbez' : (1 : PadicInt p) =
      (p : PadicInt p) * (p.gcdA 2 : PadicInt p) + (2 : PadicInt p) * (p.gcdB 2 : PadicInt p) := by
    have := congr_arg (Int.cast : ℤ → PadicInt p) hbez
    simpa using this
  have hdvd1 : (p : PadicInt p) ∣ 1 := by
    rw [hbez']
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdvd _)
  exact padicInt_not_isUnit_p p (isUnit_of_dvd_one hdvd1)

private lemma not_dvd_of_inert (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hinert : IsLocalQuadInert p D) : ¬ ((p : PadicInt p) ∣ D) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [IsLocalQuadInert, if_pos rfl] at hinert
    rcases hinert with ⟨m, rfl⟩
    rintro ⟨c, hc⟩
    apply padicInt_not_isUnit_p 2
    refine isUnit_of_dvd_one ⟨c - 1 - 4 * m, ?_⟩
    push_cast at hc ⊢
    linear_combination hc
  · rw [IsLocalQuadInert, if_neg hp2] at hinert
    intro hdvd
    exact hinert ⟨0, by simpa using hdvd⟩

private lemma localY0_ne_zero (p k : ℕ) [hp : Fact p.Prime] : localY0 p k ≠ 0 := by
  unfold localY0
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte]
    exact pow_ne_zero k (by norm_num)
  · simp only [hp2, ↓reduceIte]
    obtain ⟨u, hu⟩ := padicInt_isUnit_two p hp2
    rw [← hu, Ring.inverse_unit]
    exact mul_ne_zero u⁻¹.isUnit.ne_zero (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))

private lemma localY0_zero_isUnit (p : ℕ) [Fact p.Prime] : IsUnit (localY0 p 0) := by
  unfold localY0
  by_cases hp2 : p = 2
  · simp [hp2]
  · simp only [hp2, ↓reduceIte, pow_zero, mul_one]
    obtain ⟨u, hu⟩ := padicInt_isUnit_two p hp2
    rw [← hu, Ring.inverse_unit]
    exact u⁻¹.isUnit

private lemma p_dvd_localY0_of_pos (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (p : PadicInt p) ∣ localY0 p k := by
  unfold localY0
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte, Nat.cast_ofNat]
    exact dvd_pow_self _ (by omega)
  · simp only [hp2, ↓reduceIte]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _

private lemma localOrder_dvd_p_iff_re_im (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (α : localMaxOrder p D) :
    (p : localMaxOrder p D) ∣ α ↔ (p : PadicInt p) ∣ α.re ∧ (p : PadicInt p) ∣ α.im := by
  constructor
  · rintro ⟨β, rfl⟩
    simp
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp [ha, hb]

private lemma localOrderNorm_coe_eq_localQuadNorm (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (α : localMaxOrder p D) :
    localQuadNorm (localOrderToAlg p D α) = (localOrderNorm p D α : Padic p) := by
  rcases α with ⟨x₁, y₁⟩
  exact (localOrder_mem_iff p D hD).1.2.2.2.2.2.1 x₁ y₁

private lemma inert_localOrderNorm_ne_zero (p : ℕ) [hp : Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (hinert : IsLocalQuadInert p D)
    {α : localMaxOrder p D} (hα : α ≠ 0) :
    localOrderNorm p D α ≠ 0 := by
  have hinj := (localOrder_mem_iff p D hD).1.1
  obtain ⟨φ, hφ⟩ := (localOrder_mem_iff p D hD).1.2.1
  have hmem : localOrderToAlg p D α ∈ localMaxOrderSet p D \ {0} := by
    refine ⟨⟨α, rfl⟩, ?_⟩
    intro h0
    apply hα
    apply hinj
    rw [h0, ← hφ 0, map_zero]
  have himg := (normFiberMeas_inert p D hinert).1.2.2.1
  have hval : localQuadNorm (localOrderToAlg p D α) ∈
      ⋃ j : ℕ, {x : Padic p | ∃ u : (PadicInt p)ˣ,
        x = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p)} := by
    rw [← himg]
    exact ⟨localOrderToAlg p D α, hmem, rfl⟩
  rw [Set.mem_iUnion] at hval
  rcases hval with ⟨j, u, hju⟩
  rw [localOrderNorm_coe_eq_localQuadNorm p D hD] at hju
  intro h0
  rw [h0, PadicInt.coe_zero] at hju
  have hp0 : (p : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hu0 : ((u : PadicInt p) : Padic p) ≠ 0 := by
    intro hc
    exact u.isUnit.ne_zero (Subtype.ext hc)
  exact mul_ne_zero (pow_ne_zero (2 * j) hp0) hu0 hju.symm

private lemma inert_p_dvd_iff_norm (p : ℕ) [hp : Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (hinert : IsLocalQuadInert p D)
    (α : localMaxOrder p D) :
    (p : localMaxOrder p D) ∣ α ↔ (p : PadicInt p) ∣ localOrderNorm p D α := by
  constructor
  · rintro ⟨β, rfl⟩
    rw [localOrderNorm_mul, localOrderNorm_natCast]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  · intro hdvd
    by_cases hα : α = 0
    · simp [hα]
    · have hinj := (localOrder_mem_iff p D hD).1.1
      obtain ⟨φ, hφ⟩ := (localOrder_mem_iff p D hD).1.2.1
      have hmem : localOrderToAlg p D α ∈ localMaxOrderSet p D \ {0} := by
        refine ⟨⟨α, rfl⟩, ?_⟩
        intro h0
        apply hα
        apply hinj
        rw [h0, ← hφ 0, map_zero]
      have himg := (normFiberMeas_inert p D hinert).1.2.2.1
      have hval : localQuadNorm (localOrderToAlg p D α) ∈
          ⋃ j : ℕ, {x : Padic p | ∃ u : (PadicInt p)ˣ,
            x = (p : Padic p) ^ (2 * j) * ((u : PadicInt p) : Padic p)} := by
        rw [← himg]
        exact ⟨localOrderToAlg p D α, hmem, rfl⟩
      rw [Set.mem_iUnion] at hval
      rcases hval with ⟨j, u, hju⟩
      have hnorm_rhs : ‖localQuadNorm (localOrderToAlg p D α)‖ = ((p : ℝ) ^ (2 * j))⁻¹ := by
        rw [hju, norm_mul, norm_pow, Padic.norm_p, inv_pow]
        have hu1 : ‖((u : PadicInt p) : Padic p)‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
        rw [hu1, mul_one]
      have hnu : ¬ IsUnit (localOrderNorm p D α) :=
        (padicInt_dvd_p_iff_not_isUnit p _).mp hdvd
      have hj : j ≠ 0 := by
        intro hj0
        apply hnu
        rw [PadicInt.isUnit_iff]
        change ‖(localOrderNorm p D α : Padic p)‖ = 1
        rw [← localOrderNorm_coe_eq_localQuadNorm p D hD, hnorm_rhs, hj0]
        simp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
      have hle : ‖localQuadNorm (localOrderToAlg p D α)‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
        rw [hnorm_rhs]
        refine inv_anti₀ (pow_pos hp_pos 2) ?_
        exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (by omega)
      have hpmem : localOrderToAlg p D α ∈
          (fun ξ : localQuadAlg p D => (p : localQuadAlg p D) * ξ) '' localMaxOrderSet p D := by
        rw [(normFiberMeas_inert p D hinert).1.2.1]
        exact ⟨⟨α, rfl⟩, hle⟩
      rcases hpmem with ⟨_, ⟨β, rfl⟩, hβ⟩
      refine ⟨β, hinj ?_⟩
      rw [← hβ, ← hφ, ← hφ, map_mul, map_natCast]

private lemma padic_valuation_coe_of_isUnit (p : ℕ) [hp : Fact p.Prime]
    {u : PadicInt p} (hu : IsUnit u) :
    Padic.valuation (u : Padic p) = 0 := by
  have hu0 : (u : Padic p) ≠ 0 := fun h => hu.ne_zero (Subtype.ext h)
  have h1 : ‖(u : Padic p)‖ = 1 := PadicInt.isUnit_iff.mp hu
  rw [Padic.norm_eq_zpow_neg_valuation hu0] at h1
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hneg : -(u : Padic p).valuation = 0 :=
    (zpow_right_strictMono₀ hp1).injective (by rw [h1, zpow_zero])
  omega

private lemma normFiberMeas_eq_univ_of_subset (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (M : PadicInt p) (S : Set (localMaxOrder p D))
    (hS : ∀ α : localMaxOrder p D, localOrderNorm p D α = M → α ∈ S) :
    normFiberMeas p D M S = normFiberMeas p D M Set.univ := by
  unfold normFiberMeas
  refine MeasureTheory.lintegral_congr fun y₁ => tsum_congr fun x₁ => ?_
  dsimp only
  split_ifs
  · rfl
  · rename_i h1 h2
    exact absurd ⟨h1.1, Set.mem_univ _, h1.2.2⟩ h2
  · rename_i h1 h2
    exfalso
    apply h1
    refine ⟨h2.1, hS ⟨x₁, y₁⟩ ?_, h2.2.2⟩
    have hn := h2.2.2
    rw [localOrderNorm_coe_eq_localQuadNorm p D hD] at hn
    exact Subtype.ext hn
  · rfl

private lemma normFiberMeas_eq_zero_of_disjoint (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (M : PadicInt p) (S : Set (localMaxOrder p D))
    (hS : ∀ α : localMaxOrder p D, localOrderNorm p D α = M → α ∉ S) :
    normFiberMeas p D M S = 0 := by
  unfold normFiberMeas
  trans MeasureTheory.lintegral (padicMeas p) (fun _ => 0)
  · refine MeasureTheory.lintegral_congr fun y₁ => ?_
    trans ∑' _ : PadicInt p, (0 : ENNReal)
    · refine tsum_congr fun x₁ => ?_
      dsimp only
      split_ifs with h
      · exfalso
        have hn := h.2.2
        rw [localOrderNorm_coe_eq_localQuadNorm p D hD] at hn
        exact hS ⟨x₁, y₁⟩ (Subtype.ext hn) h.2.1
      · rfl
    · exact tsum_zero
  · exact MeasureTheory.lintegral_zero

private lemma measurableSet_padicInt_isUnit (p : ℕ) [Fact p.Prime] :
    MeasurableSet {y : PadicInt p | IsUnit y} := by
  have hset : {y : PadicInt p | IsUnit y} = {y : PadicInt p | ‖y‖ = 1} := by
    ext y
    exact PadicInt.isUnit_iff
  rw [hset]
  exact (isClosed_eq continuous_norm continuous_const).measurableSet

private lemma padicMeas_isUnit (p : ℕ) [Fact p.Prime] :
    padicMeas p {y : PadicInt p | IsUnit y} = 1 - (p : ENNReal)⁻¹ := by
  have h := (padicMeas_linear_image p 1 le_rfl).1.2 0
  have hset : Set.range (fun u : (PadicInt p)ˣ => (p : PadicInt p) ^ 0 * (u : PadicInt p)) =
      {y : PadicInt p | IsUnit y} := by
    ext y
    simp [IsUnit]
  rw [hset] at h
  simpa using h

private lemma inner_lintegral_of_isUnit_norm (p k : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (hinert : IsLocalQuadInert p D)
    (γ : localMaxOrder p D) (hN : IsUnit (localOrderNorm p D γ)) :
    (open Classical in
      MeasureTheory.lintegral
        ((padicMeas p).restrict {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D γ})
        (fun y : PadicInt p =>
          if h : ∃ z : PadicInt p, localOrderNorm p D γ = y * z then
            let z : PadicInt p := Classical.choose h
            ENNReal.ofReal (1 / ‖y‖) *
              normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z)
          else 0)) =
      (1 + (p : ENNReal)⁻¹) * (1 - (p : ENNReal)⁻¹) := by
  have hset : {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D γ} =
      {y : PadicInt p | IsUnit y} := by
    ext y
    constructor
    · rintro ⟨_, hdvd⟩
      exact isUnit_of_dvd_unit hdvd hN
    · intro hy
      exact ⟨hy.ne_zero, hy.dvd⟩
  rw [hset]
  have hcongr : ∀ y ∈ {y : PadicInt p | IsUnit y},
      (open Classical in
        if h : ∃ z : PadicInt p, localOrderNorm p D γ = y * z then
          let z : PadicInt p := Classical.choose h
          ENNReal.ofReal (1 / ‖y‖) *
            normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z)
        else 0) = 1 + (p : ENNReal)⁻¹ := by
    intro y hy
    have hex : ∃ z : PadicInt p, localOrderNorm p D γ = y * z := hy.dvd
    rw [dif_pos hex]
    dsimp only
    set z : PadicInt p := Classical.choose hex
    have hmul : localOrderNorm p D γ = y * z := Classical.choose_spec hex
    have hz : IsUnit z := isUnit_of_mul_isUnit_right (hmul ▸ hN)
    have hnormy : ‖y‖ = 1 := PadicInt.isUnit_iff.mp hy
    have hM_unit : IsUnit (y ^ 2 * z) := (hy.pow 2).mul hz
    have hfiber : normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z) =
        normFiberMeas p D (y ^ 2 * z) Set.univ := by
      refine normFiberMeas_eq_univ_of_subset p D hD _ _ ?_
      intro α₁ hα₁
      rcases hy with ⟨uy, rfl⟩
      rcases hz with ⟨uz, huz⟩
      refine ⟨((uy⁻¹ : (PadicInt p)ˣ) : PadicInt p) • (localOrderConj p D α₁ * γ),
        ((uz⁻¹ : (PadicInt p)ˣ) : PadicInt p) • (α₁ * γ),
        (((uy⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2) • (localOrderConj p D α₁ * γ ^ 2),
        ?_, ?_, ?_, ?_⟩
      · rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      · rw [← huz, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      · rw [smul_smul, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow,
          one_smul]
      · intro _
        refine ⟨fun hd => absurd hd (not_dvd_of_inert p D hinert), fun _ => ⟨?_, ?_⟩⟩
        · rw [inert_p_dvd_iff_norm p D hD hinert, padicInt_dvd_p_iff_not_isUnit, not_not,
            localOrderNorm_smul, localOrderNorm_mul, hα₁]
          exact ((Units.isUnit uz⁻¹).pow 2).mul (hM_unit.mul hN)
        · rw [inert_p_dvd_iff_norm p D hD hinert, padicInt_dvd_p_iff_not_isUnit, not_not,
            localOrderNorm_smul, localOrderNorm_mul, localOrderNorm_conj, localOrderNorm_pow, hα₁]
          exact (((Units.isUnit uy⁻¹).pow 2).pow 2).mul (hM_unit.mul (hN.pow 2))
    have hval0 : (2 : ℤ) ∣ Padic.valuation ((y ^ 2 * z : PadicInt p) : Padic p) := by
      rw [padic_valuation_coe_of_isUnit p hM_unit]
      exact dvd_zero 2
    have huniv : normFiberMeas p D (y ^ 2 * z) Set.univ = 1 + (p : ENNReal)⁻¹ :=
      ((normFiberMeas_inert p D hinert).2 (y ^ 2 * z) hM_unit.ne_zero).1 hval0
    rw [hnormy, div_one, ENNReal.ofReal_one, one_mul, hfiber, huniv]
  rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_padicInt_isUnit p) hcongr,
    MeasureTheory.setLIntegral_const, padicMeas_isUnit]

private lemma inner_lintegral_of_p_dvd_norm (p k : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (hinert : IsLocalQuadInert p D) (hk : 1 ≤ k)
    (γ : localMaxOrder p D) (hN0 : localOrderNorm p D γ ≠ 0)
    (hNp : (p : PadicInt p) ∣ localOrderNorm p D γ) :
    (open Classical in
      MeasureTheory.lintegral
        ((padicMeas p).restrict {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D γ})
        (fun y : PadicInt p =>
          if h : ∃ z : PadicInt p, localOrderNorm p D γ = y * z then
            let z : PadicInt p := Classical.choose h
            ENNReal.ofReal (1 / ‖y‖) *
              normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z)
          else 0)) = 0 := by
  trans MeasureTheory.lintegral
      ((padicMeas p).restrict {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D γ})
      (fun _ => 0)
  · refine MeasureTheory.lintegral_congr fun y => ?_
    by_cases hex : ∃ z : PadicInt p, localOrderNorm p D γ = y * z
    · rw [dif_pos hex]
      dsimp only
      set z : PadicInt p := Classical.choose hex
      have hmul : localOrderNorm p D γ = y * z := Classical.choose_spec hex
      have hy0 : y ≠ 0 := left_ne_zero_of_mul (hmul ▸ hN0)
      have hz0 : z ≠ 0 := right_ne_zero_of_mul (hmul ▸ hN0)
      have hpyz : (p : PadicInt p) ∣ y ∨ (p : PadicInt p) ∣ z := by
        rw [padicInt_dvd_p_iff_not_isUnit, padicInt_dvd_p_iff_not_isUnit]
        by_contra h
        push Not at h
        exact (padicInt_dvd_p_iff_not_isUnit p _).mp hNp (hmul ▸ h.1.mul h.2)
      have hmeas0 : normFiberMeas p D (y ^ 2 * z) (localFiberSet p k D γ y z) = 0 := by
        refine normFiberMeas_eq_zero_of_disjoint p D hD _ _ ?_
        rintro α₁ hα₁ ⟨α₂, β₁, β₂, _, hβ₁, hβ₂, hcond⟩
        have ⟨hnb₁, hnb₂⟩ := (hcond hk).2 (not_dvd_of_inert p D hinert)
        rcases hpyz with hpy | hpz
        · apply hnb₁
          rw [inert_p_dvd_iff_norm p D hD hinert]
          have hn1 : z ^ 2 * localOrderNorm p D β₁ = z ^ 2 * y ^ 3 := by
            have := congr_arg (localOrderNorm p D) hβ₁
            rw [localOrderNorm_smul, localOrderNorm_mul, hα₁, hmul] at this
            linear_combination this
          have hnb1_eq : localOrderNorm p D β₁ = y ^ 3 :=
            mul_left_cancel₀ (pow_ne_zero 2 hz0) hn1
          rw [hnb1_eq]
          exact dvd_pow hpy (by decide)
        · apply hnb₂
          rw [inert_p_dvd_iff_norm p D hD hinert]
          have hn2 : y ^ 4 * localOrderNorm p D β₂ = y ^ 4 * z ^ 3 := by
            have := congr_arg (localOrderNorm p D) hβ₂
            rw [localOrderNorm_smul, localOrderNorm_mul, localOrderNorm_conj,
              localOrderNorm_pow, hα₁, hmul] at this
            linear_combination this
          have hnb2_eq : localOrderNorm p D β₂ = z ^ 3 :=
            mul_left_cancel₀ (pow_ne_zero 4 hy0) hn2
          rw [hnb2_eq]
          exact dvd_pow hpz (by decide)
      rw [hmeas0, mul_zero]
    · rw [dif_neg hex]
  · exact MeasureTheory.lintegral_zero

theorem Ip_inert_eq (p k : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) (hinert : IsLocalQuadInert p D) :
    localIpENN p k D =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k) ∧
    localIp p k D =
      (1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_one_le : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp_one_le
  have hsub_nn : 0 ≤ 1 - (p : ℝ)⁻¹ := by linarith
  have hsq_nn : 0 ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr hp_pos.le]
  have hofReal_inv : ENNReal.ofReal (p : ℝ)⁻¹ = (p : ENNReal)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast]
  have hofReal_add : ENNReal.ofReal (1 + (p : ℝ)⁻¹) = 1 + (p : ENNReal)⁻¹ := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, hofReal_inv]
  have hofReal_sub : ENNReal.ofReal (1 - (p : ℝ)⁻¹) = 1 - (p : ENNReal)⁻¹ := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, hofReal_inv]
  have hofReal_prod : (1 + (p : ENNReal)⁻¹) * (1 - (p : ENNReal)⁻¹) =
      ENNReal.ofReal (1 - (p : ℝ)⁻¹ ^ 2) := by
    rw [← hofReal_add, ← hofReal_sub, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hγ_ne : ∀ x₀ : PadicInt p, localGamma p k D x₀ ≠ 0 := by
    intro x₀ h0
    have him : (localGamma p k D x₀).im = 0 := by simp [h0]
    exact localY0_ne_zero p k him
  have hN_ne : ∀ x₀ : PadicInt p, localOrderNorm p D (localGamma p k D x₀) ≠ 0 :=
    fun x₀ => inert_localOrderNorm_ne_zero p D hD hinert (hγ_ne x₀)
  have hdomain : {x₀ : PadicInt p | localOrderNorm p D (localGamma p k D x₀) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall hN_ne
  have hENN : localIpENN p k D =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k) := by
    unfold localIpENN
    rw [hdomain, MeasureTheory.Measure.restrict_univ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hconst : ∀ x₀ : PadicInt p,
          (open Classical in
            MeasureTheory.lintegral
              ((padicMeas p).restrict
                {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D (localGamma p 0 D x₀)})
              (fun y : PadicInt p =>
                if h : ∃ z : PadicInt p, localOrderNorm p D (localGamma p 0 D x₀) = y * z then
                  let z : PadicInt p := Classical.choose h
                  ENNReal.ofReal (1 / ‖y‖) *
                    normFiberMeas p D (y ^ 2 * z)
                      (localFiberSet p 0 D (localGamma p 0 D x₀) y z)
                else 0)) =
            (1 + (p : ENNReal)⁻¹) * (1 - (p : ENNReal)⁻¹) := by
        intro x₀
        refine inner_lintegral_of_isUnit_norm p 0 D hD hinert (localGamma p 0 D x₀) ?_
        by_contra hnu
        have hdvd : (p : localMaxOrder p D) ∣ localGamma p 0 D x₀ :=
          (inert_p_dvd_iff_norm p D hD hinert _).mpr
            ((padicInt_dvd_p_iff_not_isUnit p _).mpr hnu)
        have him : (p : PadicInt p) ∣ localY0 p 0 :=
          ((localOrder_dvd_p_iff_re_im p D _).mp hdvd).2
        exact (padicInt_dvd_p_iff_not_isUnit p _).mp him (localY0_zero_isUnit p)
      rw [MeasureTheory.lintegral_congr hconst, MeasureTheory.lintegral_const,
        MeasureTheory.measure_univ, mul_one, hofReal_prod]
      simp
    · set c : ENNReal := (1 + (p : ENNReal)⁻¹) * (1 - (p : ENNReal)⁻¹)
      have hind : ∀ x₀ : PadicInt p,
          (open Classical in
            MeasureTheory.lintegral
              ((padicMeas p).restrict
                {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D (localGamma p k D x₀)})
              (fun y : PadicInt p =>
                if h : ∃ z : PadicInt p, localOrderNorm p D (localGamma p k D x₀) = y * z then
                  let z : PadicInt p := Classical.choose h
                  ENNReal.ofReal (1 / ‖y‖) *
                    normFiberMeas p D (y ^ 2 * z)
                      (localFiberSet p k D (localGamma p k D x₀) y z)
                else 0)) =
            ({x : PadicInt p | IsUnit x}).indicator (fun _ => c) x₀ := by
        intro x₀
        by_cases hx : IsUnit x₀
        · rw [Set.indicator_of_mem (s := {x : PadicInt p | IsUnit x}) hx]
          refine inner_lintegral_of_isUnit_norm p k D hD hinert (localGamma p k D x₀) ?_
          by_contra hnu
          have hdvd : (p : localMaxOrder p D) ∣ localGamma p k D x₀ :=
            (inert_p_dvd_iff_norm p D hD hinert _).mpr
              ((padicInt_dvd_p_iff_not_isUnit p _).mpr hnu)
          have hre : (p : PadicInt p) ∣ x₀ :=
            ((localOrder_dvd_p_iff_re_im p D _).mp hdvd).1
          exact (padicInt_dvd_p_iff_not_isUnit p _).mp hre hx
        · rw [Set.indicator_of_notMem (s := {x : PadicInt p | IsUnit x}) hx]
          have hre : (p : PadicInt p) ∣ x₀ := (padicInt_dvd_p_iff_not_isUnit p x₀).mpr hx
          have him : (p : PadicInt p) ∣ localY0 p k := p_dvd_localY0_of_pos p k hk
          have hγp : (p : localMaxOrder p D) ∣ localGamma p k D x₀ :=
            (localOrder_dvd_p_iff_re_im p D _).mpr ⟨hre, him⟩
          have hNp : (p : PadicInt p) ∣ localOrderNorm p D (localGamma p k D x₀) :=
            (inert_p_dvd_iff_norm p D hD hinert _).mp hγp
          exact inner_lintegral_of_p_dvd_norm p k D hD hinert hk (localGamma p k D x₀)
            (hN_ne x₀) hNp
      rw [MeasureTheory.lintegral_congr hind,
        MeasureTheory.lintegral_indicator_const (measurableSet_padicInt_isUnit p),
        padicMeas_isUnit]
      show c * (1 - (p : ENNReal)⁻¹) = _
      rw [show c = ENNReal.ofReal (1 - (p : ℝ)⁻¹ ^ 2) from hofReal_prod,
        ← hofReal_sub, ← ENNReal.ofReal_mul hsq_nn]
      congr 1
      rw [mul_div_assoc]
      congr 1
      rw [Nat.totient_prime_pow hp hk]
      have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one, hpk]
      have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
      field_simp [hp0]
  refine ⟨hENN, ?_⟩
  rw [localIp, hENN, ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg hsq_nn (Nat.cast_nonneg _)) (pow_nonneg hp_pos.le k)

end Cl3DhN2Lattice
end
