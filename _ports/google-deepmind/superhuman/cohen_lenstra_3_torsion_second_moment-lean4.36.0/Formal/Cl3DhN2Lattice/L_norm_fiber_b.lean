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
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_padic_hensel_sq
import Formal.Cl3DhN2Lattice.L_norm_fiber_general

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma mem_localFundDisc_of_split {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hsplit : IsLocalQuadSplit p D) : D ∈ localFundDisc p := by
  unfold IsLocalQuadSplit at hsplit
  unfold localFundDisc
  by_cases hp : p = 2 <;> simp only [hp, ↓reduceIte] at hsplit ⊢
  · obtain ⟨k, rfl⟩ := hsplit
    left
    refine ⟨1 + 2 * k, ?_⟩
    ring
  · intro h
    exact hsplit.1 (dvd_trans (dvd_pow_self (p : PadicInt p) two_ne_zero) h)

private lemma padicInt_isUnit_or_p_dvd {p : ℕ} [Fact p.Prime] (x : PadicInt p) :
    IsUnit x ∨ (p : PadicInt p) ∣ x := by
  by_cases hx : x = 0
  · exact Or.inr (hx ▸ dvd_zero _)
  · have h := PadicInt.unitCoeff_spec hx
    cases hv : x.valuation with
    | zero =>
      rw [hv, pow_zero, mul_one] at h
      exact Or.inl (h ▸ (PadicInt.unitCoeff hx).isUnit)
    | succ k =>
      rw [hv, pow_succ] at h
      exact Or.inr ⟨(PadicInt.unitCoeff hx : PadicInt p) * (p : PadicInt p) ^ k,
        by linear_combination h⟩

private lemma padicInt_isUnit_two_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    IsUnit (2 : PadicInt p) := by
  rcases padicInt_isUnit_or_p_dvd (2 : PadicInt p) with hu | ⟨c, hc⟩
  · exact hu
  · exfalso
    have h2 : ((2 : ℕ) : PadicInt p) = (p : PadicInt p) * c := by simpa using hc
    have hzero : ((2 : ℕ) : ZMod p) = 0 := by
      calc
        ((2 : ℕ) : ZMod p) = PadicInt.toZMod ((2 : ℕ) : PadicInt p) := (map_natCast _ 2).symm
        _ = PadicInt.toZMod ((p : PadicInt p) * c) := by rw [h2]
        _ = 0 := by rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
    have hprime : p.Prime := Fact.out
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2'
    · exact hprime.ne_one h1
    · exact hp h2'

private lemma padicInt_two_dvd_one_add_unit {p : ℕ} [Fact p.Prime] (hp : p = 2)
    (δ : (PadicInt p)ˣ) : (2 : PadicInt p) ∣ (1 + δ.val) := by
  subst hp
  have hne : PadicInt.toZMod δ.val ≠ 0 := (δ.isUnit.map PadicInt.toZMod).ne_zero
  have hzmod2 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := fun y hy => by
    fin_cases y
    · exact absurd rfl hy
    · rfl
  have h1 : PadicInt.toZMod δ.val = 1 := hzmod2 _ hne
  rcases padicInt_isUnit_or_p_dvd (1 + δ.val) with hunit | hdvd
  · exfalso
    have hzero : PadicInt.toZMod (1 + δ.val) = 0 := by
      rw [map_add, map_one, h1]
      rfl
    have h1u : IsUnit (PadicInt.toZMod (1 + δ.val)) := hunit.map PadicInt.toZMod
    rw [hzero] at h1u
    exact not_isUnit_zero h1u
  · simpa using hdvd

private lemma split_exists_omega_roots {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hsplit : IsLocalQuadSplit p D) (δ : (PadicInt p)ˣ) (hδ : δ.val ^ 2 = -D) :
    ∃ ω₁ ω₂ : PadicInt p,
      ω₁ + ω₂ = localOrderTraceCoeff p D ∧
      ω₁ * ω₂ = localOrderNormCoeff p D ∧
      IsUnit (ω₁ - ω₂) ∧
      (ω₁ : Padic p) = (localOmega p D).re + (localOmega p D).im * (δ.val : Padic p) ∧
      (ω₂ : Padic p) = (localOmega p D).re - (localOmega p D).im * (δ.val : Padic p) := by
  by_cases hp : p = 2
  · have hsplit2 : ∃ k : PadicInt p, D = 7 + 8 * k := by
      simpa [IsLocalQuadSplit, hp] using hsplit
    obtain ⟨k, hk⟩ := hsplit2
    have h3 : ∃ k' : PadicInt p, D = 3 + 4 * k' := ⟨1 + 2 * k, by rw [hk]; ring⟩
    obtain ⟨ω₁, hω₁⟩ := padicInt_two_dvd_one_add_unit hp δ
    have h2ω₁ : 2 * ω₁ = 1 + δ.val := hω₁.symm
    let ω₂ : PadicInt p := 1 - ω₁
    have h2ω₂ : 2 * ω₂ = 1 - δ.val := by
      change 2 * (1 - ω₁) = 1 - δ.val
      linear_combination -h2ω₁
    refine ⟨ω₁, ω₂, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [localOrderTraceCoeff, hp, ↓reduceIte, h3, ω₂]
      ring
    · simp only [localOrderNormCoeff, hp, ↓reduceIte, h3, ↓reduceDIte]
      have hspec : D = 3 + 4 * Classical.choose h3 := Classical.choose_spec h3
      have h4 : (4 : PadicInt p) * (ω₁ * ω₂) = (4 : PadicInt p) * (Classical.choose h3 + 1) := by
        calc
          (4 : PadicInt p) * (ω₁ * ω₂) = (2 * ω₁) * (2 * ω₂) := by ring
          _ = (1 + δ.val) * (1 - δ.val) := by rw [h2ω₁, h2ω₂]
          _ = 1 - δ.val ^ 2 := by ring
          _ = 1 + D := by linear_combination -hδ
          _ = 4 * (Classical.choose h3 + 1) := by linear_combination hspec
      exact mul_left_cancel₀ (by norm_num : (4 : PadicInt p) ≠ 0) h4
    · have hsub : ω₁ - ω₂ = δ.val := by
        have : (2 : PadicInt p) * (ω₁ - ω₂) = 2 * δ.val := by
          linear_combination h2ω₁ - h2ω₂
        exact mul_left_cancel₀ (by norm_num : (2 : PadicInt p) ≠ 0) this
      rw [hsub]
      exact δ.isUnit
    · simp only [localOmega, hp, ↓reduceIte, h3]
      have hcast : (2 : Padic p) * (ω₁ : Padic p) = 1 + (δ.val : Padic p) := by
        have := congrArg (fun x : PadicInt p => (x : Padic p)) h2ω₁
        simpa [two_mul] using this
      linear_combination (1 / 2 : Padic p) * hcast
    · simp only [localOmega, hp, ↓reduceIte, h3]
      have hcast : (2 : Padic p) * (ω₂ : Padic p) = 1 - (δ.val : Padic p) := by
        have := congrArg (fun x : PadicInt p => (x : Padic p)) h2ω₂
        simpa [two_mul] using this
      linear_combination (1 / 2 : Padic p) * hcast
  · refine ⟨δ.val, -δ.val, ?_, ?_, ?_, ?_, ?_⟩
    · simp [localOrderTraceCoeff, hp]
    · simp only [localOrderNormCoeff, hp, ↓reduceIte]
      linear_combination -hδ
    · have : δ.val - -δ.val = 2 * δ.val := by ring
      rw [this]
      exact (padicInt_isUnit_two_of_ne_two hp).mul δ.isUnit
    · simp [localOmega, hp]
    · simp [localOmega, hp]

private lemma measurePreserving_finTwoArrow_padicMeas (p : ℕ) [Fact p.Prime] :
    MeasureTheory.MeasurePreserving
      (MeasurableEquiv.finTwoArrow : (Fin 2 → PadicInt p) ≃ᵐ PadicInt p × PadicInt p)
      (padicMeasPi p 2) ((padicMeas p).prod (padicMeas p)) := by
  refine ⟨MeasurableEquiv.finTwoArrow.measurable, ?_⟩
  symm
  refine MeasureTheory.Measure.prod_eq fun s t hs ht => ?_
  rw [MeasureTheory.Measure.map_apply MeasurableEquiv.finTwoArrow.measurable (hs.prod ht)]
  have hpre : (MeasurableEquiv.finTwoArrow : (Fin 2 → PadicInt p) → PadicInt p × PadicInt p) ⁻¹'
      (s ×ˢ t) = Set.univ.pi ![s, t] := by
    ext v
    simp [Set.mem_pi, Fin.forall_fin_two]
  rw [hpre, padicMeasPi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_two]
  simp

private def localOrderMeasEquiv (p : ℕ) [Fact p.Prime] (D : PadicInt p) :
    (Fin 2 → PadicInt p) ≃ᵐ localMaxOrder p D where
  toEquiv := (localOrderEquiv p D).toEquiv
  measurable_toFun := by
    rintro _ ⟨t, ht, rfl⟩
    have hpre : (localOrderEquiv p D).toEquiv ⁻¹'
        ((fun z : localMaxOrder p D => ![z.re, z.im]) ⁻¹' t) = t := by
      ext v
      change (localOrderEquiv p D).symm (localOrderEquiv p D v) ∈ t ↔ v ∈ t
      rw [LinearEquiv.symm_apply_apply]
    rwa [hpre]
  measurable_invFun := by
    change Measurable (fun z : localMaxOrder p D => ![z.re, z.im])
    exact comap_measurable _

private def padicUnitShell (p j : ℕ) [Fact p.Prime] : Set (PadicInt p) :=
  {x : PadicInt p | ∃ u : (PadicInt p)ˣ, x = (p : PadicInt p) ^ j * (u : PadicInt p)}

private lemma norm_eq_zpow_iff_mem_padicUnitShell {p j : ℕ} [Fact p.Prime] (x : PadicInt p) :
    ‖x‖ = (p : ℝ) ^ (-(j : ℤ)) ↔ x ∈ padicUnitShell p j := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  constructor
  · intro hnorm
    have hx : x ≠ 0 := by
      intro hx0
      rw [hx0, norm_zero] at hnorm
      exact (zpow_pos hp_pos _).ne hnorm
    have hspec : x = (p : PadicInt p) ^ x.valuation * (PadicInt.unitCoeff hx : PadicInt p) := by
      rw [mul_comm]
      exact PadicInt.unitCoeff_spec hx
    have hval_norm : ‖x‖ = (p : ℝ) ^ (-(x.valuation : ℤ)) := by
      calc
        ‖x‖ = ‖(p : PadicInt p) ^ x.valuation * (PadicInt.unitCoeff hx : PadicInt p)‖ := by
          rw [← hspec]
        _ = ‖(p : PadicInt p)‖ ^ x.valuation * ‖(PadicInt.unitCoeff hx : PadicInt p)‖ := by
          rw [norm_mul, norm_pow]
        _ = ((p : ℝ)⁻¹) ^ x.valuation * 1 := by
          rw [PadicInt.norm_p, PadicInt.norm_units]
        _ = (p : ℝ) ^ (-(x.valuation : ℤ)) := by
          rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
    have hzeq : -(x.valuation : ℤ) = -(j : ℤ) :=
      (zpow_right_strictMono₀ hp_gt1).injective (hval_norm.symm.trans hnorm)
    have hveq : x.valuation = j := by omega
    refine ⟨PadicInt.unitCoeff hx, ?_⟩
    rwa [← hveq]
  · rintro ⟨u, rfl⟩
    rw [norm_mul, norm_pow, PadicInt.norm_p, PadicInt.norm_units, mul_one, zpow_neg,
      zpow_natCast, inv_pow]

private lemma padicUnitShell_isClosed {p j : ℕ} [Fact p.Prime] :
    IsClosed (padicUnitShell p j) := by
  have heq : padicUnitShell p j = {x : PadicInt p | ‖x‖ = (p : ℝ) ^ (-(j : ℤ))} := by
    ext x
    exact (norm_eq_zpow_iff_mem_padicUnitShell x).symm
  rw [heq]
  exact isClosed_eq continuous_norm continuous_const

private lemma padicUnitShell_isOpen {p j : ℕ} [Fact p.Prime] :
    IsOpen (padicUnitShell p j) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have heq : padicUnitShell p j =
      {x : PadicInt p | (p : ℝ) ^ (-((j : ℤ) + 1)) < ‖x‖} ∩
      {x : PadicInt p | ‖x‖ < (p : ℝ) ^ (1 - (j : ℤ))} := by
    ext x
    rw [← norm_eq_zpow_iff_mem_padicUnitShell]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [h]
      exact ⟨zpow_lt_zpow_right₀ hp_gt1 (by omega), zpow_lt_zpow_right₀ hp_gt1 (by omega)⟩
    · rintro ⟨hlo, hhi⟩
      have hx : x ≠ 0 := by
        intro hx0
        rw [hx0, norm_zero] at hlo
        exact not_lt_of_ge (zpow_pos hp_pos _).le hlo
      have hspec : x = (p : PadicInt p) ^ x.valuation * (PadicInt.unitCoeff hx : PadicInt p) := by
        rw [mul_comm]
        exact PadicInt.unitCoeff_spec hx
      have hval_norm : ‖x‖ = (p : ℝ) ^ (-(x.valuation : ℤ)) := by
        calc
          ‖x‖ = ‖(p : PadicInt p) ^ x.valuation * (PadicInt.unitCoeff hx : PadicInt p)‖ := by
            rw [← hspec]
          _ = ‖(p : PadicInt p)‖ ^ x.valuation * ‖(PadicInt.unitCoeff hx : PadicInt p)‖ := by
            rw [norm_mul, norm_pow]
          _ = ((p : ℝ)⁻¹) ^ x.valuation * 1 := by
            rw [PadicInt.norm_p, PadicInt.norm_units]
          _ = (p : ℝ) ^ (-(x.valuation : ℤ)) := by
            rw [mul_one, zpow_neg, zpow_natCast, inv_pow]
      rw [hval_norm] at hlo hhi ⊢
      have h1 : -((j : ℤ) + 1) < -(x.valuation : ℤ) :=
        (zpow_lt_zpow_iff_right₀ hp_gt1).mp hlo
      have h2 : -(x.valuation : ℤ) < 1 - (j : ℤ) :=
        (zpow_lt_zpow_iff_right₀ hp_gt1).mp hhi
      congr 1
      omega
  rw [heq]
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

private lemma padicUnitShell_zero_notMem {p j : ℕ} [Fact p.Prime] :
    (0 : PadicInt p) ∉ padicUnitShell p j := by
  rintro ⟨u, hu⟩
  have hprime : p.Prime := Fact.out
  have hp0 : (p : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  exact mul_ne_zero (pow_ne_zero j hp0) u.ne_zero hu.symm

private lemma padicMeas_padicUnitShell {p j : ℕ} [Fact p.Prime] :
    padicMeas p (padicUnitShell p j) = ((p : ENNReal) ^ j)⁻¹ * (1 - (p : ENNReal)⁻¹) := by
  have heq : padicUnitShell p j =
      Set.range (fun u : (PadicInt p)ˣ => (p : PadicInt p) ^ j * (u : PadicInt p)) := by
    ext x
    simp [padicUnitShell, Set.mem_range, eq_comm]
  rw [heq]
  exact (padicMeas_linear_image p 1 le_rfl).1.2 j

private lemma algEquiv_prod_eq_or_swap {R A : Type*} [CommRing R] [IsDomain R]
    [Semiring A] [Algebra R A]
    (θ₁ θ₂ : A ≃ₐ[R] R × R) :
    (∀ z : A, θ₂ z = θ₁ z) ∨ (∀ z : A, θ₂ z = ((θ₁ z).2, (θ₁ z).1)) := by
  let ψ : (R × R) ≃ₐ[R] (R × R) := θ₁.symm.trans θ₂
  have hidem : ψ (1, 0) * ψ (1, 0) = ψ (1, 0) := by
    rw [← map_mul]
    congr 1
    ext <;> simp
  have h1 : (ψ (1, 0)).1 = 0 ∨ (ψ (1, 0)).1 = 1 := by
    have hmul : (ψ (1, 0)).1 * ((ψ (1, 0)).1 - 1) = 0 := by
      have := congrArg Prod.fst hidem
      simp only [Prod.fst_mul] at this
      linear_combination this
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have h2 : (ψ (1, 0)).2 = 0 ∨ (ψ (1, 0)).2 = 1 := by
    have hmul : (ψ (1, 0)).2 * ((ψ (1, 0)).2 - 1) = 0 := by
      have := congrArg Prod.snd hidem
      simp only [Prod.snd_mul] at this
      linear_combination this
    rcases mul_eq_zero.mp hmul with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have h10_cases : ψ (1, 0) = (1, 0) ∨ ψ (1, 0) = (0, 1) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso
      have h0 : ψ (1, 0) = ψ (0, 0) := by
        change ψ (1, 0) = ψ 0
        rw [map_zero]
        exact Prod.ext h1 h2
      exact one_ne_zero (congrArg Prod.fst (ψ.injective h0))
    · exact Or.inr (Prod.ext h1 h2)
    · exact Or.inl (Prod.ext h1 h2)
    · exfalso
      have h11 : ψ (1, 0) = ψ (1, 1) := by
        change ψ (1, 0) = ψ 1
        rw [map_one]
        exact Prod.ext h1 h2
      exact zero_ne_one (congrArg Prod.snd (ψ.injective h11))
  have hdecomp : ∀ x : R × R, x = x.1 • (1, 0) + x.2 • (0, 1) := by
    intro ⟨a, b⟩
    ext <;> simp
  have hψ_apply : ∀ z : A, ψ (θ₁ z) = θ₂ z := by
    intro z
    simp [ψ, AlgEquiv.trans_apply]
  rcases h10_cases with heq | heq
  · left
    have h01 : ψ (0, 1) = (0, 1) := by
      have : (0, 1) = (1 : R × R) - (1, 0) := by ext <;> simp
      rw [this, map_sub, map_one, heq]
    intro z
    rw [← hψ_apply z, hdecomp (θ₁ z), map_add, map_smul, map_smul, heq, h01]
  · right
    have h01 : ψ (0, 1) = (1, 0) := by
      have : (0, 1) = (1 : R × R) - (1, 0) := by ext <;> simp
      rw [this, map_sub, map_one, heq]
      ext <;> simp
    intro z
    rw [← hψ_apply z, hdecomp (θ₁ z), map_add, map_smul, map_smul, heq, h01]
    ext <;> simp

theorem normFiberMeas_split {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hsplit : IsLocalQuadSplit p D) :
    (∃ (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p)
        (Θ : localQuadAlg p D ≃ₐ[Padic p] Padic p × Padic p),
      MeasureTheory.MeasurePreserving
        (θ : localMaxOrder p D → PadicInt p × PadicInt p)
        (localOrderMeas p D) ((padicMeas p).prod (padicMeas p)) ∧
      MeasureTheory.MeasurePreserving
        (θ.symm : PadicInt p × PadicInt p → localMaxOrder p D)
        ((padicMeas p).prod (padicMeas p)) (localOrderMeas p D) ∧
      (∀ z : localMaxOrder p D, θ (star z) = ((θ z).2, (θ z).1)) ∧
      (∀ z : localMaxOrder p D,
        localQuadNorm (localOrderToAlg p D z) =
          ((θ z).1 : Padic p) * ((θ z).2 : Padic p)) ∧
      (θ : localMaxOrder p D → PadicInt p × PadicInt p) ''
          {z : localMaxOrder p D | (p : localMaxOrder p D) ∣ z} =
        Set.prod {a : PadicInt p | (p : PadicInt p) ∣ a}
          {b : PadicInt p | (p : PadicInt p) ∣ b} ∧
      (∀ z : localMaxOrder p D,
        Θ (localOrderToAlg p D z) =
          (((θ z).1 : Padic p), ((θ z).2 : Padic p))) ∧
      (∀ z : localQuadAlg p D, Θ (localQuadConj z) = ((Θ z).2, (Θ z).1)) ∧
      (∀ z : localQuadAlg p D, localQuadNorm z = (Θ z).1 * (Θ z).2) ∧
      IsUnit ((θ (⟨0, 1⟩ : localMaxOrder p D)).1 -
        (θ (⟨0, 1⟩ : localMaxOrder p D)).2)) ∧
    (∀ (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p)
        (j₁ j₂ : ℕ) (S : Set (localMaxOrder p D)),
      S = (θ : localMaxOrder p D → PadicInt p × PadicInt p) ⁻¹'
            (Set.prod
              {x : PadicInt p | ∃ u : (PadicInt p)ˣ,
                x = (p : PadicInt p) ^ j₁ * (u : PadicInt p)}
              {x : PadicInt p | ∃ u : (PadicInt p)ˣ,
                x = (p : PadicInt p) ^ j₂ * (u : PadicInt p)}) →
      ∀ (M : PadicInt p), M ≠ 0 →
        (‖M‖ = (p : ℝ) ^ (-((j₁ + j₂ : ℕ) : ℤ)) →
          normFiberMeas p D M S = 1 - (p : ENNReal)⁻¹) ∧
        (‖M‖ ≠ (p : ℝ) ^ (-((j₁ + j₂ : ℕ) : ℤ)) →
          normFiberMeas p D M S = 0)) := by
  have hD : D ∈ localFundDisc p := mem_localFundDisc_of_split hsplit
  obtain ⟨δ, hδ⟩ := (padicInt_one_add_pow_three_isSquare p).2.2.1 D hD hsplit
  have hδ_cast_sq : (δ.val : Padic p) ^ 2 = -(D : Padic p) := by
    have := congrArg (fun x : PadicInt p => (x : Padic p)) hδ
    simpa [sq] using this
  have hδ_ne : (δ.val : Padic p) ≠ 0 :=
    fun h => δ.ne_zero (PadicInt.ext h)
  obtain ⟨ω₁, ω₂, hsum, hprod, hdiff_unit, hω₁_cast, hω₂_cast⟩ :=
    split_exists_omega_roots hsplit δ hδ
  have hdiff_unit' : IsUnit (ω₁ - ω₂) := hdiff_unit
  obtain ⟨u, hu⟩ := hdiff_unit'
  let uinv : PadicInt p := (u⁻¹ : (PadicInt p)ˣ).val
  have hu_mul : (ω₁ - ω₂) * uinv = 1 := by
    rw [← hu]
    simp [uinv]
  have hu_mul_exp : (ω₁ - ω₂) * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) = 1 := hu_mul
  have hu_mul_p : ((ω₁ : Padic p) - (ω₂ : Padic p)) * (uinv : Padic p) = 1 := by
    simpa using congrArg (fun x : PadicInt p => (x : Padic p)) hu_mul_exp
  let Θ : localQuadAlg p D ≃ₐ[Padic p] Padic p × Padic p :=
    { toFun := fun z => (z.re + z.im * (δ.val : Padic p), z.re - z.im * (δ.val : Padic p))
      invFun := fun ab => ⟨(ab.1 + ab.2) / 2, (ab.1 - ab.2) / (2 * (δ.val : Padic p))⟩
      left_inv := fun z => by
        ext
        · dsimp only
          field_simp [hδ_ne]
          ring
        · dsimp only
          field_simp [hδ_ne]
          ring
      right_inv := fun ⟨a, b⟩ => by
        ext
        · dsimp only
          field_simp [hδ_ne]
          ring
        · dsimp only
          field_simp [hδ_ne]
          ring
      map_mul' := fun z₁ z₂ => by
        ext
        · change (z₁ * z₂).re + (z₁ * z₂).im * (δ.val : Padic p) =
            (z₁.re + z₁.im * (δ.val : Padic p)) * (z₂.re + z₂.im * (δ.val : Padic p))
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
          linear_combination -z₁.im * z₂.im * hδ_cast_sq
        · change (z₁ * z₂).re - (z₁ * z₂).im * (δ.val : Padic p) =
            (z₁.re - z₁.im * (δ.val : Padic p)) * (z₂.re - z₂.im * (δ.val : Padic p))
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
          linear_combination -z₁.im * z₂.im * hδ_cast_sq
      map_add' := fun z₁ z₂ => by
        ext <;> simp <;> ring
      commutes' := fun r => by
        ext <;> simp }
  have hcompat0 : ∀ z : localMaxOrder p D,
      Θ (localOrderToAlg p D z) =
        (((z.re + z.im * ω₁ : PadicInt p) : Padic p),
         ((z.re + z.im * ω₂ : PadicInt p) : Padic p)) := by
    intro z
    have hω_compat : Θ (localOmega p D) = ((ω₁ : Padic p), (ω₂ : Padic p)) := by
      ext
      · exact hω₁_cast.symm
      · exact hω₂_cast.symm
    rw [localOrderToAlg, map_add, map_mul, Θ.commutes, Θ.commutes, hω_compat]
    ext
    · change (z.re : Padic p) + (z.im : Padic p) * (ω₁ : Padic p) =
        ((z.re + z.im * ω₁ : PadicInt p) : Padic p)
      simp
    · change (z.re : Padic p) + (z.im : Padic p) * (ω₂ : Padic p) =
        ((z.re + z.im * ω₂ : PadicInt p) : Padic p)
      simp
  let θ₀ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p :=
    { toFun := fun z => (z.re + z.im * ω₁, z.re + z.im * ω₂)
      invFun := fun ab => ⟨(ab.2 * ω₁ - ab.1 * ω₂) * uinv, (ab.1 - ab.2) * uinv⟩
      left_inv := fun z => by
        ext
        · dsimp only
          have : ((z.re + z.im * ω₂) * ω₁ - (z.re + z.im * ω₁) * ω₂) * uinv =
              z.re * ((ω₁ - ω₂) * uinv) := by ring
          rw [this, hu_mul, mul_one]
        · dsimp only
          have : ((z.re + z.im * ω₁) - (z.re + z.im * ω₂)) * uinv =
              z.im * ((ω₁ - ω₂) * uinv) := by ring
          rw [this, hu_mul, mul_one]
      right_inv := fun ⟨a, b⟩ => by
        ext
        · dsimp only
          have : (b * ω₁ - a * ω₂) * uinv + (a - b) * uinv * ω₁ =
              a * ((ω₁ - ω₂) * uinv) := by ring
          rw [this, hu_mul, mul_one]
        · dsimp only
          have : (b * ω₁ - a * ω₂) * uinv + (a - b) * uinv * ω₂ =
              b * ((ω₁ - ω₂) * uinv) := by ring
          rw [this, hu_mul, mul_one]
      map_mul' := fun z₁ z₂ => by
        have c0 := hcompat0 (z₁ * z₂)
        have c1 := hcompat0 z₁
        have c2 := hcompat0 z₂
        have h1 : ((z₁ * z₂).re + (z₁ * z₂).im * ω₁ : PadicInt p) =
            (z₁.re + z₁.im * ω₁) * (z₂.re + z₂.im * ω₁) := by
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ← hsum, ← hprod]
          ring
        have h2 : ((z₁ * z₂).re + (z₁ * z₂).im * ω₂ : PadicInt p) =
            (z₁.re + z₁.im * ω₂) * (z₂.re + z₂.im * ω₂) := by
          simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ← hsum, ← hprod]
          ring
        have hkey : Θ (localOrderToAlg p D (z₁ * z₂)) =
            Θ (localOrderToAlg p D z₁) * Θ (localOrderToAlg p D z₂) := by
          rw [hcompat0 (z₁ * z₂), hcompat0 z₁, hcompat0 z₂]
          exact Prod.ext
            (by
              simp only [Prod.fst_mul]
              rw [← PadicInt.coe_mul]
              exact congrArg (fun t : PadicInt p => (t : Padic p)) h1)
            (by
              simp only [Prod.snd_mul]
              rw [← PadicInt.coe_mul]
              exact congrArg (fun t : PadicInt p => (t : Padic p)) h2)
        rw [hkey, c1, c2] at c0
        have cf := congrArg Prod.fst c0
        have cs := congrArg Prod.snd c0
        ext
        · first
          | (apply PadicInt.ext
             rw [Prod.fst_mul, PadicInt.coe_mul]
             exact cf.symm)
          | (simpa only [Prod.fst_mul, PadicInt.coe_mul] using cf.symm)
        · first
          | (apply PadicInt.ext
             rw [Prod.snd_mul, PadicInt.coe_mul]
             exact cs.symm)
          | (simpa only [Prod.snd_mul, PadicInt.coe_mul] using cs.symm)
      map_add' := fun z₁ z₂ => by
        ext <;> simp <;> ring
      commutes' := fun r => by
        ext <;> simp }
  -- Measure preservation for θ₀ and θ₀.symm via GL₂(ℤ_p)
  let A : Matrix (Fin 2) (Fin 2) (PadicInt p) := !![1, ω₁; 1, ω₂]
  let B : Matrix (Fin 2) (Fin 2) (PadicInt p) := !![-ω₂ * uinv, ω₁ * uinv; uinv, -uinv]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      first
        | (linear_combination hu_mul)
        | (linear_combination hu_mul_p)
        | (linear_combination hu_mul_exp)
    · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      first
        | (linear_combination hu_mul)
        | (linear_combination hu_mul_p)
        | (linear_combination hu_mul_exp)
  have hBA : B * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      first
        | (linear_combination hu_mul)
        | (linear_combination hu_mul_p)
        | (linear_combination hu_mul_exp)
    · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
      first
        | (linear_combination hu_mul)
        | (linear_combination hu_mul_p)
        | (linear_combination hu_mul_exp)
  let U : Matrix.GeneralLinearGroup (Fin 2) (PadicInt p) := ⟨A, B, hAB, hBA⟩
  have hmpA : MeasureTheory.MeasurePreserving (Matrix.mulVec A)
      (padicMeasPi p 2) (padicMeasPi p 2) :=
    (padicMeas_linear_image p 2 (by norm_num)).2.2.1 U
  have hmpB : MeasureTheory.MeasurePreserving (Matrix.mulVec B)
      (padicMeasPi p 2) (padicMeasPi p 2) :=
    (padicMeas_linear_image p 2 (by norm_num)).2.2.1 U⁻¹
  let e₁ := localOrderMeasEquiv p D
  have hmp_e₁ : MeasureTheory.MeasurePreserving e₁ (padicMeasPi p 2) (localOrderMeas p D) :=
    ⟨e₁.measurable, rfl⟩
  have hmp_e₁_symm : MeasureTheory.MeasurePreserving e₁.symm
      (localOrderMeas p D) (padicMeasPi p 2) :=
    hmp_e₁.symm e₁
  have hmp_e₂ := measurePreserving_finTwoArrow_padicMeas p
  have hmp_e₂_symm : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.finTwoArrow.symm : PadicInt p × PadicInt p → Fin 2 → PadicInt p)
      ((padicMeas p).prod (padicMeas p)) (padicMeasPi p 2) :=
    hmp_e₂.symm MeasurableEquiv.finTwoArrow
  have hθ₀_eq : (θ₀ : localMaxOrder p D → PadicInt p × PadicInt p) =
      ((MeasurableEquiv.finTwoArrow : (Fin 2 → PadicInt p) → PadicInt p × PadicInt p) ∘
        Matrix.mulVec A ∘ e₁.symm : localMaxOrder p D → PadicInt p × PadicInt p) := by
    funext z
    apply Prod.ext
    · first
      | (change z.re + z.im * ω₁ = (A.mulVec ![z.re, z.im]) 0
         simp [A, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two] <;> ring)
      | (change z.re + z.im * ω₁ = (A.mulVec ![z.re, z.im]) 0
         simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
      | (change z.re + z.im * ω₁ = (A.mulVec ![z.re, z.im]) 0
         simp [A, Matrix.mulVec, Fin.sum_univ_two] <;> ring)
      | (change z.re + z.im * ω₁ = (A.mulVec ![z.re, z.im]) 0
         simp [A, Matrix.mulVec] <;> ring)
    · first
      | (change z.re + z.im * ω₂ = (A.mulVec ![z.re, z.im]) 1
         simp [A, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two] <;> ring)
      | (change z.re + z.im * ω₂ = (A.mulVec ![z.re, z.im]) 1
         simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
      | (change z.re + z.im * ω₂ = (A.mulVec ![z.re, z.im]) 1
         simp [A, Matrix.mulVec, Fin.sum_univ_two] <;> ring)
      | (change z.re + z.im * ω₂ = (A.mulVec ![z.re, z.im]) 1
         simp [A, Matrix.mulVec] <;> ring)
  have hθ₀_symm_eq : (θ₀.symm : PadicInt p × PadicInt p → localMaxOrder p D) =
      (e₁ ∘ Matrix.mulVec B ∘
        (MeasurableEquiv.finTwoArrow.symm : PadicInt p × PadicInt p → Fin 2 → PadicInt p) :
          PadicInt p × PadicInt p → localMaxOrder p D) := by
    funext ⟨a, b⟩
    first
      | apply QuadraticAlgebra.ext
      | ext
    · first
      | (change (b * ω₁ - a * ω₂) * uinv = (B.mulVec ![a, b]) 0
         simp [B, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two] <;> ring)
      | (change (b * ω₁ - a * ω₂) * uinv = (B.mulVec ![a, b]) 0
         simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
      | (change (b * ω₁ - a * ω₂) * uinv = (B.mulVec ![a, b]) 0
         simp [B, Matrix.mulVec, Fin.sum_univ_two] <;> ring)
      | (change (b * ω₁ - a * ω₂) * uinv = (B.mulVec ![a, b]) 0
         simp [B, Matrix.mulVec] <;> ring)
    · first
      | (change (a - b) * uinv = (B.mulVec ![a, b]) 1
         simp [B, Matrix.mulVec, Matrix.dotProduct, Fin.sum_univ_two] <;> ring)
      | (change (a - b) * uinv = (B.mulVec ![a, b]) 1
         simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring)
      | (change (a - b) * uinv = (B.mulVec ![a, b]) 1
         simp [B, Matrix.mulVec, Fin.sum_univ_two] <;> ring)
      | (change (a - b) * uinv = (B.mulVec ![a, b]) 1
         simp [B, Matrix.mulVec] <;> ring)
  have hmp_θ₀ : MeasureTheory.MeasurePreserving
      (θ₀ : localMaxOrder p D → PadicInt p × PadicInt p)
      (localOrderMeas p D) ((padicMeas p).prod (padicMeas p)) := by
    rw [hθ₀_eq]
    exact hmp_e₂.comp (hmpA.comp hmp_e₁_symm)
  have hmp_θ₀_symm : MeasureTheory.MeasurePreserving
      (θ₀.symm : PadicInt p × PadicInt p → localMaxOrder p D)
      ((padicMeas p).prod (padicMeas p)) (localOrderMeas p D) := by
    rw [hθ₀_symm_eq]
    exact hmp_e₁.comp (hmpB.comp hmp_e₂_symm)
  -- Algebraic compatibilities for Θ and θ₀
  have hΘ_conj : ∀ z : localQuadAlg p D, Θ (localQuadConj z) = ((Θ z).2, (Θ z).1) := by
    intro z
    ext
    · change z.re + -z.im * (δ.val : Padic p) = z.re - z.im * (δ.val : Padic p)
      ring
    · change z.re - -z.im * (δ.val : Padic p) = z.re + z.im * (δ.val : Padic p)
      ring
  have hΘ_norm : ∀ z : localQuadAlg p D, localQuadNorm z = (Θ z).1 * (Θ z).2 := by
    intro z
    change z.re ^ 2 + (D : Padic p) * z.im ^ 2 =
      (z.re + z.im * (δ.val : Padic p)) * (z.re - z.im * (δ.val : Padic p))
    linear_combination z.im ^ 2 * hδ_cast_sq
  have hcompat : ∀ z : localMaxOrder p D,
      Θ (localOrderToAlg p D z) = (((θ₀ z).1 : Padic p), ((θ₀ z).2 : Padic p)) := by
    intro z
    have hω_compat : Θ (localOmega p D) = ((ω₁ : Padic p), (ω₂ : Padic p)) := by
      ext
      · exact hω₁_cast.symm
      · exact hω₂_cast.symm
    rw [localOrderToAlg, map_add, map_mul, Θ.commutes, Θ.commutes, hω_compat]
    ext
    · change (z.re : Padic p) + (z.im : Padic p) * (ω₁ : Padic p) =
        ((z.re + z.im * ω₁ : PadicInt p) : Padic p)
      simp
    · change (z.re : Padic p) + (z.im : Padic p) * (ω₂ : Padic p) =
        ((z.re + z.im * ω₂ : PadicInt p) : Padic p)
      simp
  have hθ₀_norm_alg : ∀ z : localMaxOrder p D,
      localQuadNorm (localOrderToAlg p D z) =
        ((θ₀ z).1 : Padic p) * ((θ₀ z).2 : Padic p) := by
    intro z
    rw [hΘ_norm, hcompat]
  have hθ₀_star : ∀ z : localMaxOrder p D,
      (θ₀ (star z) : PadicInt p × PadicInt p) = ((θ₀ z).2, (θ₀ z).1) := by
    intro z
    apply Prod.ext
    · change (star z).re + (star z).im * ω₁ = z.re + z.im * ω₂
      first
        | (rw [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, ← hsum]
           ring)
        | (simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
           rw [← hsum]
           ring)
        | (have hre : (star z).re = z.re + z.im * localOrderTraceCoeff p D := by
             first
               | rfl
               | exact QuadraticAlgebra.re_star z
               | simp [QuadraticAlgebra.re_star]
           have him : (star z).im = -z.im := by
             first
               | rfl
               | exact QuadraticAlgebra.im_star z
               | simp [QuadraticAlgebra.im_star]
           rw [hre, him]
           linear_combination -z.im * hsum)
        | (have hre : (star z).re = z.re + z.im * localOrderTraceCoeff p D := by
             first
               | rfl
               | exact QuadraticAlgebra.re_star z
               | simp [QuadraticAlgebra.re_star]
           have him : (star z).im = -z.im := by
             first
               | rfl
               | exact QuadraticAlgebra.im_star z
               | simp [QuadraticAlgebra.im_star]
           rw [hre, him, ← hsum]
           ring)
        | (simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, ← hsum] <;> ring)
    · change (star z).re + (star z).im * ω₂ = z.re + z.im * ω₁
      first
        | (rw [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, ← hsum]
           ring)
        | (simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
           rw [← hsum]
           ring)
        | (have hre : (star z).re = z.re + z.im * localOrderTraceCoeff p D := by
             first
               | rfl
               | exact QuadraticAlgebra.re_star z
               | simp [QuadraticAlgebra.re_star]
           have him : (star z).im = -z.im := by
             first
               | rfl
               | exact QuadraticAlgebra.im_star z
               | simp [QuadraticAlgebra.im_star]
           rw [hre, him]
           linear_combination -z.im * hsum)
        | (have hre : (star z).re = z.re + z.im * localOrderTraceCoeff p D := by
             first
               | rfl
               | exact QuadraticAlgebra.re_star z
               | simp [QuadraticAlgebra.re_star]
           have him : (star z).im = -z.im := by
             first
               | rfl
               | exact QuadraticAlgebra.im_star z
               | simp [QuadraticAlgebra.im_star]
           rw [hre, him, ← hsum]
           ring)
        | (simp [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, ← hsum] <;> ring)
  have hθ₀_qnorm : ∀ z : localMaxOrder p D,
      QuadraticAlgebra.norm z = (θ₀ z).1 * (θ₀ z).2 := by
    intro z
    change QuadraticAlgebra.norm z = (z.re + z.im * ω₁) * (z.re + z.im * ω₂)
    simp only [QuadraticAlgebra.norm, MonoidHom.coe_mk, OneHom.coe_mk, ← hsum, ← hprod]
    ring
  have hθ₀_p : (θ₀ : localMaxOrder p D → PadicInt p × PadicInt p) ''
      {z : localMaxOrder p D | (p : localMaxOrder p D) ∣ z} =
      Set.prod {a : PadicInt p | (p : PadicInt p) ∣ a}
        {b : PadicInt p | (p : PadicInt p) ∣ b} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨z, ⟨w, rfl⟩, hzw⟩
      rw [map_mul, map_natCast] at hzw
      refine ⟨⟨(θ₀ w).1, ?_⟩, ⟨(θ₀ w).2, ?_⟩⟩
      · simpa using (congrArg Prod.fst hzw).symm
      · simpa using (congrArg Prod.snd hzw).symm
    · rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
      refine ⟨(p : localMaxOrder p D) * θ₀.symm (a', b'), ⟨θ₀.symm (a', b'), rfl⟩, ?_⟩
      rw [map_mul, map_natCast, AlgEquiv.apply_symm_apply]
      ext <;> simp
  have hθ₀_unit : IsUnit ((θ₀ (⟨0, 1⟩ : localMaxOrder p D)).1 -
      (θ₀ (⟨0, 1⟩ : localMaxOrder p D)).2) := by
    simpa [θ₀] using hdiff_unit
  refine ⟨⟨θ₀, Θ, hmp_θ₀, hmp_θ₀_symm, hθ₀_star, hθ₀_norm_alg, hθ₀_p,
      hcompat, hΘ_conj, hΘ_norm, hθ₀_unit⟩, ?_⟩
  -- Part (2): first prove for θ₀ and arbitrary (j₁, j₂)
  have hpart2_θ₀ : ∀ (j₁ j₂ : ℕ) (M : PadicInt p), M ≠ 0 →
      let S := (θ₀ : localMaxOrder p D → PadicInt p × PadicInt p) ⁻¹'
        (padicUnitShell p j₁ ×ˢ padicUnitShell p j₂)
      (‖M‖ = (p : ℝ) ^ (-((j₁ + j₂ : ℕ) : ℤ)) →
        normFiberMeas p D M S = 1 - (p : ENNReal)⁻¹) ∧
      (‖M‖ ≠ (p : ℝ) ^ (-((j₁ + j₂ : ℕ) : ℤ)) →
        normFiberMeas p D M S = 0) := by
    intro j₁ j₂ M hM S
    set m : ℕ := j₁ + j₂
    constructor
    · intro hM_norm
      have hS_pre_eq : (localOrderEquiv p D) ⁻¹' S =
          (fun v : Fin 2 → PadicInt p => (v 0 + v 1 * ω₁, v 0 + v 1 * ω₂)) ⁻¹'
            (padicUnitShell p j₁ ×ˢ padicUnitShell p j₂) := by
        ext v
        rfl
      have hf_cont : Continuous
          (fun v : Fin 2 → PadicInt p => (v 0 + v 1 * ω₁, v 0 + v 1 * ω₂)) := by
        fun_prop
      have hS_open : IsOpen ((localOrderEquiv p D) ⁻¹' S) := by
        rw [hS_pre_eq]
        exact (padicUnitShell_isOpen.prod padicUnitShell_isOpen).preimage hf_cont
      have hS_compact : IsCompact ((localOrderEquiv p D) ⁻¹' S) := by
        rw [hS_pre_eq]
        exact ((padicUnitShell_isClosed.prod padicUnitShell_isClosed).preimage hf_cont).isCompact
      have hS_zeta : ∀ ζ : (localMaxOrder p D)ˣ,
          (fun α : localMaxOrder p D => (ζ : localMaxOrder p D) * α) '' S = S := by
        intro ζ
        have hζ1 : IsUnit (θ₀ ζ.val).1 := by
          refine ⟨⟨(θ₀ ζ.val).1, (θ₀ ζ.inv).1, ?_, ?_⟩, rfl⟩
          · rw [← Prod.fst_mul, ← map_mul, ζ.val_inv, map_one, Prod.fst_one]
          · rw [← Prod.fst_mul, ← map_mul, ζ.inv_val, map_one, Prod.fst_one]
        have hζ2 : IsUnit (θ₀ ζ.val).2 := by
          refine ⟨⟨(θ₀ ζ.val).2, (θ₀ ζ.inv).2, ?_, ?_⟩, rfl⟩
          · rw [← Prod.snd_mul, ← map_mul, ζ.val_inv, map_one, Prod.snd_one]
          · rw [← Prod.snd_mul, ← map_mul, ζ.inv_val, map_one, Prod.snd_one]
        obtain ⟨v₁, hv₁⟩ := hζ1
        obtain ⟨v₂, hv₂⟩ := hζ2
        ext β
        constructor
        · rintro ⟨α, ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩, rfl⟩
          refine ⟨⟨v₁ * u₁, ?_⟩, ⟨v₂ * u₂, ?_⟩⟩
          · change (θ₀ (ζ.val * α)).1 = (p : PadicInt p) ^ j₁ * (v₁ * u₁ : (PadicInt p)ˣ).val
            rw [map_mul, Prod.fst_mul, ← hv₁, hu₁]
            simp only [Units.val_mul]
            ring
          · change (θ₀ (ζ.val * α)).2 = (p : PadicInt p) ^ j₂ * (v₂ * u₂ : (PadicInt p)ˣ).val
            rw [map_mul, Prod.snd_mul, ← hv₂, hu₂]
            simp only [Units.val_mul]
            ring
        · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
          refine ⟨ζ.inv * β, ?_, by dsimp only; rw [← mul_assoc, ζ.val_inv, one_mul]⟩
          have hinv1 : (θ₀ ζ.inv).1 = (v₁⁻¹ : (PadicInt p)ˣ).val := by
            apply mul_left_cancel₀ v₁.ne_zero
            rw [hv₁, ← Prod.fst_mul, ← map_mul, ζ.val_inv, map_one, Prod.fst_one]
            symm
            rw [← hv₁]
            simp
          have hinv2 : (θ₀ ζ.inv).2 = (v₂⁻¹ : (PadicInt p)ˣ).val := by
            apply mul_left_cancel₀ v₂.ne_zero
            rw [hv₂, ← Prod.snd_mul, ← map_mul, ζ.val_inv, map_one, Prod.snd_one]
            symm
            rw [← hv₂]
            simp
          refine ⟨⟨v₁⁻¹ * u₁, ?_⟩, ⟨v₂⁻¹ * u₂, ?_⟩⟩
          · rw [map_mul, Prod.fst_mul, hinv1, hu₁]
            simp only [Units.val_mul]
            ring
          · rw [map_mul, Prod.snd_mul, hinv2, hu₂]
            simp only [Units.val_mul]
            ring
      have hS_unit : ∀ w : (PadicInt p)ˣ,
          (fun α : localMaxOrder p D => (w : PadicInt p) • α) '' S = S := by
        intro w
        let ζ : (localMaxOrder p D)ˣ :=
          Units.map (algebraMap (PadicInt p) (localMaxOrder p D)).toMonoidHom w
        convert hS_zeta ζ using 2
        exact Algebra.smul_def w.val _
      have hgen := normFiberMeas_eq_congruence p D hD S hS_compact hS_open hS_unit
      let E : Set (PadicInt p) := padicUnitShell p m
      have hE_meas : MeasurableSet E := padicUnitShell_isOpen.measurableSet
      have hE_zero : (0 : PadicInt p) ∉ E := padicUnitShell_zero_notMem
      have hM_mem : M ∈ E := (norm_eq_zpow_iff_mem_padicUnitShell M).mp hM_norm
      obtain ⟨uM, huM⟩ := hM_mem
      have hconst : ∀ M' ∈ E, normFiberMeas p D M' S = normFiberMeas p D M S := by
        rintro M' ⟨u', hu'⟩
        let v : (PadicInt p)ˣ := u' * uM⁻¹
        let ζ : (localMaxOrder p D)ˣ :=
          { val := θ₀.symm (v.val, 1)
            inv := θ₀.symm (v.inv, 1)
            val_inv := by
              rw [← map_mul]
              have : ((v.val, (1 : PadicInt p)) * (v.inv, 1) : PadicInt p × PadicInt p) = 1 := by
                ext
                · first
                  | exact v.val_inv
                  | exact congrArg (fun x : PadicInt p => (x : Padic p)) v.val_inv
                · first
                  | exact mul_one 1
                  | exact_mod_cast mul_one 1
              rw [this, map_one]
            inv_val := by
              rw [← map_mul]
              have : ((v.inv, (1 : PadicInt p)) * (v.val, 1) : PadicInt p × PadicInt p) = 1 := by
                ext
                · first
                  | exact v.inv_val
                  | exact congrArg (fun x : PadicInt p => (x : Padic p)) v.inv_val
                · first
                  | exact mul_one 1
                  | exact_mod_cast mul_one 1
              rw [this, map_one] }
        have hNζ : QuadraticAlgebra.norm ζ.val = v.val := by
          rw [hθ₀_qnorm]
          change (θ₀ (θ₀.symm (v.val, 1))).1 * (θ₀ (θ₀.symm (v.val, 1))).2 = v.val
          rw [AlgEquiv.apply_symm_apply, mul_one]
        have hM'_eq : M' = QuadraticAlgebra.norm ζ.val * M := by
          rw [hNζ, hu', huM]
          have hvu : (v : PadicInt p) * uM.val = u'.val := by
            simp [v, ← Units.val_mul]
          calc
            (p : PadicInt p) ^ m * u'.val = (p : PadicInt p) ^ m * (v.val * uM.val) := by
              rw [hvu]
            _ = v.val * ((p : PadicInt p) ^ m * uM.val) := by ring
        rw [hM'_eq]
        exact hgen.2.2.1 ζ (hS_zeta ζ) M hM
      have hintegral := hgen.1 E hE_meas hE_zero
      have hset_eq : {α₁ ∈ S | QuadraticAlgebra.norm α₁ ∈ E} = S := by
        ext α
        simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
        rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
        refine ⟨u₁ * u₂, ?_⟩
        rw [hθ₀_qnorm, hu₁, hu₂, pow_add]
        simp only [Units.val_mul]
        ring
      rw [hset_eq] at hintegral
      have hrhs : MeasureTheory.lintegral ((padicMeas p).restrict E)
          (fun M' : PadicInt p => normFiberMeas p D M' S) =
          normFiberMeas p D M S * padicMeas p E := by
        rw [MeasureTheory.setLIntegral_congr_fun hE_meas (fun M' hM' => hconst M' hM'),
          MeasureTheory.setLIntegral_const]
      rw [hrhs] at hintegral
      have hS_meas : localOrderMeas p D S = (1 - (p : ENNReal)⁻¹) * padicMeas p E := by
        have hprod_meas : MeasurableSet (padicUnitShell p j₁ ×ˢ padicUnitShell p j₂) :=
          padicUnitShell_isOpen.measurableSet.prod padicUnitShell_isOpen.measurableSet
        change localOrderMeas p D ((θ₀ : localMaxOrder p D → PadicInt p × PadicInt p) ⁻¹'
            (padicUnitShell p j₁ ×ˢ padicUnitShell p j₂)) = _
        rw [hmp_θ₀.measure_preimage hprod_meas.nullMeasurableSet,
          MeasureTheory.Measure.prod_prod, padicMeas_padicUnitShell, padicMeas_padicUnitShell]
        change (((p : ENNReal) ^ j₁)⁻¹ * (1 - (p : ENNReal)⁻¹)) *
            (((p : ENNReal) ^ j₂)⁻¹ * (1 - (p : ENNReal)⁻¹)) =
          (1 - (p : ENNReal)⁻¹) * padicMeas p (padicUnitShell p m)
        rw [padicMeas_padicUnitShell]
        have hprime : p.Prime := Fact.out
        have hp_ne0 : (p : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
        have hp_netop : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
        have hpow : ((p : ENNReal) ^ m)⁻¹ =
            ((p : ENNReal) ^ j₁)⁻¹ * ((p : ENNReal) ^ j₂)⁻¹ := by
          change ((p : ENNReal) ^ (j₁ + j₂))⁻¹ = _
          rw [pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero j₁ hp_ne0))
            (Or.inl (ENNReal.pow_ne_top hp_netop))]
        rw [hpow]
        ring
      rw [hS_meas] at hintegral
      have hE_ne0 : padicMeas p E ≠ 0 := by
        change padicMeas p (padicUnitShell p m) ≠ 0
        rw [padicMeas_padicUnitShell]
        refine mul_ne_zero ?_ ?_
        · exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top p))
        · have hprime : p.Prime := Fact.out
          have h1lt : (1 : ENNReal) < (p : ENNReal) := by
            exact_mod_cast hprime.one_lt
          have hinvlt : (p : ENNReal)⁻¹ < 1 := ENNReal.inv_lt_one.mpr h1lt
          exact (tsub_pos_iff_lt.mpr hinvlt).ne'
      have hE_netop : padicMeas p E ≠ ⊤ := MeasureTheory.measure_ne_top (padicMeas p) E
      exact ((ENNReal.mul_left_inj hE_ne0 hE_netop).mp hintegral).symm
    · intro hM_ne
      unfold normFiberMeas
      have hfalse : ∀ (y₁ x₁ : PadicInt p),
          ¬ (localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
            (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S ∧
            localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p)) := by
        rintro y₁ x₁ ⟨_, ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩, hnorm⟩
        rw [hθ₀_norm_alg] at hnorm
        have hMeq : M = (p : PadicInt p) ^ m * (u₁ * u₂ : (PadicInt p)ˣ).val := by
          apply PadicInt.ext
          rw [← hnorm, hu₁, hu₂, pow_add]
          simp only [Units.val_mul, PadicInt.coe_mul, PadicInt.coe_pow]
          ring
        exact hM_ne ((norm_eq_zpow_iff_mem_padicUnitShell M).mpr ⟨u₁ * u₂, hMeq⟩)
      simp only [hfalse, ↓reduceIte, tsum_zero, MeasureTheory.lintegral_zero]
  -- Deduce Part (2) for any θ by uniqueness up to coordinate swap
  intro θ j₁ j₂ S hS M hM
  rcases algEquiv_prod_eq_or_swap θ₀ θ with hθ_eq | hθ_eq
  · have hSeq : S = (θ₀ : localMaxOrder p D → PadicInt p × PadicInt p) ⁻¹'
        (padicUnitShell p j₁ ×ˢ padicUnitShell p j₂) := by
      rw [hS]
      ext z
      change θ z ∈ Set.prod (padicUnitShell p j₁) (padicUnitShell p j₂) ↔
        θ₀ z ∈ Set.prod (padicUnitShell p j₁) (padicUnitShell p j₂)
      rw [hθ_eq z]
    rw [hSeq]
    exact hpart2_θ₀ j₁ j₂ M hM
  · have hSeq : S = (θ₀ : localMaxOrder p D → PadicInt p × PadicInt p) ⁻¹'
        (padicUnitShell p j₂ ×ˢ padicUnitShell p j₁) := by
      rw [hS]
      ext z
      change (θ z).1 ∈ padicUnitShell p j₁ ∧ (θ z).2 ∈ padicUnitShell p j₂ ↔
        (θ₀ z).1 ∈ padicUnitShell p j₂ ∧ (θ₀ z).2 ∈ padicUnitShell p j₁
      rw [hθ_eq z]
      exact and_comm
    rw [hSeq, add_comm j₁ j₂]
    exact hpart2_θ₀ j₂ j₁ M hM

end Cl3DhN2Lattice
end
