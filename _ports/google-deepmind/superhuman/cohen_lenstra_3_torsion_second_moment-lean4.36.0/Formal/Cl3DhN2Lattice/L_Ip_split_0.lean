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
import Formal.Cl3DhN2Lattice.L_norm_fiber_b
import Formal.Cl3DhN2Lattice.L_sigma_fiber_bij
import Formal.Cl3DhN2Lattice.L_sigma_integral_red
import Formal.Cl3DhN2Lattice.D_syzygy

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def padicShell (p : ℕ) [Fact p.Prime] (r : ℕ) : Set (PadicInt p) :=
  Set.range (fun u : (PadicInt p)ˣ => (p : PadicInt p) ^ r * (u : PadicInt p))

private def padicBall (p : ℕ) [Fact p.Prime] (r : ℕ) : Set (PadicInt p) :=
  {x : PadicInt p | (p : PadicInt p) ^ r ∣ x}

private lemma norm_padic_pow_mul_unit (p : ℕ) [Fact p.Prime] (r : ℕ) (u : (PadicInt p)ˣ) :
    ‖(p : PadicInt p) ^ r * (u : PadicInt p)‖ = ((p : ℝ)⁻¹) ^ r := by
  have hu : ‖(u : PadicInt p)‖ = 1 := PadicInt.isUnit_iff.mp u.isUnit
  rw [norm_mul, norm_pow, PadicInt.norm_p, hu, mul_one]

private lemma norm_padic_pow_mul_unit_zpow (p : ℕ) [Fact p.Prime] (r : ℕ) (u : (PadicInt p)ˣ) :
    ‖(p : PadicInt p) ^ r * (u : PadicInt p)‖ = (p : ℝ) ^ (-(r : ℤ)) := by
  rw [norm_padic_pow_mul_unit, zpow_neg, zpow_natCast, inv_pow]

private lemma padic_pow_mul_unit_ne_zero (p : ℕ) [Fact p.Prime] (r : ℕ) (u : (PadicInt p)ˣ) :
    (p : PadicInt p) ^ r * (u : PadicInt p) ≠ 0 := by
  intro h
  have hnorm : ‖(p : PadicInt p) ^ r * (u : PadicInt p)‖ = 0 := by rw [h, norm_zero]
  rw [norm_padic_pow_mul_unit] at hnorm
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact (pow_pos (inv_pos.mpr hp) r).ne' hnorm

private lemma padic_not_isUnit_p (p : ℕ) [Fact p.Prime] : ¬ IsUnit (p : PadicInt p) := by
  intro h
  have hnorm : ‖(p : PadicInt p)‖ = 1 := PadicInt.isUnit_iff.mp h
  rw [PadicInt.norm_p] at hnorm
  have hp : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  linarith

private lemma padic_exists_pow_mul_unit {p : ℕ} [Fact p.Prime] {x : PadicInt p} (hx : x ≠ 0) :
    ∃ (r : ℕ) (u : (PadicInt p)ˣ), x = (p : PadicInt p) ^ r * (u : PadicInt p) := by
  refine ⟨x.valuation, PadicInt.unitCoeff hx, ?_⟩
  have hspec := PadicInt.unitCoeff_spec hx
  simpa [mul_comm] using hspec

private lemma padic_inv_pow_le_iff (p : ℕ) [Fact p.Prime] {r s : ℕ} :
    ((p : ℝ)⁻¹) ^ s ≤ ((p : ℝ)⁻¹) ^ r ↔ r ≤ s := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rw [inv_pow, inv_pow, inv_le_inv₀ (pow_pos hp0 s) (pow_pos hp0 r)]
  exact pow_le_pow_iff_right₀ hp1

private lemma padic_pow_mul_unit_eq_exp {p : ℕ} [Fact p.Prime] {r s : ℕ}
    {u v : (PadicInt p)ˣ}
    (h : (p : PadicInt p) ^ r * (u : PadicInt p) = (p : PadicInt p) ^ s * (v : PadicInt p)) :
    r = s := by
  have hnorm := congrArg norm h
  rw [norm_padic_pow_mul_unit, norm_padic_pow_mul_unit] at hnorm
  exact le_antisymm ((padic_inv_pow_le_iff p).mp hnorm.ge) ((padic_inv_pow_le_iff p).mp hnorm.le)

private lemma padic_pow_mul_unit_dvd_iff {p : ℕ} [Fact p.Prime] {r s : ℕ}
    (u v : (PadicInt p)ˣ) :
    ((p : PadicInt p) ^ r * (u : PadicInt p)) ∣ ((p : PadicInt p) ^ s * (v : PadicInt p)) ↔
      r ≤ s := by
  constructor
  · rintro ⟨c, hc⟩
    have hnorm := congrArg norm hc
    rw [norm_padic_pow_mul_unit, norm_mul, norm_padic_pow_mul_unit] at hnorm
    have hle : ((p : ℝ)⁻¹) ^ s ≤ ((p : ℝ)⁻¹) ^ r := by
      calc ((p : ℝ)⁻¹) ^ s = ((p : ℝ)⁻¹) ^ r * ‖c‖ := hnorm
        _ ≤ ((p : ℝ)⁻¹) ^ r * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ r := mul_one _
    exact (padic_inv_pow_le_iff p).mp hle
  · intro hrs
    refine ⟨(p : PadicInt p) ^ (s - r) * ((u⁻¹ * v : (PadicInt p)ˣ) : PadicInt p), ?_⟩
    have hpow : (p : PadicInt p) ^ r * (p : PadicInt p) ^ (s - r) = (p : PadicInt p) ^ s := by
      rw [← pow_add, Nat.add_sub_of_le hrs]
    calc (p : PadicInt p) ^ s * (v : PadicInt p)
        = (p : PadicInt p) ^ r * (p : PadicInt p) ^ (s - r) *
            ((u : PadicInt p) * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * (v : PadicInt p)) := by
          rw [hpow, Units.mul_inv, one_mul]
      _ = (p : PadicInt p) ^ r * (u : PadicInt p) *
            ((p : PadicInt p) ^ (s - r) * ((u⁻¹ * v : (PadicInt p)ˣ) : PadicInt p)) := by
          simp only [Units.val_mul]
          ring

private lemma padic_p_dvd_pow_mul_unit_iff {p : ℕ} [Fact p.Prime] {r : ℕ}
    (u : (PadicInt p)ˣ) :
    (p : PadicInt p) ∣ ((p : PadicInt p) ^ r * (u : PadicInt p)) ↔ 1 ≤ r := by
  have h := padic_pow_mul_unit_dvd_iff (p := p) (r := 1) (s := r) 1 u
  simpa using h

private lemma padic_not_dvd_iff_mem_shell_zero {p : ℕ} [Fact p.Prime] {x : PadicInt p} :
    ¬ ((p : PadicInt p) ∣ x) ↔ x ∈ padicShell p 0 := by
  constructor
  · intro hnd
    have hx : x ≠ 0 := by
      rintro rfl
      exact hnd (dvd_zero _)
    rcases padic_exists_pow_mul_unit hx with ⟨r, u, rfl⟩
    have hr : r = 0 := by
      by_contra h0
      exact hnd ((padic_p_dvd_pow_mul_unit_iff u).mpr (Nat.one_le_iff_ne_zero.mpr h0))
    subst hr
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩ hdvd
    have h1 : 1 ≤ 0 := (padic_p_dvd_pow_mul_unit_iff u).mp hdvd
    omega

private lemma padicBall_eq_closedBall (p : ℕ) [Fact p.Prime] (r : ℕ) :
    padicBall p r = Metric.closedBall (0 : PadicInt p) (((p : ℝ)⁻¹) ^ r) := by
  ext x
  simp only [padicBall, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨c, rfl⟩
    rw [norm_mul, norm_pow, PadicInt.norm_p]
    calc ((p : ℝ)⁻¹) ^ r * ‖c‖ ≤ ((p : ℝ)⁻¹) ^ r * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one c) (by positivity)
      _ = ((p : ℝ)⁻¹) ^ r := mul_one _
  · intro hle
    by_cases hx : x = 0
    · subst hx; exact dvd_zero _
    · rcases padic_exists_pow_mul_unit hx with ⟨s, u, rfl⟩
      rw [norm_padic_pow_mul_unit] at hle
      have hrs : r ≤ s := (padic_inv_pow_le_iff p).mp hle
      have h := (padic_pow_mul_unit_dvd_iff (p := p) (r := r) (s := s) 1 u).mpr hrs
      simpa using h

private lemma measurableSet_padicBall (p : ℕ) [Fact p.Prime] (r : ℕ) :
    MeasurableSet (padicBall p r) := by
  rw [padicBall_eq_closedBall]
  exact Metric.isClosed_closedBall.measurableSet

private lemma padicShell_eq_diff (p : ℕ) [Fact p.Prime] (r : ℕ) :
    padicShell p r = padicBall p r \ padicBall p (r + 1) := by
  ext x
  simp only [padicShell, Set.mem_range, Set.mem_sdiff, padicBall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨(u : PadicInt p), rfl⟩, ?_⟩
    intro hdvd
    have h : (p : PadicInt p) ^ (r + 1) * ((1 : (PadicInt p)ˣ) : PadicInt p) ∣
        (p : PadicInt p) ^ r * (u : PadicInt p) := by simpa using hdvd
    have hle : r + 1 ≤ r := (padic_pow_mul_unit_dvd_iff 1 u).mp h
    omega
  · rintro ⟨h1, h2⟩
    have hx : x ≠ 0 := by
      rintro rfl; exact h2 (dvd_zero _)
    rcases padic_exists_pow_mul_unit hx with ⟨s, u, rfl⟩
    have h1' : r ≤ s :=
      (padic_pow_mul_unit_dvd_iff (p := p) (r := r) (s := s) 1 u).mp (by simpa using h1)
    have h2' : ¬ (r + 1 ≤ s) := fun h => h2 (by
      simpa using (padic_pow_mul_unit_dvd_iff (p := p) (r := r + 1) (s := s) 1 u).mpr h)
    have hrs : s = r := by omega
    subst hrs
    exact ⟨u, rfl⟩

private lemma measurableSet_padicShell (p : ℕ) [Fact p.Prime] (r : ℕ) :
    MeasurableSet (padicShell p r) := by
  rw [padicShell_eq_diff]
  exact (measurableSet_padicBall p r).diff (measurableSet_padicBall p (r + 1))

private lemma padicShell_disjoint (p : ℕ) [Fact p.Prime] {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (padicShell p r) (padicShell p s) := by
  rw [Set.disjoint_left]
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  exact hrs (padic_pow_mul_unit_eq_exp hv.symm)

private lemma padicMeas_padicShell (p : ℕ) [Fact p.Prime] (r : ℕ) :
    padicMeas p (padicShell p r) = ((p : ENNReal) ^ r)⁻¹ * (1 - (p : ENNReal)⁻¹) :=
  (padicMeas_linear_image p 1 le_rfl).1.2 r

private lemma padicMeas_padicBall_one (p : ℕ) [Fact p.Prime] :
    padicMeas p (padicBall p 1) = (p : ENNReal)⁻¹ := by
  have hcomp : (padicBall p 1)ᶜ = padicShell p 0 := by
    rw [padicShell_eq_diff]
    ext x
    simp [padicBall]
  have hsum : padicMeas p (padicBall p 1) + padicMeas p (padicBall p 1)ᶜ = 1 := by
    rw [MeasureTheory.measure_add_measure_compl (measurableSet_padicBall p 1),
      MeasureTheory.measure_univ]
  rw [hcomp, padicMeas_padicShell p 0, pow_zero, inv_one, one_mul] at hsum
  have hle : (p : ENNReal)⁻¹ ≤ 1 := by
    have hp1 : (1 : ENNReal) ≤ (p : ENNReal) := by
      exact_mod_cast (Fact.out : p.Prime).one_le
    exact ENNReal.inv_le_one.mpr hp1
  have hadd : (p : ENNReal)⁻¹ + (1 - (p : ENNReal)⁻¹) = 1 := add_tsub_cancel_of_le hle
  have hne : (1 - (p : ENNReal)⁻¹ : ENNReal) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  exact (ENNReal.add_left_inj hne).mp (hsum.trans hadd.symm)

private lemma isUnit_localY0_zero (p : ℕ) [Fact p.Prime] : IsUnit (localY0 p 0) := by
  unfold localY0
  split_ifs with hp2
  · simp
  · rw [pow_zero, mul_one]
    have hp : p.Prime := Fact.out
    have hndvd : ¬ (p ∣ 2) := by
      intro h
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
      have hge : 2 ≤ p := hp.two_le
      omega
    have hcop_nat : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr hndvd
    have hcop_int : IsCoprime (p : ℤ) (2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_nat
    rcases hcop_int with ⟨a, b, hab⟩
    have h2_unit : IsUnit (2 : PadicInt p) := by
      by_contra hnu
      have h2_dvd : (p : PadicInt p) ∣ (2 : PadicInt p) := by
        by_contra hnd
        rcases padic_not_dvd_iff_mem_shell_zero.mp hnd with ⟨u, hu⟩
        dsimp only at hu
        rw [pow_zero, one_mul] at hu
        exact hnu (hu ▸ u.isUnit)
      have hab' : (a : PadicInt p) * (p : PadicInt p) + (b : PadicInt p) * 2 = 1 := by
        exact_mod_cast hab
      have h1 : (p : PadicInt p) ∣ 1 := by
        rw [← hab']
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h2_dvd _)
      exact padic_not_isUnit_p p (isUnit_of_dvd_one h1)
    rcases h2_unit with ⟨u, hu⟩
    rw [← hu, Ring.inverse_unit]
    exact u⁻¹.isUnit

private lemma localOrderConj_eq_star (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (z : localMaxOrder p D) : localOrderConj p D z = star z := by
  ext <;> simp [localOrderConj]

private lemma localOrderNorm_eq_mul_theta {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p)
    (hstar : ∀ z : localMaxOrder p D, θ (star z) = ((θ z).2, (θ z).1))
    (z : localMaxOrder p D) :
    localOrderNorm p D z = (θ z).1 * (θ z).2 := by
  have h1r : (1 : localMaxOrder p D).re = 1 := rfl
  have h1i : (1 : localMaxOrder p D).im = 0 := rfl
  have hmul : z * localOrderConj p D z =
      algebraMap (PadicInt p) (localMaxOrder p D) (localOrderNorm p D z) := by
    ext <;>
      simp [localOrderConj, localOrderNorm, Algebra.algebraMap_eq_smul_one, h1r, h1i] <;>
      ring
  have h1 := congrArg (fun w => (θ w).1) hmul
  rw [map_mul, localOrderConj_eq_star, hstar, θ.commutes] at h1
  simpa using h1.symm

private lemma normFiberMeas_congr_set {p : ℕ} [Fact p.Prime] {D M : PadicInt p}
    {S₁ S₂ : Set (localMaxOrder p D)}
    (h : ∀ α : localMaxOrder p D,
      localQuadNorm (localOrderToAlg p D α) = (M : Padic p) → (α ∈ S₁ ↔ α ∈ S₂)) :
    normFiberMeas p D M S₁ = normFiberMeas p D M S₂ := by
  unfold normFiberMeas
  congr 1; funext y₁
  congr 1; funext x₁
  dsimp only
  by_cases hN : localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p)
  · have hiff : (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S₁ ↔ (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S₂ :=
      h ⟨x₁, y₁⟩ hN
    by_cases h1 : localQuadTrace (localOrderToAlg p D ⟨x₁, y₁⟩) ≠ 0 ∧
        (⟨x₁, y₁⟩ : localMaxOrder p D) ∈ S₁ ∧
        localQuadNorm (localOrderToAlg p D ⟨x₁, y₁⟩) = (M : Padic p)
    · rw [if_pos h1, if_pos ⟨h1.1, hiff.mp h1.2.1, h1.2.2⟩]
    · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, hiff.mpr h2.2.1, h2.2.2⟩)]
  · rw [if_neg (fun hc => hN hc.2.2), if_neg (fun hc => hN hc.2.2)]

private lemma localFiberSet_zero_iff_val {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p)
    (hstar : ∀ z : localMaxOrder p D, θ (star z) = ((θ z).2, (θ z).1))
    {γ α₁ : localMaxOrder p D} {y z : PadicInt p}
    {g₁ g₂ a b j₁ j₂ : ℕ}
    {w₁ w₂ u v s₁ s₂ : (PadicInt p)ˣ}
    (hγ1 : (θ γ).1 = (p : PadicInt p) ^ g₁ * (w₁ : PadicInt p))
    (hγ2 : (θ γ).2 = (p : PadicInt p) ^ g₂ * (w₂ : PadicInt p))
    (hy : y = (p : PadicInt p) ^ a * (u : PadicInt p))
    (hz : z = (p : PadicInt p) ^ b * (v : PadicInt p))
    (hα1 : (θ α₁).1 = (p : PadicInt p) ^ j₁ * (s₁ : PadicInt p))
    (hα2 : (θ α₁).2 = (p : PadicInt p) ^ j₂ * (s₂ : PadicInt p)) :
    α₁ ∈ localFiberSet p 0 D γ y z ↔
      a ≤ j₂ + g₁ ∧ a ≤ j₁ + g₂ ∧
      b ≤ j₁ + g₁ ∧ b ≤ j₂ + g₂ ∧
      2 * a ≤ j₂ + 2 * g₁ ∧ 2 * a ≤ j₁ + 2 * g₂ := by
  have hex_smul : ∀ (c : PadicInt p) (rhs : localMaxOrder p D),
      (∃ ξ : localMaxOrder p D, c • ξ = rhs) ↔
        c ∣ (θ rhs).1 ∧ c ∣ (θ rhs).2 := by
    intro c rhs
    constructor
    · rintro ⟨ξ, hξ⟩
      have h1 := congrArg θ hξ
      rw [map_smul] at h1
      exact ⟨⟨(θ ξ).1, (congrArg Prod.fst h1).symm⟩, ⟨(θ ξ).2, (congrArg Prod.snd h1).symm⟩⟩
    · rintro ⟨⟨q₁, hq1⟩, ⟨q₂, hq2⟩⟩
      refine ⟨θ.symm (q₁, q₂), θ.injective ?_⟩
      rw [map_smul, AlgEquiv.apply_symm_apply]
      exact Prod.ext hq1.symm hq2.symm
  have hmem : α₁ ∈ localFiberSet p 0 D γ y z ↔
      (∃ α₂, y • α₂ = localOrderConj p D α₁ * γ) ∧
      (∃ β₁, z • β₁ = α₁ * γ) ∧
      (∃ β₂, (y ^ 2) • β₂ = localOrderConj p D α₁ * γ ^ 2) := by
    simp only [localFiberSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨α₂, β₁, β₂, h1, h2, h3, _⟩
      exact ⟨⟨α₂, h1⟩, ⟨β₁, h2⟩, ⟨β₂, h3⟩⟩
    · rintro ⟨⟨α₂, h1⟩, ⟨β₁, h2⟩, ⟨β₂, h3⟩⟩
      exact ⟨α₂, β₁, β₂, h1, h2, h3, fun h => by omega⟩
  rw [hmem, hex_smul, hex_smul, hex_smul]
  have hθ1 : θ (localOrderConj p D α₁ * γ) = ((θ α₁).2 * (θ γ).1, (θ α₁).1 * (θ γ).2) := by
    rw [map_mul, localOrderConj_eq_star, hstar]; rfl
  have hθ2 : θ (α₁ * γ) = ((θ α₁).1 * (θ γ).1, (θ α₁).2 * (θ γ).2) := by
    rw [map_mul]; rfl
  have hθ3 : θ (localOrderConj p D α₁ * γ ^ 2) =
      ((θ α₁).2 * (θ γ).1 ^ 2, (θ α₁).1 * (θ γ).2 ^ 2) := by
    rw [map_mul, map_pow, localOrderConj_eq_star, hstar]; rfl
  rw [hθ1, hθ2, hθ3]
  have hmul_pow : ∀ (r₁ r₂ : ℕ) (t₁ t₂ : (PadicInt p)ˣ),
      ((p : PadicInt p) ^ r₁ * (t₁ : PadicInt p)) *
        ((p : PadicInt p) ^ r₂ * (t₂ : PadicInt p)) =
      (p : PadicInt p) ^ (r₁ + r₂) * ((t₁ * t₂ : (PadicInt p)ˣ) : PadicInt p) := by
    intro r₁ r₂ t₁ t₂; rw [pow_add, Units.val_mul]; ring
  have hsq_pow : ∀ (r : ℕ) (t : (PadicInt p)ˣ),
      ((p : PadicInt p) ^ r * (t : PadicInt p)) ^ 2 =
      (p : PadicInt p) ^ (2 * r) * ((t ^ 2 : (PadicInt p)ˣ) : PadicInt p) := by
    intro r t; rw [mul_pow, ← pow_mul, mul_comm r 2, Units.val_pow_eq_pow_val]
  simp only [hγ1, hγ2, hy, hz, hα1, hα2, hsq_pow, hmul_pow, padic_pow_mul_unit_dvd_iff, and_assoc]

private lemma inner_lintegral_split_zero {p : ℕ} [Fact p.Prime] {D : PadicInt p}
    (hsplit : IsLocalQuadSplit p D)
    (θ : localMaxOrder p D ≃ₐ[PadicInt p] PadicInt p × PadicInt p)
    (hstar : ∀ z : localMaxOrder p D, θ (star z) = ((θ z).2, (θ z).1))
    (hnorm_alg : ∀ z : localMaxOrder p D,
      localQuadNorm (localOrderToAlg p D z) = ((θ z).1 : Padic p) * ((θ z).2 : Padic p))
    (γ : localMaxOrder p D) (n g₁ g₂ : ℕ)
    (hg1 : (θ γ).1 ∈ padicShell p g₁)
    (hg2 : (θ γ).2 ∈ padicShell p g₂)
    (hg : (g₁ = n ∧ g₂ = 0) ∨ (g₁ = 0 ∧ g₂ = n)) :
    (open Classical in
      MeasureTheory.lintegral
        ((padicMeas p).restrict {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D γ})
        (fun y : PadicInt p =>
          if h : ∃ z : PadicInt p, localOrderNorm p D γ = y * z then
            let z : PadicInt p := Classical.choose h
            ENNReal.ofReal (1 / ‖y‖) *
              normFiberMeas p D (y ^ 2 * z) (localFiberSet p 0 D γ y z)
          else
            0)) =
      ((n + 1 : ℕ) : ENNReal) * (1 - (p : ENNReal)⁻¹) ^ 2 := by
  classical
  rcases hg1 with ⟨w₁, hw1⟩
  rcases hg2 with ⟨w₂, hw2⟩
  have hgn : g₁ + g₂ = n := by omega
  have hNγ : localOrderNorm p D γ =
      (p : PadicInt p) ^ n * ((w₁ * w₂ : (PadicInt p)ˣ) : PadicInt p) := by
    rw [localOrderNorm_eq_mul_theta θ hstar γ, ← hw1, ← hw2, ← hgn, pow_add, Units.val_mul]
    ring
  have hset : {y : PadicInt p | y ≠ 0 ∧ y ∣ localOrderNorm p D γ} =
      ⋃ a ∈ Finset.range (n + 1), padicShell p a := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hy0, hdvd⟩
      rcases padic_exists_pow_mul_unit hy0 with ⟨a, u, rfl⟩
      rw [hNγ] at hdvd
      exact ⟨a, (padic_pow_mul_unit_dvd_iff u (w₁ * w₂)).mp hdvd, u, rfl⟩
    · rintro ⟨a, han, u, rfl⟩
      refine ⟨padic_pow_mul_unit_ne_zero p a u, ?_⟩
      rw [hNγ]
      exact (padic_pow_mul_unit_dvd_iff u (w₁ * w₂)).mpr han
  rw [hset]
  have hpd : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint (padicShell p) := by
    intro r _ s _ hrs
    exact padicShell_disjoint p hrs
  rw [MeasureTheory.lintegral_biUnion_finset hpd (fun a _ => measurableSet_padicShell p a)]
  have hterm : ∀ a ∈ Finset.range (n + 1),
      MeasureTheory.lintegral ((padicMeas p).restrict (padicShell p a))
        (fun y : PadicInt p =>
          if h : ∃ z : PadicInt p, localOrderNorm p D γ = y * z then
            let z : PadicInt p := Classical.choose h
            ENNReal.ofReal (1 / ‖y‖) *
              normFiberMeas p D (y ^ 2 * z) (localFiberSet p 0 D γ y z)
          else
            0) = (1 - (p : ENNReal)⁻¹) ^ 2 := by
    intro a ha
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    set b : ℕ := n - a
    have hab : a + b = n := Nat.add_sub_of_le han
    have hcongr : ∀ y ∈ padicShell p a,
        (if h : ∃ z : PadicInt p, localOrderNorm p D γ = y * z then
          let z : PadicInt p := Classical.choose h
          ENNReal.ofReal (1 / ‖y‖) *
            normFiberMeas p D (y ^ 2 * z) (localFiberSet p 0 D γ y z)
        else
          0) = (p : ENNReal) ^ a * (1 - (p : ENNReal)⁻¹) := by
      rintro y ⟨u, rfl⟩
      have hex : ∃ z : PadicInt p,
          localOrderNorm p D γ = ((p : PadicInt p) ^ a * (u : PadicInt p)) * z := by
        rw [hNγ]
        exact (padic_pow_mul_unit_dvd_iff u (w₁ * w₂)).mpr han
      rw [dif_pos hex]
      set z : PadicInt p := Classical.choose hex
      have hz_eq : localOrderNorm p D γ = ((p : PadicInt p) ^ a * (u : PadicInt p)) * z :=
        Classical.choose_spec hex
      set v : (PadicInt p)ˣ := u⁻¹ * (w₁ * w₂)
      have hz : z = (p : PadicInt p) ^ b * (v : PadicInt p) := by
        apply mul_left_cancel₀ (padic_pow_mul_unit_ne_zero p a u)
        rw [← hz_eq, hNγ, ← hab, pow_add]
        simp only [v, Units.val_mul]
        calc (p : PadicInt p) ^ a * (p : PadicInt p) ^ b *
              ((w₁ : PadicInt p) * (w₂ : PadicInt p))
            = (p : PadicInt p) ^ a * (p : PadicInt p) ^ b *
                (((u : PadicInt p) * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)) *
                  ((w₁ : PadicInt p) * (w₂ : PadicInt p))) := by
              rw [Units.mul_inv, one_mul]
          _ = (p : PadicInt p) ^ a * (u : PadicInt p) *
                ((p : PadicInt p) ^ b *
                  (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) *
                    ((w₁ : PadicInt p) * (w₂ : PadicInt p)))) := by ring
      set M : PadicInt p := ((p : PadicInt p) ^ a * (u : PadicInt p)) ^ 2 * z
      set uM : (PadicInt p)ˣ := u ^ 2 * v
      have hM : M = (p : PadicInt p) ^ (2 * a + b) * (uM : PadicInt p) := by
        simp only [M, hz, uM, mul_pow, ← pow_mul, mul_comm a 2, pow_add,
          Units.val_mul, Units.val_pow_eq_pow_val]
        ring
      have hM_ne : M ≠ 0 := by rw [hM]; exact padic_pow_mul_unit_ne_zero p (2 * a + b) uM
      have hM_norm : ‖M‖ = (p : ℝ) ^ (-((2 * a + b : ℕ) : ℤ)) := by
        rw [hM]; exact norm_padic_pow_mul_unit_zpow p (2 * a + b) uM
      let j₁₀ : ℕ := if g₁ = n ∧ g₂ = 0 then 2 * a else b
      let j₂₀ : ℕ := if g₁ = n ∧ g₂ = 0 then b else 2 * a
      let S₀ : Set (localMaxOrder p D) :=
        (θ : localMaxOrder p D → PadicInt p × PadicInt p) ⁻¹'
          (Set.prod
            {x : PadicInt p | ∃ s : (PadicInt p)ˣ, x = (p : PadicInt p) ^ j₁₀ * (s : PadicInt p)}
            {x : PadicInt p | ∃ s : (PadicInt p)ˣ, x = (p : PadicInt p) ^ j₂₀ * (s : PadicInt p)})
      have hfib_eq : normFiberMeas p D M
          (localFiberSet p 0 D γ ((p : PadicInt p) ^ a * (u : PadicInt p)) z) =
          normFiberMeas p D M S₀ := by
        apply normFiberMeas_congr_set
        intro α₁ hαN
        have hprod : (θ α₁).1 * (θ α₁).2 = M := by
          rw [hnorm_alg α₁] at hαN
          exact Subtype.ext (by simpa using hαN)
        have h1_ne : (θ α₁).1 ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hM_ne)
        have h2_ne : (θ α₁).2 ≠ 0 := right_ne_zero_of_mul (hprod.symm ▸ hM_ne)
        rcases padic_exists_pow_mul_unit h1_ne with ⟨j₁, s₁, hα1⟩
        rcases padic_exists_pow_mul_unit h2_ne with ⟨j₂, s₂, hα2⟩
        have hj_sum : j₁ + j₂ = 2 * a + b := by
          have heq : (p : PadicInt p) ^ (j₁ + j₂) * ((s₁ * s₂ : (PadicInt p)ˣ) : PadicInt p) =
              (p : PadicInt p) ^ (2 * a + b) * (uM : PadicInt p) := by
            rw [← hM, ← hprod, hα1, hα2, pow_add, Units.val_mul]
            ring
          exact padic_pow_mul_unit_eq_exp heq
        rw [localFiberSet_zero_iff_val θ hstar hw1.symm hw2.symm rfl hz hα1 hα2]
        have hS₀_iff : α₁ ∈ S₀ ↔ j₁ = j₁₀ ∧ j₂ = j₂₀ := by
          simp only [S₀, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨⟨t₁, ht1⟩, ⟨t₂, ht2⟩⟩
            exact ⟨padic_pow_mul_unit_eq_exp (hα1.symm.trans ht1),
              padic_pow_mul_unit_eq_exp (hα2.symm.trans ht2)⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨⟨s₁, hα1⟩, ⟨s₂, hα2⟩⟩
        rw [hS₀_iff]
        rcases hg with ⟨hg1', hg2'⟩ | ⟨hg1', hg2'⟩
        · simp only [j₁₀, j₂₀, hg1', hg2', and_self, ↓reduceIte]
          omega
        · by_cases hn0 : n = 0
          · simp only [j₁₀, j₂₀, hg1', hg2', hn0, and_self, ↓reduceIte]
            omega
          · have hne : ¬ (g₁ = n ∧ g₂ = 0) := by omega
            simp only [j₁₀, j₂₀, hne, ↓reduceIte]
            omega
      have hj_sum0 : j₁₀ + j₂₀ = 2 * a + b := by
        simp only [j₁₀, j₂₀]
        split_ifs <;> omega
      have hμ : normFiberMeas p D M S₀ = 1 - (p : ENNReal)⁻¹ :=
        ((normFiberMeas_split hsplit).2 θ j₁₀ j₂₀ S₀ rfl M hM_ne).1
          (by rw [hM_norm, hj_sum0])
      have hy_inv : ENNReal.ofReal (1 / ‖(p : PadicInt p) ^ a * (u : PadicInt p)‖) =
          (p : ENNReal) ^ a := by
        rw [norm_padic_pow_mul_unit, one_div, inv_pow, inv_inv,
          ENNReal.ofReal_pow (Nat.cast_nonneg p), ENNReal.ofReal_natCast]
      change ENNReal.ofReal (1 / ‖(p : PadicInt p) ^ a * (u : PadicInt p)‖) *
          normFiberMeas p D M
            (localFiberSet p 0 D γ ((p : PadicInt p) ^ a * (u : PadicInt p)) z) = _
      rw [hfib_eq, hμ, hy_inv]
    rw [MeasureTheory.setLIntegral_congr_fun (measurableSet_padicShell p a) hcongr,
      MeasureTheory.setLIntegral_const, padicMeas_padicShell p a]
    have hpa0 : (p : ENNReal) ^ a ≠ 0 :=
      pow_ne_zero a (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hpaT : (p : ENNReal) ^ a ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
    calc (p : ENNReal) ^ a * (1 - (p : ENNReal)⁻¹) *
          (((p : ENNReal) ^ a)⁻¹ * (1 - (p : ENNReal)⁻¹))
        = ((p : ENNReal) ^ a * ((p : ENNReal) ^ a)⁻¹) *
            ((1 - (p : ENNReal)⁻¹) * (1 - (p : ENNReal)⁻¹)) := by ring
      _ = 1 * (1 - (p : ENNReal)⁻¹) ^ 2 := by rw [ENNReal.mul_inv_cancel hpa0 hpaT, sq]
      _ = (1 - (p : ENNReal)⁻¹) ^ 2 := one_mul _
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma hasSum_succ_mul_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * q ^ (m + 1)) ((1 - q)⁻¹ ^ 2 - 1) := by
  have hgeo : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ :=
    hasSum_geometric_of_lt_one hq0 hq1
  have hngeo : HasSum (fun n : ℕ => (n : ℝ) * q ^ n) (q / (1 - q) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0])
  have h1q : 1 - q ≠ 0 := by linarith
  have hsum : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ n) ((1 - q)⁻¹ ^ 2) := by
    have h := hngeo.add hgeo
    have hfun : (fun n : ℕ => (n : ℝ) * q ^ n + q ^ n) =
        (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ n) := by
      funext n; push_cast; ring
    have hval : q / (1 - q) ^ 2 + (1 - q)⁻¹ = (1 - q)⁻¹ ^ 2 := by
      field_simp [h1q]; ring
    rwa [hfun, hval] at h
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  rw [Finset.sum_range_one, pow_zero, mul_one, zero_add, Nat.cast_one] at hshift
  exact hshift

theorem Ip_split_zero_eq (p : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hsplit : IsLocalQuadSplit p D) :
    localIpENN p 0 D = ENNReal.ofReal (1 - (p : ℝ)⁻¹ ^ 2) ∧
      localIp p 0 D = 1 - (p : ℝ)⁻¹ ^ 2 := by
  classical
  have hp : p.Prime := Fact.out
  have hp_real_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  set q : ℝ := (p : ℝ)⁻¹
  have hq0 : 0 < q := inv_pos.mpr (by linarith)
  have hq_le_half : q ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp_real_ge2
  have hq1 : q < 1 := by linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
  have h1_2q_nonneg : 0 ≤ 1 - 2 * q := by linarith
  have h1_q2_nonneg : 0 ≤ 1 - q ^ 2 := by nlinarith
  have hENN : localIpENN p 0 D = ENNReal.ofReal (1 - q ^ 2) := by
    rcases (normFiberMeas_split hsplit).1 with
      ⟨θ, _, _, _, hstar, hnorm_alg, _, _, _, _, hdiff_unit⟩
    set y₀ : PadicInt p := localY0 p 0
    have hy0_unit : IsUnit y₀ := isUnit_localY0_zero p
    set ω₁ : PadicInt p := (θ (⟨0, 1⟩ : localMaxOrder p D)).1
    set ω₂ : PadicInt p := (θ (⟨0, 1⟩ : localMaxOrder p D)).2
    set c₁ : PadicInt p := -(y₀ * ω₁)
    set c₂ : PadicInt p := -(y₀ * ω₂)
    have hdiff_c : IsUnit (c₂ - c₁) := by
      have heq : c₂ - c₁ = y₀ * (ω₁ - ω₂) := by simp only [c₁, c₂]; ring
      rw [heq]
      exact hy0_unit.mul hdiff_unit
    have hnot_both_dvd : ∀ x₀ : PadicInt p,
        ¬ ((p : PadicInt p) ∣ (x₀ - c₁) ∧ (p : PadicInt p) ∣ (x₀ - c₂)) := by
      rintro x₀ ⟨h1, h2⟩
      have hd : (p : PadicInt p) ∣ (c₂ - c₁) := by
        have heq : c₂ - c₁ = (x₀ - c₁) - (x₀ - c₂) := by ring
        rw [heq]
        exact dvd_sub h1 h2
      rcases hdiff_c with ⟨u, hu⟩
      rw [← hu] at hd
      have h1_dvd : (p : PadicInt p) ∣ 1 := by
        have := dvd_mul_of_dvd_left hd ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)
        simpa [Units.mul_inv] using this
      exact padic_not_isUnit_p p (isUnit_of_dvd_one h1_dvd)
    have hθ_gamma : ∀ x₀ : PadicInt p,
        θ (localGamma p 0 D x₀) = (x₀ - c₁, x₀ - c₂) := by
      intro x₀
      have h1r : (1 : localMaxOrder p D).re = 1 := rfl
      have h1i : (1 : localMaxOrder p D).im = 0 := rfl
      have hdecomp : localGamma p 0 D x₀ =
          algebraMap (PadicInt p) (localMaxOrder p D) x₀ +
            y₀ • (⟨0, 1⟩ : localMaxOrder p D) := by
        ext <;> simp [localGamma, y₀, Algebra.algebraMap_eq_smul_one, h1r, h1i]
      rw [hdecomp, map_add, θ.commutes, map_smul]
      ext <;> simp [c₁, c₂, ω₁, ω₂, sub_eq_add_neg]
    let B₁ : Set (PadicInt p) := (fun x₀ : PadicInt p => x₀ + (-c₁)) ⁻¹' padicBall p 1
    let B₂ : Set (PadicInt p) := (fun x₀ : PadicInt p => x₀ + (-c₂)) ⁻¹' padicBall p 1
    let S₀ : Set (PadicInt p) := (B₁ ∪ B₂)ᶜ
    let S₁ : ℕ → Set (PadicInt p) :=
      fun m => (fun x₀ : PadicInt p => x₀ + (-c₁)) ⁻¹' padicShell p (m + 1)
    let S₂ : ℕ → Set (PadicInt p) :=
      fun m => (fun x₀ : PadicInt p => x₀ + (-c₂)) ⁻¹' padicShell p (m + 1)
    let U₁ : Set (PadicInt p) := ⋃ m : ℕ, S₁ m
    let U₂ : Set (PadicInt p) := ⋃ m : ℕ, S₂ m
    have hmB1 : MeasurableSet B₁ :=
      (measurableSet_padicBall p 1).preimage (measurable_add_const (-c₁))
    have hmB2 : MeasurableSet B₂ :=
      (measurableSet_padicBall p 1).preimage (measurable_add_const (-c₂))
    have hmS0 : MeasurableSet S₀ := (hmB1.union hmB2).compl
    have hmS1 : ∀ m : ℕ, MeasurableSet (S₁ m) :=
      fun m => (measurableSet_padicShell p (m + 1)).preimage (measurable_add_const (-c₁))
    have hmS2 : ∀ m : ℕ, MeasurableSet (S₂ m) :=
      fun m => (measurableSet_padicShell p (m + 1)).preimage (measurable_add_const (-c₂))
    have hmU1 : MeasurableSet U₁ := MeasurableSet.iUnion hmS1
    have hmU2 : MeasurableSet U₂ := MeasurableSet.iUnion hmS2
    have hdisj_B : Disjoint B₁ B₂ := by
      rw [Set.disjoint_left]
      intro x₀ h1 h2
      simp only [B₁, B₂, Set.mem_preimage, padicBall, Set.mem_ofPred_eq, pow_one,
        ← sub_eq_add_neg] at h1 h2
      exact hnot_both_dvd x₀ ⟨h1, h2⟩
    have hS1_sub_B1 : ∀ m, S₁ m ⊆ B₁ := by
      intro m x₀ ⟨u, hu⟩
      simp only [B₁, Set.mem_preimage, padicBall, Set.mem_ofPred_eq, pow_one]
      dsimp only at hu
      rw [← hu]
      exact (padic_p_dvd_pow_mul_unit_iff u).mpr (Nat.succ_pos m)
    have hS2_sub_B2 : ∀ m, S₂ m ⊆ B₂ := by
      intro m x₀ ⟨u, hu⟩
      simp only [B₂, Set.mem_preimage, padicBall, Set.mem_ofPred_eq, pow_one]
      dsimp only at hu
      rw [← hu]
      exact (padic_p_dvd_pow_mul_unit_iff u).mpr (Nat.succ_pos m)
    have hU1_sub_B1 : U₁ ⊆ B₁ := Set.iUnion_subset hS1_sub_B1
    have hU2_sub_B2 : U₂ ⊆ B₂ := Set.iUnion_subset hS2_sub_B2
    have hdisj_S0_U1 : Disjoint S₀ U₁ :=
      (disjoint_compl_left : Disjoint (B₁ ∪ B₂)ᶜ (B₁ ∪ B₂)).mono_right
        (hU1_sub_B1.trans Set.subset_union_left)
    have hdisj_S0U1_U2 : Disjoint (S₀ ∪ U₁) U₂ :=
      Disjoint.union_left
        ((disjoint_compl_left : Disjoint (B₁ ∪ B₂)ᶜ (B₁ ∪ B₂)).mono_right
          (hU2_sub_B2.trans Set.subset_union_right))
        (hdisj_B.mono hU1_sub_B1 hU2_sub_B2)
    have hpair_S1 : Pairwise (fun i j => Disjoint (S₁ i) (S₁ j)) := by
      intro i j hij
      exact (padicShell_disjoint p (Nat.succ_ne_succ.mpr hij)).preimage _
    have hpair_S2 : Pairwise (fun i j => Disjoint (S₂ i) (S₂ j)) := by
      intro i j hij
      exact (padicShell_disjoint p (Nat.succ_ne_succ.mpr hij)).preimage _
    have hpart : {x₀ : PadicInt p | localOrderNorm p D (localGamma p 0 D x₀) ≠ 0} =
        S₀ ∪ U₁ ∪ U₂ := by
      ext x₀
      rw [Set.mem_ofPred_eq, localOrderNorm_eq_mul_theta θ hstar, hθ_gamma]
      simp only [mul_ne_zero_iff]
      constructor
      · rintro ⟨hne1, hne2⟩
        by_cases h1 : x₀ ∈ B₁
        · left; right
          rcases padic_exists_pow_mul_unit hne1 with ⟨r, u, hr⟩
          have hr1 : 1 ≤ r := by
            simp only [B₁, Set.mem_preimage, padicBall, Set.mem_ofPred_eq, pow_one,
              ← sub_eq_add_neg] at h1
            rw [hr] at h1
            exact (padic_p_dvd_pow_mul_unit_iff u).mp h1
          refine Set.mem_iUnion.mpr ⟨r - 1, u, ?_⟩
          dsimp only
          rw [Nat.sub_add_cancel hr1, ← sub_eq_add_neg, hr]
        · by_cases h2 : x₀ ∈ B₂
          · right
            rcases padic_exists_pow_mul_unit hne2 with ⟨r, u, hr⟩
            have hr1 : 1 ≤ r := by
              simp only [B₂, Set.mem_preimage, padicBall, Set.mem_ofPred_eq, pow_one,
                ← sub_eq_add_neg] at h2
              rw [hr] at h2
              exact (padic_p_dvd_pow_mul_unit_iff u).mp h2
            refine Set.mem_iUnion.mpr ⟨r - 1, u, ?_⟩
            dsimp only
            rw [Nat.sub_add_cancel hr1, ← sub_eq_add_neg, hr]
          · left; left
            simp only [S₀, Set.mem_compl_iff, Set.mem_union, not_or]
            exact ⟨h1, h2⟩
      · rintro ((h0 | h1) | h2)
        · simp only [S₀, Set.mem_compl_iff, Set.mem_union, not_or, B₁, B₂, Set.mem_preimage,
            padicBall, Set.mem_ofPred_eq, pow_one, ← sub_eq_add_neg] at h0
          exact ⟨fun he => h0.1 (he ▸ dvd_zero _), fun he => h0.2 (he ▸ dvd_zero _)⟩
        · rcases Set.mem_iUnion.mp h1 with ⟨m, u, hu⟩
          dsimp only at hu
          rw [← sub_eq_add_neg] at hu
          refine ⟨hu ▸ padic_pow_mul_unit_ne_zero p (m + 1) u, fun he => ?_⟩
          exact hnot_both_dvd x₀
            ⟨hu ▸ (padic_p_dvd_pow_mul_unit_iff u).mpr (Nat.succ_pos m), he ▸ dvd_zero _⟩
        · rcases Set.mem_iUnion.mp h2 with ⟨m, u, hu⟩
          dsimp only at hu
          rw [← sub_eq_add_neg] at hu
          refine ⟨fun he => ?_, hu ▸ padic_pow_mul_unit_ne_zero p (m + 1) u⟩
          exact hnot_both_dvd x₀
            ⟨he ▸ dvd_zero _, hu ▸ (padic_p_dvd_pow_mul_unit_iff u).mpr (Nat.succ_pos m)⟩
    let F : PadicInt p → ENNReal := fun x₀ =>
      let γ : localMaxOrder p D := localGamma p 0 D x₀
      let Nγ : PadicInt p := localOrderNorm p D γ
      MeasureTheory.lintegral
        ((padicMeas p).restrict {y : PadicInt p | y ≠ 0 ∧ y ∣ Nγ})
        (fun y : PadicInt p =>
          if h : ∃ z : PadicInt p, Nγ = y * z then
            let z : PadicInt p := Classical.choose h
            ENNReal.ofReal (1 / ‖y‖) *
              normFiberMeas p D (y ^ 2 * z) (localFiberSet p 0 D γ y z)
          else
            0)
    have hF_S0 : ∀ x₀ ∈ S₀, F x₀ = (1 - (p : ENNReal)⁻¹) ^ 2 := by
      intro x₀ hx0
      simp only [S₀, Set.mem_compl_iff, Set.mem_union, not_or, B₁, B₂, Set.mem_preimage,
        padicBall, Set.mem_ofPred_eq, pow_one, ← sub_eq_add_neg] at hx0
      have hg1 : (θ (localGamma p 0 D x₀)).1 ∈ padicShell p 0 := by
        rw [hθ_gamma]; exact padic_not_dvd_iff_mem_shell_zero.mp hx0.1
      have hg2 : (θ (localGamma p 0 D x₀)).2 ∈ padicShell p 0 := by
        rw [hθ_gamma]; exact padic_not_dvd_iff_mem_shell_zero.mp hx0.2
      have h := inner_lintegral_split_zero hsplit θ hstar hnorm_alg
        (localGamma p 0 D x₀) 0 0 0 hg1 hg2 (Or.inl ⟨rfl, rfl⟩)
      simpa [F] using h
    have hF_S1 : ∀ (m : ℕ) (x₀ : PadicInt p), x₀ ∈ S₁ m →
        F x₀ = ((m + 2 : ℕ) : ENNReal) * (1 - (p : ENNReal)⁻¹) ^ 2 := by
      intro m x₀ hx1
      have hg1 : (θ (localGamma p 0 D x₀)).1 ∈ padicShell p (m + 1) := by
        rw [hθ_gamma]; simpa [S₁, sub_eq_add_neg] using hx1
      have hB1 : (p : PadicInt p) ∣ x₀ - c₁ := by
        have := hS1_sub_B1 m hx1
        simpa [B₁, padicBall, sub_eq_add_neg] using this
      have hg2 : (θ (localGamma p 0 D x₀)).2 ∈ padicShell p 0 := by
        rw [hθ_gamma]
        exact padic_not_dvd_iff_mem_shell_zero.mp (fun h2 => hnot_both_dvd x₀ ⟨hB1, h2⟩)
      exact inner_lintegral_split_zero hsplit θ hstar hnorm_alg
        (localGamma p 0 D x₀) (m + 1) (m + 1) 0 hg1 hg2 (Or.inl ⟨rfl, rfl⟩)
    have hF_S2 : ∀ (m : ℕ) (x₀ : PadicInt p), x₀ ∈ S₂ m →
        F x₀ = ((m + 2 : ℕ) : ENNReal) * (1 - (p : ENNReal)⁻¹) ^ 2 := by
      intro m x₀ hx2
      have hg2 : (θ (localGamma p 0 D x₀)).2 ∈ padicShell p (m + 1) := by
        rw [hθ_gamma]; simpa [S₂, sub_eq_add_neg] using hx2
      have hB2 : (p : PadicInt p) ∣ x₀ - c₂ := by
        have := hS2_sub_B2 m hx2
        simpa [B₂, padicBall, sub_eq_add_neg] using this
      have hg1 : (θ (localGamma p 0 D x₀)).1 ∈ padicShell p 0 := by
        rw [hθ_gamma]
        exact padic_not_dvd_iff_mem_shell_zero.mp (fun h1 => hnot_both_dvd x₀ ⟨h1, hB2⟩)
      exact inner_lintegral_split_zero hsplit θ hstar hnorm_alg
        (localGamma p 0 D x₀) (m + 1) 0 (m + 1) hg1 hg2 (Or.inr ⟨rfl, rfl⟩)
    have hmeas_S0 : padicMeas p S₀ = ENNReal.ofReal (1 - 2 * q) := by
      have hB1m : padicMeas p B₁ = (p : ENNReal)⁻¹ := by
        dsimp only [B₁]
        rw [MeasureTheory.measure_preimage_add_right, padicMeas_padicBall_one]
      have hB2m : padicMeas p B₂ = (p : ENNReal)⁻¹ := by
        dsimp only [B₂]
        rw [MeasureTheory.measure_preimage_add_right, padicMeas_padicBall_one]
      have hBm : padicMeas p (B₁ ∪ B₂) = (p : ENNReal)⁻¹ + (p : ENNReal)⁻¹ := by
        rw [MeasureTheory.measure_union hdisj_B hmB2, hB1m, hB2m]
      have hq_enn : (p : ENNReal)⁻¹ = ENNReal.ofReal q := by
        rw [ENNReal.ofReal_inv_of_pos (by linarith : (0 : ℝ) < p), ENNReal.ofReal_natCast]
      rw [MeasureTheory.measure_compl (hmB1.union hmB2) (MeasureTheory.measure_ne_top _ _),
        MeasureTheory.measure_univ, hBm, hq_enn, ← ENNReal.ofReal_add hq0.le hq0.le,
        ← two_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
    have hmeas_S1 : ∀ m : ℕ, padicMeas p (S₁ m) =
        ((p : ENNReal) ^ (m + 1))⁻¹ * (1 - (p : ENNReal)⁻¹) := by
      intro m; dsimp only [S₁]
      rw [MeasureTheory.measure_preimage_add_right, padicMeas_padicShell]
    have hmeas_S2 : ∀ m : ℕ, padicMeas p (S₂ m) =
        ((p : ENNReal) ^ (m + 1))⁻¹ * (1 - (p : ENNReal)⁻¹) := by
      intro m; dsimp only [S₂]
      rw [MeasureTheory.measure_preimage_add_right, padicMeas_padicShell]
    have h1q_enn : (1 - (p : ENNReal)⁻¹ : ENNReal) = ENNReal.ofReal (1 - q) := by
      rw [ENNReal.ofReal_sub _ hq0.le, ENNReal.ofReal_one,
        ENNReal.ofReal_inv_of_pos (by linarith : (0 : ℝ) < p), ENNReal.ofReal_natCast]
    have hpow_enn : ∀ m : ℕ, ((p : ENNReal) ^ (m + 1))⁻¹ = ENNReal.ofReal (q ^ (m + 1)) := by
      intro m
      rw [ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_inv_of_pos (by linarith : (0 : ℝ) < p),
        ENNReal.ofReal_natCast, ENNReal.inv_pow]
    have hI0 : MeasureTheory.lintegral ((padicMeas p).restrict S₀) F =
        ENNReal.ofReal ((1 - q) ^ 2 * (1 - 2 * q)) := by
      rw [MeasureTheory.setLIntegral_congr_fun hmS0 hF_S0,
        MeasureTheory.setLIntegral_const, hmeas_S0, h1q_enn,
        ← ENNReal.ofReal_pow h1q_pos.le,
        ← ENNReal.ofReal_mul (pow_nonneg h1q_pos.le 2)]
    let term : ℕ → ℝ := fun m => ((m + 2 : ℕ) : ℝ) * q ^ (m + 1) * (1 - q) ^ 3
    have hterm_nonneg : ∀ m : ℕ, 0 ≤ term m := fun m => by
      dsimp only [term]; positivity
    have hhasSum : HasSum term (((1 - q)⁻¹ ^ 2 - 1) * (1 - q) ^ 3) :=
      (hasSum_succ_mul_pow hq0.le hq1).mul_right ((1 - q) ^ 3)
    have hI1_m : ∀ m : ℕ, MeasureTheory.lintegral ((padicMeas p).restrict (S₁ m)) F =
        ENNReal.ofReal (term m) := by
      intro m
      rw [MeasureTheory.setLIntegral_congr_fun (hmS1 m) (hF_S1 m),
        MeasureTheory.setLIntegral_const, hmeas_S1 m, h1q_enn, hpow_enn m,
        ← ENNReal.ofReal_natCast (m + 2)]
      have h1 : ENNReal.ofReal (1 - q) ^ 2 = ENNReal.ofReal ((1 - q) ^ 2) :=
        (ENNReal.ofReal_pow h1q_pos.le 2).symm
      rw [h1, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg hq0.le _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [term]; ring
    have hI2_m : ∀ m : ℕ, MeasureTheory.lintegral ((padicMeas p).restrict (S₂ m)) F =
        ENNReal.ofReal (term m) := by
      intro m
      rw [MeasureTheory.setLIntegral_congr_fun (hmS2 m) (hF_S2 m),
        MeasureTheory.setLIntegral_const, hmeas_S2 m, h1q_enn, hpow_enn m,
        ← ENNReal.ofReal_natCast (m + 2)]
      have h1 : ENNReal.ofReal (1 - q) ^ 2 = ENNReal.ofReal ((1 - q) ^ 2) :=
        (ENNReal.ofReal_pow h1q_pos.le 2).symm
      rw [h1, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg hq0.le _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp only [term]; ring
    have htsum_eq : tsum (fun m : ℕ => ENNReal.ofReal (term m)) =
        ENNReal.ofReal (((1 - q)⁻¹ ^ 2 - 1) * (1 - q) ^ 3) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hhasSum.summable, hhasSum.tsum_eq]
    have hS_val_nonneg : 0 ≤ ((1 - q)⁻¹ ^ 2 - 1) * (1 - q) ^ 3 :=
      hhasSum.nonneg hterm_nonneg
    change MeasureTheory.lintegral
        ((padicMeas p).restrict {x₀ : PadicInt p | localOrderNorm p D (localGamma p 0 D x₀) ≠ 0})
        F = ENNReal.ofReal (1 - q ^ 2)
    rw [hpart, MeasureTheory.lintegral_union hmU2 hdisj_S0U1_U2,
      MeasureTheory.lintegral_union hmU1 hdisj_S0_U1,
      MeasureTheory.lintegral_iUnion hmS1 hpair_S1,
      MeasureTheory.lintegral_iUnion hmS2 hpair_S2,
      hI0, tsum_congr hI1_m, tsum_congr hI2_m, htsum_eq,
      ← ENNReal.ofReal_add (by positivity) hS_val_nonneg,
      ← ENNReal.ofReal_add (by positivity) hS_val_nonneg]
    congr 1
    field_simp [h1q_ne]
    ring
  refine ⟨hENN, ?_⟩
  rw [localIp, hENN, ENNReal.toReal_ofReal h1_q2_nonneg]

end Cl3DhN2Lattice
end
