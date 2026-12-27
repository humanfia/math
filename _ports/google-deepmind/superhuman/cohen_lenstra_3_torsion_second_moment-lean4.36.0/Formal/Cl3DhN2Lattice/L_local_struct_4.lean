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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_local_struct_1
import Formal.Cl3DhN2Lattice.D_local_quad

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma padicInt_dvd_of_toZModPow_one {p : ℕ} [Fact p.Prime] {a : PadicInt p}
    (h : PadicInt.toZModPow 1 a = 0) : (p : PadicInt p) ∣ a := by
  have hmem : a ∈ RingHom.ker (PadicInt.toZModPow 1) := h
  rw [PadicInt.ker_toZModPow, pow_one, Ideal.mem_span_singleton] at hmem
  exact hmem

private lemma padicInt_two_dvd_or_sub_one (a : PadicInt 2) :
    (2 : PadicInt 2) ∣ a ∨ (2 : PadicInt 2) ∣ a - 1 := by
  have h : PadicInt.toZModPow 1 a = 0 ∨ PadicInt.toZModPow 1 a = 1 := by
    generalize PadicInt.toZModPow 1 a = z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with h0 | h1
  · exact Or.inl (padicInt_dvd_of_toZModPow_one h0)
  · refine Or.inr (padicInt_dvd_of_toZModPow_one ?_)
    rw [map_sub, map_one, h1, sub_self]

private lemma padicInt_two_unit_sub_one (u : (PadicInt 2)ˣ) :
    ∃ c : PadicInt 2, (u : PadicInt 2) = 1 + 2 * c := by
  rcases padicInt_two_dvd_or_sub_one (u : PadicInt 2) with ⟨q, hq⟩ | ⟨c, hc⟩
  · exfalso
    have h1 : (1 : PadicInt 2) = 2 * (q * ((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2)) := by
      calc (1 : PadicInt 2)
          = (u : PadicInt 2) * ((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2) := u.mul_inv.symm
        _ = 2 * (q * ((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2)) := by rw [hq]; ring
    have hz := congrArg (PadicInt.toZModPow 1) h1
    rw [map_one, map_mul, map_ofNat] at hz
    have h2 : (2 : ZMod (2 ^ 1)) = 0 := by decide
    rw [h2, zero_mul] at hz
    exact absurd hz (by decide)
  · exact ⟨c, by rw [← hc]; ring⟩

private lemma padicInt_two_unit_sq (u : (PadicInt 2)ˣ) :
    ∃ c : PadicInt 2, (u : PadicInt 2) ^ 2 = 1 + 8 * c := by
  obtain ⟨a, ha⟩ := padicInt_two_unit_sub_one u
  rcases padicInt_two_dvd_or_sub_one a with ⟨b, hb⟩ | ⟨b, hb⟩
  · refine ⟨b + 2 * b ^ 2, ?_⟩
    rw [ha, hb]
    ring
  · have ha' : a = 1 + 2 * b := by rw [← hb]; ring
    refine ⟨1 + 3 * b + 2 * b ^ 2, ?_⟩
    rw [ha, ha']
    ring

private lemma padicInt_two_dvd_sub_scale (u : (PadicInt 2)ˣ) (D a b : PadicInt 2)
    (h : (2 : PadicInt 2) ∣ a - b * D) :
    (2 : PadicInt 2) ∣
      a - (u : PadicInt 2) * b * (((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2) ^ 2 * D) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨c, hc⟩ := padicInt_two_unit_sub_one u⁻¹
  have hmul :
      (u : PadicInt 2) * b * (((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2) ^ 2 * D) =
        ((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2) * b * D := by
    calc (u : PadicInt 2) * b * (((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2) ^ 2 * D)
        = ((u : PadicInt 2) * ((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2)) *
            ((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2) * b * D := by ring
      _ = ((u⁻¹ : (PadicInt 2)ˣ) : PadicInt 2) * b * D := by rw [u.mul_inv, one_mul]
  refine ⟨q - c * b * D, ?_⟩
  rw [hmul, hc]
  calc a - (1 + 2 * c) * b * D
      = (a - b * D) - 2 * (c * b * D) := by ring
    _ = 2 * q - 2 * (c * b * D) := by rw [hq]
    _ = 2 * (q - c * b * D) := by ring

private lemma unit_sq_mul_mem_localFundDisc (p : ℕ) [Fact p.Prime] (v : (PadicInt p)ˣ)
    (D : PadicInt p) (hD : D ∈ localFundDisc p) :
    (v : PadicInt p) ^ 2 * D ∈ localFundDisc p := by
  by_cases hp : p = 2
  · subst hp
    obtain ⟨c, hc⟩ := padicInt_two_unit_sq v
    simp only [localFundDisc, ↓reduceIte, Set.mem_ofPred_eq] at hD ⊢
    rcases hD with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      exact ⟨k + 6 * c + 8 * c * k, by rw [hc]; ring⟩
    · right; left
      exact ⟨k + 2 * c + 8 * c * k, by rw [hc]; ring⟩
    · right; right
      exact ⟨k + 4 * c + 8 * c * k, by rw [hc]; ring⟩
  · simp only [localFundDisc, hp, ↓reduceIte, Set.mem_ofPred_eq] at hD ⊢
    rintro ⟨q, hq⟩
    apply hD
    refine ⟨((v⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * q, ?_⟩
    calc D
        = (((v⁻¹ : (PadicInt p)ˣ) : PadicInt p) * (v : PadicInt p)) ^ 2 * D := by
            rw [v.inv_mul, one_pow, one_mul]
      _ = ((v⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * ((v : PadicInt p) ^ 2 * D) := by ring
      _ = ((v⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * ((p : PadicInt p) ^ 2 * q) := by rw [hq]
      _ = (p : PadicInt p) ^ 2 * (((v⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * q) := by ring

private def halfElem {p : ℕ} [Fact p.Prime] (D a b : PadicInt p) : localQuadAlg p D :=
  ⟨(a : Padic p) / 2, (b : Padic p) / 2⟩

private lemma halfElem_eq_smul {p : ℕ} [Fact p.Prime] (D a b : PadicInt p) :
    halfElem D a b =
      (2 : Padic p)⁻¹ •
        (algebraMap (Padic p) (localQuadAlg p D) (a : Padic p) +
          algebraMap (Padic p) (localQuadAlg p D) (b : Padic p) * localQuadGen p D) := by
  ext <;> simp [halfElem, localQuadGen, div_eq_inv_mul]

private lemma halfElem_mem_localMaxOrderSet_scale {p : ℕ} [Fact p.Prime]
    (u : (PadicInt p)ˣ) (D : PadicInt p) (hD : D ∈ localFundDisc p) (a b : PadicInt p)
    (h : halfElem D a b ∈ localMaxOrderSet p D) :
    halfElem (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D) a ((u : PadicInt p) * b) ∈
      localMaxOrderSet p (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D) := by
  set D₁ : PadicInt p := ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D
  have hD₁ : D₁ ∈ localFundDisc p := unit_sq_mul_mem_localFundDisc p u⁻¹ D hD
  by_cases hp : p = 2
  · subst hp
    rw [halfElem_eq_smul] at h ⊢
    have hdvd : (2 : PadicInt 2) ∣ a - b * D :=
      (((localOrder_mem_iff 2 D hD).2.1.1 a b).2 rfl).1.mp h
    exact (((localOrder_mem_iff 2 D₁ hD₁).2.1.1 a ((u : PadicInt 2) * b)).2 rfl).1.mpr
      (padicInt_two_dvd_sub_scale u D a b hdvd)
  · rw [halfElem_eq_smul]
    exact (((localOrder_mem_iff p D₁ hD₁).2.1.1 a ((u : PadicInt p) * b)).1 hp).1

private lemma halfElem_mem_localMaxOrderSet_scale_iff {p : ℕ} [Fact p.Prime]
    (u : (PadicInt p)ˣ) (D : PadicInt p) (hD : D ∈ localFundDisc p) (a b : PadicInt p) :
    halfElem (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D) a ((u : PadicInt p) * b) ∈
        localMaxOrderSet p (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D) ↔
      halfElem D a b ∈ localMaxOrderSet p D := by
  constructor
  · intro h
    have hD₁ : ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D ∈ localFundDisc p :=
      unit_sq_mul_mem_localFundDisc p u⁻¹ D hD
    have hback := halfElem_mem_localMaxOrderSet_scale u⁻¹ _ hD₁ a ((u : PadicInt p) * b) h
    have hDeq :
        (u : PadicInt p) ^ 2 * (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D) = D := by
      calc (u : PadicInt p) ^ 2 * (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D)
          = ((u : PadicInt p) * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)) ^ 2 * D := by ring
        _ = D := by rw [u.mul_inv, one_pow, one_mul]
    have hbeq : ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * ((u : PadicInt p) * b) = b := by
      rw [← mul_assoc, u.inv_mul, one_mul]
    rwa [inv_inv, hDeq, hbeq] at hback
  · exact halfElem_mem_localMaxOrderSet_scale u D hD a b

private lemma halfElem_mem_p_mul_scale {p : ℕ} [Fact p.Prime]
    (u : (PadicInt p)ˣ) (D : PadicInt p) (hD : D ∈ localFundDisc p) (a b : PadicInt p)
    (h : ∃ ξ ∈ localMaxOrderSet p D, halfElem D a b = (p : localQuadAlg p D) * ξ) :
    ∃ ξ ∈ localMaxOrderSet p (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D),
      halfElem (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D) a ((u : PadicInt p) * b) =
        (p : localQuadAlg p (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D)) * ξ := by
  set D₁ : PadicInt p := ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D
  have hD₁ : D₁ ∈ localFundDisc p := unit_sq_mul_mem_localFundDisc p u⁻¹ D hD
  have himg : halfElem D a b ∈ ((p : localQuadAlg p D) * ·) '' localMaxOrderSet p D := by
    rcases h with ⟨ξ, hξ, hx⟩
    exact ⟨ξ, hξ, hx.symm⟩
  suffices hres :
      halfElem D₁ a ((u : PadicInt p) * b) ∈
        ((p : localQuadAlg p D₁) * ·) '' localMaxOrderSet p D₁ by
    rcases hres with ⟨ξ, hξ, hx⟩
    exact ⟨ξ, hξ, hx.symm⟩
  by_cases hp : p = 2
  · subst hp
    simp only [Nat.cast_ofNat] at himg ⊢
    rw [halfElem_eq_smul] at himg ⊢
    obtain ⟨a', b', ha', hb', hdvd⟩ :=
      (((localOrder_mem_iff 2 D hD).2.1.1 a b).2 rfl).2.mp himg
    refine (((localOrder_mem_iff 2 D₁ hD₁).2.1.1 a ((u : PadicInt 2) * b)).2 rfl).2.mpr ?_
    exact ⟨a', (u : PadicInt 2) * b', ha', by rw [hb']; ring,
      padicInt_two_dvd_sub_scale u D a' b' hdvd⟩
  · rw [halfElem_eq_smul] at himg ⊢
    obtain ⟨ha, hb⟩ := (((localOrder_mem_iff p D hD).2.1.1 a b).1 hp).2.mp himg
    exact (((localOrder_mem_iff p D₁ hD₁).2.1.1 a ((u : PadicInt p) * b)).1 hp).2.mpr
      ⟨ha, dvd_mul_of_dvd_right hb _⟩

private lemma halfElem_mem_p_mul_scale_iff {p : ℕ} [Fact p.Prime]
    (u : (PadicInt p)ˣ) (D : PadicInt p) (hD : D ∈ localFundDisc p) (a b : PadicInt p) :
    (∃ ξ ∈ localMaxOrderSet p (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D),
        halfElem (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D) a ((u : PadicInt p) * b) =
          (p : localQuadAlg p (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D)) * ξ) ↔
      (∃ ξ ∈ localMaxOrderSet p D,
        halfElem D a b = (p : localQuadAlg p D) * ξ) := by
  constructor
  · intro h
    have hD₁ : ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D ∈ localFundDisc p :=
      unit_sq_mul_mem_localFundDisc p u⁻¹ D hD
    have hback := halfElem_mem_p_mul_scale u⁻¹ _ hD₁ a ((u : PadicInt p) * b) h
    have hDeq :
        (u : PadicInt p) ^ 2 * (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D) = D := by
      calc (u : PadicInt p) ^ 2 * (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D)
          = ((u : PadicInt p) * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)) ^ 2 * D := by ring
        _ = D := by rw [u.mul_inv, one_pow, one_mul]
    have hbeq : ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * ((u : PadicInt p) * b) = b := by
      rw [← mul_assoc, u.inv_mul, one_mul]
    rwa [inv_inv, hDeq, hbeq] at hback
  · exact halfElem_mem_p_mul_scale u D hD a b

private lemma syzygy_scale {F : Type*} [Field F] (x : Fin 4 → F) (s u : F)
    (hs : s ≠ 0) (hu : u ≠ 0) :
    syzygyY (fun i => u * x i) (s * u) = syzygyY x s ∧
    syzygyZ (fun i => u * x i) (s * u) = syzygyZ x s ∧
    syzygyR (fun i => u * x i) (s * u) = syzygyR x s ∧
    syzygyD (fun i => u * x i) (s * u) = u⁻¹ ^ 2 * syzygyD x s ∧
    syzygyU1 (fun i => u * x i) (s * u) = syzygyU1 x s ∧
    syzygyU2 (fun i => u * x i) (s * u) = syzygyU2 x s ∧
    syzygyW1 (fun i => u * x i) (s * u) = syzygyW1 x s ∧
    syzygyW2 (fun i => u * x i) (s * u) = syzygyW2 x s := by
  have hsu : s * u ≠ 0 := mul_ne_zero hs hu
  have hY : syzygyY (fun i => u * x i) (s * u) = syzygyY x s := by
    simp only [syzygyY]
    rw [div_eq_div_iff (pow_ne_zero 2 hsu) (pow_ne_zero 2 hs)]
    ring
  have hZ : syzygyZ (fun i => u * x i) (s * u) = syzygyZ x s := by
    simp only [syzygyZ]
    rw [div_eq_div_iff (pow_ne_zero 2 hsu) (pow_ne_zero 2 hs)]
    ring
  have hR : syzygyR (fun i => u * x i) (s * u) = syzygyR x s := by
    simp only [syzygyR]
    rw [div_eq_div_iff (pow_ne_zero 2 hsu) (pow_ne_zero 2 hs)]
    ring
  have hD : syzygyD (fun i => u * x i) (s * u) = u⁻¹ ^ 2 * syzygyD x s := by
    simp only [syzygyD, hY, hZ, hR]
    rw [mul_pow, ← div_div, div_eq_inv_mul, ← inv_pow]
  have hU1 : syzygyU1 (fun i => u * x i) (s * u) = syzygyU1 x s := by
    simp only [syzygyU1, hY, hZ]
    rw [div_eq_div_iff hsu hs]
    ring
  have hU2 : syzygyU2 (fun i => u * x i) (s * u) = syzygyU2 x s := by
    simp only [syzygyU2, hY, hZ]
    rw [div_eq_div_iff hsu hs]
    ring
  have hW1 : syzygyW1 (fun i => u * x i) (s * u) = syzygyW1 x s := by
    simp only [syzygyW1]
    rw [div_eq_div_iff (pow_ne_zero 3 hsu) (pow_ne_zero 3 hs)]
    ring
  have hW2 : syzygyW2 (fun i => u * x i) (s * u) = syzygyW2 x s := by
    simp only [syzygyW2]
    rw [div_eq_div_iff (pow_ne_zero 3 hsu) (pow_ne_zero 3 hs)]
    ring
  exact ⟨hY, hZ, hR, hD, hU1, hU2, hW1, hW2⟩

private lemma exists_padicInt_unit_part (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s) :
    ∃ u : (PadicInt p)ˣ,
      (s : PadicInt p) = (p : PadicInt p) ^ padicValNat p s * (u : PadicInt p) := by
  set k := padicValNat p s
  have hs0 : s ≠ 0 := by omega
  have hp_prime : p.Prime := Fact.out
  have hp1 : p ≠ 1 := hp_prime.ne_one
  have hb : padicValNat p s = multiplicity p s := by
    first | exact Nat.padicValNat_def | exact Nat.padicValNat_def hs0 | exact Nat.padicValNat_def hp1 | exact Nat.padicValNat_def.symm | exact padicValNat_def | exact padicValNat_def hs0 | exact padicValNat_def hp1 | exact padicValNat_def.symm | exact (padicValNat_def.trans Nat.padicValNat_def) | exact ((padicValNat_def hs0).trans (Nat.padicValNat_def hs0)) | exact ((padicValNat_def hp1).trans (Nat.padicValNat_def hp1)) | rw [Nat.padicValNat_def] | rw [padicValNat_def] | simp only [Nat.padicValNat_def] | simp only [Nat.padicValNat_def, hs0] | simp only [padicValNat_def] | simp only [padicValNat_def, hs0]
  have hk : k = multiplicity p s := hb
  have hdvd : p ^ k ∣ s := by
    rw [hk]
    exact pow_padicValNat_dvd p s
  set m := s / p ^ k
  have hsm : s = p ^ k * m := (Nat.mul_div_cancel' hdvd).symm
  have hpm : ¬ p ∣ m := by
    intro h
    have h1 : p ^ (k + 1) ∣ s := by
      rw [hsm, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ k) h
    have h2 : k + 1 ≤ k := by
      have h3 : k + 1 ≤ multiplicity p s := (padicValNat_dvd_iff_le hs0).mp h1
      rwa [← hk] at h3
    omega
  have hm0 : m ≠ 0 := by
    intro h
    exact hpm (h ▸ dvd_zero p)
  have hm_ne : (m : PadicInt p) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hspec := PadicInt.unitCoeff_spec hm_ne
  have hval0 : (m : PadicInt p).valuation = 0 := by
    by_contra hv
    have hp_dvd_m : (p : PadicInt p) ∣ (m : PadicInt p) := by
      rw [hspec]
      have h1 : (p : PadicInt p) ∣ (p : PadicInt p) ^ (m : PadicInt p).valuation :=
        dvd_pow_self (p : PadicInt p) hv
      exact dvd_mul_of_dvd_right h1 _
    rcases hp_dvd_m with ⟨q, hq⟩
    have hz := congrArg (PadicInt.toZModPow 1) hq
    simp only [map_mul, map_natCast] at hz
    have hp0 : (p : ZMod (p ^ 1)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, pow_one]
    rw [hp0, zero_mul, ZMod.natCast_eq_zero_iff, pow_one] at hz
    exact hpm hz
  refine ⟨PadicInt.unitCoeff hm_ne, ?_⟩
  have hmu : (m : PadicInt p) = (PadicInt.unitCoeff hm_ne : PadicInt p) := by
    have h := hspec
    rw [hval0, pow_zero, mul_one] at h
    exact h
  calc (s : PadicInt p)
      = ((p ^ k * m : ℕ) : PadicInt p) := by rw [← hsm]
    _ = (p : PadicInt p) ^ k * (m : PadicInt p) := by push_cast; rfl
    _ = (p : PadicInt p) ^ k * (PadicInt.unitCoeff hm_ne : PadicInt p) :=
          congrArg ((p : PadicInt p) ^ k * ·) hmu

theorem localValidSet_measure_eq_sigmaLocal (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s) :
    (∃ u : (PadicInt p)ˣ,
      (s : PadicInt p) = (p : PadicInt p) ^ padicValNat p s * (u : PadicInt p) ∧
      localValidSet p s =
        (fun x : Fin 4 → PadicInt p => (u : PadicInt p) • x) ''
          localValidSetPow p (padicValNat p s)) ∧
    padicMeasPi p 4 (localValidSet p s) =
      padicMeasPi p 4 (localValidSetPow p (padicValNat p s)) ∧
    (padicMeasPi p 4 (localValidSet p s)).toReal = sigmaLocal p (padicValNat p s) := by
  have hp_prime : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  set k := padicValNat p s
  obtain ⟨u, hsu⟩ := exists_padicInt_unit_part p s hs
  have hu_coe_ne : ((u : PadicInt p) : Padic p) ≠ 0 := by
    intro h
    have h1 : ((u : PadicInt p) : Padic p) * (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) : Padic p) = 1 := by
      rw [← PadicInt.coe_mul, u.mul_inv, PadicInt.coe_one]
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hu_inv_coe :
      (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) : Padic p) = ((u : PadicInt p) : Padic p)⁻¹ := by
    apply mul_left_cancel₀ hu_coe_ne
    rw [mul_inv_cancel₀ hu_coe_ne, ← PadicInt.coe_mul, u.mul_inv, PadicInt.coe_one]
  have hpk_ne : ((p ^ k : ℕ) : Padic p) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k hp_prime.ne_zero)
  have hsuQ : (s : Padic p) = ((p ^ k : ℕ) : Padic p) * ((u : PadicInt p) : Padic p) := by
    have h1 := congrArg (fun z : PadicInt p => (z : Padic p)) hsu
    simpa [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] using h1
  have hmem_iff : ∀ x' : Fin 4 → PadicInt p,
      (u : PadicInt p) • x' ∈ localValidSet p s ↔ x' ∈ localValidSetPow p k := by
    intro x'
    set x'Q : Fin 4 → Padic p := fun i => (x' i : Padic p)
    set s'Q : Padic p := ((p ^ k : ℕ) : Padic p)
    set uQ : Padic p := ((u : PadicInt p) : Padic p)
    have huxQ : (fun i : Fin 4 => (((u : PadicInt p) • x') i : Padic p)) =
        fun i => uQ * x'Q i := by
      ext i
      simp [uQ, x'Q, Pi.smul_apply, smul_eq_mul]
    obtain ⟨hY, hZ, hR, hD, hU1, hU2, hW1, hW2⟩ := syzygy_scale x'Q s'Q uQ hpk_ne hu_coe_ne
    have hk_eq : padicValNat p (p ^ k) = k := by
      have hb2 : padicValNat p (p ^ k) = multiplicity p (p ^ k) := by
        first | exact Nat.padicValNat_def | exact Nat.padicValNat_def (pow_ne_zero k hp0) | exact Nat.padicValNat_def.symm | exact padicValNat_def | exact padicValNat_def (pow_ne_zero k hp0) | exact padicValNat_def.symm | rw [Nat.padicValNat_def] | rw [padicValNat_def] | simp only [Nat.padicValNat_def] | simp only [padicValNat_def]
      rw [hb2]
      first | exact Nat.multiplicity_prime_pow k | exact padicValNat.prime_pow k
    have hpdvd_iff : ∀ D' : PadicInt p,
        (p : PadicInt p) ∣ ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D' ↔
          (p : PadicInt p) ∣ D' := by
      intro D'
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨(u : PadicInt p) ^ 2 * q, ?_⟩
        calc D'
            = ((u : PadicInt p) * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p)) ^ 2 * D' := by
                rw [u.mul_inv, one_pow, one_mul]
          _ = (u : PadicInt p) ^ 2 * (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D') := by ring
          _ = (u : PadicInt p) ^ 2 * ((p : PadicInt p) * q) := by rw [hq]
          _ = (p : PadicInt p) * ((u : PadicInt p) ^ 2 * q) := by ring
      · intro h
        exact dvd_mul_of_dvd_right h _
    have hbody : ∀ (y z r D' u₁ u₂ w₁ w₂ : PadicInt p)
        (hD' : D' ∈ localFundDisc p),
        let D : PadicInt p := ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D'
        (halfElem D u₁ ((u : PadicInt p) * x' 0) ∈ localMaxOrderSet p D ∧
         halfElem D u₂ ((u : PadicInt p) * x' 1) ∈ localMaxOrderSet p D ∧
         halfElem D r ((u : PadicInt p) * ((p ^ k : ℕ) : PadicInt p)) ∈ localMaxOrderSet p D ∧
         halfElem D w₁ ((u : PadicInt p) * x' 2) ∈ localMaxOrderSet p D ∧
         halfElem D w₂ ((u : PadicInt p) * x' 3) ∈ localMaxOrderSet p D ∧
         (1 ≤ k →
           (((p : PadicInt p) ∣ D → ¬ ((p : PadicInt p) ^ 2 ∣ y) ∧ ¬ ((p : PadicInt p) ^ 2 ∣ z)) ∧
            (¬ ((p : PadicInt p) ∣ D) →
              (¬ ∃ ξ ∈ localMaxOrderSet p D,
                  halfElem D w₁ ((u : PadicInt p) * x' 2) = (p : localQuadAlg p D) * ξ) ∧
              (¬ ∃ ξ ∈ localMaxOrderSet p D,
                  halfElem D w₂ ((u : PadicInt p) * x' 3) = (p : localQuadAlg p D) * ξ))))) ↔
        (halfElem D' u₁ (x' 0) ∈ localMaxOrderSet p D' ∧
         halfElem D' u₂ (x' 1) ∈ localMaxOrderSet p D' ∧
         halfElem D' r ((p ^ k : ℕ) : PadicInt p) ∈ localMaxOrderSet p D' ∧
         halfElem D' w₁ (x' 2) ∈ localMaxOrderSet p D' ∧
         halfElem D' w₂ (x' 3) ∈ localMaxOrderSet p D' ∧
         (1 ≤ k →
           (((p : PadicInt p) ∣ D' → ¬ ((p : PadicInt p) ^ 2 ∣ y) ∧ ¬ ((p : PadicInt p) ^ 2 ∣ z)) ∧
            (¬ ((p : PadicInt p) ∣ D') →
              (¬ ∃ ξ ∈ localMaxOrderSet p D',
                  halfElem D' w₁ (x' 2) = (p : localQuadAlg p D') * ξ) ∧
              (¬ ∃ ξ ∈ localMaxOrderSet p D',
                  halfElem D' w₂ (x' 3) = (p : localQuadAlg p D') * ξ))))) := by
      intro y z r D' u₁ u₂ w₁ w₂ hD'
      simp only [halfElem_mem_localMaxOrderSet_scale_iff u D' hD',
        halfElem_mem_p_mul_scale_iff u D' hD', hpdvd_iff D']
    constructor
    · rintro ⟨y, z, r, D, u₁, u₂, w₁, w₂, hy, hz, hr, hDeq, hu₁, hu₂, hw₁, hw₂, hDmem, hrest⟩
      rw [huxQ, hsuQ, hY] at hy
      rw [huxQ, hsuQ, hZ] at hz
      rw [huxQ, hsuQ, hR] at hr
      rw [huxQ, hsuQ, hD] at hDeq
      rw [huxQ, hsuQ, hU1] at hu₁
      rw [huxQ, hsuQ, hU2] at hu₂
      rw [huxQ, hsuQ, hW1] at hw₁
      rw [huxQ, hsuQ, hW2] at hw₂
      set D' : PadicInt p := (u : PadicInt p) ^ 2 * D
      have hD_from_D' : ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D' = D := by
        calc ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * ((u : PadicInt p) ^ 2 * D)
            = (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * (u : PadicInt p)) ^ 2 * D := by ring
          _ = D := by rw [u.inv_mul, one_pow, one_mul]
      have hD'mem : D' ∈ localFundDisc p := unit_sq_mul_mem_localFundDisc p u D hDmem
      have hD'eq : (D' : Padic p) = syzygyD x'Q s'Q := by
        simp only [D', PadicInt.coe_mul, PadicInt.coe_pow]
        rw [hDeq, ← mul_assoc, ← mul_pow]
        change (uQ * uQ⁻¹) ^ 2 * syzygyD x'Q s'Q = syzygyD x'Q s'Q
        rw [mul_inv_cancel₀ hu_coe_ne, one_pow, one_mul]
      refine ⟨y, z, r, D', u₁, u₂, w₁, w₂, hy, hz, hr, hD'eq, hu₁, hu₂, hw₁, hw₂, hD'mem, ?_⟩
      have hrest' := (hbody y z r D' u₁ u₂ w₁ w₂ hD'mem).mp
      rw [hD_from_D'] at hrest'
      have hpre :
          halfElem D u₁ ((u : PadicInt p) * x' 0) ∈ localMaxOrderSet p D ∧
          halfElem D u₂ ((u : PadicInt p) * x' 1) ∈ localMaxOrderSet p D ∧
          halfElem D r ((u : PadicInt p) * ((p ^ k : ℕ) : PadicInt p)) ∈ localMaxOrderSet p D ∧
          halfElem D w₁ ((u : PadicInt p) * x' 2) ∈ localMaxOrderSet p D ∧
          halfElem D w₂ ((u : PadicInt p) * x' 3) ∈ localMaxOrderSet p D ∧
          (1 ≤ k →
            (((p : PadicInt p) ∣ D → ¬ ((p : PadicInt p) ^ 2 ∣ y) ∧ ¬ ((p : PadicInt p) ^ 2 ∣ z)) ∧
             (¬ ((p : PadicInt p) ∣ D) →
               (¬ ∃ ξ ∈ localMaxOrderSet p D,
                   halfElem D w₁ ((u : PadicInt p) * x' 2) = (p : localQuadAlg p D) * ξ) ∧
               (¬ ∃ ξ ∈ localMaxOrderSet p D,
                   halfElem D w₂ ((u : PadicInt p) * x' 3) = (p : localQuadAlg p D) * ξ)))) := by
        simp only [syzygyAlpha1, syzygyAlpha2, syzygyGamma, syzygyBeta1, syzygyBeta2,
          huxQ, hsuQ, hU1, hU2, hR, hW1, hW2, ← hu₁, ← hu₂, ← hr, ← hw₁, ← hw₂] at hrest
        simpa only [halfElem, Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, PadicInt.coe_natCast,
          uQ, s'Q, mul_comm ((p ^ k : ℕ) : Padic p) ((u : PadicInt p) : Padic p)] using hrest
      have hout := hrest' hpre
      simpa only [halfElem, syzygyAlpha1, syzygyAlpha2, syzygyGamma, syzygyBeta1, syzygyBeta2,
        hk_eq, ← hu₁, ← hu₂, ← hr, ← hw₁, ← hw₂, x'Q, s'Q, PadicInt.coe_natCast] using hout
    · rintro ⟨y, z, r, D', u₁, u₂, w₁, w₂, hy, hz, hr, hD'eq, hu₁, hu₂, hw₁, hw₂, hD'mem, hrest⟩
      set D : PadicInt p := ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ 2 * D'
      have hDmem : D ∈ localFundDisc p := unit_sq_mul_mem_localFundDisc p u⁻¹ D' hD'mem
      have hDeq : (D : Padic p) = syzygyD (fun i => uQ * x'Q i) (s'Q * uQ) := by
        rw [hD]
        simp only [D, PadicInt.coe_mul, PadicInt.coe_pow, hu_inv_coe, hD'eq, uQ, x'Q, s'Q]
      refine ⟨y, z, r, D, u₁, u₂, w₁, w₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDmem, ?_⟩
      · rw [huxQ, hsuQ, hY]; exact hy
      · rw [huxQ, hsuQ, hZ]; exact hz
      · rw [huxQ, hsuQ, hR]; exact hr
      · rw [huxQ, hsuQ]; exact hDeq
      · rw [huxQ, hsuQ, hU1]; exact hu₁
      · rw [huxQ, hsuQ, hU2]; exact hu₂
      · rw [huxQ, hsuQ, hW1]; exact hw₁
      · rw [huxQ, hsuQ, hW2]; exact hw₂
      · have hpre :
            halfElem D' u₁ (x' 0) ∈ localMaxOrderSet p D' ∧
            halfElem D' u₂ (x' 1) ∈ localMaxOrderSet p D' ∧
            halfElem D' r ((p ^ k : ℕ) : PadicInt p) ∈ localMaxOrderSet p D' ∧
            halfElem D' w₁ (x' 2) ∈ localMaxOrderSet p D' ∧
            halfElem D' w₂ (x' 3) ∈ localMaxOrderSet p D' ∧
            (1 ≤ k →
              (((p : PadicInt p) ∣ D' → ¬ ((p : PadicInt p) ^ 2 ∣ y) ∧ ¬ ((p : PadicInt p) ^ 2 ∣ z)) ∧
               (¬ ((p : PadicInt p) ∣ D') →
                 (¬ ∃ ξ ∈ localMaxOrderSet p D',
                     halfElem D' w₁ (x' 2) = (p : localQuadAlg p D') * ξ) ∧
                 (¬ ∃ ξ ∈ localMaxOrderSet p D',
                     halfElem D' w₂ (x' 3) = (p : localQuadAlg p D') * ξ)))) := by
          simpa only [halfElem, syzygyAlpha1, syzygyAlpha2, syzygyGamma, syzygyBeta1, syzygyBeta2,
            hk_eq, ← hu₁, ← hu₂, ← hr, ← hw₁, ← hw₂, x'Q, s'Q, PadicInt.coe_natCast] using hrest
        have hout := (hbody y z r D' u₁ u₂ w₁ w₂ hD'mem).mpr hpre
        simp only [syzygyAlpha1, syzygyAlpha2, syzygyGamma, syzygyBeta1, syzygyBeta2,
          huxQ, hsuQ, hU1, hU2, hR, hW1, hW2]
        simp only [x'Q, s'Q, uQ, ← hu₁, ← hu₂, ← hr, ← hw₁, ← hw₂,
          Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul,
          mul_comm ((p ^ k : ℕ) : Padic p) ((u : PadicInt p) : Padic p)]
        simp only [halfElem, PadicInt.coe_mul, PadicInt.coe_natCast] at hout
        dsimp only [D, k] at hout ⊢
        exact hout
  have hset : localValidSet p s =
      (fun x : Fin 4 → PadicInt p => (u : PadicInt p) • x) '' localValidSetPow p k := by
    ext x
    constructor
    · intro hx
      refine ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) • x, ?_, ?_⟩
      · rw [← hmem_iff, smul_smul, u.mul_inv, one_smul]
        exact hx
      · dsimp only
        rw [smul_smul, u.mul_inv, one_smul]
    · rintro ⟨x', hx', rfl⟩
      exact (hmem_iff x').mpr hx'
  have hmeas : padicMeasPi p 4 (localValidSet p s) = padicMeasPi p 4 (localValidSetPow p k) := by
    let Uinv : Matrix.GeneralLinearGroup (Fin 4) (PadicInt p) :=
      { val := ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) • (1 : Matrix (Fin 4) (Fin 4) (PadicInt p))
        inv := (u : PadicInt p) • (1 : Matrix (Fin 4) (Fin 4) (PadicInt p))
        val_inv := by rw [smul_mul_smul_comm, mul_one, u.inv_mul, one_smul]
        inv_val := by rw [smul_mul_smul_comm, mul_one, u.mul_inv, one_smul] }
    have hpre :
        Matrix.mulVec (Uinv : Matrix (Fin 4) (Fin 4) (PadicInt p)) ⁻¹' localValidSetPow p k =
          (fun x : Fin 4 → PadicInt p => (u : PadicInt p) • x) '' localValidSetPow p k := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Uinv,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      constructor
      · intro hx
        exact ⟨((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) • x, hx,
          by rw [smul_smul, u.mul_inv, one_smul]⟩
      · rintro ⟨y, hy, rfl⟩
        rwa [smul_smul, u.inv_mul, one_smul]
    have hmp := (padicMeas_linear_image p 4 (by norm_num)).2.2.1 Uinv
    have hopen : IsOpen (localValidSetPow p k) :=
      (localValidSet_mod_pow p (p ^ k) (Nat.one_le_pow k p hp_prime.pos)).2.2.1
    rw [hset, ← hpre, hmp.measure_preimage hopen.measurableSet.nullMeasurableSet]
  refine ⟨⟨u, hsu, hset⟩, hmeas, ?_⟩
  unfold sigmaLocal
  rw [hmeas]

end Cl3DhN2Lattice
end
