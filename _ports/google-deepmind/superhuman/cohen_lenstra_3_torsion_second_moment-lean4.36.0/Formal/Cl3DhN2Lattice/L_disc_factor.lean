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
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma mod_pow_two_of_padicInt_eq {D r e : ℕ} {k : PadicInt 2}
    (hk : (D : PadicInt 2) = (r : PadicInt 2) + ((2 ^ e : ℕ) : PadicInt 2) * k) :
    D % 2 ^ e = r % 2 ^ e := by
  have h := congrArg (PadicInt.toZModPow e) hk
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero] at h
  exact (ZMod.natCast_eq_natCast_iff' D r (2 ^ e)).mp h

private lemma mem_localFundDisc_two_iff (D : ℕ) :
    (D : PadicInt 2) ∈ localFundDisc 2 ↔ D % 4 = 3 ∨ D % 16 = 4 ∨ D % 16 = 8 := by
  unfold localFundDisc
  rw [if_pos rfl, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩)
    · left
      have h := mod_pow_two_of_padicInt_eq (D := D) (r := 3) (e := 2) (k := k)
        (by push_cast; exact hk)
      omega
    · right; left
      have h := mod_pow_two_of_padicInt_eq (D := D) (r := 4) (e := 4) (k := k)
        (by push_cast; exact hk)
      omega
    · right; right
      have h := mod_pow_two_of_padicInt_eq (D := D) (r := 8) (e := 4) (k := k)
        (by push_cast; exact hk)
      omega
  · rintro (h3 | h4 | h8)
    · left
      refine ⟨((D / 4 : ℕ) : PadicInt 2), ?_⟩
      have hD : (D : PadicInt 2) = ((3 + 4 * (D / 4) : ℕ) : PadicInt 2) := by
        congr 1; omega
      push_cast at hD
      exact hD
    · right; left
      refine ⟨((D / 16 : ℕ) : PadicInt 2), ?_⟩
      have hD : (D : PadicInt 2) = ((4 + 16 * (D / 16) : ℕ) : PadicInt 2) := by
        congr 1; omega
      push_cast at hD
      exact hD
    · right; right
      refine ⟨((D / 16 : ℕ) : PadicInt 2), ?_⟩
      have hD : (D : PadicInt 2) = ((8 + 16 * (D / 16) : ℕ) : PadicInt 2) := by
        congr 1; omega
      push_cast at hD
      exact hD

private lemma nat_squarefree_iff_forall_prime_sq (n : ℕ) :
    Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  constructor
  · intro hn p hp hdvd
    rw [sq] at hdvd
    exact hp.ne_one (Nat.isUnit_iff.mp (hn p hdvd))
  · intro h x hx
    by_contra hxu
    have hx1 : x ≠ 1 := fun h1 => hxu (h1 ▸ isUnit_one)
    rcases eq_or_ne x 0 with rfl | _
    · simp only [mul_zero, zero_dvd_iff] at hx
      exact h 2 Nat.prime_two (hx ▸ dvd_zero _)
    · have hp : x.minFac.Prime := Nat.minFac_prime hx1
      have hpdvd : x.minFac ∣ x := Nat.minFac_dvd x
      have hp2 : x.minFac ^ 2 ∣ n := by
        rw [sq]
        exact (mul_dvd_mul hpdvd hpdvd).trans hx
      exact h x.minFac hp hp2

private lemma nat_exists_sq_mul_squarefree :
    ∀ D : ℕ, 1 ≤ D → ∃ m d : ℕ, 1 ≤ m ∧ 1 ≤ d ∧ Squarefree d ∧ D = m ^ 2 * d := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD
    by_cases hsq : Squarefree D
    · exact ⟨1, D, le_rfl, hD, hsq, by ring⟩
    · rw [nat_squarefree_iff_forall_prime_sq] at hsq
      push Not at hsq
      rcases hsq with ⟨p, hp, q, hDq⟩
      have hp2 : 4 ≤ p ^ 2 := by
        have := hp.two_le
        nlinarith
      have hq1 : 1 ≤ q := by nlinarith
      have hqlt : q < D := by nlinarith
      rcases ih q hqlt hq1 with ⟨m, d, hm, hd, hdsq, hqeq⟩
      refine ⟨p * m, d, by nlinarith [hp.two_le], hd, hdsq, ?_⟩
      rw [hDq, hqeq]
      ring

private lemma isNegFundDisc_iff_local (D : ℕ) :
    IsNegFundDisc D ↔
      (D : PadicInt 2) ∈ localFundDisc 2 ∧
        ∀ p : ℕ, p.Prime → Odd p → ¬ (p ^ 2 ∣ D) := by
  rw [mem_localFundDisc_two_iff]
  constructor
  · rintro (⟨hmod, hsq⟩ | ⟨m, rfl, hm_mod, hm_sq⟩)
    · exact ⟨Or.inl hmod, fun p hp _ => (nat_squarefree_iff_forall_prime_sq D).mp hsq p hp⟩
    · refine ⟨by omega, fun p hp hpodd hdvd => ?_⟩
      have hcop2 : Nat.Coprime p 2 := Nat.coprime_two_right.mpr hpodd
      have hcop4 : Nat.Coprime (p ^ 2) 4 := hcop2.pow 2 2
      have hpm : p ^ 2 ∣ m := hcop4.dvd_of_dvd_mul_left hdvd
      exact (nat_squarefree_iff_forall_prime_sq m).mp hm_sq p hp hpm
  · rintro ⟨h2, hodd⟩
    rcases h2 with h3 | h48
    · left
      refine ⟨h3, (nat_squarefree_iff_forall_prime_sq D).mpr fun p hp hdvd => ?_⟩
      rcases hp.eq_two_or_odd with rfl | hpodd
      · rcases hdvd with ⟨k, hk⟩; omega
      · exact hodd p hp (Nat.odd_iff.mpr hpodd) hdvd
    · right
      refine ⟨D / 4, by omega, by omega,
        (nat_squarefree_iff_forall_prime_sq (D / 4)).mpr fun p hp hdvd => ?_⟩
      rcases hp.eq_two_or_odd with rfl | hpodd
      · rcases hdvd with ⟨k, hk⟩; omega
      · exact hodd p hp (Nat.odd_iff.mpr hpodd) (hdvd.trans ⟨4, by omega⟩)

private lemma eq_one_of_sq_mul_isNegFundDisc_eq {a b D₁ D₂ : ℕ}
    (hcop : Nat.Coprime a b)
    (hD₁ : IsNegFundDisc D₁) (hD₂ : IsNegFundDisc D₂)
    (heq : a ^ 2 * D₁ = b ^ 2 * D₂) : a = 1 := by
  by_contra ha1
  have hp : a.minFac.Prime := Nat.minFac_prime ha1
  have hpa : a.minFac ∣ a := Nat.minFac_dvd a
  have hpb : Nat.Coprime a.minFac b := hcop.coprime_dvd_left hpa
  have hp2D2 : a.minFac ^ 2 ∣ D₂ := by
    have hp2_mul : a.minFac ^ 2 ∣ b ^ 2 * D₂ :=
      heq ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpa 2) D₁
    exact (hpb.pow 2 2).dvd_of_dvd_mul_left hp2_mul
  rcases hp.eq_two_or_odd with hp2 | hpodd
  · rw [hp2] at hpa hpb hp2D2
    rcases hpa with ⟨a', ha'⟩
    have hbodd : Odd b := Nat.coprime_two_left.mp hpb
    rcases hbodd with ⟨b', hb'⟩
    rcases hD₂ with ⟨hD₂mod, _⟩ | ⟨m₂, rfl, hm₂mod, _⟩
    · rcases hp2D2 with ⟨k, hk⟩; omega
    · have h4 : 4 * (a' ^ 2 * D₁) = 4 * ((2 * b' + 1) ^ 2 * m₂) := by
        rw [ha', hb'] at heq
        linarith [show (2 * a') ^ 2 * D₁ = 4 * (a' ^ 2 * D₁) by ring,
                  show (2 * b' + 1) ^ 2 * (4 * m₂) = 4 * ((2 * b' + 1) ^ 2 * m₂) by ring]
      have heq' : a' ^ 2 * D₁ = (2 * b' + 1) ^ 2 * m₂ := by omega
      have hD₁mod : D₁ % 4 = 0 ∨ D₁ % 4 = 3 := by
        rcases hD₁ with ⟨h, _⟩ | ⟨m₁, rfl, _, _⟩
        · exact Or.inr h
        · left; omega
      have ha'sq : a' ^ 2 % 4 = 0 ∨ a' ^ 2 % 4 = 1 := by
        rcases Nat.even_or_odd a' with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left
          have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
          omega
        · right
          have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
          omega
      have hb'sq : (2 * b' + 1) ^ 2 % 4 = 1 := by
        have : (2 * b' + 1) ^ 2 = 4 * (b' ^ 2 + b') + 1 := by ring
        omega
      have hmod : (a' ^ 2 % 4 * (D₁ % 4)) % 4 = ((2 * b' + 1) ^ 2 % 4 * (m₂ % 4)) % 4 := by
        rw [← Nat.mul_mod, ← Nat.mul_mod, heq']
      rw [hb'sq, one_mul, Nat.mod_mod] at hmod
      rcases hD₁mod with h1 | h1 <;> rcases ha'sq with h2 | h2 <;>
        rw [h1, h2] at hmod <;> omega
  · exact ((isNegFundDisc_iff_local D₂).mp hD₂).2 a.minFac hp (Nat.odd_iff.mpr hpodd) hp2D2

theorem disc_unique_factorization (D : ℕ) (hD : 1 ≤ D) :
    ((IsNegFundDisc D ↔
        (D : PadicInt 2) ∈ localFundDisc 2 ∧
          ∀ p : ℕ, p.Prime → Odd p → ¬ (p ^ 2 ∣ D)) ∧
      (IsNegFundDisc D → 3 ≤ D)) ∧
    (IsNegDisc D →
      ∃! fd : ℕ × ℕ, 1 ≤ fd.1 ∧ IsNegFundDisc fd.2 ∧ D = fd.1 ^ 2 * fd.2) ∧
    (∀ f D₀ : ℕ, 1 ≤ f → IsNegFundDisc D₀ → D = f ^ 2 * D₀ →
      ((D : PadicInt 2) ∈ localFundDisc 2 ↔ Odd f)) := by
  refine ⟨⟨isNegFundDisc_iff_local D, ?_⟩, ?_, ?_⟩
  · rintro (⟨hmod, _⟩ | ⟨m, rfl, hm_mod, _⟩) <;> omega
  · rintro ⟨_, hDmod⟩
    obtain ⟨m, d₁, hm, _hd₁, hd₁sq, hDeq⟩ := nat_exists_sq_mul_squarefree D hD
    have hd₁_not0 : d₁ % 4 ≠ 0 := by
      intro h0
      exact (nat_squarefree_iff_forall_prime_sq d₁).mp hd₁sq 2 Nat.prime_two
        ⟨d₁ / 4, by omega⟩
    have hex : ∃ fd : ℕ × ℕ, 1 ≤ fd.1 ∧ IsNegFundDisc fd.2 ∧ D = fd.1 ^ 2 * fd.2 := by
      by_cases h3 : d₁ % 4 = 3
      · exact ⟨(m, d₁), hm, Or.inl ⟨h3, hd₁sq⟩, hDeq⟩
      · have hm_even : m % 2 = 0 := by
          by_contra hm_odd
          set k := m / 2
          have hm1 : m = 2 * k + 1 := by omega
          have hmsq : m ^ 2 % 4 = 1 := by
            have : m ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hm1]; ring
            omega
          have hmod : D % 4 = d₁ % 4 := by
            rw [hDeq, Nat.mul_mod, hmsq, one_mul, Nat.mod_mod]
          omega
        set m' := m / 2
        have hm2 : m = 2 * m' := by omega
        refine ⟨(m', 4 * d₁), by omega, Or.inr ⟨d₁, rfl, by omega, hd₁sq⟩, ?_⟩
        rw [hDeq, hm2]
        ring
    rcases hex with ⟨⟨f₁, D₁⟩, hf₁, hD₁, hDeq₁⟩
    refine ⟨(f₁, D₁), ⟨hf₁, hD₁, hDeq₁⟩, ?_⟩
    rintro ⟨f₂, D₂⟩ ⟨_hf₂, hD₂, hDeq₂⟩
    dsimp only at hf₁ hD₁ hDeq₁ hD₂ hDeq₂ ⊢
    have heq : f₁ ^ 2 * D₁ = f₂ ^ 2 * D₂ := hDeq₁.symm.trans hDeq₂
    set g := Nat.gcd f₁ f₂
    have hg : 0 < g := Nat.gcd_pos_of_pos_left f₂ (by omega)
    set a := f₁ / g
    set b := f₂ / g
    have hf₁_eq : f₁ = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left f₁ f₂)).symm
    have hf₂_eq : f₂ = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right f₁ f₂)).symm
    have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
    have hab : a ^ 2 * D₁ = b ^ 2 * D₂ := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ 2)
      calc g ^ 2 * (a ^ 2 * D₁) = (g * a) ^ 2 * D₁ := by ring
        _ = f₁ ^ 2 * D₁ := by rw [← hf₁_eq]
        _ = f₂ ^ 2 * D₂ := heq
        _ = (g * b) ^ 2 * D₂ := by rw [hf₂_eq]
        _ = g ^ 2 * (b ^ 2 * D₂) := by ring
    have ha1 : a = 1 := eq_one_of_sq_mul_isNegFundDisc_eq hcop hD₁ hD₂ hab
    have hb1 : b = 1 := eq_one_of_sq_mul_isNegFundDisc_eq hcop.symm hD₂ hD₁ hab.symm
    have hf_eq : f₂ = f₁ := by rw [hf₁_eq, hf₂_eq, ha1, hb1]
    have hD_eq : D₂ = D₁ := by
      rw [hf_eq] at heq
      exact (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < f₁ ^ 2) heq).symm
    exact Prod.ext hf_eq hD_eq
  · intro f D₀ _hf hD₀ hDeq
    rw [mem_localFundDisc_two_iff, hDeq]
    have hD₀_mod : D₀ % 4 = 3 ∨ D₀ % 16 = 4 ∨ D₀ % 16 = 8 :=
      (mem_localFundDisc_two_iff D₀).mp ((isNegFundDisc_iff_local D₀).mp hD₀).1
    constructor
    · intro hmem
      rcases Nat.even_or_odd f with ⟨k, rfl⟩ | hodd
      · exfalso
        have hfk : (k + k) ^ 2 = 4 * k ^ 2 := by ring
        rw [hfk] at hmem
        rcases hD₀_mod with h3 | h4 | h8
        · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · have : 4 * (j + j) ^ 2 * D₀ = 16 * (j ^ 2 * D₀) := by ring
            omega
          · set q := D₀ / 4
            have hq : D₀ = 4 * q + 3 := by omega
            have : 4 * (2 * j + 1) ^ 2 * D₀ = 16 * ((j ^ 2 + j) * D₀ + q) + 12 := by
              linarith [show 4 * (2 * j + 1) ^ 2 * D₀ =
                  16 * ((j ^ 2 + j) * D₀) + 4 * D₀ by ring]
            omega
        · set q := D₀ / 4
          have hq : D₀ = 4 * q := by omega
          have : 4 * k ^ 2 * D₀ = 16 * (k ^ 2 * q) := by rw [hq]; ring
          omega
        · set q := D₀ / 4
          have hq : D₀ = 4 * q := by omega
          have : 4 * k ^ 2 * D₀ = 16 * (k ^ 2 * q) := by rw [hq]; ring
          omega
      · exact hodd
    · rintro ⟨k, rfl⟩
      have h8 : (2 * k + 1) ^ 2 % 8 = 1 := by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · have : (2 * (j + j) + 1) ^ 2 = 8 * (2 * j ^ 2 + j) + 1 := by ring
          omega
        · have : (2 * (2 * j + 1) + 1) ^ 2 = 8 * (2 * j ^ 2 + 3 * j + 1) + 1 := by ring
          omega
      set t := (2 * k + 1) ^ 2 / 8
      have hsq : (2 * k + 1) ^ 2 = 8 * t + 1 := by omega
      rcases hD₀_mod with h3 | h4 | h8'
      · left
        simp [Nat.mul_mod, show (2 * k + 1) ^ 2 % 4 = 1 by omega, h3]
      · right; left
        set q := D₀ / 16
        have hq : D₀ = 16 * q + 4 := by omega
        have : (2 * k + 1) ^ 2 * D₀ = 16 * (8 * t * q + 2 * t + q) + 4 := by
          rw [hsq, hq]; ring
        omega
      · right; right
        set q := D₀ / 16
        have hq : D₀ = 16 * q + 8 := by omega
        have : (2 * k + 1) ^ 2 * D₀ = 16 * (8 * t * q + 4 * t + q) + 8 := by
          rw [hsq, hq]; ring
        omega

end Cl3DhN2Lattice
end
