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
import Formal.Cl3SecondMoment.D_quartic_inv
import Formal.Cl3SecondMoment.L2_5_int

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma quarticDisc_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : Polynomial R) : quarticDisc (f.map φ) = φ (quarticDisc f) := by
  simp only [quarticDisc, quarticDisc_c, Polynomial.coeff_map,
    map_sub, map_add, map_mul, map_pow, map_ofNat]

private lemma quarticDisc_mul_X_sub_C_sq {R : Type*} [CommRing R] (r a b c : R) :
    quarticDisc ((Polynomial.X - Polynomial.C r) ^ 2 *
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)) = 0 := by
  set g : Polynomial R :=
    Polynomial.C a * Polynomial.X ^ 4 +
    Polynomial.C (b - 2 * a * r) * Polynomial.X ^ 3 +
    Polynomial.C (a * r ^ 2 - 2 * b * r + c) * Polynomial.X ^ 2 +
    Polynomial.C (b * r ^ 2 - 2 * c * r) * Polynomial.X +
    Polynomial.C (c * r ^ 2)
  have hg : (Polynomial.X - Polynomial.C r) ^ 2 *
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) = g := by
    simp only [g, map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hg]
  have h0 : g.coeff 0 = c * r ^ 2 := by
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have h1 : g.coeff 1 = b * r ^ 2 - 2 * c * r := by
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have h2 : g.coeff 2 = a * r ^ 2 - 2 * b * r + c := by
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have h3 : g.coeff 3 = b - 2 * a * r := by
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have h4 : g.coeff 4 = a := by
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  unfold quarticDisc quarticDisc_c
  rw [h0, h1, h2, h3, h4]
  ring

private lemma poly_taylor_dvd {R : Type*} [CommRing R] (f : Polynomial R) (x h : R) :
    h ^ 2 ∣ f.eval (x + h) - f.eval x - h * f.derivative.eval x := by
  refine Polynomial.induction_on' f (fun p q hp hq => ?_) (fun n a => ?_)
  · have heq : (p + q).eval (x + h) - (p + q).eval x - h * (p + q).derivative.eval x =
        (p.eval (x + h) - p.eval x - h * p.derivative.eval x) +
        (q.eval (x + h) - q.eval x - h * q.derivative.eval x) := by
      simp only [Polynomial.eval_add, Polynomial.derivative_add]
      ring
    rw [heq]
    exact dvd_add hp hq
  · rw [← Polynomial.C_mul_X_pow_eq_monomial]
    induction n with
    | zero =>
      simp
    | succ n ih =>
      set p : Polynomial R := Polynomial.C a * Polynomial.X ^ n
      have hpX : Polynomial.C a * Polynomial.X ^ (n + 1) = p * Polynomial.X := by
        simp only [p, pow_succ, mul_assoc]
      rw [hpX]
      rcases ih with ⟨q, hq⟩
      refine ⟨p.derivative.eval x + q * (x + h), ?_⟩
      have hp' : p.eval (x + h) = p.eval x + h * p.derivative.eval x + h ^ 2 * q := by
        linear_combination hq
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.derivative_mul,
        Polynomial.derivative_X, Polynomial.eval_add, mul_one]
      rw [hp']
      ring

theorem quartic_hensel_bound (f : Polynomial ℤ) (hf : f.natDegree ≤ 4)
    (p : ℕ) (hp : p.Prime) (hdisc : ¬ (p : ℤ) ∣ quarticDisc f)
    (m : ℕ) (hm : 1 ≤ m) :
    ((Finset.range (p ^ m)).filter (fun s : ℕ => (p : ℤ) ^ m ∣ f.eval (s : ℤ))).card ≤ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let f_p : Polynomial (ZMod p) := f.map φ
  have hdisc_p : quarticDisc f_p ≠ 0 := by
    rw [quarticDisc_map]
    intro h0
    apply hdisc
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (quarticDisc f) p).mp h0
  have hf_p_ne : f_p ≠ 0 := by
    intro h0
    apply hdisc_p
    simp [h0, quarticDisc, quarticDisc_c]
  have hf_p_deg : f_p.natDegree ≤ 4 := le_trans Polynomial.natDegree_map_le hf
  have hsimple_p : ∀ r : ZMod p, f_p.eval r = 0 → f_p.derivative.eval r ≠ 0 := by
    intro r hr hr'
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hqr : q.eval r = 0 := by
      have hd := congr_arg (fun g : Polynomial (ZMod p) => g.derivative.eval r) hq
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
        add_zero] at hd
      rw [hr'] at hd
      exact hd.symm
    obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hqr
    have hf_eq : f_p = (Polynomial.X - Polynomial.C r) ^ 2 * h := by
      rw [hq, hh]
      ring
    have hh_ne : h ≠ 0 := by
      intro hh0
      apply hf_p_ne
      rw [hf_eq, hh0, mul_zero]
    have hX_ne : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
    have hX2_ne : (Polynomial.X - Polynomial.C r) ^ 2 ≠ 0 := pow_ne_zero 2 hX_ne
    have hX2_deg : ((Polynomial.X - Polynomial.C r) ^ 2).natDegree = 2 := by
      rw [sq, Polynomial.natDegree_mul hX_ne hX_ne, Polynomial.natDegree_X_sub_C]
    have hh_deg : h.natDegree ≤ 2 := by
      have hdeg : f_p.natDegree = 2 + h.natDegree := by
        rw [hf_eq, Polynomial.natDegree_mul hX2_ne hh_ne, hX2_deg]
      omega
    have hh_eq : h = Polynomial.C (h.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (h.coeff 1) * Polynomial.X + Polynomial.C (h.coeff 0) := by
      ext n
      rcases n with _ | _ | _ | n
      · simp
      · simp
      · simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    apply hdisc_p
    rw [hf_eq, hh_eq]
    exact quarticDisc_mul_X_sub_C_sq r (h.coeff 2) (h.coeff 1) (h.coeff 0)
  have hsimple : ∀ x : ℤ, (p : ℤ) ∣ f.eval x → ¬ (p : ℤ) ∣ f.derivative.eval x := by
    intro x hx hx'
    have hr : f_p.eval (φ x) = 0 := by
      rw [Polynomial.eval_map_apply]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval x) p).mpr hx
    have hr' : f_p.derivative.eval (φ x) = 0 := by
      change (f.map φ).derivative.eval (φ x) = 0
      rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.derivative.eval x) p).mpr hx'
    exact hsimple_p (φ x) hr hr'
  let S : ℕ → Finset ℕ := fun k =>
    (Finset.range (p ^ k)).filter (fun s : ℕ => (p : ℤ) ^ k ∣ f.eval (s : ℤ))
  change (S m).card ≤ 4
  have hbase : (S 1).card ≤ 4 := by
    have hroots : f_p.roots.toFinset.card ≤ 4 :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' f_p) hf_p_deg)
    refine le_trans ?_ hroots
    refine Finset.card_le_card_of_injOn (fun s : ℕ => (s : ZMod p)) ?_ ?_
    · intro s hs
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, pow_one] at hs
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf_p_ne, Polynomial.IsRoot]
      dsimp only
      have hcast : (s : ZMod p) = φ (s : ℤ) := by simp [φ]
      rw [hcast, Polynomial.eval_map_apply]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval (s : ℤ)) p).mpr hs.2
    · intro s₁ hs₁ s₂ hs₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, pow_one] at hs₁ hs₂
      dsimp only at heq
      have h1 : (s₁ : ZMod p).val = s₁ := ZMod.val_natCast_of_lt hs₁.1
      have h2 : (s₂ : ZMod p).val = s₂ := ZMod.val_natCast_of_lt hs₂.1
      rw [← h1, ← h2, heq]
  have hstep : ∀ k : ℕ, 1 ≤ k → (S (k + 1)).card ≤ (S k).card := by
    intro k hk
    refine Finset.card_le_card_of_injOn (fun s : ℕ => s % p ^ k) ?_ ?_
    · intro s hs
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs ⊢
      refine ⟨Nat.mod_lt s (pow_pos hp.pos k), ?_⟩
      have h1 : (p : ℤ) ^ k ∣ f.eval (s : ℤ) :=
        dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ k)) hs.2
      have hdiff : (p : ℤ) ^ k ∣ (s : ℤ) - ((s % p ^ k : ℕ) : ℤ) := by
        refine ⟨(s / p ^ k : ℕ), ?_⟩
        have hdm := Nat.div_add_mod s (p ^ k)
        have hdmz : (p : ℤ) ^ k * ((s / p ^ k : ℕ) : ℤ) + ((s % p ^ k : ℕ) : ℤ) = (s : ℤ) := by
          exact_mod_cast hdm
        linarith
      have h2 : (p : ℤ) ^ k ∣ f.eval (s : ℤ) - f.eval ((s % p ^ k : ℕ) : ℤ) :=
        dvd_trans hdiff (Polynomial.sub_dvd_eval_sub (s : ℤ) ((s % p ^ k : ℕ) : ℤ) f)
      have heq : f.eval ((s % p ^ k : ℕ) : ℤ) =
          f.eval (s : ℤ) - (f.eval (s : ℤ) - f.eval ((s % p ^ k : ℕ) : ℤ)) := by ring
      rw [heq]
      exact dvd_sub h1 h2
    · intro s₁ hs₁ s₂ hs₂ hmod
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs₁ hs₂
      set t₁ : ℕ := s₁ / p ^ k
      set t₂ : ℕ := s₂ / p ^ k
      have ht₁_lt : t₁ < p := by
        refine Nat.div_lt_of_lt_mul ?_
        simpa [pow_succ] using hs₁.1
      have ht₂_lt : t₂ < p := by
        refine Nat.div_lt_of_lt_mul ?_
        simpa [pow_succ] using hs₂.1
      have hdm₁ : p ^ k * t₁ + s₁ % p ^ k = s₁ := Nat.div_add_mod s₁ (p ^ k)
      have hdm₂ : p ^ k * t₂ + s₂ % p ^ k = s₂ := Nat.div_add_mod s₂ (p ^ k)
      set d : ℤ := (t₂ : ℤ) - (t₁ : ℤ)
      set h : ℤ := (p : ℤ) ^ k * d
      have hs₂_eq : (s₁ : ℤ) + h = (s₂ : ℤ) := by
        have h1z : (p : ℤ) ^ k * (t₁ : ℤ) + ((s₁ % p ^ k : ℕ) : ℤ) = (s₁ : ℤ) := by
          exact_mod_cast hdm₁
        have h2z : (p : ℤ) ^ k * (t₂ : ℤ) + ((s₂ % p ^ k : ℕ) : ℤ) = (s₂ : ℤ) := by
          exact_mod_cast hdm₂
        have hmodz : ((s₁ % p ^ k : ℕ) : ℤ) = ((s₂ % p ^ k : ℕ) : ℤ) := by
          exact_mod_cast hmod
        simp only [h, d]
        linarith
      have htay : h ^ 2 ∣ f.eval (s₂ : ℤ) - f.eval (s₁ : ℤ) - h * f.derivative.eval (s₁ : ℤ) := by
        simpa [hs₂_eq] using poly_taylor_dvd f (s₁ : ℤ) h
      have hpow_dvd : (p : ℤ) ^ (k + 1) ∣ h ^ 2 := by
        have hh2 : h ^ 2 = (p : ℤ) ^ (k * 2) * d ^ 2 := by
          simp only [h, mul_pow, pow_mul]
        rw [hh2]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) (d ^ 2)
      have hrem : (p : ℤ) ^ (k + 1) ∣
          f.eval (s₂ : ℤ) - f.eval (s₁ : ℤ) - h * f.derivative.eval (s₁ : ℤ) :=
        dvd_trans hpow_dvd htay
      have hterm : (p : ℤ) ^ (k + 1) ∣ h * f.derivative.eval (s₁ : ℤ) := by
        have heq : h * f.derivative.eval (s₁ : ℤ) =
            (f.eval (s₂ : ℤ) - f.eval (s₁ : ℤ)) -
            (f.eval (s₂ : ℤ) - f.eval (s₁ : ℤ) - h * f.derivative.eval (s₁ : ℤ)) := by ring
        rw [heq]
        exact dvd_sub (dvd_sub hs₂.2 hs₁.2) hrem
      have hpdvd_mul : (p : ℤ) ∣ d * f.derivative.eval (s₁ : ℤ) := by
        have hpk_ne : (p : ℤ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
        rw [pow_succ, show h * f.derivative.eval (s₁ : ℤ) =
            (p : ℤ) ^ k * (d * f.derivative.eval (s₁ : ℤ)) by simp only [h]; ring] at hterm
        exact (mul_dvd_mul_iff_left hpk_ne).mp hterm
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hdvd_d : (p : ℤ) ∣ d := by
        rcases hp_int.dvd_or_dvd hpdvd_mul with hd | hderiv
        · exact hd
        · exfalso
          have hfev : (p : ℤ) ∣ f.eval (s₁ : ℤ) := by
            simpa using dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 1 ≤ k + 1)) hs₁.2
          exact hsimple (s₁ : ℤ) hfev hderiv
      rcases hdvd_d with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hqne
        have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
        have ht₁z : (t₁ : ℤ) < (p : ℤ) := Nat.cast_lt.mpr ht₁_lt
        have ht₂z : (t₂ : ℤ) < (p : ℤ) := Nat.cast_lt.mpr ht₂_lt
        rcases lt_or_gt_of_ne hqne with hqneg | hqpos
        · have : q ≤ -1 := by omega
          nlinarith [hq]
        · have : 1 ≤ q := by omega
          nlinarith [hq]
      have ht_eq : t₁ = t₂ := by
        have hd0 : (t₂ : ℤ) - (t₁ : ℤ) = 0 := by simpa [d, hq0] using hq
        omega
      dsimp only at hmod
      rw [← hdm₁, ← hdm₂, ht_eq, hmod]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  clear hm
  induction n with
  | zero => exact hbase
  | succ n ih => exact le_trans (hstep (n + 1) (by omega)) ih

end Cl3SecondMoment
end
