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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.L_syzygy_a

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem sieve_caseB_bootstrap
    {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {s : ℤ} (hs : 1 ≤ s) (hps : ¬ (p : ℤ) ∣ s)
    {x : Fin 4 → ℤ}
    {y z r D u₁ : ℤ}
    (hy : syzygyY (fun i => (x i : ℚ)) (s : ℚ) = (y : ℚ))
    (hz : syzygyZ (fun i => (x i : ℚ)) (s : ℚ) = (z : ℚ))
    (hr : syzygyR (fun i => (x i : ℚ)) (s : ℚ) = (r : ℚ))
    (hD : syzygyD (fun i => (x i : ℚ)) (s : ℚ) = (D : ℚ))
    (hu₁ : syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) = (u₁ : ℚ))
    (hD_dvd : (p : ℤ) ^ 2 ∣ D)
    (hy_dvd : (p : ℤ) ∣ y)
    (hz_ndvd : ¬ (p : ℤ) ∣ z) :
    (p : ℤ) ∣ r ∧
    (p : ℤ) ^ 2 ∣ y ∧
    (p : ℤ) ∣ u₁ ∧
    (p : ℤ) ∣ x 2 ∧
    (p : ℤ) ∣ x 0 ∧
    (p : ℤ) ^ 2 ∣ u₁ ∧
    (p : ℤ) ^ 2 ∣ x 2 := by
  have _ := hps
  have hs0 : s ≠ 0 := by omega
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs0
  -- Clear denominators to obtain the integer syzygy identities.
  have hy_eq : x 0 ^ 2 + x 1 * x 2 = y * s ^ 2 := by
    have hy' := hy
    unfold syzygyY at hy'
    have h := (div_eq_iff (pow_ne_zero 2 hsQ)).mp hy'
    exact Int.cast_injective (by push_cast; exact h :
      ((x 0 ^ 2 + x 1 * x 2 : ℤ) : ℚ) = ((y * s ^ 2 : ℤ) : ℚ))
  have hz_eq : x 1 ^ 2 + x 0 * x 3 = z * s ^ 2 := by
    have hz' := hz
    unfold syzygyZ at hz'
    have h := (div_eq_iff (pow_ne_zero 2 hsQ)).mp hz'
    exact Int.cast_injective (by push_cast; exact h :
      ((x 1 ^ 2 + x 0 * x 3 : ℤ) : ℚ) = ((z * s ^ 2 : ℤ) : ℚ))
  have hr_eq : x 2 * x 3 - x 0 * x 1 = r * s ^ 2 := by
    have hr' := hr
    unfold syzygyR at hr'
    have h := (div_eq_iff (pow_ne_zero 2 hsQ)).mp hr'
    exact Int.cast_injective (by push_cast; exact h :
      ((x 2 * x 3 - x 0 * x 1 : ℤ) : ℚ) = ((r * s ^ 2 : ℤ) : ℚ))
  have hD_eq : 4 * y * z - r ^ 2 = D * s ^ 2 := by
    unfold syzygyD at hD
    rw [hy, hz, hr] at hD
    have h := (div_eq_iff (pow_ne_zero 2 hsQ)).mp hD
    exact Int.cast_injective (by push_cast; exact h :
      ((4 * y * z - r ^ 2 : ℤ) : ℚ) = ((D * s ^ 2 : ℤ) : ℚ))
  have hu₁_eq : z * x 2 + y * x 1 = u₁ * s := by
    unfold syzygyU1 at hu₁
    rw [hy, hz] at hu₁
    have h := (div_eq_iff hsQ).mp hu₁
    exact Int.cast_injective (by push_cast; exact h :
      ((z * x 2 + y * x 1 : ℤ) : ℚ) = ((u₁ * s : ℤ) : ℚ))
  have hdiff : z * x 2 - y * x 1 = x 0 * r := by
    apply mul_right_cancel₀ hs2
    linear_combination -x 2 * hz_eq + x 1 * hy_eq + x 0 * hr_eq
  have hu₁_sq : u₁ ^ 2 = 4 * y ^ 2 * z - D * x 0 ^ 2 := by
    apply mul_right_cancel₀ hs2
    have h12 : x 1 * x 2 = y * s ^ 2 - x 0 ^ 2 := by linarith [hy_eq]
    calc u₁ ^ 2 * s ^ 2
        = (u₁ * s) ^ 2 := by ring
      _ = (z * x 2 + y * x 1) ^ 2 := by rw [← hu₁_eq]
      _ = (z * x 2 - y * x 1) ^ 2 + 4 * y * z * (x 1 * x 2) := by ring
      _ = (x 0 * r) ^ 2 + 4 * y * z * (y * s ^ 2 - x 0 ^ 2) := by rw [hdiff, h12]
      _ = 4 * y ^ 2 * z * s ^ 2 - x 0 ^ 2 * (4 * y * z - r ^ 2) := by ring
      _ = 4 * y ^ 2 * z * s ^ 2 - x 0 ^ 2 * (D * s ^ 2) := by rw [hD_eq]
      _ = (4 * y ^ 2 * z - D * x 0 ^ 2) * s ^ 2 := by ring
  -- Primality helpers in `ℤ` for the odd prime `p`.
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_ndvd_two : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h2 : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
    have hge : 2 ≤ p := hp.two_le
    rcases hp_odd with ⟨k, hk⟩
    omega
  have hp_ndvd_4z : ¬ (p : ℤ) ∣ 4 * z := by
    intro h
    rcases hp_int.dvd_or_dvd h with h4 | hz'
    · rw [show (4 : ℤ) = 2 * 2 by norm_num] at h4
      exact (hp_int.dvd_or_dvd h4).elim hp_ndvd_two hp_ndvd_two
    · exact hz_ndvd hz'
  have dvd_of_mul : ∀ {a b : ℤ}, ¬ (p : ℤ) ∣ a → (p : ℤ) ∣ a * b → (p : ℤ) ∣ b :=
    fun ha h => (hp_int.dvd_or_dvd h).resolve_left ha
  have dvd_of_dvd_sq : ∀ {a : ℤ}, (p : ℤ) ∣ a ^ 2 → (p : ℤ) ∣ a := fun h => by
    rw [sq] at h
    exact (hp_int.dvd_or_dvd h).elim id id
  have dvd_sq_of_mul : ∀ {a b : ℤ}, ¬ (p : ℤ) ∣ a → (p : ℤ) ^ 2 ∣ a * b → (p : ℤ) ^ 2 ∣ b := by
    intro a b ha h
    have hb1 : (p : ℤ) ∣ b := dvd_of_mul ha (dvd_trans ⟨(p : ℤ), by ring⟩ h)
    rcases hb1 with ⟨b', rfl⟩
    rcases h with ⟨k, hk⟩
    have h2 : a * b' = (p : ℤ) * k := by
      apply mul_left_cancel₀ hp_int.ne_zero
      linear_combination hk
    rcases dvd_of_mul ha ⟨k, h2⟩ with ⟨b'', rfl⟩
    exact ⟨b'', by ring⟩
  have dvd_sq_of_dvd_pow4 : ∀ {a : ℤ}, (p : ℤ) ^ 4 ∣ a ^ 2 → (p : ℤ) ^ 2 ∣ a := by
    intro a h
    have ha1 : (p : ℤ) ∣ a := dvd_of_dvd_sq (dvd_trans ⟨(p : ℤ) ^ 3, by ring⟩ h)
    rcases ha1 with ⟨a', rfl⟩
    rcases h with ⟨k, hk⟩
    have ha2 : (p : ℤ) ∣ a' ^ 2 := by
      refine ⟨(p : ℤ) * k, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hp_int.ne_zero)
      linear_combination hk
    rcases dvd_of_dvd_sq ha2 with ⟨a'', rfl⟩
    exact ⟨a'', by ring⟩
  obtain ⟨D', hD'⟩ := hD_dvd
  obtain ⟨y1, hy1⟩ := hy_dvd
  -- Step (i): p ∣ r from r² = 4 y z - D s².
  have hr_dvd : (p : ℤ) ∣ r := by
    apply dvd_of_dvd_sq
    refine ⟨4 * y1 * z - (p : ℤ) * D' * s ^ 2, ?_⟩
    have hr2 : r ^ 2 = 4 * y * z - D * s ^ 2 := by linarith [hD_eq]
    rw [hr2, hy1, hD']
    ring
  obtain ⟨r', hr'⟩ := hr_dvd
  -- Step (ii): p² ∣ y from 4 y z = r² + D s².
  have hy_dvd2 : (p : ℤ) ^ 2 ∣ y := by
    apply dvd_sq_of_mul hp_ndvd_4z
    refine ⟨r' ^ 2 + D' * s ^ 2, ?_⟩
    have h4yz : 4 * y * z = r ^ 2 + D * s ^ 2 := by linarith [hD_eq]
    rw [show 4 * z * y = 4 * y * z by ring, h4yz, hr', hD']
    ring
  obtain ⟨y2, hy2⟩ := hy_dvd2
  -- Step (iii): p ∣ u₁ from u₁² = 4 y² z - D v₁².
  have hu₁_dvd : (p : ℤ) ∣ u₁ := by
    apply dvd_of_dvd_sq
    refine ⟨4 * (p : ℤ) ^ 3 * y2 ^ 2 * z - (p : ℤ) * D' * x 0 ^ 2, ?_⟩
    rw [hu₁_sq, hy2, hD']
    ring
  obtain ⟨u1', hu1'⟩ := hu₁_dvd
  -- Step (iv): p ∣ t₁ (= x 2) from z t₁ = u₁ s - y v₂.
  have ht₁_dvd : (p : ℤ) ∣ x 2 := by
    apply dvd_of_mul hz_ndvd
    refine ⟨u1' * s - (p : ℤ) * y2 * x 1, ?_⟩
    have hzt1 : z * x 2 = u₁ * s - y * x 1 := by linarith [hu₁_eq]
    rw [hzt1, hu1', hy2]
    ring
  obtain ⟨t1', ht1'⟩ := ht₁_dvd
  -- Step (v): p ∣ v₁ (= x 0) from v₁² = y s² - v₂ t₁.
  have hv₁_dvd : (p : ℤ) ∣ x 0 := by
    apply dvd_of_dvd_sq
    refine ⟨(p : ℤ) * y2 * s ^ 2 - x 1 * t1', ?_⟩
    have hv12 : x 0 ^ 2 = y * s ^ 2 - x 1 * x 2 := by linarith [hy_eq]
    rw [hv12, hy2, ht1']
    ring
  obtain ⟨v1', hv1'⟩ := hv₁_dvd
  -- Step (vi): p² ∣ u₁ from u₁² = 4 y² z - D v₁² divisible by p⁴.
  have hu₁_dvd2 : (p : ℤ) ^ 2 ∣ u₁ := by
    apply dvd_sq_of_dvd_pow4
    refine ⟨4 * y2 ^ 2 * z - D' * v1' ^ 2, ?_⟩
    rw [hu₁_sq, hy2, hD', hv1']
    ring
  obtain ⟨u1'', hu1''⟩ := hu₁_dvd2
  -- Step (vii): p² ∣ t₁ (= x 2) from z t₁ = u₁ s - y v₂ divisible by p².
  have ht₁_dvd2 : (p : ℤ) ^ 2 ∣ x 2 := by
    apply dvd_sq_of_mul hz_ndvd
    refine ⟨u1'' * s - y2 * x 1, ?_⟩
    have hzt1 : z * x 2 = u₁ * s - y * x 1 := by linarith [hu₁_eq]
    rw [hzt1, hu1'', hy2]
    ring
  exact ⟨⟨r', hr'⟩, ⟨y2, hy2⟩, ⟨u1', hu1'⟩, ⟨t1', ht1'⟩, ⟨v1', hv1'⟩, ⟨u1'', hu1''⟩, ht₁_dvd2⟩

end Cl3DhN2Lattice
end
