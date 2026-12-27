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
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_padic_linear_measure
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.D_local_quad

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma exists_div_pow_mod (p : ℕ) [Fact p.Prime] {s k n r M : ℕ}
    (hs : s ≠ 0) (u : (PadicInt p)ˣ)
    (hsu : (s : PadicInt p) = (p : PadicInt p) ^ k * (u : PadicInt p))
    (hM : M = n * k + r)
    {a a' q : PadicInt p}
    (ha : (p : PadicInt p) ^ M ∣ a' - a)
    (hq : (q : Padic p) = (a : Padic p) / (s : Padic p) ^ n) :
    ∃ q' : PadicInt p,
      (q' : Padic p) = (a' : Padic p) / (s : Padic p) ^ n ∧
      (p : PadicInt p) ^ r ∣ q' - q := by
  obtain ⟨d, hd⟩ := ha
  let δ : PadicInt p := (p : PadicInt p) ^ r * (d * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ n)
  refine ⟨q + δ, ?_, ⟨d * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ n, by ring⟩⟩
  have hsn : (s : Padic p) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hs)
  have hδs : δ * (s : PadicInt p) ^ n = a' - a := by
    calc δ * (s : PadicInt p) ^ n
        = (p : PadicInt p) ^ r * (d * ((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) ^ n) *
            ((p : PadicInt p) ^ k * (u : PadicInt p)) ^ n := by rw [hsu]
      _ = (p : PadicInt p) ^ (n * k + r) * d *
            (((u⁻¹ : (PadicInt p)ˣ) : PadicInt p) * (u : PadicInt p)) ^ n := by
          rw [mul_pow, ← pow_mul, mul_comm k n, pow_add, mul_pow]
          ring
      _ = (p : PadicInt p) ^ M * d := by
          rw [← hM, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, mul_one]
      _ = a' - a := hd.symm
  rw [eq_div_iff hsn]
  have hq' : (q : Padic p) * (s : Padic p) ^ n = (a : Padic p) := by
    rw [hq, div_mul_cancel₀ _ hsn]
  have hδsQ : (δ : Padic p) * (s : Padic p) ^ n = (a' : Padic p) - (a : Padic p) := by
    have h := congrArg (fun z : PadicInt p => (z : Padic p)) hδs
    simpa using h
  push_cast
  rw [add_mul, hq', hδsQ]
  ring

private lemma localFundDisc_of_dvd (p : ℕ) [Fact p.Prime] {D D' : PadicInt p}
    (hD : D ∈ localFundDisc p)
    (hdvd : (p : PadicInt p) ^ localExp p ∣ D' - D) :
    D' ∈ localFundDisc p := by
  by_cases hp2 : p = 2
  · simp only [localFundDisc, localExp, hp2, ↓reduceIte, Set.mem_ofPred_eq] at hD hdvd ⊢
    obtain ⟨t, ht⟩ := hdvd
    have hD' : D' = D + 16 * t := by
      have h16 : ((2 : ℕ) : PadicInt p) ^ 4 = 16 := by norm_num
      rw [h16] at ht
      linear_combination ht
    rcases hD with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · left; exact ⟨c + 4 * t, by rw [hD']; ring⟩
    · right; left; exact ⟨c + t, by rw [hD']; ring⟩
    · right; right; exact ⟨c + t, by rw [hD']; ring⟩
  · simp only [localFundDisc, localExp, hp2, ↓reduceIte, Set.mem_ofPred_eq] at hD hdvd ⊢
    intro h
    apply hD
    rw [show D = D' - (D' - D) by ring]
    exact dvd_sub h hdvd

private lemma mk_half_eq_smul (p : ℕ) [Fact p.Prime] (D a b : PadicInt p) :
    (⟨(a : Padic p) / 2, (b : Padic p) / 2⟩ : localQuadAlg p D) =
      (2 : Padic p)⁻¹ •
        (algebraMap (Padic p) (localQuadAlg p D) (a : Padic p) +
          algebraMap (Padic p) (localQuadAlg p D) (b : Padic p) * localQuadGen p D) := by
  ext <;> simp [localQuadGen, div_eq_inv_mul]

private lemma mem_localMaxOrderSet_of_dvd (p : ℕ) [Fact p.Prime]
    {D D' a a' b b' : PadicInt p}
    (hD : D ∈ localFundDisc p) (hD' : D' ∈ localFundDisc p)
    (hDD : (p : PadicInt p) ∣ D' - D)
    (haa : (p : PadicInt p) ∣ a' - a)
    (hbb : (p : PadicInt p) ∣ b' - b)
    (hmem : (⟨(a : Padic p) / 2, (b : Padic p) / 2⟩ : localQuadAlg p D) ∈ localMaxOrderSet p D) :
    (⟨(a' : Padic p) / 2, (b' : Padic p) / 2⟩ : localQuadAlg p D') ∈ localMaxOrderSet p D' := by
  rw [mk_half_eq_smul] at hmem ⊢
  by_cases hp2 : p = 2
  · have hp : (p : PadicInt p) = 2 := by exact_mod_cast hp2
    rw [hp] at hDD haa hbb
    rw [(((localOrder_mem_iff p D hD).2.1.1 a b).2 hp2).1] at hmem
    rw [(((localOrder_mem_iff p D' hD').2.1.1 a' b').2 hp2).1]
    have hEq : a' - b' * D' = (a - b * D) + (a' - a) - (b' - b) * D' - b * (D' - D) := by ring
    rw [hEq]
    exact dvd_sub (dvd_sub (dvd_add hmem haa) (dvd_mul_of_dvd_left hbb D'))
      (dvd_mul_of_dvd_right hDD b)
  · exact (((localOrder_mem_iff p D' hD').2.1.1 a' b').1 hp2).1

private lemma mem_p_mul_localMaxOrderSet_of_dvd (p : ℕ) [Fact p.Prime]
    {D D' a a' b b' : PadicInt p}
    (hD : D ∈ localFundDisc p) (hD' : D' ∈ localFundDisc p)
    (hDD : (p : PadicInt p) ∣ D' - D)
    (haa : (p : PadicInt p) ^ 2 ∣ a' - a)
    (hbb : (p : PadicInt p) ^ 2 ∣ b' - b)
    (hmem : ∃ ξ ∈ localMaxOrderSet p D,
      (⟨(a : Padic p) / 2, (b : Padic p) / 2⟩ : localQuadAlg p D) =
        (p : localQuadAlg p D) * ξ) :
    ∃ ξ ∈ localMaxOrderSet p D',
      (⟨(a' : Padic p) / 2, (b' : Padic p) / 2⟩ : localQuadAlg p D') =
        (p : localQuadAlg p D') * ξ := by
  have hmem' : (⟨(a : Padic p) / 2, (b : Padic p) / 2⟩ : localQuadAlg p D) ∈
      ((p : localQuadAlg p D) * ·) '' localMaxOrderSet p D := by
    rcases hmem with ⟨ξ, hξ, heq⟩
    exact ⟨ξ, hξ, heq.symm⟩
  suffices h : (⟨(a' : Padic p) / 2, (b' : Padic p) / 2⟩ : localQuadAlg p D') ∈
      ((p : localQuadAlg p D') * ·) '' localMaxOrderSet p D' by
    rcases h with ⟨ξ, hξ, heq⟩
    exact ⟨ξ, hξ, heq.symm⟩
  rw [mk_half_eq_smul] at hmem' ⊢
  by_cases hp2 : p = 2
  · have hp : (p : PadicInt p) = 2 := by exact_mod_cast hp2
    have hpD : (p : localQuadAlg p D) = 2 := by exact_mod_cast hp2
    have hpD' : (p : localQuadAlg p D') = 2 := by exact_mod_cast hp2
    rw [hp] at hDD haa hbb
    rw [hpD] at hmem'
    rw [hpD']
    rw [(((localOrder_mem_iff p D hD).2.1.1 a b).2 hp2).2] at hmem'
    rw [(((localOrder_mem_iff p D' hD').2.1.1 a' b').2 hp2).2]
    rcases hmem' with ⟨a₀, b₀, rfl, rfl, hab⟩
    obtain ⟨ca, hca⟩ := haa
    obtain ⟨cb, hcb⟩ := hbb
    refine ⟨a₀ + 2 * ca, b₀ + 2 * cb, ?_, ?_, ?_⟩
    · linear_combination hca
    · linear_combination hcb
    · have hEq : (a₀ + 2 * ca) - (b₀ + 2 * cb) * D' =
          (a₀ - b₀ * D) + 2 * (ca - cb * D') - b₀ * (D' - D) := by ring
      rw [hEq]
      exact dvd_sub (dvd_add hab (dvd_mul_right 2 _)) (dvd_mul_of_dvd_right hDD b₀)
  · rw [(((localOrder_mem_iff p D hD).2.1.1 a b).1 hp2).2] at hmem'
    rw [(((localOrder_mem_iff p D' hD').2.1.1 a' b').1 hp2).2]
    have haa1 : (p : PadicInt p) ∣ a' - a := (dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans haa
    have hbb1 : (p : PadicInt p) ∣ b' - b := (dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hbb
    exact ⟨by rw [show a' = a + (a' - a) by ring]; exact dvd_add hmem'.1 haa1,
           by rw [show b' = b + (b' - b) by ring]; exact dvd_add hmem'.2 hbb1⟩

private lemma localValidSet_imp_of_dvd (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s)
    {x x' : Fin 4 → PadicInt p}
    (hxdvd : ∀ i : Fin 4,
      (p : PadicInt p) ^ (6 * padicValNat p s + localExp p) ∣ x' i - x i)
    (hx : x ∈ localValidSet p s) :
    x' ∈ localValidSet p s := by
  set k := padicValNat p s
  set e := localExp p
  set M := 6 * k + e
  have hs0 : s ≠ 0 := by omega
  have hsQ : (s : Padic p) ≠ 0 := Nat.cast_ne_zero.mpr hs0
  have he2 : 2 ≤ e := by
    dsimp [e, localExp]
    split_ifs <;> norm_num
  have hbridge : padicValNat p s = multiplicity p s := by
    first
    | exact rfl
    | exact (by simp [padicValNat, hs0])
    | exact (by rw [padicValNat, if_neg hs0]; rfl)
    | exact padicValNat_eq_multiplicity
    | exact padicValNat_eq_multiplicity hs0
    | exact padicValNat_eq_multiplicity (Fact.out : p.Prime).ne_zero
    | exact (multiplicity_eq_padicValNat).symm
    | exact (multiplicity_eq_padicValNat hs0).symm
    | exact (multiplicity_eq_padicValNat (Fact.out : p.Prime).ne_zero).symm
    | exact padicValNat_def hs0
    | exact (padicValNat_def hs0).symm
    | exact (by rw [padicValNat, Nat.factorization_eq_multiplicity (Fact.out : p.Prime).ne_zero]; rfl)
    | exact (by rw [padicValNat, multiplicity_eq_factorization (Fact.out : p.Prime).ne_zero]; rfl)
  have hdvd_pk : p ^ k ∣ s := by
    first
    | exact (padicValNat_dvd_iff_le hs0).mpr (by dsimp only [k]; exact le_of_eq hbridge)
    | exact (padicValNat_dvd_iff_le hs0).mpr (by simp only [k]; exact le_of_eq hbridge)
    | exact (padicValNat_dvd_iff_le hs0).mpr (by dsimp only [k]; rw [hbridge]; exact le_rfl)
    | exact (multiplicity_dvd_iff_le hs0).mpr (by dsimp only [k]; exact le_of_eq hbridge)
    | exact (multiplicity_dvd_iff_le hs0).mpr (by dsimp only [k]; rw [hbridge]; exact le_rfl)
    | exact (padicValNat_dvd_iff_le hs0).mpr (by dsimp only [k]; exact le_rfl)
    | exact (padicValNat_dvd_iff_le hs0).mpr (by exact le_of_eq hbridge)
    | exact (padicValNat_dvd_iff_le hs0).mpr (by exact le_rfl)
    | dsimp only [k]; exact padicValNat_dvd hs0
    | dsimp only [k]; exact padicValNat_dvd (Fact.out : p.Prime).ne_zero
    | dsimp only [k]; exact pow_padicValNat_dvd hs0
  obtain ⟨m, hm⟩ := hdvd_pk
  have hm_ndvd : ¬ p ∣ m := by
    rintro ⟨t, rfl⟩
    have hdvd : p ^ (k + 1) ∣ s := ⟨t, by rw [hm, pow_succ]; ring⟩
    have hle : k + 1 ≤ padicValNat p s := by
      have hle' := (padicValNat_dvd_iff_le hs0).mp hdvd
      first
      | exact hle'
      | rw [← hbridge] at hle'; exact hle'
      | dsimp only [k] at hle' ⊢; exact hle'
      | dsimp only [k] at hle' ⊢; rw [← hbridge] at hle'; exact hle'
    omega
  have hm_unit : IsUnit (m : PadicInt p) := by
    by_contra hnu
    have h1 : (1 : PadicInt p) = (m : PadicInt p) * (Nat.gcdA m p : PadicInt p) +
        (p : PadicInt p) * (Nat.gcdB m p : PadicInt p) := by
      have hgcd : (Nat.gcd m p : ℤ) = (m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p :=
        Nat.gcd_eq_gcd_ab m p
      have hcop : Nat.gcd m p = 1 :=
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm_ndvd).symm
      rw [hcop, Nat.cast_one] at hgcd
      simpa using congrArg (Int.cast : ℤ → PadicInt p) hgcd
    have hp_nu : ¬ IsUnit (p : PadicInt p) := by
      intro h
      have h1u : IsUnit (PadicInt.toZModPow 1 (p : PadicInt p)) := h.map _
      have h0 : PadicInt.toZModPow 1 (p : PadicInt p) = 0 := by
        rw [map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
      rw [h0] at h1u
      obtain ⟨v, hv⟩ := h1u
      have h01 : ((1 : ℕ) : ZMod (p ^ 1)) = 0 := by
        calc ((1 : ℕ) : ZMod (p ^ 1)) = 1 := Nat.cast_one
          _ = (v : ZMod (p ^ 1)) * (v⁻¹ : (ZMod (p ^ 1))ˣ) := by simp
          _ = 0 * (v⁻¹ : (ZMod (p ^ 1))ˣ) := by rw [hv]
          _ = 0 := zero_mul _
      rw [ZMod.natCast_eq_zero_iff, pow_one] at h01
      exact (Fact.out : p.Prime).not_dvd_one h01
    have hma_nu : ¬ IsUnit ((m : PadicInt p) * (Nat.gcdA m p : PadicInt p)) :=
      fun h => hnu (isUnit_of_mul_isUnit_left h)
    have hpb_nu : ¬ IsUnit ((p : PadicInt p) * (Nat.gcdB m p : PadicInt p)) :=
      fun h => hp_nu (isUnit_of_mul_isUnit_left h)
    have h1_mem : (1 : PadicInt p) ∈ IsLocalRing.maximalIdeal (PadicInt p) := by
      rw [h1]
      exact Ideal.add_mem _
        ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hma_nu))
        ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hpb_nu))
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h1_mem)) isUnit_one
  obtain ⟨u, hu⟩ := hm_unit
  have hsu : (s : PadicInt p) = (p : PadicInt p) ^ k * (u : PadicInt p) := by
    rw [hu]
    exact_mod_cast hm
  have hc2 : ((2 : PadicInt p) : Padic p) = 2 := by
    rw [show (2 : PadicInt p) = 1 + 1 by norm_num]; push_cast; norm_num
  have hc3 : ((3 : PadicInt p) : Padic p) = 3 := by
    rw [show (3 : PadicInt p) = 1 + 1 + 1 by norm_num]; push_cast; norm_num
  have hc4 : ((4 : PadicInt p) : Padic p) = 4 := by
    rw [show (4 : PadicInt p) = 2 + 2 by norm_num]; push_cast; rw [hc2]; norm_num
  have hc6 : ((6 : PadicInt p) : Padic p) = 6 := by
    rw [show (6 : PadicInt p) = 3 + 3 by norm_num]; push_cast; rw [hc3]; norm_num
  let I : Ideal (PadicInt p) := Ideal.span {(p : PadicInt p) ^ M}
  let φ := Ideal.Quotient.mk I
  have hφ_iff : ∀ a b : PadicInt p, (p : PadicInt p) ^ M ∣ a - b ↔ φ a = φ b := by
    intro a b
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hφx : ∀ i : Fin 4, φ (x' i) = φ (x i) := fun i => (hφ_iff _ _).mp (hxdvd i)
  set xQ : Fin 4 → Padic p := fun i => (x i : Padic p)
  set x'Q : Fin 4 → Padic p := fun i => (x' i : Padic p)
  have hsf := syzygy_forward xQ (s : Padic p) hsQ
  have hsf' := syzygy_forward x'Q (s : Padic p) hsQ
  rcases hx with
    ⟨y, z, r, D, u₁, u₂, w₁, w₂,
      hy, hz, hr, hD_eq, hu1, hu2, hw1, hw2, hD_mem,
      hα1, hα2, hγ, hβ1, hβ2, hiii⟩
  obtain ⟨y', hy', hy_dvd⟩ := exists_div_pow_mod p hs0 u hsu
    (show M = 2 * k + (4 * k + e) by omega)
    (a := x 0 ^ 2 + x 1 * x 2) (a' := x' 0 ^ 2 + x' 1 * x' 2) (q := y)
    ((hφ_iff _ _).mpr (by simp [hφx])) (by simpa [syzygyY, xQ] using hy)
  obtain ⟨z', hz', hz_dvd⟩ := exists_div_pow_mod p hs0 u hsu
    (show M = 2 * k + (4 * k + e) by omega)
    (a := x 1 ^ 2 + x 0 * x 3) (a' := x' 1 ^ 2 + x' 0 * x' 3) (q := z)
    ((hφ_iff _ _).mpr (by simp [hφx])) (by simpa [syzygyZ, xQ] using hz)
  obtain ⟨r', hr', hr_dvd⟩ := exists_div_pow_mod p hs0 u hsu
    (show M = 2 * k + (4 * k + e) by omega)
    (a := x 2 * x 3 - x 0 * x 1) (a' := x' 2 * x' 3 - x' 0 * x' 1) (q := r)
    ((hφ_iff _ _).mpr (by simp [hφx])) (by simpa [syzygyR, xQ] using hr)
  obtain ⟨D', hD'_eq, hD_dvd⟩ := exists_div_pow_mod p hs0 u hsu
    (show M = 6 * k + e by rfl)
    (a := Dnum x) (a' := Dnum x') (q := D)
    ((hφ_iff _ _).mpr (by simp [Dnum, hφx]))
    (by
      rw [hD_eq, eq_div_iff (pow_ne_zero 6 hsQ), hsf.2.2.1]
      simp [Dnum, xQ, hc3, hc4, hc6])
  obtain ⟨u₁', hu1', hu1_dvd⟩ := exists_div_pow_mod p hs0 u hsu
    (show M = 3 * k + (3 * k + e) by omega)
    (a := x 0 ^ 2 * x 1 + 2 * x 1 ^ 2 * x 2 + x 0 * x 2 * x 3)
    (a' := x' 0 ^ 2 * x' 1 + 2 * x' 1 ^ 2 * x' 2 + x' 0 * x' 2 * x' 3) (q := u₁)
    ((hφ_iff _ _).mpr (by simp [hφx])) (by simpa [hsf.1, xQ, hc2] using hu1)
  obtain ⟨u₂', hu2', hu2_dvd⟩ := exists_div_pow_mod p hs0 u hsu
    (show M = 3 * k + (3 * k + e) by omega)
    (a := x 0 * x 1 ^ 2 + 2 * x 0 ^ 2 * x 3 + x 1 * x 2 * x 3)
    (a' := x' 0 * x' 1 ^ 2 + 2 * x' 0 ^ 2 * x' 3 + x' 1 * x' 2 * x' 3) (q := u₂)
    ((hφ_iff _ _).mpr (by simp [hφx])) (by simpa [hsf.2.1, xQ, hc2] using hu2)
  obtain ⟨w₁', hw1', hw1_dvd⟩ := exists_div_pow_mod p hs0 u hsu
    (show M = 3 * k + (3 * k + e) by omega)
    (a := x 2 ^ 2 * x 3 - 3 * x 2 * x 0 * x 1 - 2 * x 0 ^ 3)
    (a' := x' 2 ^ 2 * x' 3 - 3 * x' 2 * x' 0 * x' 1 - 2 * x' 0 ^ 3) (q := w₁)
    ((hφ_iff _ _).mpr (by simp [hφx])) (by simpa [syzygyW1, xQ, hc2, hc3] using hw1)
  obtain ⟨w₂', hw2', hw2_dvd⟩ := exists_div_pow_mod p hs0 u hsu
    (show M = 3 * k + (3 * k + e) by omega)
    (a := x 2 * x 3 ^ 2 - 3 * x 3 * x 0 * x 1 - 2 * x 1 ^ 3)
    (a' := x' 2 * x' 3 ^ 2 - 3 * x' 3 * x' 0 * x' 1 - 2 * x' 1 ^ 3) (q := w₂)
    ((hφ_iff _ _).mpr (by simp [hφx])) (by simpa [syzygyW2, xQ, hc2, hc3] using hw2)
  have hy'_eq : (y' : Padic p) = syzygyY x'Q (s : Padic p) := by simpa [syzygyY, x'Q] using hy'
  have hz'_eq : (z' : Padic p) = syzygyZ x'Q (s : Padic p) := by simpa [syzygyZ, x'Q] using hz'
  have hr'_eq : (r' : Padic p) = syzygyR x'Q (s : Padic p) := by simpa [syzygyR, x'Q] using hr'
  have hD'_syz : (D' : Padic p) = syzygyD x'Q (s : Padic p) := by
    rw [hD'_eq, div_eq_iff (pow_ne_zero 6 hsQ), hsf'.2.2.1]
    simp [Dnum, x'Q, hc3, hc4, hc6]
  have hu1'_eq : (u₁' : Padic p) = syzygyU1 x'Q (s : Padic p) := by
    simpa [hsf'.1, x'Q, hc2] using hu1'
  have hu2'_eq : (u₂' : Padic p) = syzygyU2 x'Q (s : Padic p) := by
    simpa [hsf'.2.1, x'Q, hc2] using hu2'
  have hw1'_eq : (w₁' : Padic p) = syzygyW1 x'Q (s : Padic p) := by
    simpa [syzygyW1, x'Q, hc2, hc3] using hw1'
  have hw2'_eq : (w₂' : Padic p) = syzygyW2 x'Q (s : Padic p) := by
    simpa [syzygyW2, x'Q, hc2, hc3] using hw2'
  have hD'_mem : D' ∈ localFundDisc p := localFundDisc_of_dvd p hD_mem hD_dvd
  have hD_dvd1 : (p : PadicInt p) ∣ D' - D := by
    simpa using (pow_dvd_pow (p : PadicInt p) (by omega : 1 ≤ e)).trans hD_dvd
  have hx_dvd2 : ∀ i : Fin 4, (p : PadicInt p) ^ 2 ∣ x' i - x i := fun i =>
    (pow_dvd_pow (p : PadicInt p) (by omega : 2 ≤ M)).trans (hxdvd i)
  have hx_dvd1 : ∀ i : Fin 4, (p : PadicInt p) ∣ x' i - x i := fun i => by
    simpa using (pow_dvd_pow (p : PadicInt p) (by omega : 1 ≤ M)).trans (hxdvd i)
  have hy_dvd2 : (p : PadicInt p) ^ 2 ∣ y' - y :=
    (pow_dvd_pow (p : PadicInt p) (by omega : 2 ≤ 4 * k + e)).trans hy_dvd
  have hz_dvd2 : (p : PadicInt p) ^ 2 ∣ z' - z :=
    (pow_dvd_pow (p : PadicInt p) (by omega : 2 ≤ 4 * k + e)).trans hz_dvd
  have hr_dvd1 : (p : PadicInt p) ∣ r' - r := by
    simpa using (pow_dvd_pow (p : PadicInt p) (by omega : 1 ≤ 4 * k + e)).trans hr_dvd
  have hu1_dvd1 : (p : PadicInt p) ∣ u₁' - u₁ := by
    simpa using (pow_dvd_pow (p : PadicInt p) (by omega : 1 ≤ 3 * k + e)).trans hu1_dvd
  have hu2_dvd1 : (p : PadicInt p) ∣ u₂' - u₂ := by
    simpa using (pow_dvd_pow (p : PadicInt p) (by omega : 1 ≤ 3 * k + e)).trans hu2_dvd
  have hw1_dvd2 : (p : PadicInt p) ^ 2 ∣ w₁' - w₁ :=
    (pow_dvd_pow (p : PadicInt p) (by omega : 2 ≤ 3 * k + e)).trans hw1_dvd
  have hw2_dvd2 : (p : PadicInt p) ^ 2 ∣ w₂' - w₂ :=
    (pow_dvd_pow (p : PadicInt p) (by omega : 2 ≤ 3 * k + e)).trans hw2_dvd
  have hw1_dvd1 : (p : PadicInt p) ∣ w₁' - w₁ := by
    simpa using (pow_dvd_pow (p : PadicInt p) (by omega : 1 ≤ 3 * k + e)).trans hw1_dvd
  have hw2_dvd1 : (p : PadicInt p) ∣ w₂' - w₂ := by
    simpa using (pow_dvd_pow (p : PadicInt p) (by omega : 1 ≤ 3 * k + e)).trans hw2_dvd
  have hs_cast : (s : Padic p) = ((s : PadicInt p) : Padic p) := by push_cast; rfl
  refine ⟨y', z', r', D', u₁', u₂', w₁', w₂',
    hy'_eq, hz'_eq, hr'_eq, hD'_syz, hu1'_eq, hu2'_eq, hw1'_eq, hw2'_eq, hD'_mem,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (⟨syzygyU1 xQ (s : Padic p) / 2, (x 0 : Padic p) / 2⟩ : localQuadAlg p D) ∈ _ at hα1
    change (⟨syzygyU1 x'Q (s : Padic p) / 2, (x' 0 : Padic p) / 2⟩ : localQuadAlg p D') ∈ _
    rw [← hu1] at hα1
    rw [← hu1'_eq]
    exact mem_localMaxOrderSet_of_dvd p hD_mem hD'_mem hD_dvd1 hu1_dvd1 (hx_dvd1 0) hα1
  · change (⟨syzygyU2 xQ (s : Padic p) / 2, (x 1 : Padic p) / 2⟩ : localQuadAlg p D) ∈ _ at hα2
    change (⟨syzygyU2 x'Q (s : Padic p) / 2, (x' 1 : Padic p) / 2⟩ : localQuadAlg p D') ∈ _
    rw [← hu2] at hα2
    rw [← hu2'_eq]
    exact mem_localMaxOrderSet_of_dvd p hD_mem hD'_mem hD_dvd1 hu2_dvd1 (hx_dvd1 1) hα2
  · change (⟨syzygyR xQ (s : Padic p) / 2, (s : Padic p) / 2⟩ : localQuadAlg p D) ∈ _ at hγ
    change (⟨syzygyR x'Q (s : Padic p) / 2, (s : Padic p) / 2⟩ : localQuadAlg p D') ∈ _
    rw [← hr, hs_cast] at hγ
    rw [← hr'_eq, hs_cast]
    exact mem_localMaxOrderSet_of_dvd p hD_mem hD'_mem hD_dvd1 hr_dvd1
      (by rw [sub_self]; exact dvd_zero _) hγ
  · change (⟨syzygyW1 xQ (s : Padic p) / 2, (x 2 : Padic p) / 2⟩ : localQuadAlg p D) ∈ _ at hβ1
    change (⟨syzygyW1 x'Q (s : Padic p) / 2, (x' 2 : Padic p) / 2⟩ : localQuadAlg p D') ∈ _
    rw [← hw1] at hβ1
    rw [← hw1'_eq]
    exact mem_localMaxOrderSet_of_dvd p hD_mem hD'_mem hD_dvd1 hw1_dvd1 (hx_dvd1 2) hβ1
  · change (⟨syzygyW2 xQ (s : Padic p) / 2, (x 3 : Padic p) / 2⟩ : localQuadAlg p D) ∈ _ at hβ2
    change (⟨syzygyW2 x'Q (s : Padic p) / 2, (x' 3 : Padic p) / 2⟩ : localQuadAlg p D') ∈ _
    rw [← hw2] at hβ2
    rw [← hw2'_eq]
    exact mem_localMaxOrderSet_of_dvd p hD_mem hD'_mem hD_dvd1 hw2_dvd1 (hx_dvd1 3) hβ2
  · intro hk
    rcases hiii hk with ⟨hdiv, hndiv⟩
    refine ⟨?_, ?_⟩
    · intro hD'_dvd
      have hD_p : (p : PadicInt p) ∣ D := by
        rw [show D = D' - (D' - D) by ring]
        exact dvd_sub hD'_dvd hD_dvd1
      rcases hdiv hD_p with ⟨hny, hnz⟩
      refine ⟨fun hy'p => hny ?_, fun hz'p => hnz ?_⟩
      · rw [show y = y' - (y' - y) by ring]
        exact dvd_sub hy'p hy_dvd2
      · rw [show z = z' - (z' - z) by ring]
        exact dvd_sub hz'p hz_dvd2
    · intro hD'_ndvd
      have hD_np : ¬ (p : PadicInt p) ∣ D := fun h => hD'_ndvd <| by
        rw [show D' = D + (D' - D) by ring]
        exact dvd_add h hD_dvd1
      rcases hndiv hD_np with ⟨hnβ1, hnβ2⟩
      refine ⟨fun h1 => hnβ1 ?_, fun h2 => hnβ2 ?_⟩
      · change ∃ ξ ∈ localMaxOrderSet p D',
          (⟨syzygyW1 x'Q (s : Padic p) / 2, (x' 2 : Padic p) / 2⟩ : localQuadAlg p D') = _ at h1
        change ∃ ξ ∈ localMaxOrderSet p D,
          (⟨syzygyW1 xQ (s : Padic p) / 2, (x 2 : Padic p) / 2⟩ : localQuadAlg p D) = _
        rw [← hw1'_eq] at h1
        rw [← hw1]
        exact mem_p_mul_localMaxOrderSet_of_dvd p hD'_mem hD_mem
          (dvd_sub_comm.mp hD_dvd1) (dvd_sub_comm.mp hw1_dvd2) (dvd_sub_comm.mp (hx_dvd2 2)) h1
      · change ∃ ξ ∈ localMaxOrderSet p D',
          (⟨syzygyW2 x'Q (s : Padic p) / 2, (x' 3 : Padic p) / 2⟩ : localQuadAlg p D') = _ at h2
        change ∃ ξ ∈ localMaxOrderSet p D,
          (⟨syzygyW2 xQ (s : Padic p) / 2, (x 3 : Padic p) / 2⟩ : localQuadAlg p D) = _
        rw [← hw2'_eq] at h2
        rw [← hw2]
        exact mem_p_mul_localMaxOrderSet_of_dvd p hD'_mem hD_mem
          (dvd_sub_comm.mp hD_dvd1) (dvd_sub_comm.mp hw2_dvd2) (dvd_sub_comm.mp (hx_dvd2 3)) h2

theorem localValidSet_mod_pow (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 1 ≤ s) :
    (∀ x x' : Fin 4 → PadicInt p,
      (∀ i : Fin 4,
        (p : PadicInt p) ^ (6 * padicValNat p s + localExp p) ∣ x' i - x i) →
      (x ∈ localValidSet p s ↔ x' ∈ localValidSet p s)) ∧
    IsCompact (localValidSet p s) ∧
    IsOpen (localValidSet p s) ∧
    (∀ x : Fin 4 → PadicInt p,
      x ∈ localValidSet p s ↔
        (fun i : Fin 4 =>
          PadicInt.toZModPow (6 * padicValNat p s + localExp p) (x i)) ∈
        (fun (y : Fin 4 → PadicInt p) (i : Fin 4) =>
          PadicInt.toZModPow (6 * padicValNat p s + localExp p) (y i)) ''
            localValidSet p s) ∧
    (∀ x : Fin 4 → ℤ,
      (fun i : Fin 4 => (x i : PadicInt p)) ∈ localValidSet p s ↔
        (fun i : Fin 4 =>
          (x i : ZMod (p ^ (6 * padicValNat p s + localExp p)))) ∈
        (fun (y : Fin 4 → PadicInt p) (i : Fin 4) =>
          PadicInt.toZModPow (6 * padicValNat p s + localExp p) (y i)) ''
            localValidSet p s) ∧
    padicMeasPi p 4 (localValidSet p s) =
      ((p : ENNReal) ^ (4 * (6 * padicValNat p s + localExp p)))⁻¹ *
        (((fun (y : Fin 4 → PadicInt p) (i : Fin 4) =>
          PadicInt.toZModPow (6 * padicValNat p s + localExp p) (y i)) ''
            localValidSet p s).ncard : ENNReal) := by
  let M := 6 * padicValNat p s + localExp p
  let proj : (Fin 4 → PadicInt p) → (Fin 4 → ZMod (p ^ M)) :=
    fun y i => PadicInt.toZModPow M (y i)
  let U := localValidSet p s
  let Ubar : Set (Fin 4 → ZMod (p ^ M)) := proj '' U
  have hinv : ∀ x x' : Fin 4 → PadicInt p,
      (∀ i : Fin 4, (p : PadicInt p) ^ M ∣ x' i - x i) →
      (x ∈ U ↔ x' ∈ U) := fun x x' h =>
    ⟨localValidSet_imp_of_dvd p s hs h,
     localValidSet_imp_of_dvd p s hs (fun i => dvd_sub_comm.mp (h i))⟩
  have htoZMod_eq : ∀ a b : PadicInt p,
      PadicInt.toZModPow M a = PadicInt.toZModPow M b ↔ (p : PadicInt p) ^ M ∣ a - b := by
    intro a b
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton]
  have hiff_padic : ∀ x : Fin 4 → PadicInt p, x ∈ U ↔ proj x ∈ Ubar := by
    intro x
    refine ⟨fun hx => Set.mem_image_of_mem proj hx, ?_⟩
    rintro ⟨y, hy, hxy⟩
    refine (hinv y x ?_).mp hy
    intro i
    exact (htoZMod_eq (x i) (y i)).mp (congrFun hxy.symm i)
  have hiff_int : ∀ x : Fin 4 → ℤ,
      (fun i : Fin 4 => (x i : PadicInt p)) ∈ U ↔
        (fun i : Fin 4 => (x i : ZMod (p ^ M))) ∈ Ubar := by
    intro x
    rw [hiff_padic]
    have hEq : proj (fun i => (x i : PadicInt p)) = fun i => (x i : ZMod (p ^ M)) :=
      funext fun i => map_intCast (PadicInt.toZModPow M) (x i)
    rw [hEq]
  let coset : (Fin 4 → PadicInt p) → Set (Fin 4 → PadicInt p) :=
    fun a => Set.range (fun z : Fin 4 → PadicInt p => a + ((p : PadicInt p) ^ M) • z)
  have hmem_coset : ∀ x a : Fin 4 → PadicInt p, x ∈ coset a ↔ proj x = proj a := by
    intro x a
    constructor
    · rintro ⟨z, rfl⟩
      exact funext fun i => (htoZMod_eq _ _).mpr ⟨z i, by simp⟩
    · intro h
      have hdvd : ∀ i : Fin 4, ∃ zi : PadicInt p, x i - a i = (p : PadicInt p) ^ M * zi :=
        fun i => (htoZMod_eq (x i) (a i)).mp (congrFun h i)
      refine ⟨fun i => Classical.choose (hdvd i), funext fun i => ?_⟩
      have hi := Classical.choose_spec (hdvd i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -hi
  let rep : Ubar → (Fin 4 → PadicInt p) := fun c => Classical.choose c.2
  have hrep_pi : ∀ c : Ubar, proj (rep c) = c.1 := fun c => (Classical.choose_spec c.2).2
  have hU_eq : U = ⋃ c : Ubar, coset (rep c) := by
    ext x
    simp only [Set.mem_iUnion, hmem_coset, hrep_pi]
    constructor
    · intro hx
      exact ⟨⟨proj x, Set.mem_image_of_mem proj hx⟩, rfl⟩
    · rintro ⟨c, hc⟩
      exact (hiff_padic x).mpr (hc ▸ c.2)
  have hdisj : Pairwise (fun c₁ c₂ : Ubar => Disjoint (coset (rep c₁)) (coset (rep c₂))) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    apply Subtype.ext
    rw [hmem_coset, hrep_pi] at hx1 hx2
    exact hx1.symm.trans hx2
  haveI : NeZero (p ^ M) := ⟨pow_ne_zero M (Fact.out : p.Prime).ne_zero⟩
  have hlin := (padicMeas_linear_image p 4 (by norm_num)).1.1
  have hcompact : IsCompact U := by
    rw [hU_eq]
    exact isCompact_iUnion (fun c => (hlin (rep c) M).1)
  have hopen : IsOpen U := by
    rw [hU_eq]
    exact isOpen_iUnion (fun c => (hlin (rep c) M).2.1)
  have hmeas : padicMeasPi p 4 U =
      ((p : ENNReal) ^ (4 * M))⁻¹ * (Ubar.ncard : ENNReal) := by
    haveI : Fintype Ubar := Fintype.ofFinite Ubar
    rw [hU_eq, MeasureTheory.measure_iUnion hdisj
      (fun c => (hlin (rep c) M).2.1.measurableSet)]
    simp_rw [show ∀ c : Ubar, padicMeasPi p 4 (coset (rep c)) = ((p : ENNReal) ^ (4 * M))⁻¹
      from fun c => (hlin (rep c) M).2.2]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact ⟨hinv, hcompact, hopen, hiff_padic, hiff_int, hmeas⟩

end Cl3DhN2Lattice
end
