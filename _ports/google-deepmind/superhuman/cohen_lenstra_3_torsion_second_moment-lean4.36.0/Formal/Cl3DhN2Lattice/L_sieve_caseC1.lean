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
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_zeta_moebius
import Formal.Cl3DhN2Lattice.L_quad_cong_count
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private def caseC1Box (B : ℝ) : Finset ℤ :=
  Finset.Ioo (-⌈B⌉) ⌈B⌉

private lemma mem_caseC1Box_iff {B : ℝ} {n : ℤ} :
    n ∈ caseC1Box B ↔ |(n : ℝ)| < B := by
  rw [caseC1Box, Finset.mem_Ioo, abs_lt, neg_lt, Int.lt_ceil, Int.lt_ceil, Int.cast_neg, neg_lt]

private lemma card_caseC1Box_le {B : ℝ} (hB : 1 ≤ B) :
    ((caseC1Box B).card : ℝ) ≤ 3 * B := by
  have hceil_ge : (1 : ℤ) ≤ ⌈B⌉ := by
    have : (1 : ℝ) ≤ (⌈B⌉ : ℝ) := le_trans hB (Int.le_ceil B)
    exact_mod_cast this
  have hcard : (caseC1Box B).card = (2 * ⌈B⌉ - 1).toNat := by
    rw [caseC1Box, Int.card_Ioo]
    congr 1
    ring
  have hcardR : ((caseC1Box B).card : ℝ) = 2 * (⌈B⌉ : ℝ) - 1 := by
    rw [hcard]
    have hnn : (0 : ℤ) ≤ 2 * ⌈B⌉ - 1 := by omega
    have hZ : ((2 * ⌈B⌉ - 1).toNat : ℤ) = 2 * ⌈B⌉ - 1 := Int.toNat_of_nonneg hnn
    have hR : (((2 * ⌈B⌉ - 1).toNat : ℤ) : ℝ) = ((2 * ⌈B⌉ - 1 : ℤ) : ℝ) := by
      exact_mod_cast hZ
    push_cast at hR
    exact hR
  have hlt : (⌈B⌉ : ℝ) < B + 1 := Int.ceil_lt_add_one B
  linarith

private lemma card_caseC1Box_mults_le {B : ℝ} (hB : 0 ≤ B) {p : ℕ} (hp : 1 ≤ p) :
    (((caseC1Box B).filter (fun n : ℤ => n ≠ 0 ∧ (p : ℤ) ∣ n)).card : ℝ) ≤
      2 * B / (p : ℝ) := by
  let m : ℕ := ⌊B / (p : ℝ)⌋₊
  let I : Finset ℕ := Finset.Icc 1 m
  let Spos : Finset ℤ := I.image (fun k : ℕ => (p : ℤ) * (k : ℤ))
  let Sneg : Finset ℤ := I.image (fun k : ℕ => -((p : ℤ) * (k : ℤ)))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hsub :
      (caseC1Box B).filter (fun n : ℤ => n ≠ 0 ∧ (p : ℤ) ∣ n) ⊆ Spos ∪ Sneg := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hbox, hne, k, rfl⟩
    rw [mem_caseC1Box_iff] at hbox
    have hk_ne : k ≠ 0 := fun hk0 => hne (by simp [hk0])
    have hk_pos : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk_ne)
    have habs : (p : ℝ) * (k.natAbs : ℝ) < B := by
      have : |(((p : ℤ) * k : ℤ) : ℝ)| = (p : ℝ) * (k.natAbs : ℝ) := by
        rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hp_pos, ← Int.cast_abs,
          Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    have hk_le : k.natAbs ≤ m :=
      Nat.le_floor ((le_div_iff₀' hp_pos).mpr habs.le)
    have hk_mem : k.natAbs ∈ I := Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩
    rw [Finset.mem_union]
    by_cases hk0 : 0 ≤ k
    · left
      exact Finset.mem_image.mpr ⟨k.natAbs, hk_mem, by
        congr 1
        exact Int.natAbs_of_nonneg hk0⟩
    · right
      refine Finset.mem_image.mpr ⟨k.natAbs, hk_mem, ?_⟩
      have hk_eq : -(k.natAbs : ℤ) = k := by omega
      rw [← mul_neg, hk_eq]
  have hcard_nat :
      ((caseC1Box B).filter (fun n : ℤ => n ≠ 0 ∧ (p : ℤ) ∣ n)).card ≤ 2 * m := by
    calc ((caseC1Box B).filter (fun n : ℤ => n ≠ 0 ∧ (p : ℤ) ∣ n)).card
        ≤ (Spos ∪ Sneg).card := Finset.card_le_card hsub
      _ ≤ Spos.card + Sneg.card := Finset.card_union_le Spos Sneg
      _ ≤ I.card + I.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = m + m := by simp [I]
      _ = 2 * m := by ring
  have hm_le : (m : ℝ) ≤ B / (p : ℝ) := Nat.floor_le (div_nonneg hB hp_pos.le)
  calc (((caseC1Box B).filter (fun n : ℤ => n ≠ 0 ∧ (p : ℤ) ∣ n)).card : ℝ)
      ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = 2 * (m : ℝ) := by push_cast; ring
    _ ≤ 2 * (B / (p : ℝ)) := by linarith
    _ = 2 * B / (p : ℝ) := by ring

private lemma card_caseC1Box_linCong_le {B : ℝ} (hB : 0 < B) {p : ℕ} (hp : Nat.Prime p)
    (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    (((caseC1Box B).filter (fun t : ℤ => (p : ℤ) ∣ a + b * t)).card : ℝ) ≤
      2 * B / (p : ℝ) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro h0
    exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
  let r : ℤ := ((-(a : ZMod p) * (b : ZMod p)⁻¹).val : ℤ)
  have hr_cast : (r : ZMod p) = -(a : ZMod p) * (b : ZMod p)⁻¹ := by
    dsimp [r]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let F : Finset ℤ := (caseC1Box B).filter (fun t : ℤ => (p : ℤ) ∣ a + b * t)
  let S := {n : ℤ // (n : ℝ) ∈ Set.Ico (-B) B ∧ Int.ModEq (p : ℤ) n r}
  have : Finite S := by
    refine Finite.of_injective
      (f := fun x : S => (⟨x.1, by
        rw [Finset.mem_Icc]
        have h1 : -B ≤ (x.1 : ℝ) := x.2.1.1
        have h2 : (x.1 : ℝ) < B := x.2.1.2
        have hBceil : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
        constructor
        · have : ((-(⌈B⌉ : ℤ) : ℤ) : ℝ) ≤ (x.1 : ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : (x.1 : ℝ) ≤ (⌈B⌉ : ℝ) := by linarith
          exact_mod_cast this⟩ : Finset.Icc (-⌈B⌉) ⌈B⌉))
      (fun _ _ hxy => by dsimp only at hxy; exact Subtype.ext (Subtype.mk.inj hxy))
  have hcard_le : F.card ≤ Nat.card S := by
    rw [← Fintype.card_coe F, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective
      (fun x : F => ⟨x.1, ?_, ?_⟩)
      (fun _ _ hxy => by dsimp only at hxy; exact Subtype.ext (Subtype.mk.inj hxy))
    · have hbox : |(x.1 : ℝ)| < B := mem_caseC1Box_iff.mp (Finset.mem_filter.mp x.2).1
      rw [abs_lt] at hbox
      exact ⟨hbox.1.le, hbox.2⟩
    · have hdvd : (p : ℤ) ∣ a + b * x.1 := (Finset.mem_filter.mp x.2).2
      have hzero : ((a + b * x.1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      push_cast at hzero
      have hbt : (b : ZMod p) * (x.1 : ZMod p) = -(a : ZMod p) :=
        eq_neg_of_add_eq_zero_right hzero
      have ht_eq : (x.1 : ZMod p) = (r : ZMod p) := by
        rw [hr_cast, ← hbt, mul_comm (b : ZMod p) (x.1 : ZMod p), mul_assoc,
          mul_inv_cancel₀ hb_ne, mul_one]
      exact (ZMod.intCast_eq_intCast_iff x.1 r p).mp ht_eq
  have hbound := (card_sq_mod_sq_coprime_le.2 p hp.one_le r (-B) B (by linarith)).1
  calc (F.card : ℝ)
      ≤ (Nat.card S : ℝ) := by exact_mod_cast hcard_le
    _ ≤ (B - -B) / (p : ℝ) + 1 := hbound
    _ = 2 * B / (p : ℝ) + 1 := by ring

private def caseC1Tuples (B : ℝ) (p : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset (fun _ : Fin 4 => caseC1Box B)).filter (fun v =>
    v 0 ≠ 0 ∧ v 1 ≠ 0 ∧
      (p : ℤ) ∣ v 0 ^ 2 + v 1 * v 2 ∧
      (p : ℤ) ∣ v 1 ^ 2 + v 0 * v 3)

private lemma card_caseC1Tuples_le {B : ℝ} (hB : 1 ≤ B) {p : ℕ} (hp : Nat.Prime p) :
    ((caseC1Tuples B p).card : ℝ) ≤ 108 * B ^ 4 / (p : ℝ) ^ 2 + 18 * B ^ 2 := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hB_pos : 0 < B := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  let A := caseC1Tuples B p
  let A1 := A.filter (fun v => (p : ℤ) ∣ v 0 * v 1)
  let A2 := A.filter (fun v => ¬ ((p : ℤ) ∣ v 0 * v 1))
  have hsplit : A1.card + A2.card = A.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hbox_le : ((caseC1Box B).card : ℝ) ≤ 3 * B := card_caseC1Box_le hB
  -- Subcase (i): p ∣ v 0 * v 1
  have hA1 : (A1.card : ℝ) ≤ 36 * B ^ 4 / (p : ℝ) ^ 2 := by
    let mults : Finset ℤ := (caseC1Box B).filter (fun n : ℤ => n ≠ 0 ∧ (p : ℤ) ∣ n)
    have hmults_le : (mults.card : ℝ) ≤ 2 * B / (p : ℝ) :=
      card_caseC1Box_mults_le hB_pos.le hp.one_le
    let tgt := mults ×ˢ (mults ×ˢ (caseC1Box B ×ˢ caseC1Box B))
    have hcard1 : A1.card ≤ tgt.card := by
      refine Finset.card_le_card_of_injOn (fun v => (v 0, (v 1, (v 2, v 3)))) ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvA, hpmul⟩
        rcases Finset.mem_filter.mp hvA with ⟨hvbox, hv0, hv1, hd1, hd2⟩
        rw [Fintype.mem_piFinset] at hvbox
        have hboth : (p : ℤ) ∣ v 0 ∧ (p : ℤ) ∣ v 1 := by
          rcases hp_int.dvd_or_dvd hpmul with h0 | h1
          · refine ⟨h0, ?_⟩
            have hv1sq : (p : ℤ) ∣ v 1 ^ 2 := by
              have := dvd_sub hd2 (dvd_mul_of_dvd_left h0 (v 3))
              simpa using this
            exact hp_int.dvd_of_dvd_pow hv1sq
          · refine ⟨?_, h1⟩
            have hv0sq : (p : ℤ) ∣ v 0 ^ 2 := by
              have := dvd_sub hd1 (dvd_mul_of_dvd_left h1 (v 2))
              simpa using this
            exact hp_int.dvd_of_dvd_pow hv0sq
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
        · exact Finset.mem_filter.mpr ⟨hvbox 0, hv0, hboth.1⟩
        · exact Finset.mem_filter.mpr ⟨hvbox 1, hv1, hboth.2⟩
        · exact hvbox 2
        · exact hvbox 3
      · intro v _ w _ hvw
        simp only [Prod.mk.injEq] at hvw
        ext i
        fin_cases i
        · exact hvw.1
        · exact hvw.2.1
        · exact hvw.2.2.1
        · exact hvw.2.2.2
    have hcard1R :
        (A1.card : ℝ) ≤
          (mults.card : ℝ) * ((mults.card : ℝ) *
            (((caseC1Box B).card : ℝ) * ((caseC1Box B).card : ℝ))) := by
      have : A1.card ≤ mults.card * (mults.card * ((caseC1Box B).card * (caseC1Box B).card)) := by
        simpa [tgt, Finset.card_product] using hcard1
      exact_mod_cast this
    calc (A1.card : ℝ)
        ≤ (mults.card : ℝ) * ((mults.card : ℝ) *
            (((caseC1Box B).card : ℝ) * ((caseC1Box B).card : ℝ))) := hcard1R
      _ ≤ (2 * B / (p : ℝ)) * ((2 * B / (p : ℝ)) * ((3 * B) * (3 * B))) := by gcongr
      _ = 36 * B ^ 4 / (p : ℝ) ^ 2 := by ring
  -- Subcase (ii): ¬ (p ∣ v 0 * v 1)
  have hA2 : (A2.card : ℝ) ≤ 72 * B ^ 4 / (p : ℝ) ^ 2 + 18 * B ^ 2 := by
    let pairs : Finset (ℤ × ℤ) :=
      (caseC1Box B ×ˢ caseC1Box B).filter (fun q => ¬ ((p : ℤ) ∣ q.1 * q.2))
    let fib : ℤ × ℤ → Finset (ℤ × ℤ) := fun q =>
      ((caseC1Box B).filter (fun t1 : ℤ => (p : ℤ) ∣ q.1 ^ 2 + q.2 * t1)) ×ˢ
      ((caseC1Box B).filter (fun t2 : ℤ => (p : ℤ) ∣ q.2 ^ 2 + q.1 * t2))
    have hcard2 : A2.card ≤ (pairs.sigma fib).card := by
      refine Finset.card_le_card_of_injOn
        (fun v : Fin 4 → ℤ => (⟨(v 0, v 1), (v 2, v 3)⟩ : Σ _ : ℤ × ℤ, ℤ × ℤ)) ?_ ?_
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvA, hndvd⟩
        rcases Finset.mem_filter.mp hvA with ⟨hvbox, _, _, hd1, hd2⟩
        rw [Fintype.mem_piFinset] at hvbox
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvbox 0, hvbox 1⟩, hndvd⟩
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hvbox 2, hd1⟩, Finset.mem_filter.mpr ⟨hvbox 3, hd2⟩⟩
      · intro v _ w _ hvw
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at hvw
        ext i
        fin_cases i
        · exact hvw.1.1
        · exact hvw.1.2
        · exact hvw.2.1
        · exact hvw.2.2
    have hfib_le : ∀ q ∈ pairs, ((fib q).card : ℝ) ≤ 8 * B ^ 2 / (p : ℝ) ^ 2 + 2 := by
      intro q hq
      have hndvd : ¬ ((p : ℤ) ∣ q.1 * q.2) := (Finset.mem_filter.mp hq).2
      have hnd1 : ¬ ((p : ℤ) ∣ q.1) := fun h => hndvd (dvd_mul_of_dvd_left h q.2)
      have hnd2 : ¬ ((p : ℤ) ∣ q.2) := fun h => hndvd (dvd_mul_of_dvd_right h q.1)
      have hc1 := card_caseC1Box_linCong_le hB_pos hp (q.1 ^ 2) q.2 hnd2
      have hc2 := card_caseC1Box_linCong_le hB_pos hp (q.2 ^ 2) q.1 hnd1
      have hsq : (2 * B / (p : ℝ) + 1) * (2 * B / (p : ℝ) + 1) ≤
          8 * B ^ 2 / (p : ℝ) ^ 2 + 2 := by
        have hnn : 0 ≤ (2 * B / (p : ℝ) - 1) ^ 2 := sq_nonneg _
        have hring : 8 * B ^ 2 / (p : ℝ) ^ 2 + 2 -
            (2 * B / (p : ℝ) + 1) * (2 * B / (p : ℝ) + 1) = (2 * B / (p : ℝ) - 1) ^ 2 := by
          ring
        linarith
      calc ((fib q).card : ℝ)
          = (((caseC1Box B).filter (fun t1 : ℤ => (p : ℤ) ∣ q.1 ^ 2 + q.2 * t1)).card : ℝ) *
            (((caseC1Box B).filter (fun t2 : ℤ => (p : ℤ) ∣ q.2 ^ 2 + q.1 * t2)).card : ℝ) := by
              simp [fib, Finset.card_product]
        _ ≤ (2 * B / (p : ℝ) + 1) * (2 * B / (p : ℝ) + 1) := by gcongr
        _ ≤ 8 * B ^ 2 / (p : ℝ) ^ 2 + 2 := hsq
    have hpairs_le : (pairs.card : ℝ) ≤ 9 * B ^ 2 := by
      have hp_nat : pairs.card ≤ (caseC1Box B).card * (caseC1Box B).card := by
        simpa [Finset.card_product] using
          Finset.card_filter_le (caseC1Box B ×ˢ caseC1Box B) (fun q => ¬ ((p : ℤ) ∣ q.1 * q.2))
      calc (pairs.card : ℝ)
          ≤ ((caseC1Box B).card : ℝ) * ((caseC1Box B).card : ℝ) := by exact_mod_cast hp_nat
        _ ≤ (3 * B) * (3 * B) := by gcongr
        _ = 9 * B ^ 2 := by ring
    have hcard2_sum : (A2.card : ℝ) ≤ ∑ q ∈ pairs, ((fib q).card : ℝ) := by
      rw [Finset.card_sigma] at hcard2
      exact_mod_cast hcard2
    calc (A2.card : ℝ)
        ≤ ∑ q ∈ pairs, ((fib q).card : ℝ) := hcard2_sum
      _ ≤ ∑ _q ∈ pairs, (8 * B ^ 2 / (p : ℝ) ^ 2 + 2) := Finset.sum_le_sum hfib_le
      _ = (pairs.card : ℝ) * (8 * B ^ 2 / (p : ℝ) ^ 2 + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 * B ^ 2) * (8 * B ^ 2 / (p : ℝ) ^ 2 + 2) := by gcongr
      _ = 72 * B ^ 4 / (p : ℝ) ^ 2 + 18 * B ^ 2 := by ring
  have hsplitR : (A.card : ℝ) = (A1.card : ℝ) + (A2.card : ℝ) := by
    exact_mod_cast hsplit.symm
  calc (A.card : ℝ)
      = (A1.card : ℝ) + (A2.card : ℝ) := hsplitR
    _ ≤ 36 * B ^ 4 / (p : ℝ) ^ 2 + (72 * B ^ 4 / (p : ℝ) ^ 2 + 18 * B ^ 2) := add_le_add hA1 hA2
    _ = 108 * B ^ 4 / (p : ℝ) ^ 2 + 18 * B ^ 2 := by ring

private lemma sum_inv_sq_primes_le {u v : ℝ} (hu : 1 ≤ u) :
    ∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime, (1 / (p : ℝ) ^ 2) ≤ 2 / u := by
  let P : Finset ℕ := (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime
  rcases (hasSum_moebius_div_sq.2.2.2.1 u hu).1 with ⟨hsumm, htsum⟩
  let emb : {p : ℕ // p ∈ P} ↪ {d : ℕ // u < (d : ℝ)} :=
    ⟨fun x => ⟨x.1, by
      have hIoc := (Finset.mem_filter.mp x.2).1
      exact (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hIoc).1⟩,
     fun _ _ h => by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩
  let P' : Finset {d : ℕ // u < (d : ℝ)} := P.attach.map emb
  calc ∑ p ∈ P, (1 / (p : ℝ) ^ 2)
      = ∑ x ∈ P.attach, (1 / (x.1 : ℝ) ^ 2) :=
          (Finset.sum_attach P (fun p => (1 / (p : ℝ) ^ 2))).symm
    _ = ∑ d ∈ P', (1 / (d.val : ℝ) ^ 2) :=
          (Finset.sum_map P.attach emb (fun d => (1 / (d.val : ℝ) ^ 2))).symm
    _ ≤ ∑' d : {d : ℕ // u < (d : ℝ)}, (1 / (d.val : ℝ) ^ 2) :=
          hsumm.sum_le_tsum P' (fun _ _ => by positivity)
    _ ≤ 2 / u := htsum

private lemma card_caseC1_biUnion_le {B u v : ℝ} (hB : 1 ≤ B) (hu : 1 ≤ u) (hv : 0 ≤ v) :
    ((((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).biUnion (caseC1Tuples B)).card : ℝ) ≤
      216 * B ^ 4 / u + 18 * B ^ 2 * v := by
  let P : Finset ℕ := (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime
  have hsum : ∑ p ∈ P, (1 / (p : ℝ) ^ 2) ≤ 2 / u := sum_inv_sq_primes_le hu
  have hP_card : (P.card : ℝ) ≤ v := by
    have hP_nat : P.card ≤ ⌊v⌋₊ := by
      calc P.card
          ≤ (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).card := Finset.card_filter_le _ _
        _ = ⌊v⌋₊ - ⌊u⌋₊ := Nat.card_Ioc _ _
        _ ≤ ⌊v⌋₊ := Nat.sub_le _ _
    exact le_trans (by exact_mod_cast hP_nat) (Nat.floor_le hv)
  have hbi : ((P.biUnion (caseC1Tuples B)).card : ℝ) ≤
      ∑ p ∈ P, ((caseC1Tuples B p).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le :
      (P.biUnion (caseC1Tuples B)).card ≤ ∑ p ∈ P, (caseC1Tuples B p).card)
  calc ((P.biUnion (caseC1Tuples B)).card : ℝ)
      ≤ ∑ p ∈ P, ((caseC1Tuples B p).card : ℝ) := hbi
    _ ≤ ∑ p ∈ P, (108 * B ^ 4 * (1 / (p : ℝ) ^ 2) + 18 * B ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mul_one_div]
        exact card_caseC1Tuples_le hB (Finset.mem_filter.mp hp).2
    _ = 108 * B ^ 4 * (∑ p ∈ P, (1 / (p : ℝ) ^ 2)) + (P.card : ℝ) * (18 * B ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 108 * B ^ 4 * (2 / u) + v * (18 * B ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hsum (by positivity))
          (mul_le_mul_of_nonneg_right hP_card (by positivity))
    _ = 216 * B ^ 4 / u + 18 * B ^ 2 * v := by ring

private lemma caseC1_algebra_le {X T B M : ℝ} (hX : 1 ≤ X) (hM : 0 ≤ M)
    (hT : T = X ^ (1 / 400 : ℝ))
    (hB : B = 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) :
    (2 * M * T⁻¹) *
        (216 * B ^ 4 / X ^ (1 / 16 : ℝ) + 18 * B ^ 2 * X ^ (1 / 3 : ℝ)) ≤
      (35316 * M + 1) * X ^ (96 / 100 : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hB_rpow : B = 3 * X ^ (203 / 800 : ℝ) := by
    rw [hB, hT, ← Real.rpow_mul hX_pos.le, mul_assoc, ← Real.rpow_add hX_pos]
    congr 2
    norm_num
  have hterm1 : T⁻¹ * B ^ 4 / X ^ (1 / 16 : ℝ) = 81 * X ^ (19 / 20 : ℝ) := by
    rw [hB_rpow, hT, mul_pow, ← Real.rpow_natCast (X ^ (203 / 800 : ℝ)) 4,
      ← Real.rpow_mul hX_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hX_pos.le, ← Real.rpow_neg hX_pos.le]
    have h3 : (3 : ℝ) ^ 4 = 81 := by norm_num
    rw [h3]
    calc X ^ (-(1 / 400 : ℝ)) * (81 * X ^ ((203 / 800 : ℝ) * ((4 : ℕ) : ℝ))) *
            X ^ (-(1 / 16 : ℝ))
        = 81 * (X ^ (-(1 / 400 : ℝ)) * X ^ ((203 / 800 : ℝ) * ((4 : ℕ) : ℝ)) *
            X ^ (-(1 / 16 : ℝ))) := by ring
      _ = 81 * X ^ (-(1 / 400 : ℝ) + (203 / 800 : ℝ) * ((4 : ℕ) : ℝ) + -(1 / 16 : ℝ)) := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      _ = 81 * X ^ (19 / 20 : ℝ) := by congr 2; norm_num
  have hterm2 : T⁻¹ * B ^ 2 * X ^ (1 / 3 : ℝ) = 9 * X ^ (503 / 600 : ℝ) := by
    rw [hB_rpow, hT, mul_pow, ← Real.rpow_natCast (X ^ (203 / 800 : ℝ)) 2,
      ← Real.rpow_mul hX_pos.le, ← Real.rpow_neg hX_pos.le]
    have h3 : (3 : ℝ) ^ 2 = 9 := by norm_num
    rw [h3]
    calc X ^ (-(1 / 400 : ℝ)) * (9 * X ^ ((203 / 800 : ℝ) * ((2 : ℕ) : ℝ))) *
            X ^ (1 / 3 : ℝ)
        = 9 * (X ^ (-(1 / 400 : ℝ)) * X ^ ((203 / 800 : ℝ) * ((2 : ℕ) : ℝ)) *
            X ^ (1 / 3 : ℝ)) := by ring
      _ = 9 * X ^ (-(1 / 400 : ℝ) + (203 / 800 : ℝ) * ((2 : ℕ) : ℝ) + (1 / 3 : ℝ)) := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      _ = 9 * X ^ (503 / 600 : ℝ) := by congr 2; norm_num
  have hexp1 : X ^ (19 / 20 : ℝ) ≤ X ^ (96 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hexp2 : X ^ (503 / 600 : ℝ) ≤ X ^ (96 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hX96_nn : 0 ≤ X ^ (96 / 100 : ℝ) := by positivity
  calc (2 * M * T⁻¹) *
          (216 * B ^ 4 / X ^ (1 / 16 : ℝ) + 18 * B ^ 2 * X ^ (1 / 3 : ℝ))
      = M * (432 * (T⁻¹ * B ^ 4 / X ^ (1 / 16 : ℝ)) +
          36 * (T⁻¹ * B ^ 2 * X ^ (1 / 3 : ℝ))) := by ring
    _ = M * (432 * (81 * X ^ (19 / 20 : ℝ)) + 36 * (9 * X ^ (503 / 600 : ℝ))) := by
        rw [hterm1, hterm2]
    _ ≤ M * (432 * (81 * X ^ (96 / 100 : ℝ)) + 36 * (9 * X ^ (96 / 100 : ℝ))) := by gcongr
    _ = (35316 * M) * X ^ (96 / 100 : ℝ) := by ring
    _ ≤ (35316 * M + 1) * X ^ (96 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hX96_nn

theorem sieve_caseC1_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, X1 ≤ X →
        ∀ T : ℝ, T = X ^ (1 / 400 : ℝ) →
          ∀ η : ℝ → ℝ, Measurable η →
            (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
            tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
            (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
              ∑' x : Fin 4 → ℤ,
                Set.indicator
                  {v : Fin 4 → ℤ |
                    v ∈ Ubase s ∧ v 0 * v 1 ≠ 0 ∧
                      0 < archWeight X T s η (fun i => (v i : ℝ)) ∧
                      ∃ y z : ℤ,
                        (s : ℤ) ^ 2 * y = v 0 ^ 2 + v 1 * v 2 ∧
                        (s : ℤ) ^ 2 * z = v 1 ^ 2 + v 0 * v 3 ∧
                        ∃ p : ℕ, Nat.Prime p ∧
                          X ^ (1 / 16 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ X ^ (1 / 3 : ℝ) ∧
                          (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z}
                  (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) ≤
              C * X ^ (96 / 100 : ℝ) := by
  let M : ℝ := (⨆ u : ℝ, |psi u|) ^ 2
  have hM_nn : 0 ≤ M := sq_nonneg _
  refine ⟨35316 * M + 1, by linarith, ?_⟩
  intro X hX T hT η _hη_meas hη_bnd hη_tsupp
  have hX1 : (1 : ℝ) ≤ X1 := by
    rw [X1]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)
  have hX_ge1 : (1 : ℝ) ≤ X := le_trans hX1 hX
  have hX_pos : (0 : ℝ) < X := by linarith
  let B : ℝ := 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
  rcases sieve_param_bounds X T (X ^ (1 / 32 : ℝ)) B hX hT rfl rfl with
    ⟨⟨hT8, _, _, hX16_gt, _⟩, hparam2⟩
  have hT_pos : 0 < T := by linarith
  have hX16_ge1 : (1 : ℝ) ≤ X ^ (1 / 16 : ℝ) := by linarith
  have hB_ge1 : (1 : ℝ) ≤ B := by
    have h1 : (1 : ℝ) ≤ T ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    have h12 : (1 : ℝ) ≤ T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ) :=
      one_le_mul_of_one_le_of_one_le h1 h2
    dsimp [B]
    linarith
  have hη_supp : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0 := fun u hu =>
    image_eq_zero_of_notMem_tsupport (fun hmem => hu (hη_tsupp hmem))
  have htuple : ∀ (s : ℕ) (v : Fin 4 → ℤ), 1 ≤ s → (s : ℝ) < 2 * T → v ∈ Ubase s →
      0 < archWeight X T s η (fun i => (v i : ℝ)) →
      ‖(fun i => (v i : ℝ))‖ < B ∧
        archWeight X T s η (fun i => (v i : ℝ)) ≤ M * T ^ (-2 : ℤ) := by
    intro s v hs1 hs_lt hvU hpos
    obtain ⟨_, _, _, _, _, _, _, _, hrest⟩ :=
      hparam2 η s v hη_bnd hη_supp hs1 hs_lt hvU hpos
    let h16 := hrest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨h16.1, h16.2.2.2.2.2.2⟩
  let P : Finset ℕ := (Finset.Ioc ⌊X ^ (1 / 16 : ℝ)⌋₊ ⌊X ^ (1 / 3 : ℝ)⌋₊).filter Nat.Prime
  let F_all : Finset (Fin 4 → ℤ) := P.biUnion (caseC1Tuples B)
  let C1set : ℕ → Set (Fin 4 → ℤ) := fun s =>
    {v : Fin 4 → ℤ |
      v ∈ Ubase s ∧ v 0 * v 1 ≠ 0 ∧
        0 < archWeight X T s η (fun i => (v i : ℝ)) ∧
        ∃ y z : ℤ,
          (s : ℤ) ^ 2 * y = v 0 ^ 2 + v 1 * v 2 ∧
          (s : ℤ) ^ 2 * z = v 1 ^ 2 + v 0 * v 3 ∧
          ∃ p : ℕ, Nat.Prime p ∧
            X ^ (1 / 16 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ X ^ (1 / 3 : ℝ) ∧
            (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z}
  have hw_nn : 0 ≤ M * T ^ (-2 : ℤ) := mul_nonneg hM_nn (zpow_nonneg hT_pos.le (-2))
  have hinner : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
      (∑' x : Fin 4 → ℤ,
        Set.indicator (C1set s) (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) ≤
        (F_all.card : ℝ) * (M * T ^ (-2 : ℤ)) := by
    intro s hs
    rcases Finset.mem_Ico.mp hs with ⟨hs1, hs2⟩
    have hs_lt : (s : ℝ) < 2 * T := Nat.lt_ceil.mp hs2
    have hS_sub : ∀ v ∈ C1set s, v ∈ F_all := by
      intro v hv
      rcases hv with ⟨hvU, hmul, hpos, y, z, hy, hz, p, hp, hplo, hphi, hpy, hpz⟩
      have hnorm : ‖(fun i => (v i : ℝ))‖ < B := (htuple s v hs1 hs_lt hvU hpos).1
      have hp_mem : p ∈ P :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hplo, Nat.le_floor hphi⟩, hp⟩
      refine Finset.mem_biUnion.mpr ⟨p, hp_mem, ?_⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [mem_caseC1Box_iff, ← Real.norm_eq_abs]
        exact lt_of_le_of_lt (norm_le_pi_norm (fun j : Fin 4 => (v j : ℝ)) i) hnorm
      · exact left_ne_zero_of_mul hmul
      · exact right_ne_zero_of_mul hmul
      · rw [← hy]; exact dvd_mul_of_dvd_right hpy _
      · rw [← hz]; exact dvd_mul_of_dvd_right hpz _
    rw [tsum_eq_sum (s := F_all) fun x hx =>
      Set.indicator_of_notMem (fun hmem => hx (hS_sub x hmem)) _]
    calc ∑ x ∈ F_all,
            Set.indicator (C1set s) (fun v => archWeight X T s η (fun i => (v i : ℝ))) x
        ≤ ∑ _x ∈ F_all, (M * T ^ (-2 : ℤ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ C1set s
          · rw [Set.indicator_of_mem hx]
            rcases hx with ⟨hxU, _, hpos, _⟩
            exact (htuple s x hs1 hs_lt hxU hpos).2
          · rw [Set.indicator_of_notMem hx]
            exact hw_nn
      _ = (F_all.card : ℝ) * (M * T ^ (-2 : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hF_card :
      (F_all.card : ℝ) ≤
        216 * B ^ 4 / X ^ (1 / 16 : ℝ) + 18 * B ^ 2 * X ^ (1 / 3 : ℝ) :=
    card_caseC1_biUnion_le hB_ge1 hX16_ge1 (Real.rpow_nonneg hX_pos.le _)
  have hs_card : ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) ≤ 2 * T := by
    rw [Nat.card_Ico]
    have hceil_pos : 1 ≤ ⌈2 * T⌉₊ := Nat.ceil_pos.mpr (by linarith)
    rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have hlt : (⌈2 * T⌉₊ : ℝ) < 2 * T + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hT_simp : 2 * T * (M * T ^ (-2 : ℤ)) = 2 * M * T⁻¹ := by
    rw [zpow_neg, zpow_two, mul_inv]
    calc 2 * T * (M * (T⁻¹ * T⁻¹))
        = 2 * M * (T * T⁻¹) * T⁻¹ := by ring
      _ = 2 * M * T⁻¹ := by rw [mul_inv_cancel₀ hT_pos.ne', mul_one]
  change (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
      ∑' x : Fin 4 → ℤ,
        Set.indicator (C1set s) (fun v => archWeight X T s η (fun i => (v i : ℝ))) x) ≤ _
  calc (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
          ∑' x : Fin 4 → ℤ,
            Set.indicator (C1set s) (fun v => archWeight X T s η (fun i => (v i : ℝ))) x)
      ≤ ∑ _s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ((F_all.card : ℝ) * (M * T ^ (-2 : ℤ))) :=
        Finset.sum_le_sum hinner
    _ = ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) * ((F_all.card : ℝ) * (M * T ^ (-2 : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * T) * ((F_all.card : ℝ) * (M * T ^ (-2 : ℤ))) :=
        mul_le_mul_of_nonneg_right hs_card (mul_nonneg (Nat.cast_nonneg _) hw_nn)
    _ = (2 * M * T⁻¹) * (F_all.card : ℝ) := by
        rw [← hT_simp]; ring
    _ ≤ (2 * M * T⁻¹) *
          (216 * B ^ 4 / X ^ (1 / 16 : ℝ) + 18 * B ^ 2 * X ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hF_card
          (mul_nonneg (mul_nonneg (by norm_num) hM_nn) (inv_nonneg.mpr hT_pos.le))
    _ ≤ (35316 * M + 1) * X ^ (96 / 100 : ℝ) :=
        caseC1_algebra_le hX_ge1 hM_nn hT rfl

end Cl3DhN2Lattice
end
