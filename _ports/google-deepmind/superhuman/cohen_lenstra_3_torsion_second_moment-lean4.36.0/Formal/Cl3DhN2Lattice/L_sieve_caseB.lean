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
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.L_sieve_bootstrap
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

private lemma int_ediv_eq_of_ratCast {a b c : ℤ} (hb : b ≠ 0)
    (h : (c : ℚ) = (a : ℚ) / (b : ℚ)) : a / b = c := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have haQ : (a : ℚ) = ((c * b : ℤ) : ℚ) := by
    push_cast
    exact ((eq_div_iff hbQ).mp h).symm
  have ha : a = c * b := Int.cast_injective haQ
  rw [ha, Int.mul_ediv_cancel c hb]

private lemma card_Icc_symm (m : ℕ) :
    (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
  rw [Int.card_Icc]
  omega

private lemma card_filter_dvd_le (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t : ℤ => (d : ℤ) ∣ t)).card ≤
      2 * (N / d) + 1 := by
  let I : Finset ℤ := Finset.Icc (-((N / d : ℕ) : ℤ)) ((N / d : ℕ) : ℤ)
  let S : Finset ℤ := I.image (fun k => (d : ℤ) * k)
  have hsub : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t : ℤ => (d : ℤ) ∣ t) ⊆ S := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    obtain ⟨⟨ht1, ht2⟩, hdvd⟩ := ht
    have htle : t.natAbs ≤ N := by omega
    obtain ⟨k, rfl⟩ := hdvd
    rw [Int.natAbs_mul, Int.natAbs_natCast] at htle
    have hk : k.natAbs ≤ N / d :=
      (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact htle)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  calc ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun t : ℤ => (d : ℤ) ∣ t)).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ I.card := Finset.card_image_le
    _ = 2 * (N / d) + 1 := card_Icc_symm (N / d)

private lemma card_filter_ne_zero_dvd_le (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun v : ℤ => v ≠ 0 ∧ (d : ℤ) ∣ v)).card ≤
      2 * (N / d) := by
  have heq : (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun v : ℤ => v ≠ 0 ∧ (d : ℤ) ∣ v) =
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun v : ℤ => (d : ℤ) ∣ v)).erase 0 := by
    ext v
    simp
    tauto
  have h0 : (0 : ℤ) ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun v : ℤ => (d : ℤ) ∣ v) := by
    simp
  rw [heq, Finset.card_erase_of_mem h0]
  have hle := card_filter_dvd_le N d hd
  omega

private lemma nat_div_cast_le_div {B : ℝ} {d : ℕ} (hB : 0 ≤ B) (hd : 0 < d) :
    ((⌊B⌋₊ / d : ℕ) : ℝ) ≤ B / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdR]
  have h1 : (⌊B⌋₊ / d) * d ≤ ⌊B⌋₊ := Nat.div_mul_le_self ⌊B⌋₊ d
  have h2 : (((⌊B⌋₊ / d) * d : ℕ) : ℝ) ≤ (⌊B⌋₊ : ℝ) := Nat.cast_le.mpr h1
  rw [Nat.cast_mul] at h2
  exact h2.trans (Nat.floor_le hB)

private def caseBBox (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ)) (N : ℤ)

private def caseBDivNz (N p : ℕ) : Finset ℤ :=
  (caseBBox N).filter (fun v : ℤ => v ≠ 0 ∧ (p : ℤ) ∣ v)

private def caseBDivSq (N p : ℕ) : Finset ℤ :=
  (caseBBox N).filter (fun t : ℤ => ((p ^ 2 : ℕ) : ℤ) ∣ t)

private def caseBA1 (N p : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset ![caseBDivNz N p, caseBBox N, caseBDivSq N p, caseBBox N]

private def caseBA2 (N p : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset ![caseBBox N, caseBDivNz N p, caseBBox N, caseBDivSq N p]

private def caseBCover (u B : ℝ) : Finset (Fin 4 → ℤ) :=
  (Finset.Ioc ⌊u⌋₊ ⌊B⌋₊).biUnion (fun p => caseBA1 ⌊B⌋₊ p ∪ caseBA2 ⌊B⌋₊ p)

private lemma card_caseBCover_le {u B : ℝ} (hu_ge1 : (1 : ℝ) ≤ u) (hB_ge1 : (1 : ℝ) ≤ B) :
    ((caseBCover u B).card : ℝ) ≤
      72 * B ^ 4 * (2 / u ^ 2) + 36 * B ^ 3 * (1 + Real.log B) := by
  let N : ℕ := ⌊B⌋₊
  let Pset : Finset ℕ := Finset.Ioc ⌊u⌋₊ N
  have hB_nonneg : (0 : ℝ) ≤ B := by linarith
  have hcard_S : ((caseBCover u B).card : ℝ) ≤
      ∑ p ∈ Pset, (72 * B ^ 4 * (1 / (p : ℝ) ^ 3) + 36 * B ^ 3 * (1 / (p : ℝ))) := by
    have h1 : ((caseBCover u B).card : ℝ) ≤
        ∑ p ∈ Pset, ((caseBA1 N p ∪ caseBA2 N p).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Pset) (t := fun p => caseBA1 N p ∪ caseBA2 N p))
    refine h1.trans (Finset.sum_le_sum fun p hp => ?_)
    have hp_pos : 0 < p := by
      have := (Finset.mem_Ioc.mp hp).1
      omega
    have hA1_card : (caseBA1 N p).card =
        (caseBDivNz N p).card * (caseBBox N).card * (caseBDivSq N p).card * (caseBBox N).card := by
      unfold caseBA1
      rw [Fintype.card_piFinset, Fin.prod_univ_four]
      rfl
    have hA2_card : (caseBA2 N p).card =
        (caseBBox N).card * (caseBDivNz N p).card * (caseBBox N).card * (caseBDivSq N p).card := by
      unfold caseBA2
      rw [Fintype.card_piFinset, Fin.prod_univ_four]
      rfl
    have h_unionR : ((caseBA1 N p ∪ caseBA2 N p).card : ℝ) ≤ 2 * ((caseBA1 N p).card : ℝ) := by
      have hu := Finset.card_union_le (caseBA1 N p) (caseBA2 N p)
      have heq : (caseBA2 N p).card = (caseBA1 N p).card := by rw [hA1_card, hA2_card]; ring
      exact_mod_cast (show (caseBA1 N p ∪ caseBA2 N p).card ≤ 2 * (caseBA1 N p).card by omega)
    have hA1R : ((caseBA1 N p).card : ℝ) =
        ((caseBDivNz N p).card : ℝ) * ((caseBBox N).card : ℝ) *
          ((caseBDivSq N p).card : ℝ) * ((caseBBox N).card : ℝ) := by
      exact_mod_cast hA1_card
    have hboxR : ((caseBBox N).card : ℝ) ≤ 3 * B := by
      have hcard : ((caseBBox N).card : ℝ) = 2 * (N : ℝ) + 1 := by
        exact_mod_cast card_Icc_symm N
      have hNB : (N : ℝ) ≤ B := Nat.floor_le hB_nonneg
      linarith
    have hdivNzR : ((caseBDivNz N p).card : ℝ) ≤ 2 * B / (p : ℝ) := by
      have hnat : ((caseBDivNz N p).card : ℝ) ≤ 2 * ((N / p : ℕ) : ℝ) := by
        exact_mod_cast card_filter_ne_zero_dvd_le N p hp_pos
      have hdiv : ((N / p : ℕ) : ℝ) ≤ B / (p : ℝ) := nat_div_cast_le_div hB_nonneg hp_pos
      rw [mul_div_assoc]
      linarith
    have hdivSqR : ((caseBDivSq N p).card : ℝ) ≤ 2 * B / (p : ℝ) ^ 2 + 1 := by
      have hnat : ((caseBDivSq N p).card : ℝ) ≤ 2 * ((N / p ^ 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast card_filter_dvd_le N (p ^ 2) (pow_pos hp_pos 2)
      have hdiv : ((N / p ^ 2 : ℕ) : ℝ) ≤ B / ((p ^ 2 : ℕ) : ℝ) :=
        nat_div_cast_le_div hB_nonneg (pow_pos hp_pos 2)
      rw [Nat.cast_pow] at hdiv
      rw [mul_div_assoc]
      linarith
    calc ((caseBA1 N p ∪ caseBA2 N p).card : ℝ)
        ≤ 2 * ((caseBA1 N p).card : ℝ) := h_unionR
      _ = 2 * (((caseBDivNz N p).card : ℝ) * ((caseBBox N).card : ℝ) *
            ((caseBDivSq N p).card : ℝ) * ((caseBBox N).card : ℝ)) := by
          rw [hA1R]
      _ ≤ 2 * ((2 * B / (p : ℝ)) * (3 * B) * (2 * B / (p : ℝ) ^ 2 + 1) * (3 * B)) := by
          gcongr
      _ = 72 * B ^ 4 * (1 / (p : ℝ) ^ 3) + 36 * B ^ 3 * (1 / (p : ℝ)) := by
          simp only [div_eq_mul_inv, one_mul]
          ring
  obtain ⟨_, _, _, htail, hharm⟩ := hasSum_moebius_div_sq
  have h_sum_cube : ∑ p ∈ Pset, 1 / (p : ℝ) ^ 3 ≤ 2 / u ^ 2 := by
    obtain ⟨hsumm, htsum⟩ := (htail u hu_ge1).2
    have hmem : ∀ p ∈ Pset, u < (p : ℝ) := fun p hp =>
      Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hp).1
    let emb : {p // p ∈ Pset} ↪ {d : ℕ // u < (d : ℝ)} :=
      ⟨fun p => ⟨p.1, hmem p.1 p.2⟩,
       fun _ _ h => Subtype.ext (congrArg (fun d : {d : ℕ // u < (d : ℝ)} => d.val) h)⟩
    let Psub : Finset {d : ℕ // u < (d : ℝ)} := Pset.attach.map emb
    have heq : ∑ p ∈ Pset, (1 / (p : ℝ) ^ 3) = ∑ d ∈ Psub, (1 / (d.val : ℝ) ^ 3) := by
      rw [Finset.sum_map]
      exact (Finset.sum_attach Pset (fun p : ℕ => 1 / (p : ℝ) ^ 3)).symm
    rw [heq]
    exact (hsumm.sum_le_tsum Psub (fun _ _ => by positivity)).trans htsum
  have h_sum_inv : ∑ p ∈ Pset, 1 / (p : ℝ) ≤ 1 + Real.log B := by
    have hsub : Pset ⊆ Finset.Icc 1 N := by
      intro p hp
      simp only [Pset, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
      exact ⟨by omega, hp.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (hharm B hB_ge1)
  calc ((caseBCover u B).card : ℝ)
      ≤ ∑ p ∈ Pset, (72 * B ^ 4 * (1 / (p : ℝ) ^ 3) + 36 * B ^ 3 * (1 / (p : ℝ))) := hcard_S
    _ = 72 * B ^ 4 * (∑ p ∈ Pset, 1 / (p : ℝ) ^ 3) +
        36 * B ^ 3 * (∑ p ∈ Pset, 1 / (p : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 72 * B ^ 4 * (2 / u ^ 2) + 36 * B ^ 3 * (1 + Real.log B) := by
        gcongr

private lemma caseB_rpow_bound {X T B u : ℝ} (hX_ge1 : (1 : ℝ) ≤ X)
    (hT : T = X ^ (1 / 400 : ℝ))
    (hB : B = 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ))
    (hu : u = X ^ (1 / 16 : ℝ)) :
    2 * (72 * B ^ 4 * (2 / u ^ 2) + 36 * B ^ 3 * (1 + Real.log B)) * T⁻¹ ≤
      31104 * X ^ (9 / 10 : ℝ) := by
  have hX_pos : (0 : ℝ) < X := by linarith
  have hB_eq : B = 3 * X ^ (203 / 800 : ℝ) := by
    rw [hB, hT, ← Real.rpow_mul hX_pos.le, mul_assoc, ← Real.rpow_add hX_pos]
    norm_num
  have hB_pos : (0 : ℝ) < B := by rw [hB_eq]; positivity
  have hT_pos : (0 : ℝ) < T := by rw [hT]; positivity
  have hB4 : B ^ 4 = 81 * X ^ (203 / 200 : ℝ) := by
    rw [hB_eq, mul_pow, ← Real.rpow_natCast (X ^ (203 / 800 : ℝ)) 4, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hB3 : B ^ 3 = 27 * X ^ (609 / 800 : ℝ) := by
    rw [hB_eq, mul_pow, ← Real.rpow_natCast (X ^ (203 / 800 : ℝ)) 3, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hlogB : 1 + Real.log B ≤ 4 * X ^ (203 / 1600 : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
    have h1 : Real.log B = 2 * Real.log (Real.sqrt B) := by
      have hsq : B = (Real.sqrt B) ^ 2 := (Real.sq_sqrt hB_pos.le).symm
      conv_lhs => rw [hsq, Real.log_pow]
      norm_num
    have h2 : Real.log (Real.sqrt B) ≤ Real.sqrt B - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    have h3 : Real.sqrt B ≤ 2 * X ^ (203 / 1600 : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow,
          ← Real.rpow_natCast (X ^ (203 / 1600 : ℝ)) 2, ← Real.rpow_mul hX_pos.le]
      have hexp : (203 / 1600 : ℝ) * ((2 : ℕ) : ℝ) = 203 / 800 := by norm_num
      rw [hexp, hB_eq]
      have : (0 : ℝ) ≤ X ^ (203 / 800 : ℝ) := by positivity
      linarith
    linarith
  have hinv_T : T⁻¹ = X ^ (-(1 / 400 : ℝ)) := by
    rw [hT, ← Real.rpow_neg hX_pos.le]
  have hterm1 : 288 * B ^ 4 * (1 / u ^ 2) * T⁻¹ ≤ 23328 * X ^ (9 / 10 : ℝ) := by
    have hu2 : u ^ 2 = X ^ (1 / 8 : ℝ) := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      norm_num
    have hinv_u2 : 1 / u ^ 2 = X ^ (-(1 / 8 : ℝ)) := by
      rw [hu2, one_div, ← Real.rpow_neg hX_pos.le]
    rw [hB4, hinv_u2, hinv_T]
    have heq : 288 * (81 * X ^ (203 / 200 : ℝ)) * X ^ (-(1 / 8 : ℝ)) * X ^ (-(1 / 400 : ℝ)) =
        23328 * X ^ (71 / 80 : ℝ) := by
      calc 288 * (81 * X ^ (203 / 200 : ℝ)) * X ^ (-(1 / 8 : ℝ)) * X ^ (-(1 / 400 : ℝ))
          = (288 * 81) *
            (X ^ (203 / 200 : ℝ) * X ^ (-(1 / 8 : ℝ)) * X ^ (-(1 / 400 : ℝ))) := by ring
        _ = 23328 * X ^ (71 / 80 : ℝ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
            norm_num
    rw [heq]
    have hpow : X ^ (71 / 80 : ℝ) ≤ X ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    linarith
  have hterm2 : 72 * B ^ 3 * (1 + Real.log B) * T⁻¹ ≤ 7776 * X ^ (9 / 10 : ℝ) := by
    have hstep : 72 * B ^ 3 * (1 + Real.log B) * T⁻¹ ≤
        72 * B ^ 3 * (4 * X ^ (203 / 1600 : ℝ)) * T⁻¹ := by
      gcongr
    refine hstep.trans ?_
    rw [hB3, hinv_T]
    have heq : 72 * (27 * X ^ (609 / 800 : ℝ)) * (4 * X ^ (203 / 1600 : ℝ)) *
        X ^ (-(1 / 400 : ℝ)) = 7776 * X ^ (1417 / 1600 : ℝ) := by
      calc 72 * (27 * X ^ (609 / 800 : ℝ)) * (4 * X ^ (203 / 1600 : ℝ)) *
              X ^ (-(1 / 400 : ℝ))
          = (72 * 27 * 4) *
            (X ^ (609 / 800 : ℝ) * X ^ (203 / 1600 : ℝ) * X ^ (-(1 / 400 : ℝ))) := by ring
        _ = 7776 * X ^ (1417 / 1600 : ℝ) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
            norm_num
    rw [heq]
    have hpow : X ^ (1417 / 1600 : ℝ) ≤ X ^ (9 / 10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    linarith
  have hsplit : 2 * (72 * B ^ 4 * (2 / u ^ 2) + 36 * B ^ 3 * (1 + Real.log B)) * T⁻¹ =
      288 * B ^ 4 * (1 / u ^ 2) * T⁻¹ + 72 * B ^ 3 * (1 + Real.log B) * T⁻¹ := by
    ring
  linarith

theorem sieve_caseB_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ X : ℝ, X1 ≤ X →
        ∀ η : ℝ → ℝ,
          Measurable η →
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          (∑ s ∈ Finset.Ico 1 ⌈2 * X ^ (1 / 400 : ℝ)⌉₊,
            ∑' x : Fin 4 → ℤ,
              Set.indicator
                {x : Fin 4 → ℤ |
                  x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
                    0 < archWeight X (X ^ (1 / 400 : ℝ)) s η (fun i => (x i : ℝ)) ∧
                    ∃ p : ℕ, Nat.Prime p ∧
                      X ^ (1 / 16 : ℝ) < (p : ℝ) ∧ (p : ℝ) < X ^ (1 / 2 : ℝ) ∧
                      ¬ p ∣ 2 * s ∧
                      (p : ℤ) ^ 2 ∣ Dnum x / (s : ℤ) ^ 6 ∧
                      (((p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2 ∧
                          ¬ (p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2) ∨
                       ((p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2 ∧
                          ¬ (p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2))}
                (fun x => archWeight X (X ^ (1 / 400 : ℝ)) s η (fun i => (x i : ℝ)))
                x) ≤ C * X ^ (9 / 10 : ℝ) := by
  let M : ℝ := (⨆ u : ℝ, |psi u|) ^ 2
  have hM_nonneg : 0 ≤ M := sq_nonneg _
  refine ⟨31104 * M + 1, by positivity, ?_⟩
  intro X hX η _hη_meas hη_bnd hη_supp
  set T : ℝ := X ^ (1 / 400 : ℝ) with hT_def
  let D₁ : ℝ := X ^ (1 / 32 : ℝ)
  let B : ℝ := 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
  let u : ℝ := X ^ (1 / 16 : ℝ)
  have hparam := sieve_param_bounds X T D₁ B hX rfl rfl rfl
  obtain ⟨hT8, _, _, hu3, _⟩ := hparam.1
  have hX_ge1 : (1 : ℝ) ≤ X :=
    le_trans (by unfold X1; exact one_le_pow₀ (by norm_num)) hX
  have hX_pos : (0 : ℝ) < X := by linarith
  have hT_pos : (0 : ℝ) < T := by linarith
  have hB_ge1 : (1 : ℝ) ≤ B := by
    have h1 : (1 : ℝ) ≤ T ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
    change (1 : ℝ) ≤ 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
    nlinarith
  have hη_zero : ∀ v : ℝ, v ∉ Set.Icc (1 / 4 : ℝ) 2 → η v = 0 := fun v hv =>
    Function.notMem_support.mp fun h => hv (hη_supp (subset_tsupport η h))
  let S : Finset (Fin 4 → ℤ) := caseBCover u B
  have hinner : ∀ s ∈ Finset.Ico 1 ⌈2 * T⌉₊,
      (∑' x : Fin 4 → ℤ,
        Set.indicator
          {x : Fin 4 → ℤ |
            x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
              0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
              ∃ p : ℕ, Nat.Prime p ∧
                X ^ (1 / 16 : ℝ) < (p : ℝ) ∧ (p : ℝ) < X ^ (1 / 2 : ℝ) ∧
                ¬ p ∣ 2 * s ∧
                (p : ℤ) ^ 2 ∣ Dnum x / (s : ℤ) ^ 6 ∧
                (((p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2 ∧
                    ¬ (p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2) ∨
                 ((p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2 ∧
                    ¬ (p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2))}
          (fun x => archWeight X T s η (fun i => (x i : ℝ)))
          x) ≤ (S.card : ℝ) * (M * T ^ (-2 : ℤ)) := by
    intro s hs
    obtain ⟨hs1, hs_lt⟩ := Finset.mem_Ico.mp hs
    have hs2 : (s : ℝ) < 2 * T := Nat.lt_ceil.mp hs_lt
    have hs_ne : (s : ℤ) ≠ 0 := by omega
    set Bs : Set (Fin 4 → ℤ) :=
      {x : Fin 4 → ℤ |
        x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
          0 < archWeight X T s η (fun i => (x i : ℝ)) ∧
          ∃ p : ℕ, Nat.Prime p ∧
            X ^ (1 / 16 : ℝ) < (p : ℝ) ∧ (p : ℝ) < X ^ (1 / 2 : ℝ) ∧
            ¬ p ∣ 2 * s ∧
            (p : ℤ) ^ 2 ∣ Dnum x / (s : ℤ) ^ 6 ∧
            (((p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2 ∧
                ¬ (p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2) ∨
             ((p : ℤ) ∣ (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2 ∧
                ¬ (p : ℤ) ∣ (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2))}
    have hBs_sub : ∀ x ∈ Bs, x ∈ S := by
      intro x hx
      obtain ⟨hxU, hx01, hxW, p, hp_prime, hp_lo, _, hp_ndvd, hD_dvd_quot, hcase⟩ := hx
      obtain ⟨y, z, r, D, u₁, u₂, _, _,
        hy, hz, hr, hD, hu₁, hu₂, _, _, hDnum,
        _, _, _, _, _, _, _, hnorm, _, _, _, _, _, _⟩ :=
        hparam.2 η s x hη_bnd hη_zero hs1 hs2 hxU hxW
      have hx_natAbs : ∀ i : Fin 4, (x i).natAbs ≤ ⌊B⌋₊ := by
        intro i
        have h1 : |(x i : ℝ)| < B := by
          calc |(x i : ℝ)| = ‖(x i : ℝ)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖(fun j : Fin 4 => (x j : ℝ))‖ := norm_le_pi_norm (fun j : Fin 4 => (x j : ℝ)) i
            _ < B := hnorm
        have h2 : ((x i).natAbs : ℝ) ≤ B := by
          cases Int.natAbs_eq (x i) with
          | inl h =>
            have hcast : (x i : ℝ) = ((x i).natAbs : ℝ) := by
              conv_lhs => rw [h]
              exact Int.cast_natCast _
            linarith [(abs_lt.mp h1).2]
          | inr h =>
            have hcast : (x i : ℝ) = -((x i).natAbs : ℝ) := by
              conv_lhs => rw [h]
              rw [Int.cast_neg, Int.cast_natCast]
            linarith [(abs_lt.mp h1).1]
        exact Nat.le_floor h2
      have hx_box : ∀ i : Fin 4, x i ∈ caseBBox ⌊B⌋₊ := fun i => by
        have := hx_natAbs i
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hy_eq : (x 0 ^ 2 + x 1 * x 2) / (s : ℤ) ^ 2 = y :=
        int_ediv_eq_of_ratCast (pow_ne_zero 2 hs_ne)
          (by rw [hy]; unfold syzygyY; push_cast; rfl)
      have hz_eq : (x 1 ^ 2 + x 0 * x 3) / (s : ℤ) ^ 2 = z :=
        int_ediv_eq_of_ratCast (pow_ne_zero 2 hs_ne)
          (by rw [hz]; unfold syzygyZ; push_cast; rfl)
      have hD_eq : Dnum x / (s : ℤ) ^ 6 = D :=
        int_ediv_eq_of_ratCast (pow_ne_zero 6 hs_ne)
          (by rw [hDnum]; push_cast; rfl)
      have hD_dvd : (p : ℤ) ^ 2 ∣ D := by rwa [← hD_eq]
      have hp_ne2 : p ≠ 2 := by
        rintro rfl
        exact hp_ndvd ⟨s, rfl⟩
      have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
      have hps : ¬ (p : ℤ) ∣ (s : ℤ) := fun h =>
        hp_ndvd (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mp h) 2)
      have hp_gt : ⌊u⌋₊ < p := (Nat.floor_lt (by positivity)).mpr hp_lo
      rw [hy_eq, hz_eq] at hcase
      rcases hcase with ⟨hy_dvd, hz_ndvd⟩ | ⟨hz_dvd, hy_ndvd⟩
      · obtain ⟨_, _, _, _, hpx0, _, hp2x2⟩ :=
          sieve_caseB_bootstrap hp_prime hp_odd (by exact_mod_cast hs1) hps
            hy.symm hz.symm hr.symm hD.symm hu₁.symm hD_dvd hy_dvd hz_ndvd
        have hx0_ne : x 0 ≠ 0 := left_ne_zero_of_mul hx01
        have hp_le_N : p ≤ ⌊B⌋₊ :=
          (Nat.le_of_dvd (Int.natAbs_pos.mpr hx0_ne) (Int.natCast_dvd.mp hpx0)).trans (hx_natAbs 0)
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hp_gt, hp_le_N⟩, ?_⟩
        refine Finset.mem_union_left _ (Fintype.mem_piFinset.mpr fun i => ?_)
        fin_cases i
        · exact Finset.mem_filter.mpr ⟨hx_box 0, hx0_ne, hpx0⟩
        · exact hx_box 1
        · exact Finset.mem_filter.mpr ⟨hx_box 2, by push_cast; exact hp2x2⟩
        · exact hx_box 3
      · let x' : Fin 4 → ℤ := ![x 1, x 0, x 3, x 2]
        have hy' : syzygyY (fun i => (x' i : ℚ)) (s : ℚ) = (z : ℚ) := by
          rw [hz]; simp [syzygyY, syzygyZ, x']
        have hz' : syzygyZ (fun i => (x' i : ℚ)) (s : ℚ) = (y : ℚ) := by
          rw [hy]; simp [syzygyY, syzygyZ, x']
        have hr' : syzygyR (fun i => (x' i : ℚ)) (s : ℚ) = (r : ℚ) := by
          rw [hr]; simp [syzygyR, x']; ring
        have hD' : syzygyD (fun i => (x' i : ℚ)) (s : ℚ) = (D : ℚ) := by
          rw [hD]; simp [syzygyD, syzygyY, syzygyZ, syzygyR, x']; ring
        have hu₁' : syzygyU1 (fun i => (x' i : ℚ)) (s : ℚ) = (u₂ : ℚ) := by
          rw [hu₂]; simp [syzygyU1, syzygyU2, syzygyY, syzygyZ, x']
        obtain ⟨_, _, _, _, hpx1, _, hp2x3⟩ :=
          sieve_caseB_bootstrap hp_prime hp_odd (by exact_mod_cast hs1) hps
            hy' hz' hr' hD' hu₁' hD_dvd hz_dvd hy_ndvd
        change (p : ℤ) ∣ x 1 at hpx1
        change (p : ℤ) ^ 2 ∣ x 3 at hp2x3
        have hx1_ne : x 1 ≠ 0 := right_ne_zero_of_mul hx01
        have hp_le_N : p ≤ ⌊B⌋₊ :=
          (Nat.le_of_dvd (Int.natAbs_pos.mpr hx1_ne) (Int.natCast_dvd.mp hpx1)).trans (hx_natAbs 1)
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hp_gt, hp_le_N⟩, ?_⟩
        refine Finset.mem_union_right _ (Fintype.mem_piFinset.mpr fun i => ?_)
        fin_cases i
        · exact hx_box 0
        · exact Finset.mem_filter.mpr ⟨hx_box 1, hx1_ne, hpx1⟩
        · exact hx_box 2
        · exact Finset.mem_filter.mpr ⟨hx_box 3, by push_cast; exact hp2x3⟩
    rw [tsum_eq_sum (s := S) (fun x hx => Set.indicator_of_notMem (fun hxB => hx (hBs_sub x hxB)) _)]
    calc ∑ x ∈ S, Set.indicator Bs (fun x => archWeight X T s η (fun i => (x i : ℝ))) x
        ≤ ∑ _x ∈ S, (M * T ^ (-2 : ℤ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hxB : x ∈ Bs
          · rw [Set.indicator_of_mem hxB]
            obtain ⟨hxU, _, hxW, _⟩ := hxB
            obtain ⟨_, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _,
              _, _, _, _, _, _, _, _, _, _, _, _, _, hW_le⟩ :=
              hparam.2 η s x hη_bnd hη_zero hs1 hs2 hxU hxW
            exact hW_le
          · rw [Set.indicator_of_notMem hxB]
            positivity
      _ = (S.card : ℝ) * (M * T ^ (-2 : ℤ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_s : ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) ≤ 2 * T := by
    rw [Nat.card_Ico]
    have hpos : 0 < ⌈2 * T⌉₊ := Nat.ceil_pos.mpr (by linarith)
    exact (Nat.lt_ceil.mp (show ⌈2 * T⌉₊ - 1 < ⌈2 * T⌉₊ by omega)).le
  have htot_eq : (2 * T) * ((S.card : ℝ) * (M * T ^ (-2 : ℤ))) =
      M * (2 * (S.card : ℝ) * T⁻¹) := by
    rw [zpow_neg, zpow_two, mul_inv]
    have hmul : T * T⁻¹ = 1 := mul_inv_cancel₀ hT_pos.ne'
    calc (2 * T) * ((S.card : ℝ) * (M * (T⁻¹ * T⁻¹)))
        = M * (2 * (S.card : ℝ) * ((T * T⁻¹) * T⁻¹)) := by ring
      _ = M * (2 * (S.card : ℝ) * T⁻¹) := by rw [hmul, one_mul]
  have hS_bound : (S.card : ℝ) ≤
      72 * B ^ 4 * (2 / u ^ 2) + 36 * B ^ 3 * (1 + Real.log B) :=
    card_caseBCover_le (by linarith) hB_ge1
  have h2S : 2 * (S.card : ℝ) * T⁻¹ ≤ 31104 * X ^ (9 / 10 : ℝ) := by
    calc 2 * (S.card : ℝ) * T⁻¹
        ≤ 2 * (72 * B ^ 4 * (2 / u ^ 2) + 36 * B ^ 3 * (1 + Real.log B)) * T⁻¹ := by
          gcongr
      _ ≤ 31104 * X ^ (9 / 10 : ℝ) :=
          caseB_rpow_bound hX_ge1 hT_def rfl rfl
  calc (∑ s ∈ Finset.Ico 1 ⌈2 * T⌉₊, _)
      ≤ ∑ _s ∈ Finset.Ico 1 ⌈2 * T⌉₊, ((S.card : ℝ) * (M * T ^ (-2 : ℤ))) :=
        Finset.sum_le_sum hinner
    _ = ((Finset.Ico 1 ⌈2 * T⌉₊).card : ℝ) * ((S.card : ℝ) * (M * T ^ (-2 : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * T) * ((S.card : ℝ) * (M * T ^ (-2 : ℤ))) := by
        gcongr
    _ = M * (2 * (S.card : ℝ) * T⁻¹) := htot_eq
    _ ≤ M * (31104 * X ^ (9 / 10 : ℝ)) := by gcongr
    _ ≤ (31104 * M + 1) * X ^ (9 / 10 : ℝ) := by
        have hX9 : (0 : ℝ) ≤ X ^ (9 / 10 : ℝ) := by positivity
        nlinarith

end Cl3DhN2Lattice
end
