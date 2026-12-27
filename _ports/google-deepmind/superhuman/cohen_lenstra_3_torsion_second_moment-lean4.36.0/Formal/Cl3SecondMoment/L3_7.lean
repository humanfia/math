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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.L1_ring_of_integers
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma zpow_dvd_of_le_padicValNat {p k : ℕ} (hp : p.Prime) {z : ℤ}
    (h : k ≤ padicValNat p z.natAbs) : (p : ℤ) ^ k ∣ z := (by
  rw [← Nat.cast_pow, Int.natCast_dvd]
  rw [Nat.padicValNat_def] at h
  exact (pow_dvd_pow p h).trans (pow_multiplicity_dvd p z.natAbs)
  )

private lemma le_padicValNat_of_zpow_dvd {p k : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0)
    (hdvd : (p : ℤ) ^ k ∣ z) : k ≤ padicValNat p z.natAbs := (by
  rw [← Nat.cast_pow, Int.natCast_dvd] at hdvd
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Int.natAbs_ne_zero.mpr hz)).mp hdvd
  )

private lemma padicValNat_mul_eq {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := (by
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [Nat.padicValNat_def]
  exact Nat.multiplicity_mul (p := p) ha hb
  )

theorem datum_padic_gcd_bound {pair : Rank2Pair} (d : Rank2Datum pair) (hd : d.IsNondeg)
    {p : ℕ} (hp : Nat.Prime p) :
    (∀ j : Fin 3,
      padicValNat p (d.nF j).natAbs =
        min (padicValNat p d.n2.natAbs)
          (min (padicValNat p d.n3.natAbs) (padicValNat p d.n4.natAbs)) →
      padicValNat p d.M1.natAbs <
        2 * min (padicValNat p d.n2.natAbs)
          (min (padicValNat p d.n3.natAbs) (padicValNat p d.n4.natAbs)) →
      6 * min (padicValNat p d.n2.natAbs)
          (min (padicValNat p d.n3.natAbs) (padicValNat p d.n4.natAbs)) ≤
        4 * padicValNat p d.M1.natAbs +
          2 * padicValNat p d.v1.natAbs +
          2 * padicValNat p (d.qF j).natAbs +
          (if 2 < p then 1 else 3)) ∧
    (2 < p →
      (padicValNat p d.M1.natAbs = 0 ∨ padicValNat p d.M1.natAbs = 1) →
      padicValNat p d.v1.natAbs = 0 →
      padicValNat p d.q2.natAbs = 0 →
      padicValNat p d.q3.natAbs = 0 →
      padicValNat p d.q4.natAbs = 0 →
      min (padicValNat p d.n2.natAbs)
        (min (padicValNat p d.n3.natAbs) (padicValNat p d.n4.natAbs)) = 0) ∧
    (∀ j : Fin 3,
      padicValNat p (d.nF j).natAbs =
        min (padicValNat p d.n2.natAbs)
          (min (padicValNat p d.n3.natAbs) (padicValNat p d.n4.natAbs)) →
      2 < p →
      padicValNat p d.M1.natAbs = 0 →
      3 * min (padicValNat p d.n2.natAbs)
          (min (padicValNat p d.n3.natAbs) (padicValNat p d.n4.natAbs)) ≤
        padicValNat p d.v1.natAbs + padicValNat p (d.qF j).natAbs) := by
  have hv1_ne : d.v1 ≠ 0 := by have := hd.1; omega
  have hM1_ne : d.M1 ≠ 0 := hd.2.1
  have hn2_ne : d.n2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hd.2.2)
  have hn3_ne : d.n3 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hd.2.2)
  have hn4_ne : d.n4 ≠ 0 := right_ne_zero_of_mul hd.2.2
  have hnF_ne : ∀ i : Fin 3, d.nF i ≠ 0 := by
    intro i
    fin_cases i
    · exact hn2_ne
    · exact hn3_ne
    · exact hn4_ne
  have hqF_ne : ∀ i : Fin 3, d.qF i ≠ 0 := fun i => (datum_q_ne_zero_and_gcd d i).1
  have hyF_ne : ∀ i : Fin 3, d.yF i ≠ 0 := by
    intro i
    fin_cases i
    · change d.y2 ≠ 0; have := d.hy2_gt; omega
    · change d.y3 ≠ 0; have := d.hy3_gt; omega
    · change d.y4 ≠ 0; have := d.hy4_gt; omega
  have hD_ne : pair.D ≠ 0 := by have := pair.hD_gt; omega
  set ct := min (padicValNat p d.n2.natAbs)
    (min (padicValNat p d.n3.natAbs) (padicValNat p d.n4.natAbs)) with hct_def
  set e := padicValNat p d.M1.natAbs with he_def
  set a := padicValNat p d.v1.natAbs with ha_def
  set pad := if 2 < p then 1 else 3 with hpad_def
  have hct_le : ∀ i : Fin 3, ct ≤ padicValNat p (d.nF i).natAbs := by
    intro i
    fin_cases i
    · change ct ≤ padicValNat p d.n2.natAbs
      exact min_le_left _ _
    · change ct ≤ padicValNat p d.n3.natAbs
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    · change ct ≤ padicValNat p d.n4.natAbs
      exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hdvd_n : ∀ i : Fin 3, (p : ℤ) ^ ct ∣ d.nF i := fun i =>
    zpow_dvd_of_le_padicValNat hp (hct_le i)
  set t := 2 * ct - e with ht_def
  have ht_le_y : ∀ m : Fin 3, t ≤ padicValNat p (d.yF m) := by
    intro m
    have hmr : m ≠ m + 1 := by fin_cases m <;> decide
    have hms : m ≠ m + 2 := by fin_cases m <;> decide
    have hrs : m + 1 ≠ m + 2 := by fin_cases m <;> decide
    have hquad := (datum_norm_and_quad_eq d m (m + 1) (m + 2) hmr hms hrs).2
    have h1 : (p : ℤ) ^ (2 * ct) ∣ d.qF m * d.nF (m + 1) * d.nF (m + 2) := by
      rw [mul_assoc]
      apply dvd_mul_of_dvd_right
      rw [two_mul, pow_add]
      exact mul_dvd_mul (hdvd_n (m + 1)) (hdvd_n (m + 2))
    have h2 : (p : ℤ) ^ (2 * ct) ∣ d.v1 * d.nF m ^ 2 := by
      apply dvd_mul_of_dvd_right
      rw [two_mul, pow_add, sq]
      exact mul_dvd_mul (hdvd_n m) (hdvd_n m)
    have hdvd_yM : (p : ℤ) ^ (2 * ct) ∣ (d.yF m : ℤ) * d.M1 := by
      rw [← hquad]
      exact dvd_sub h1 h2
    have hle := le_padicValNat_of_zpow_dvd hp
      (mul_ne_zero (Nat.cast_ne_zero.mpr (hyF_ne m)) hM1_ne) hdvd_yM
    rw [Int.natAbs_mul, Int.natAbs_natCast,
      padicValNat_mul_eq hp (hyF_ne m) (Int.natAbs_ne_zero.mpr hM1_ne), ← he_def] at hle
    omega
  have hdvd_y : ∀ m : Fin 3, (p : ℤ) ^ t ∣ (d.yF m : ℤ) := fun m => by
    apply zpow_dvd_of_le_padicValNat hp
    rw [Int.natAbs_natCast]
    exact ht_le_y m
  have hD_val : padicValNat p pair.D ≤ pad := by
    have hdisc := (mem_ringOfIntegers_iff pair.hD).2.2
    by_cases hp2 : 2 < p
    · rw [hpad_def, if_pos hp2]
      exact hdisc.1 p hp (hp.odd_of_ne_two (by omega))
    · have hp_eq : p = 2 := by have := hp.two_le; omega
      rw [hpad_def, if_neg hp2, hp_eq]
      rcases hdisc.2.1 with h | h | h <;> omega
  have hmain : ∀ j : Fin 3,
      padicValNat p (d.nF j).natAbs = ct →
      e < 2 * ct →
      6 * ct ≤ 4 * e + 2 * a + 2 * padicValNat p (d.qF j).natAbs + pad := by
    intro j hj he_lt
    set bj := padicValNat p (d.qF j).natAbs with hbj_def
    have hjk : j ≠ j + 1 := by fin_cases j <;> decide
    have hjl : j ≠ j + 2 := by fin_cases j <;> decide
    have hkl : j + 1 ≠ j + 2 := by fin_cases j <;> decide
    have hnorm := (datum_norm_and_quad_eq d j (j + 1) (j + 2) hjk hjl hkl).1
    have hu1_eq : d.nF j * d.qF j * d.u1 =
        d.v1 ^ 2 * (d.yF j : ℤ) ^ 2 - d.nF j ^ 2 * (d.yF j : ℤ) -
          d.qF j ^ 2 * (d.yF (j + 1) : ℤ) * (d.yF (j + 2) : ℤ) := by
      linarith
    have ht1 : (p : ℤ) ^ (2 * t) ∣ d.v1 ^ 2 * (d.yF j : ℤ) ^ 2 := by
      apply dvd_mul_of_dvd_right
      rw [two_mul, pow_add, sq]
      exact mul_dvd_mul (hdvd_y j) (hdvd_y j)
    have ht2 : (p : ℤ) ^ (2 * t) ∣ d.nF j ^ 2 * (d.yF j : ℤ) := by
      have h2t_le : 2 * t ≤ 2 * ct + t := by omega
      apply dvd_trans (pow_dvd_pow (p : ℤ) h2t_le)
      rw [pow_add, two_mul, pow_add, sq]
      exact mul_dvd_mul (mul_dvd_mul (hdvd_n j) (hdvd_n j)) (hdvd_y j)
    have ht3 : (p : ℤ) ^ (2 * t) ∣ d.qF j ^ 2 * (d.yF (j + 1) : ℤ) * (d.yF (j + 2) : ℤ) := by
      rw [mul_assoc]
      apply dvd_mul_of_dvd_right
      rw [two_mul, pow_add]
      exact mul_dvd_mul (hdvd_y (j + 1)) (hdvd_y (j + 2))
    have hdvd_nqu : (p : ℤ) ^ (2 * t) ∣ d.nF j * d.qF j * d.u1 := by
      rw [hu1_eq]
      exact dvd_sub (dvd_sub ht1 ht2) ht3
    set s := 2 * t - (ct + bj) with hs_def
    have hdvd_u1 : (p : ℤ) ^ s ∣ d.u1 := by
      by_cases hu1 : d.u1 = 0
      · rw [hu1]
        exact dvd_zero _
      · have hnqu_ne : d.nF j * d.qF j * d.u1 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (hnF_ne j) (hqF_ne j)) hu1
        have hle := le_padicValNat_of_zpow_dvd hp hnqu_ne hdvd_nqu
        rw [Int.natAbs_mul, Int.natAbs_mul,
          padicValNat_mul_eq hp
            (mul_ne_zero (Int.natAbs_ne_zero.mpr (hnF_ne j)) (Int.natAbs_ne_zero.mpr (hqF_ne j)))
            (Int.natAbs_ne_zero.mpr hu1),
          padicValNat_mul_eq hp (Int.natAbs_ne_zero.mpr (hnF_ne j))
            (Int.natAbs_ne_zero.mpr (hqF_ne j)),
          hj, ← hbj_def] at hle
        exact zpow_dvd_of_le_padicValNat hp (by omega)
    have hDv1_syz := (datum_syzygy_and_norms d).2.1.1.1
    have hDv1 : (pair.D : ℤ) * d.v1 ^ 2 =
        4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) - d.u1 ^ 2 := by
      linarith
    have h4y : (p : ℤ) ^ (2 * s) ∣ 4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) := by
      have h2s_le : 2 * s ≤ 3 * t := by omega
      apply dvd_trans (pow_dvd_pow (p : ℤ) h2s_le)
      have h4y_eq : 4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) =
          4 * ((d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ)) := by ring
      rw [h4y_eq]
      apply dvd_mul_of_dvd_right
      rw [show 3 * t = t + t + t by omega, pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul (hdvd_y 0) (hdvd_y 1)) (hdvd_y 2)
    have hu1_sq : (p : ℤ) ^ (2 * s) ∣ d.u1 ^ 2 := by
      rw [two_mul, pow_add, sq]
      exact mul_dvd_mul hdvd_u1 hdvd_u1
    have hdvd_Dv1 : (p : ℤ) ^ (2 * s) ∣ (pair.D : ℤ) * d.v1 ^ 2 := by
      rw [hDv1]
      exact dvd_sub h4y hu1_sq
    have hDv1_ne : (pair.D : ℤ) * d.v1 ^ 2 ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hD_ne) (pow_ne_zero 2 hv1_ne)
    have hle_Dv1 := le_padicValNat_of_zpow_dvd hp hDv1_ne hdvd_Dv1
    rw [Int.natAbs_mul, Int.natAbs_natCast, sq, Int.natAbs_mul,
      padicValNat_mul_eq hp hD_ne
        (mul_ne_zero (Int.natAbs_ne_zero.mpr hv1_ne) (Int.natAbs_ne_zero.mpr hv1_ne)),
      padicValNat_mul_eq hp (Int.natAbs_ne_zero.mpr hv1_ne) (Int.natAbs_ne_zero.mpr hv1_ne),
      ← ha_def] at hle_Dv1
    omega
  refine ⟨hmain, ?_, ?_⟩
  · intro hp2 he01 ha0 hq2 hq3 hq4
    have hex : ∃ j : Fin 3, padicValNat p (d.nF j).natAbs = ct := by
      by_cases h0 : padicValNat p d.n2.natAbs = ct
      · exact ⟨0, h0⟩
      · by_cases h1 : padicValNat p d.n3.natAbs = ct
        · exact ⟨1, h1⟩
        · exact ⟨2, by simp only [Rank2Datum.nF_two, hct_def] at h0 h1 ⊢; omega⟩
    rcases hex with ⟨j, hj⟩
    have hqj : padicValNat p (d.qF j).natAbs = 0 := by
      fin_cases j
      · exact hq2
      · exact hq3
      · exact hq4
    by_contra hct0
    have hbound := hmain j hj (by omega)
    have hpad1 : pad = 1 := by rw [hpad_def, if_pos hp2]
    omega
  · intro j hj hp2 he0
    by_cases hct0 : ct = 0
    · omega
    · have hbound := hmain j hj (by omega)
      have hpad1 : pad = 1 := by rw [hpad_def, if_pos hp2]
      omega

end Cl3SecondMoment
end
