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
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_poly_content
import Formal.Cl3SecondMoment.D_quartic_inv
import Formal.Cl3SecondMoment.L2_5_int
import Formal.Cl3SecondMoment.L2_5_1
import Formal.Cl3SecondMoment.L2_5_2

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma nat_finset_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι]
    (t : Finset ι) (a : ι → ℕ) (z : ℕ)
    (hcop : (t : Set ι).Pairwise (fun i j => Nat.Coprime (a i) (a j)))
    (hdvd : ∀ i ∈ t, a i ∣ z) :
    ∏ i ∈ t, a i ∣ z := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hcop_s : (s : Set ι).Pairwise (fun x y => Nat.Coprime (a x) (a y)) :=
      hcop.mono (by simp)
    have hdvd_s : ∏ j ∈ s, a j ∣ z :=
      ih hcop_s (fun j hj => hdvd j (Finset.mem_insert_of_mem hj))
    have hdvd_i : a i ∣ z := hdvd i (Finset.mem_insert_self i s)
    have hcop_ip : Nat.Coprime (a i) (∏ j ∈ s, a j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      exact hcop (Finset.mem_coe.mpr (Finset.mem_insert_self i s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) hne
    exact hcop_ip.mul_dvd_of_dvd_of_dvd hdvd_i hdvd_s

private lemma intPolyContent_ne_zero (f : Polynomial ℤ) (hf : f ≠ 0) :
    intPolyContent f ≠ 0 := by
  intro h0
  obtain ⟨j, hj⟩ := Polynomial.support_nonempty.mpr hf
  have hzero : (f.coeff j).natAbs = 0 :=
    (Finset.gcd_eq_zero_iff.mp h0) j hj
  have hcoeff : f.coeff j = 0 := Int.natAbs_eq_zero.mp hzero
  exact (Polynomial.mem_support_iff.mp hj) hcoeff

private lemma exists_prim_factor_of_prime (f : Polynomial ℤ) (hf : f ≠ 0)
    (p : ℕ) (hp : p.Prime) :
    let c := (intPolyContent f).factorization p
    ∃ f_tilde : Polynomial ℤ,
      f = Polynomial.C ((p : ℤ) ^ c) * f_tilde ∧
      f_tilde.natDegree = f.natDegree ∧
      ¬ p ∣ intPolyContent f_tilde := by
  intro c
  have hcont_ne : intPolyContent f ≠ 0 := intPolyContent_ne_zero f hf
  have hpc_dvd_cont : p ^ c ∣ intPolyContent f := Nat.ordProj_dvd (intPolyContent f) p
  have hpc_dvd_coeff : ∀ j : ℕ, (p : ℤ) ^ c ∣ f.coeff j := by
    intro j
    by_cases hj : j ∈ f.support
    · have h1 : intPolyContent f ∣ (f.coeff j).natAbs := Finset.gcd_dvd hj
      have h2 : p ^ c ∣ (f.coeff j).natAbs := dvd_trans hpc_dvd_cont h1
      have h3 : ((p ^ c : ℕ) : ℤ) ∣ f.coeff j := Int.ofNat_dvd_left.mpr h2
      simpa using h3
    · rw [Polynomial.notMem_support_iff.mp hj]
      exact dvd_zero _
  let f_tilde : Polynomial ℤ :=
    ∑ j ∈ f.support, Polynomial.monomial j (f.coeff j / (p : ℤ) ^ c)
  have hcoeff_tilde : ∀ j : ℕ, f_tilde.coeff j = f.coeff j / (p : ℤ) ^ c := by
    intro j
    simp only [f_tilde, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ∈ f.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj'; exact absurd hj hj'
    · rw [Polynomial.notMem_support_iff.mp hj, Int.zero_ediv]
      apply Finset.sum_eq_zero
      intro b hb
      have hbj : b ≠ j := fun h => hj (h ▸ hb)
      simp [hbj]
  have hfac : f = Polynomial.C ((p : ℤ) ^ c) * f_tilde := by
    ext j
    rw [Polynomial.coeff_C_mul, hcoeff_tilde j, Int.mul_ediv_cancel' (hpc_dvd_coeff j)]
  have hdeg : f_tilde.natDegree = f.natDegree := by
    have hpc_ne : ((p : ℤ) ^ c) ≠ 0 := pow_ne_zero c (by exact_mod_cast hp.ne_zero)
    rw [hfac, Polynomial.natDegree_C_mul hpc_ne]
  have hprim : ¬ p ∣ intPolyContent f_tilde := by
    intro hpdvd
    have hpc1_dvd : p ^ (c + 1) ∣ intPolyContent f := by
      rw [intPolyContent, Finset.dvd_gcd_iff]
      intro j _
      have hfc : f.coeff j = (p : ℤ) ^ c * f_tilde.coeff j := by
        rw [hfac, Polynomial.coeff_C_mul]
      have habs : (f.coeff j).natAbs = p ^ c * (f_tilde.coeff j).natAbs := by
        rw [hfc, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hpt : p ∣ (f_tilde.coeff j).natAbs := by
        by_cases hjt : j ∈ f_tilde.support
        · exact dvd_trans hpdvd (Finset.gcd_dvd hjt)
        · rw [Polynomial.notMem_support_iff.mp hjt]
          simp
      rw [habs, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ c) hpt
    have hle : c + 1 ≤ (intPolyContent f).factorization p :=
      (hp.pow_dvd_iff_le_factorization hcont_ne).mp hpc1_dvd
    omega
  exact ⟨f_tilde, hfac, hdeg, hprim⟩

private lemma local_prime_pow_classes
    (f : Polynomial ℤ) (hf_ne : f ≠ 0) (hf_deg : f.natDegree ≤ 4)
    (C₀ : ℕ) (hC₀ : 1 ≤ C₀) (hcont : intPolyContent f ∣ C₀)
    (g g₁ g₂ : ℕ) (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hg : g = g₁ * g₂)
    (hg₁_coprime : Int.gcd (g₁ : ℤ) (quarticDisc f) = 1)
    (p : ℕ) (hp_mem : p ∈ g.primeFactors) :
    ∃ (k : ℕ) (R : Finset (ZMod (p ^ k))),
      R.card ≤ 4 ∧
      (∀ s : ℤ, (g : ℤ) ^ 2 ∣ f.eval s → (s : ZMod (p ^ k)) ∈ R) ∧
      8 * g₁.factorization p + 2 * g₂.factorization p ≤ 4 * k + C₀.factorization p := by
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hpg : p ∣ g := (Nat.mem_primeFactors.mp hp_mem).2.1
  have hg_ne : g ≠ 0 := (Nat.mem_primeFactors.mp hp_mem).2.2
  have hg₁_ne : g₁ ≠ 0 := by omega
  have hg₂_ne : g₂ ≠ 0 := by omega
  have hC₀_ne : C₀ ≠ 0 := by omega
  set e := g.factorization p with he_def
  have he_pos : 1 ≤ e := by
    have h1 : p ^ 1 ∣ g := by simpa using hpg
    exact (hp.pow_dvd_iff_le_factorization hg_ne).mp h1
  have hfac_g : e = g₁.factorization p + g₂.factorization p := by
    rw [he_def, hg, Nat.factorization_mul hg₁_ne hg₂_ne, Finsupp.add_apply]
  have hp2e_dvd_g2 : (p : ℤ) ^ (2 * e) ∣ (g : ℤ) ^ 2 := by
    have h1 : p ^ e ∣ g := Nat.ordProj_dvd g p
    have h2 : (p ^ e) ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd h1 2
    rw [← pow_mul, mul_comm] at h2
    exact_mod_cast h2
  by_cases hpg₁ : p ∣ g₁
  · -- Case 1: p ∣ g₁, apply Hensel bound
    have hdisc : ¬ (p : ℤ) ∣ quarticDisc f := by
      intro hpd
      have h1 : p ∣ (quarticDisc f).natAbs := Int.ofNat_dvd_left.mp hpd
      have h2 : p ∣ Nat.gcd g₁ (quarticDisc f).natAbs := Nat.dvd_gcd hpg₁ h1
      have h3 : Nat.gcd g₁ (quarticDisc f).natAbs = Int.gcd (g₁ : ℤ) (quarticDisc f) := by
        simp [Int.gcd]
      rw [h3, hg₁_coprime] at h2
      exact hp.not_dvd_one h2
    have h2e_pos : 1 ≤ 2 * e := by omega
    have hhensel := quartic_hensel_bound f hf_deg p hp hdisc (2 * e) h2e_pos
    let S_nat := (Finset.range (p ^ (2 * e))).filter (fun s : ℕ => (p : ℤ) ^ (2 * e) ∣ f.eval (s : ℤ))
    let R : Finset (ZMod (p ^ (2 * e))) := S_nat.image (fun s : ℕ => (s : ZMod (p ^ (2 * e))))
    refine ⟨2 * e, R, ?_, ?_, ?_⟩
    · exact le_trans Finset.card_image_le hhensel
    · intro s hs
      have hps : (p : ℤ) ^ (2 * e) ∣ f.eval s := dvd_trans hp2e_dvd_g2 hs
      have : NeZero (p ^ (2 * e)) := ⟨pow_ne_zero (2 * e) hp.ne_zero⟩
      let r : ℕ := (s : ZMod (p ^ (2 * e))).val
      have hr_lt : r < p ^ (2 * e) := ZMod.val_lt _
      have hr_eq : (r : ZMod (p ^ (2 * e))) = (s : ZMod (p ^ (2 * e))) := ZMod.natCast_zmod_val _
      have hdvd_sr : (p : ℤ) ^ (2 * e) ∣ s - (r : ℤ) := by
        have hzero : ((s - (r : ℤ) : ℤ) : ZMod (p ^ (2 * e))) = 0 := by
          push_cast
          rw [hr_eq, sub_self]
        have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - (r : ℤ)) (p ^ (2 * e))).mp hzero
        simpa using hd
      have hdvd_eval : (p : ℤ) ^ (2 * e) ∣ f.eval s - f.eval (r : ℤ) :=
        dvd_trans hdvd_sr (Polynomial.sub_dvd_eval_sub s (r : ℤ) f)
      have hpr : (p : ℤ) ^ (2 * e) ∣ f.eval (r : ℤ) := by
        have hsub : f.eval (r : ℤ) = f.eval s - (f.eval s - f.eval (r : ℤ)) := by ring
        rw [hsub]
        exact dvd_sub hps hdvd_eval
      rw [← hr_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hpr⟩)
    · omega
  · -- Case 2: ¬ p ∣ g₁, factor out content power of p and use quartic_prim_cong_classes
    have hv₁ : g₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpg₁
    have hv₂ : g₂.factorization p = e := by omega
    have hcont_ne : intPolyContent f ≠ 0 := intPolyContent_ne_zero f hf_ne
    set c := (intPolyContent f).factorization p with hc_def
    have hc_le : c ≤ C₀.factorization p := by
      exact (Nat.factorization_le_iff_dvd hcont_ne hC₀_ne).mpr hcont p
    obtain ⟨f_tilde, hfac, hdeg_tilde, hprim⟩ := exists_prim_factor_of_prime f hf_ne p hp
    by_cases h2e_le : 2 * e ≤ c
    · -- Subcase 2a: 2e ≤ c, take k = 0, R = {0}
      refine ⟨0, ({0} : Finset (ZMod (p ^ 0))), ?_, ?_, ?_⟩
      · rw [Finset.card_singleton]
        norm_num
      · intro s _
        have h0 : (s : ZMod (p ^ 0)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp
        rw [h0]
        exact Finset.mem_singleton_self 0
      · omega
    · -- Subcase 2b: 2e > c
      set m := 2 * e - c with hm_def
      have hm_pos : 1 ≤ m := by omega
      have hpm_of_g2 : ∀ s : ℤ, (g : ℤ) ^ 2 ∣ f.eval s → (p : ℤ) ^ m ∣ f_tilde.eval s := by
        intro s hs
        have hps : (p : ℤ) ^ (2 * e) ∣ f.eval s := dvd_trans hp2e_dvd_g2 hs
        rw [hfac, Polynomial.eval_mul, Polynomial.eval_C] at hps
        have hpow : (p : ℤ) ^ (2 * e) = (p : ℤ) ^ c * (p : ℤ) ^ m := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow] at hps
        have hpc_ne : (p : ℤ) ^ c ≠ 0 := pow_ne_zero c (by exact_mod_cast hp.ne_zero)
        exact (mul_dvd_mul_iff_left hpc_ne).mp hps
      set d₀ := (f_tilde.map (Int.castRingHom (ZMod p))).natDegree with hd₀_def
      have hd₀_le : d₀ ≤ 4 := le_trans Polynomial.natDegree_map_le (by omega)
      have hprim_res := quartic_prim_cong_classes p hp f_tilde hprim d₀ rfl m hm_pos
      by_cases hd₀_zero : d₀ = 0
      · -- No solutions at all
        have hno := hprim_res.1 hd₀_zero
        refine ⟨2 * e, ∅, by simp, ?_, by omega⟩
        intro s hs
        exact absurd (hpm_of_g2 s hs) (hno s)
      · -- 1 ≤ d₀
        have hd₀_pos : 1 ≤ d₀ := by omega
        let k : ℕ := Nat.ceil ((m : ℚ) / (d₀ : ℚ))
        obtain ⟨R, hR_card, hR_mem⟩ := hprim_res.2 hd₀_pos
        refine ⟨k, R, le_trans hR_card hd₀_le, ?_, ?_⟩
        · intro s hs
          exact hR_mem s (hpm_of_g2 s hs)
        · have hceil : (m : ℚ) / (d₀ : ℚ) ≤ (k : ℚ) := Nat.le_ceil _
          have hd₀_qpos : (0 : ℚ) < (d₀ : ℚ) := by exact_mod_cast (show 0 < d₀ by omega)
          have hmq : (m : ℚ) ≤ (k : ℚ) * (d₀ : ℚ) := (div_le_iff₀ hd₀_qpos).mp hceil
          have hm_le : m ≤ k * d₀ := by exact_mod_cast hmq
          have hkd : k * d₀ ≤ 4 * k := by nlinarith
          omega

private lemma card_Icc_residue_class_le (M : ℕ) (hM : 1 ≤ M) (r : ZMod M)
    (a₀ L : ℝ) (hL : 0 ≤ L) :
    (((Finset.Icc ⌈a₀⌉ ⌊a₀ + L⌋).filter (fun s : ℤ => (s : ZMod M) = r)).card : ℝ) ≤
      L / (M : ℝ) + 1 := by
  set T := (Finset.Icc ⌈a₀⌉ ⌊a₀ + L⌋).filter (fun s : ℤ => (s : ZMod M) = r)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMZ_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (show 0 < M by omega)
  by_cases hne : T.Nonempty
  · set s_min := T.min' hne
    set s_max := T.max' hne
    have hmin_mem : s_min ∈ T := Finset.min'_mem T hne
    have hmax_mem : s_max ∈ T := Finset.max'_mem T hne
    have hmin_r : (s_min : ZMod M) = r := (Finset.mem_filter.mp hmin_mem).2
    have hmax_r : (s_max : ZMod M) = r := (Finset.mem_filter.mp hmax_mem).2
    have hmin_ge : a₀ ≤ (s_min : ℝ) :=
      Int.ceil_le.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hmin_mem).1).1
    have hmax_le : (s_max : ℝ) ≤ a₀ + L :=
      Int.le_floor.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hmax_mem).1).2
    have hmin_le_max : s_min ≤ s_max := Finset.min'_le T s_max hmax_mem
    have hdvd_diff : ∀ s ∈ T, (M : ℤ) ∣ s - s_min := by
      intro s hs
      have hsr : (s : ZMod M) = r := (Finset.mem_filter.mp hs).2
      have hzero : ((s - s_min : ℤ) : ZMod M) = 0 := by
        push_cast
        rw [hsr, hmin_r, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (s - s_min) M).mp hzero
    set K_int : ℤ := (s_max - s_min) / (M : ℤ)
    have hK_mul : (M : ℤ) * K_int = s_max - s_min :=
      Int.mul_ediv_cancel' (hdvd_diff s_max hmax_mem)
    have hK_nonneg : 0 ≤ K_int := by nlinarith
    set K : ℕ := K_int.toNat
    have hK_cast : (K : ℤ) = K_int := Int.toNat_of_nonneg hK_nonneg
    have hcard_le : T.card ≤ K + 1 := by
      have hinj : Set.InjOn (fun s : ℤ => ((s - s_min) / (M : ℤ)).toNat) (T : Set ℤ) := by
        intro s₁ hs₁ s₂ hs₂ heq
        have hs₁_ge : s_min ≤ s₁ := Finset.min'_le T s₁ hs₁
        have hs₂_ge : s_min ≤ s₂ := Finset.min'_le T s₂ hs₂
        have h1 : (M : ℤ) * ((s₁ - s_min) / (M : ℤ)) = s₁ - s_min :=
          Int.mul_ediv_cancel' (hdvd_diff s₁ hs₁)
        have h2 : (M : ℤ) * ((s₂ - s_min) / (M : ℤ)) = s₂ - s_min :=
          Int.mul_ediv_cancel' (hdvd_diff s₂ hs₂)
        have hq₁_nn : 0 ≤ (s₁ - s_min) / (M : ℤ) := by nlinarith
        have hq₂_nn : 0 ≤ (s₂ - s_min) / (M : ℤ) := by nlinarith
        have hq_eq : (s₁ - s_min) / (M : ℤ) = (s₂ - s_min) / (M : ℤ) := by
          have := congrArg (fun n : ℕ => (n : ℤ)) heq
          rwa [Int.toNat_of_nonneg hq₁_nn, Int.toNat_of_nonneg hq₂_nn] at this
        rw [hq_eq] at h1
        linarith
      have hmaps : Set.MapsTo (fun s : ℤ => ((s - s_min) / (M : ℤ)).toNat)
          (T : Set ℤ) ((Finset.range (K + 1)) : Set ℕ) := by
        intro s hs
        rw [Finset.mem_coe, Finset.mem_range]
        have hs_ge : s_min ≤ s := Finset.min'_le T s hs
        have hs_le : s ≤ s_max := Finset.le_max' T s hs
        have hmul : (M : ℤ) * ((s - s_min) / (M : ℤ)) = s - s_min :=
          Int.mul_ediv_cancel' (hdvd_diff s hs)
        have hq_nn : 0 ≤ (s - s_min) / (M : ℤ) := by nlinarith
        have hq_le : (s - s_min) / (M : ℤ) ≤ K_int := by nlinarith
        have hq_nat_le : ((s - s_min) / (M : ℤ)).toNat ≤ K := by
          have : (((s - s_min) / (M : ℤ)).toNat : ℤ) ≤ (K : ℤ) := by
            rw [Int.toNat_of_nonneg hq_nn, hK_cast]
            exact hq_le
          exact_mod_cast this
        dsimp only
        omega
      have := Finset.card_le_card_of_injOn (fun s : ℤ => ((s - s_min) / (M : ℤ)).toNat)
        (fun s hs => Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hs)))
        (fun s₁ hs₁ s₂ hs₂ heq => hinj (Finset.mem_coe.mpr hs₁) (Finset.mem_coe.mpr hs₂) heq)
      simpa using this
    have hMK_real : (M : ℝ) * (K : ℝ) ≤ L := by
      have h1 : (M : ℝ) * (K : ℝ) = (s_max : ℝ) - (s_min : ℝ) := by
        have h2 : ((M : ℤ) * (K : ℤ) : ℤ) = s_max - s_min := by
          rw [hK_cast, hK_mul]
        exact_mod_cast h2
      linarith
    have hK_real : (K : ℝ) ≤ L / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      linarith
    have hcard_real : (T.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp
    positivity

theorem quartic_crt_interval_count
    (f : Polynomial ℤ) (hf_ne : f ≠ 0) (hf_deg : f.natDegree ≤ 4)
    (C₀ : ℕ) (hC₀ : 1 ≤ C₀) (hcont : intPolyContent f ∣ C₀)
    (g g₁ g₂ : ℕ) (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hg : g = g₁ * g₂)
    (hg₁_coprime : Int.gcd (g₁ : ℤ) (quarticDisc f) = 1)
    (a₀ L : ℝ) (hL : 0 ≤ L) (J : Set ℝ) (hJ : J ⊆ Set.Icc a₀ (a₀ + L)) :
    (Set.ncard {s : ℤ | (s : ℝ) ∈ J ∧ (g : ℤ) ^ 2 ∣ f.eval s} : ℝ) ≤
      (4 : ℝ) ^ smallOmega g *
        ((C₀ : ℝ) ^ (1 / 4 : ℝ) * L / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ (1 / 2 : ℝ)) + 1) := by
  have hg₁_ne : g₁ ≠ 0 := by omega
  have hg₂_ne : g₂ ≠ 0 := by omega
  have hg_ne : g ≠ 0 := by rw [hg]; exact mul_ne_zero hg₁_ne hg₂_ne
  have hC₀_ne : C₀ ≠ 0 := by omega
  -- Step 1: Collect local prime-power data for each p ∈ g.primeFactors
  let S := g.primeFactors
  have hlocal : ∀ p : S, ∃ (k : ℕ) (R : Finset (ZMod (p.1 ^ k))),
      R.card ≤ 4 ∧
      (∀ s : ℤ, (g : ℤ) ^ 2 ∣ f.eval s → (s : ZMod (p.1 ^ k)) ∈ R) ∧
      8 * g₁.factorization p.1 + 2 * g₂.factorization p.1 ≤ 4 * k + C₀.factorization p.1 :=
    fun p => local_prime_pow_classes f hf_ne hf_deg C₀ hC₀ hcont g g₁ g₂ hg₁ hg₂ hg hg₁_coprime p.1 p.2
  choose k R hR_card hR_mem hk_ineq using hlocal
  -- Step 2: Combine by CRT into modulus M = ∏ p : S, p ^ k p
  let M : ℕ := ∏ p : S, p.1 ^ k p
  have hM_pos : 1 ≤ M := by
    apply Finset.one_le_prod'
    intro p _
    have hp : p.1.Prime := (Nat.mem_primeFactors.mp p.2).1
    exact Nat.one_le_pow (k p) p.1 hp.pos
  have hM_ne : M ≠ 0 := by omega
  have : NeZero M := ⟨hM_ne⟩
  have hdvd_M : ∀ p : S, p.1 ^ k p ∣ M :=
    fun p => Finset.dvd_prod_of_mem (fun q : S => q.1 ^ k q) (Finset.mem_univ p)
  let Φ : ZMod M → (p : S) → ZMod (p.1 ^ k p) :=
    fun x p => ZMod.castHom (hdvd_M p) (ZMod (p.1 ^ k p)) x
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have hdiff : ∀ p : S, ZMod.castHom (hdvd_M p) (ZMod (p.1 ^ k p)) (x - y) = 0 := by
      intro p
      rw [map_sub, sub_eq_zero]
      exact congrFun hxy p
    have hdvd_val : ∀ p : S, p.1 ^ k p ∣ (x - y).val := by
      intro p
      have h0 := hdiff p
      rw [← ZMod.natCast_zmod_val (x - y), map_natCast] at h0
      exact (ZMod.natCast_eq_zero_iff (x - y).val (p.1 ^ k p)).mp h0
    have hM_dvd : M ∣ (x - y).val := by
      apply nat_finset_prod_dvd_of_coprime Finset.univ (fun p : S => p.1 ^ k p) (x - y).val
      · intro p _ q _ hpq
        have hp : p.1.Prime := (Nat.mem_primeFactors.mp p.2).1
        have hq : q.1.Prime := (Nat.mem_primeFactors.mp q.2).1
        have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        exact ((Nat.coprime_primes hp hq).mpr hne).pow (k p) (k q)
      · intro p _; exact hdvd_val p
    have hxy_zero : x - y = 0 := by
      rw [← ZMod.natCast_zmod_val (x - y)]
      exact (ZMod.natCast_eq_zero_iff (x - y).val M).mpr hM_dvd
    exact sub_eq_zero.mp hxy_zero
  -- Step 3: Define the CRT residue class finset and bound its size by 4 ^ smallOmega g
  let R_crt : Finset (ZMod M) := Finset.univ.filter (fun x : ZMod M => ∀ p : S, Φ x p ∈ R p)
  have hR_crt_card : R_crt.card ≤ 4 ^ smallOmega g := by
    let P : Finset ((p : S) → ZMod (p.1 ^ k p)) := Fintype.piFinset R
    have hle1 : R_crt.card ≤ P.card := by
      apply Finset.card_le_card_of_injOn Φ
      · intro x hx
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        exact (Finset.mem_filter.mp hx).2
      · intro x _ y _ hxy
        exact hΦ_inj hxy
    have hP_card : P.card = ∏ p : S, (R p).card := Fintype.card_piFinset R
    have hle2 : ∏ p : S, (R p).card ≤ ∏ _p : S, 4 :=
      Finset.prod_le_prod' (fun p _ => hR_card p)
    have h4 : (∏ _p : S, 4) = 4 ^ smallOmega g := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rfl
    omega
  have hR_crt_mem : ∀ s : ℤ, (g : ℤ) ^ 2 ∣ f.eval s → (s : ZMod M) ∈ R_crt := by
    intro s hs
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun p => ?_⟩
    show ZMod.castHom (hdvd_M p) (ZMod (p.1 ^ k p)) (s : ZMod M) ∈ R p
    rw [map_intCast]
    exact hR_mem p s hs
  -- Step 4: Lower bound M via g₁^8 * g₂^2 ∣ M^4 * C₀
  have hdiv_nat : g₁ ^ 8 * g₂ ^ 2 ∣ M ^ 4 * C₀ := by
    have ha_ne : g₁ ^ 8 * g₂ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 8 hg₁_ne) (pow_ne_zero 2 hg₂_ne)
    have hb_ne : M ^ 4 * C₀ ≠ 0 := mul_ne_zero (pow_ne_zero 4 hM_ne) hC₀_ne
    rw [← Nat.factorization_le_iff_dvd ha_ne hb_ne]
    intro p
    rw [Nat.factorization_mul (pow_ne_zero 8 hg₁_ne) (pow_ne_zero 2 hg₂_ne),
      Nat.factorization_mul (pow_ne_zero 4 hM_ne) hC₀_ne,
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp_mem : p ∈ S
    · let p' : S := ⟨p, hp_mem⟩
      have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
      have hk_le_M : k p' ≤ M.factorization p :=
        (hp.pow_dvd_iff_le_factorization hM_ne).mp (hdvd_M p')
      have hineq : 8 * g₁.factorization p + 2 * g₂.factorization p ≤
          4 * k p' + C₀.factorization p := hk_ineq p'
      omega
    · have hg_fac : g.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp_mem
      rw [hg, Nat.factorization_mul hg₁_ne hg₂_ne, Finsupp.add_apply] at hg_fac
      omega
  have hle_nat : g₁ ^ 8 * g₂ ^ 2 ≤ M ^ 4 * C₀ :=
    Nat.le_of_dvd (mul_pos (pow_pos (by omega) 4) (by omega)) hdiv_nat
  have hle_rpow : (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) * (C₀ : ℝ) ^ (1 / 4 : ℝ) := by
    have hreal : ((g₁ : ℝ) ^ 8 * (g₂ : ℝ) ^ 2) ≤ (M : ℝ) ^ 4 * (C₀ : ℝ) := by
      exact_mod_cast hle_nat
    have hr := Real.rpow_le_rpow (by positivity) hreal (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hlhs : ((g₁ : ℝ) ^ 8 * (g₂ : ℝ) ^ 2) ^ (1 / 4 : ℝ) =
        (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (g₁ : ℝ) 8, ← Real.rpow_natCast (g₂ : ℝ) 2,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs : ((M : ℝ) ^ 4 * (C₀ : ℝ)) ^ (1 / 4 : ℝ) =
        (M : ℝ) * (C₀ : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hdiv_L : L / (M : ℝ) ≤ (C₀ : ℝ) ^ (1 / 4 : ℝ) * L / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ (1 / 2 : ℝ)) := by
    have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hD_rpos : (0 : ℝ) < (g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ (1 / 2 : ℝ) := by
      have hg₁_pos : (0 : ℝ) < (g₁ : ℝ) := by exact_mod_cast (show 0 < g₁ by omega)
      have hg₂_pos : (0 : ℝ) < (g₂ : ℝ) := by exact_mod_cast (show 0 < g₂ by omega)
      positivity
    rw [div_le_div_iff₀ hM_rpos hD_rpos]
    have := mul_le_mul_of_nonneg_left hle_rpow hL
    linarith
  -- Step 5: Bound the interval count by summing over residue classes in R_crt
  let I_fin : Finset ℤ := Finset.Icc ⌈a₀⌉ ⌊a₀ + L⌋
  let B_fin : Finset ℤ := I_fin.filter (fun s : ℤ => (s : ZMod M) ∈ R_crt)
  have hsub : {s : ℤ | (s : ℝ) ∈ J ∧ (g : ℤ) ^ 2 ∣ f.eval s} ⊆ (B_fin : Set ℤ) := by
    intro s ⟨hsJ, hsdvd⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    have hsIcc : (s : ℝ) ∈ Set.Icc a₀ (a₀ + L) := hJ hsJ
    refine ⟨Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr hsIcc.1, Int.le_floor.mpr hsIcc.2⟩,
      hR_crt_mem s hsdvd⟩
  have hncard_le : Set.ncard {s : ℤ | (s : ℝ) ∈ J ∧ (g : ℤ) ^ 2 ∣ f.eval s} ≤ B_fin.card := by
    calc Set.ncard {s : ℤ | (s : ℝ) ∈ J ∧ (g : ℤ) ^ 2 ∣ f.eval s}
        ≤ Set.ncard (B_fin : Set ℤ) := Set.ncard_le_ncard hsub B_fin.finite_toSet
      _ = B_fin.card := Set.ncard_coe_finset B_fin
  have hB_card_eq : B_fin.card =
      ∑ r ∈ R_crt, (I_fin.filter (fun s : ℤ => (s : ZMod M) = r)).card := by
    have hbi : B_fin = R_crt.biUnion (fun r => I_fin.filter (fun s : ℤ => (s : ZMod M) = r)) := by
      ext s
      simp [B_fin, and_comm]
    rw [hbi, Finset.card_biUnion]
    intro r₁ _ r₂ _ hrne
    simp only [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    exact hrne (h1.symm.trans h2)
  have hsum_bound : (B_fin.card : ℝ) ≤ (R_crt.card : ℝ) * (L / (M : ℝ) + 1) := by
    rw [hB_card_eq, Nat.cast_sum]
    calc ∑ r ∈ R_crt, ((I_fin.filter (fun s : ℤ => (s : ZMod M) = r)).card : ℝ)
        ≤ ∑ _r ∈ R_crt, (L / (M : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro r _
          exact card_Icc_residue_class_le M hM_pos r a₀ L hL
      _ = (R_crt.card : ℝ) * (L / (M : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hLM_nn : 0 ≤ L / (M : ℝ) + 1 := by positivity
  calc (Set.ncard {s : ℤ | (s : ℝ) ∈ J ∧ (g : ℤ) ^ 2 ∣ f.eval s} : ℝ)
      ≤ (B_fin.card : ℝ) := by exact_mod_cast hncard_le
    _ ≤ (R_crt.card : ℝ) * (L / (M : ℝ) + 1) := hsum_bound
    _ ≤ (4 : ℝ) ^ smallOmega g * (L / (M : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ hLM_nn
        exact_mod_cast hR_crt_card
    _ ≤ (4 : ℝ) ^ smallOmega g *
          ((C₀ : ℝ) ^ (1 / 4 : ℝ) * L / ((g₁ : ℝ) ^ 2 * (g₂ : ℝ) ^ (1 / 2 : ℝ)) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith

end Cl3SecondMoment
end
