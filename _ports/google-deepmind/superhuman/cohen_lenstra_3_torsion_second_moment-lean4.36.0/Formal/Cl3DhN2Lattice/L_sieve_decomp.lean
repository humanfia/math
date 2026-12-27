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
import Formal.Cl3DhN2Lattice.D_valid
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_local_struct_2
import Formal.Cl3DhN2Lattice.L_local_struct_3
import Formal.Cl3DhN2Lattice.L_divisor_1
import Formal.Cl3DhN2Lattice.L_mobius_identity
import Formal.Cl3DhN2Lattice.L_sieve_params
import Formal.Cl3DhN2Lattice.L_sieve_degen_v1v2
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_rescaled

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma psi_nonneg (u : ℝ) : 0 ≤ psi u := by
  have hnorm : 0 ≤ psiNormConst := by
    unfold psiNormConst
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      (fun v _ => div_nonneg psiBump.nonneg (sq_nonneg v))
  unfold psi
  exact mul_nonneg (div_nonneg Real.pi_nonneg (mul_nonneg (by norm_num) hnorm)) psiBump.nonneg

private lemma archWeight_nonneg {X T : ℝ} (hT : 0 ≤ T) (s : ℕ) {η : ℝ → ℝ}
    (hη : ∀ u : ℝ, 0 ≤ η u) (x : Fin 4 → ℝ) :
    0 ≤ archWeight X T s η x := by
  unfold archWeight
  dsimp only
  split_ifs
  · exact mul_nonneg (mul_nonneg (hη _) (mul_nonneg (inv_nonneg.mpr hT) (psi_nonneg _)))
      (mul_nonneg (inv_nonneg.mpr hT) (psi_nonneg _))
  · exact le_rfl

private lemma padicInt_prime_sq_dvd_intCast_iff (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (p : PadicInt p) ^ 2 ∣ (n : PadicInt p) ↔ (p : ℤ) ^ 2 ∣ n := by
  constructor
  · rintro ⟨q, hq⟩
    have h0 : PadicInt.toZModPow 2 (n : PadicInt p) = 0 := by
      rw [hq, map_mul, map_pow, map_natCast]
      have hp0 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
        rw [← Nat.cast_pow]
        exact CharP.cast_eq_zero (ZMod (p ^ 2)) (p ^ 2)
      rw [hp0, zero_mul]
    rw [map_intCast] at h0
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd n (p ^ 2)).mp h0
    simpa [Nat.cast_pow] using hdvd
  · rintro ⟨k, hk⟩
    refine ⟨(k : PadicInt p), ?_⟩
    exact_mod_cast hk

private lemma sqFactorBelow_mul_sqFactorAbove_eq_one_iff (D s : ℕ) (D₁ : ℝ) (hD : 1 ≤ D) :
    sqFactorBelow D s D₁ * sqFactorAbove D s D₁ = 1 ↔
      ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * s → ¬ p ^ 2 ∣ D := by
  have hD0 : D ≠ 0 := by omega
  rw [mul_eq_one, sqFactorBelow, sqFactorAbove]
  constructor
  · rintro ⟨h1, h2⟩ p hp hndvd hsq
    have hmem : p ∈ D.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by norm_num)) hsq, hD0⟩
    rcases le_or_gt (p : ℝ) D₁ with hle | hgt
    · have hdvd : p ∣ (D.primeFactors.filter
          (fun q : ℕ => (q : ℝ) ≤ D₁ ∧ ¬ q ∣ 2 * s ∧ q ^ 2 ∣ D)).prod id :=
        Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hmem, hle, hndvd, hsq⟩)
      rw [h1] at hdvd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hdvd)
    · have hdvd : p ∣ (D.primeFactors.filter
          (fun q : ℕ => D₁ < (q : ℝ) ∧ ¬ q ∣ 2 * s ∧ q ^ 2 ∣ D)).prod id :=
        Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨hmem, hgt, hndvd, hsq⟩)
      rw [h2] at hdvd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hdvd)
  · intro h
    constructor
    · refine Finset.prod_eq_one fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hmem, _, hndvd, hsq⟩
      exact absurd hsq (h p (Nat.prime_of_mem_primeFactors hmem) hndvd)
    · refine Finset.prod_eq_one fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hmem, _, hndvd, hsq⟩
      exact absurd hsq (h p (Nat.prime_of_mem_primeFactors hmem) hndvd)

private lemma isFundValid_imp_mem_Ubase_and_ne {s : ℕ} (hs : 1 ≤ s) {x : Fin 4 → ℤ}
    (h : IsFundValid x (s : ℤ)) :
    x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 := by
  rcases h.1 with ⟨_, hv, y, z, r, D, u₁, u₂, w₁, w₂, hy, hz, _, hD, _, _, _, _,
    hy_pos, hz_pos, hD_gt4, _⟩
  rw [Int.cast_natCast] at hy hz hD
  have hy' : 0 < syzygyY (fun i => (x i : ℚ)) (s : ℚ) := by
    rw [← hy]; exact_mod_cast hy_pos
  have hz' : 0 < syzygyZ (fun i => (x i : ℚ)) (s : ℚ) := by
    rw [← hz]; exact_mod_cast hz_pos
  have hD' : 4 < syzygyD (fun i => (x i : ℚ)) (s : ℚ) := by
    rw [← hD]; exact_mod_cast hD_gt4
  have hloc := ((isValid_iff_forall_localValidSet s hs x).1 hv hy' hz' hD').2.mp h
  exact ⟨fun p _ _ => hloc p, hv⟩

private lemma isFundValid_iff_sqFactor_prod_eq_one
    {s : ℕ} (hs : 1 ≤ s) {x : Fin 4 → ℤ}
    (hx_base : x ∈ Ubase s) (hv : x 0 * x 1 ≠ 0)
    (D : ℕ) (D₁ : ℝ) (hD : 4 < D)
    (hy : 0 < syzygyY (fun i => (x i : ℚ)) (s : ℚ))
    (hz : 0 < syzygyZ (fun i => (x i : ℚ)) (s : ℚ))
    (hD_eq : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ))
    (hdvd : ∀ d : ℕ, Nat.Coprime d (2 * s) → ((d : ℤ) ^ 2 ∣ Dnum x ↔ d ^ 2 ∣ D)) :
    IsFundValid x (s : ℤ) ↔ sqFactorBelow D s D₁ * sqFactorAbove D s D₁ = 1 := by
  have hD_gt4 : 4 < syzygyD (fun i => (x i : ℚ)) (s : ℚ) := by
    rw [← hD_eq]
    exact_mod_cast hD
  rw [((isValid_iff_forall_localValidSet s hs x).1 hv hy hz hD_gt4).2,
    sqFactorBelow_mul_sqFactorAbove_eq_one_iff D s D₁ (by omega)]
  constructor
  · intro hloc p hp hndvd
    have : Fact p.Prime := ⟨hp⟩
    have hmem := hloc p
    rw [(localValidSet_of_coprime_two_mul p s hs hndvd).2] at hmem
    change ¬ ((p : PadicInt p) ^ 2 ∣ Dnum (fun i => (x i : PadicInt p))) at hmem
    have hDnum_cast : Dnum (fun i => (x i : PadicInt p)) = ((Dnum x : ℤ) : PadicInt p) := by
      unfold Dnum; push_cast; rfl
    rw [hDnum_cast, padicInt_prime_sq_dvd_intCast_iff p (Dnum x),
      hdvd p (hp.coprime_iff_not_dvd.mpr hndvd)] at hmem
    exact hmem
  · intro h p hpFact
    have hp : p.Prime := hpFact.out
    by_cases hd : p ∣ 2 * s
    · apply hx_base p
      rw [basePrimes, Finset.mem_insert]
      rcases hp.dvd_mul.mp hd with h2 | hs'
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp, hs', by omega⟩)
    · rw [(localValidSet_of_coprime_two_mul p s hs hd).2]
      change ¬ ((p : PadicInt p) ^ 2 ∣ Dnum (fun i => (x i : PadicInt p)))
      have hDnum_cast : Dnum (fun i => (x i : PadicInt p)) = ((Dnum x : ℤ) : PadicInt p) := by
        unfold Dnum; push_cast; rfl
      rw [hDnum_cast, padicInt_prime_sq_dvd_intCast_iff p (Dnum x),
        hdvd p (hp.coprime_iff_not_dvd.mpr hd)]
      exact h p hp hd

private lemma sum_mul_ite_and {α : Type*} (S : Finset α) (f : α → ℝ)
    (Q : Prop) (P : α → Prop) [Decidable Q] [DecidablePred P]
    (dQP : ∀ a, Decidable (Q ∧ P a)) (w : ℝ) :
    ∑ a ∈ S, f a * (@ite ℝ (Q ∧ P a) (dQP a) w 0) =
      if Q then (∑ a ∈ S.filter P, f a) * w else 0 := by
  by_cases hQ : Q
  · rw [if_pos hQ, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hPa : P a <;> simp [hQ, hPa]
  · rw [if_neg hQ]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hnot : ¬ (Q ∧ P a) := fun h => hQ h.1
    simp [hnot]

private lemma mobius_truncation_real (D s : ℕ) (D₁ : ℝ)
    (hD : 1 ≤ D) (hs : 1 ≤ s) (hD₁ : 1 ≤ D₁)
    (S_le S_mid : Finset ℕ)
    (hS_le : ∀ d : ℕ, d ∈ S_le ↔ d ∈ Finset.Icc 1 ⌊D₁⌋₊ ∧ Nat.Coprime d (2 * s) ∧ d ^ 2 ∣ D)
    (hS_mid : ∀ d : ℕ, d ∈ S_mid ↔
      d ∈ Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊ ∧ Nat.Coprime d (2 * s) ∧ d ^ 2 ∣ D)
    (isValid : Prop) [Decidable isValid]
    (hvalid : isValid ↔ sqFactorBelow D s D₁ * sqFactorAbove D s D₁ = 1) :
    |(if isValid then (1 : ℝ) else 0) -
        ∑ d ∈ S_le, (ArithmeticFunction.moebius d : ℝ)| ≤
      ((Nat.divisors D).card : ℝ) *
        (∑ d ∈ S_mid, (ArithmeticFunction.moebius d : ℝ) ^ 2) +
      (if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℝ) else 0) := by
  obtain ⟨hmob_eq, hmob_le⟩ := mobius_truncation_identity D s D₁ hD hs hD₁
  have hSle_eq : S_le =
      (Finset.Icc 1 (Nat.floor D₁)).filter
        (fun d : ℕ => Nat.gcd d (2 * s) = 1 ∧ d ^ 2 ∣ D) := by
    ext d
    rw [hS_le, Finset.mem_filter]
  have hSmid_eq : S_mid =
      (Finset.Ioc (Nat.floor D₁) (Nat.floor (D₁ ^ 2))).filter
        (fun d : ℕ => Nat.gcd d (2 * s) = 1 ∧ d ^ 2 ∣ D) := by
    ext d
    rw [hS_mid, Finset.mem_filter]
  rw [hSle_eq, hSmid_eq]
  have hite : (if isValid then (1 : ℝ) else 0) =
      (if sqFactorBelow D s D₁ * sqFactorAbove D s D₁ = 1 then (1 : ℝ) else 0) := by
    by_cases hv : isValid
    · rw [if_pos hv, if_pos (hvalid.mp hv)]
    · rw [if_neg hv, if_neg (fun h => hv (hvalid.mpr h))]
  rw [hite]
  set midSum : ℤ :=
    ((Nat.divisors (sqFactorBelow D s D₁)).filter (fun d : ℕ => D₁ < (d : ℝ))).sum
      (fun d : ℕ => ArithmeticFunction.moebius d)
  set largeInd : ℤ :=
    if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℤ) else 0
  have heq_R :
      (if sqFactorBelow D s D₁ * sqFactorAbove D s D₁ = 1 then (1 : ℝ) else 0) -
        ∑ d ∈ (Finset.Icc 1 (Nat.floor D₁)).filter
          (fun d : ℕ => Nat.gcd d (2 * s) = 1 ∧ d ^ 2 ∣ D),
          (ArithmeticFunction.moebius d : ℝ) =
      (midSum : ℝ) - (largeInd : ℝ) := by
    have hc := congr_arg (Int.cast (R := ℝ)) hmob_eq
    simpa [midSum, largeInd, Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_one,
      Int.cast_zero] using hc
  have hle_R : |(midSum : ℝ)| ≤
      ((Nat.divisors D).card : ℝ) *
        ∑ d ∈ (Finset.Ioc (Nat.floor D₁) (Nat.floor (D₁ ^ 2))).filter
          (fun d : ℕ => Nat.gcd d (2 * s) = 1 ∧ d ^ 2 ∣ D),
          (ArithmeticFunction.moebius d : ℝ) ^ 2 := by
    have hc : ((|midSum| : ℤ) : ℝ) ≤
        ((((Nat.divisors D).card : ℤ) *
          ((Finset.Ioc (Nat.floor D₁) (Nat.floor (D₁ ^ 2))).filter
            (fun d : ℕ => Nat.gcd d (2 * s) = 1 ∧ d ^ 2 ∣ D)).sum
            (fun d : ℕ => (ArithmeticFunction.moebius d) ^ 2) : ℤ) : ℝ) :=
      Int.cast_le.mpr hmob_le
    simpa [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow] using hc
  have hlarge_R : (largeInd : ℝ) =
      if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℝ) else 0 := by
    dsimp only [largeInd]
    split_ifs <;> norm_num
  have hlarge_nonneg : 0 ≤ (largeInd : ℝ) := by
    rw [hlarge_R]; split_ifs <;> norm_num
  rw [heq_R, ← hlarge_R]
  calc |(midSum : ℝ) - (largeInd : ℝ)|
      ≤ |(midSum : ℝ)| + |(largeInd : ℝ)| := abs_sub _ _
    _ = |(midSum : ℝ)| + (largeInd : ℝ) := by rw [abs_of_nonneg hlarge_nonneg]
    _ ≤ _ := add_le_add hle_R le_rfl

theorem SMob_sub_Sfund_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ X T D₁ : ℝ, X1 ≤ X →
        T = X ^ (1 / 400 : ℝ) →
        D₁ = X ^ (1 / 32 : ℝ) →
        ∀ η : ℝ → ℝ,
          Measurable η →
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          |SMob X T D₁ η - Sfund X T η| ≤
            C * (X ^ (76 / 100 : ℝ) +
              X ^ (1 / 1000 : ℝ) * Emid X T D₁ η +
              Elarge X T D₁ η) := by
  classical
  obtain ⟨C_deg, hC_deg_pos, hC_deg⟩ := sieve_degen_v1v2_bound
  obtain ⟨C_tau, hC_tau_ge1, hC_tau⟩ := tau_le_const_rpow.1 (1 / 1000 : ℝ) (by norm_num)
  let C_mid : ℝ := (1 / 2 : ℝ) * C_tau * (2 : ℝ) ^ (1 / 1000 : ℝ)
  refine ⟨max C_deg (max C_mid 1),
    lt_of_lt_of_le zero_lt_one (le_max_of_le_right (le_max_right _ _)), ?_⟩
  intro X T D₁ hX hT hD₁ η hη_meas hη_bnd hη_supp
  have hη_zero : ∀ u : ℝ, u ∉ Set.Icc (1 / 4 : ℝ) 2 → η u = 0 := fun u hu =>
    image_eq_zero_of_notMem_tsupport (fun hmem => hu (hη_supp hmem))
  have hX_pos : 0 < X := lt_of_lt_of_le (by unfold X1; positivity) hX
  let B : ℝ := 3 * T ^ (3 / 2 : ℝ) * X ^ (1 / 4 : ℝ)
  have hsp := sieve_param_bounds X T D₁ B hX hT hD₁ rfl
  have hT_ge8 : 8 ≤ T := hsp.1.1
  have hT_nonneg : 0 ≤ T := by linarith
  have hD₁_gt5 : 5 < D₁ := hsp.1.2.2.1
  have hD₁_ge1 : 1 ≤ D₁ := by linarith
  let S_s : Finset ℕ := Finset.Ico 1 ⌈2 * T⌉₊
  let D_le (s : ℕ) : Finset ℕ :=
    (Finset.Icc 1 ⌊D₁⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s))
  let D_mid (s : ℕ) : Finset ℕ :=
    (Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊).filter (fun d : ℕ => Nat.Coprime d (2 * s))
  let D_le_x (s : ℕ) (x : Fin 4 → ℤ) : Finset ℕ :=
    (D_le s).filter (fun d : ℕ => (d : ℤ) ^ 2 ∣ Dnum x)
  let D_mid_x (s : ℕ) (x : Fin 4 → ℤ) : Finset ℕ :=
    (D_mid s).filter (fun d : ℕ => (d : ℤ) ^ 2 ∣ Dnum x)
  let W (s : ℕ) (x : Fin 4 → ℤ) : ℝ := archWeight X T s η (fun i => (x i : ℝ))
  let Dnat (s : ℕ) (x : Fin 4 → ℤ) : ℕ := Int.toNat (Dnum x / (s : ℤ) ^ 6)
  have hW_nonneg : ∀ s x, 0 ≤ W s x :=
    fun s x => archWeight_nonneg hT_nonneg s (fun u => (hη_bnd u).1) _
  let M : ℤ := (⌈B⌉₊ : ℤ)
  let boxB : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-M) M)
  have hmem_boxB : ∀ {s : ℕ}, s ∈ S_s → ∀ {x : Fin 4 → ℤ},
      x ∈ Ubase s → W s x ≠ 0 → x ∈ boxB := by
    intro s hs x hx_base hW_ne
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    have hs2 : (s : ℝ) < 2 * T := Nat.lt_ceil.mp (Finset.mem_Ico.mp hs).2
    have hW_pos : 0 < W s x := lt_of_le_of_ne (hW_nonneg s x) (Ne.symm hW_ne)
    obtain ⟨_, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _,
      hnorm_lt, _⟩ := hsp.2 η s x hη_bnd hη_zero hs1 hs2 hx_base hW_pos
    rw [Fintype.mem_piFinset]
    intro i
    have hi : |(x i : ℝ)| < (⌈B⌉₊ : ℝ) := by
      calc |(x i : ℝ)| = ‖(x i : ℝ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(fun j => (x j : ℝ))‖ := norm_le_pi_norm (fun j => (x j : ℝ)) i
        _ < B := hnorm_lt
        _ ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have hi' := abs_lt.mp hi
    have hlo : -M < x i := by exact_mod_cast hi'.1
    have hhi : x i < M := by exact_mod_cast hi'.2
    exact Finset.mem_Icc.mpr ⟨le_of_lt hlo, le_of_lt hhi⟩
  have htsum_eq_boxB : ∀ {s : ℕ}, s ∈ S_s →
      ∀ (P : (Fin 4 → ℤ) → Prop) (dP : DecidablePred P),
      (∀ x, P x → x ∈ Ubase s) →
      (∑' x : Fin 4 → ℤ, @ite ℝ (P x) (dP x) (W s x) 0) =
        ∑ x ∈ boxB, if P x then W s x else 0 := by
    intro s hs P dP hP
    have h0 : ∀ x ∉ boxB, @ite ℝ (P x) (dP x) (W s x) 0 = 0 := by
      intro x hx
      by_cases hPx : P x
      · rw [if_pos hPx]
        by_contra hne
        exact hx (hmem_boxB hs (hP x hPx) hne)
      · rw [if_neg hPx]
    rw [tsum_eq_sum h0]
  -- Define degenerate and nondegenerate parts of SMob
  let SMob_deg : ℝ :=
    (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ d ∈ D_le s,
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ x ∈ boxB,
          if x ∈ Ubase s ∧ x 0 * x 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum x then W s x else 0
  let SMob_nondeg : ℝ :=
    (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ d ∈ D_le s,
      (ArithmeticFunction.moebius d : ℝ) *
        ∑ x ∈ boxB,
          if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧ (d : ℤ) ^ 2 ∣ Dnum x then W s x else 0
  have hSMob_split : SMob X T D₁ η = SMob_deg + SMob_nondeg := by
    have hSMob_fin : SMob X T D₁ η =
        (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ d ∈ D_le s,
          (ArithmeticFunction.moebius d : ℝ) *
            ∑ x ∈ boxB, if x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x then W s x else 0 := by
      unfold SMob
      congr 1
      refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun d _ => ?_
      congr 1
      exact htsum_eq_boxB hs (fun x => x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x) _
        (fun _ hx => hx.1)
    rw [hSMob_fin]
    dsimp only [SMob_deg, SMob_nondeg]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : x ∈ Ubase s <;> by_cases h2 : x 0 * x 1 = 0 <;>
      by_cases h3 : (d : ℤ) ^ 2 ∣ Dnum x <;> simp [h1, h2, h3]
  -- Bound |SMob_deg| using sieve_degen_v1v2_bound
  have hdeg_bound : |SMob_deg| ≤ C_deg * X ^ (76 / 100 : ℝ) := by
    have h := hC_deg X hX η hη_meas hη_bnd hη_supp
    have heq : SMob_deg =
        (1 / 2 : ℝ) * ∑ s ∈ Finset.Ico 1 ⌈2 * X ^ (1 / 400 : ℝ)⌉₊,
          ∑ d ∈ (Finset.Icc 1 ⌊X ^ (1 / 32 : ℝ)⌋₊).filter
            (fun d : ℕ => Nat.Coprime d (2 * s)),
            (ArithmeticFunction.moebius d : ℝ) *
              (∑' x : Fin 4 → ℤ,
                Set.indicator
                  {y : Fin 4 → ℤ |
                    y ∈ Ubase s ∧ y 0 * y 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum y}
                  (fun y : Fin 4 → ℤ =>
                    archWeight X (X ^ (1 / 400 : ℝ)) s η (fun i => (y i : ℝ)))
                  x) := by
      rw [← hT, ← hD₁]
      dsimp only [SMob_deg, S_s, D_le]
      congr 1
      refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun d _ => ?_
      congr 1
      rw [← htsum_eq_boxB hs
        (fun x => x ∈ Ubase s ∧ x 0 * x 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum x) _
        (fun _ hx => hx.1)]
      refine tsum_congr fun x => ?_
      rw [Set.indicator_apply]
      by_cases hx : x ∈ Ubase s ∧ x 0 * x 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum x
      · have hx' : x ∈ {y : Fin 4 → ℤ |
            y ∈ Ubase s ∧ y 0 * y 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum y} := hx
        rw [if_pos hx, if_pos hx']
      · have hx' : x ∉ {y : Fin 4 → ℤ |
            y ∈ Ubase s ∧ y 0 * y 1 = 0 ∧ (d : ℤ) ^ 2 ∣ Dnum y} := hx
        rw [if_neg hx, if_neg hx']
    rw [heq]
    exact h
  -- Rewrite SMob_nondeg by swapping sums over d and x
  have hSMob_nondeg_eq : SMob_nondeg =
      (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ x ∈ boxB,
        if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 then
          (∑ d ∈ D_le_x s x, (ArithmeticFunction.moebius d : ℝ)) * W s x
        else 0 := by
    dsimp only [SMob_nondeg]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    calc (∑ d ∈ D_le s, (ArithmeticFunction.moebius d : ℝ) *
          (∑ x ∈ boxB,
            if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧ (d : ℤ) ^ 2 ∣ Dnum x then W s x else 0))
        = ∑ d ∈ D_le s, ∑ x ∈ boxB, (ArithmeticFunction.moebius d : ℝ) *
            (if (x ∈ Ubase s ∧ x 0 * x 1 ≠ 0) ∧ (d : ℤ) ^ 2 ∣ Dnum x then W s x else 0) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          by_cases h1 : x ∈ Ubase s <;> by_cases h2 : x 0 * x 1 ≠ 0 <;>
            by_cases h3 : (d : ℤ) ^ 2 ∣ Dnum x <;> simp [h1, h2, h3]
      _ = ∑ x ∈ boxB, ∑ d ∈ D_le s, (ArithmeticFunction.moebius d : ℝ) *
            (if (x ∈ Ubase s ∧ x 0 * x 1 ≠ 0) ∧ (d : ℤ) ^ 2 ∣ Dnum x then W s x else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ boxB,
            if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 then
              (∑ d ∈ D_le_x s x, (ArithmeticFunction.moebius d : ℝ)) * W s x
            else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact sum_mul_ite_and (D_le s) (fun d => (ArithmeticFunction.moebius d : ℝ))
            (x ∈ Ubase s ∧ x 0 * x 1 ≠ 0) (fun d : ℕ => (d : ℤ) ^ 2 ∣ Dnum x) _ (W s x)
  -- Rewrite Sfund over boxB
  have hSfund_eq : Sfund X T η =
      (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ x ∈ boxB,
        if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 then
          (if IsFundValid x (s : ℤ) then (1 : ℝ) else 0) * W s x
        else 0 := by
    unfold Sfund
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    rw [htsum_eq_boxB hs (fun x => IsFundValid x (s : ℤ)) _
      (fun _ hx => (isFundValid_imp_mem_Ubase_and_ne hs1 hx).1)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hv : IsFundValid x (s : ℤ)
    · have hbase := isFundValid_imp_mem_Ubase_and_ne hs1 hv
      simp [hv, hbase]
    · simp [hv]
  -- Rewrite Emid by swapping sums over d and x
  have hEmid_eq : Emid X T D₁ η =
      ∑ s ∈ S_s, ∑ x ∈ boxB,
        if x ∈ Ubase s then
          (∑ d ∈ D_mid_x s x, (ArithmeticFunction.moebius d : ℝ) ^ 2) * W s x
        else 0 := by
    unfold Emid
    refine Finset.sum_congr rfl fun s hs => ?_
    calc (∑ d ∈ D_mid s, (ArithmeticFunction.moebius d : ℝ) ^ 2 *
          (∑' x : Fin 4 → ℤ,
            if x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x then
              archWeight X T s η (fun i => (x i : ℝ))
            else 0))
        = ∑ d ∈ D_mid s, ∑ x ∈ boxB, (ArithmeticFunction.moebius d : ℝ) ^ 2 *
            (if x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x then W s x else 0) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [htsum_eq_boxB hs (fun x => x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x) _
            (fun _ hx => hx.1), Finset.mul_sum]
      _ = ∑ x ∈ boxB, ∑ d ∈ D_mid s, (ArithmeticFunction.moebius d : ℝ) ^ 2 *
            (if x ∈ Ubase s ∧ (d : ℤ) ^ 2 ∣ Dnum x then W s x else 0) :=
          Finset.sum_comm
      _ = ∑ x ∈ boxB,
            if x ∈ Ubase s then
              (∑ d ∈ D_mid_x s x, (ArithmeticFunction.moebius d : ℝ) ^ 2) * W s x
            else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact sum_mul_ite_and (D_mid s)
            (fun d => (ArithmeticFunction.moebius d : ℝ) ^ 2)
            (x ∈ Ubase s) (fun d : ℕ => (d : ℤ) ^ 2 ∣ Dnum x) _ (W s x)
  -- Rewrite Elarge over boxB
  have hElarge_eq : Elarge X T D₁ η =
      (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ x ∈ boxB,
        if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
            sqFactorBelow (Dnat s x) s D₁ = 1 ∧ 1 < sqFactorAbove (Dnat s x) s D₁ then
          W s x
        else 0 := by
    unfold Elarge
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    exact htsum_eq_boxB hs
      (fun x => x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
        sqFactorBelow (Dnat s x) s D₁ = 1 ∧ 1 < sqFactorAbove (Dnat s x) s D₁) _
      (fun _ hx => hx.1)
  -- Pointwise bound on each (s, x) term in |Sfund - SMob_nondeg|
  have hpt : ∀ s ∈ S_s, ∀ x ∈ boxB,
      |if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 then
        ((if IsFundValid x (s : ℤ) then (1 : ℝ) else 0) -
          ∑ d ∈ D_le_x s x, (ArithmeticFunction.moebius d : ℝ)) * W s x
      else 0| ≤
      (C_tau * (2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ)) *
        (if x ∈ Ubase s then
          (∑ d ∈ D_mid_x s x, (ArithmeticFunction.moebius d : ℝ) ^ 2) * W s x
        else 0) +
      (if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
          sqFactorBelow (Dnat s x) s D₁ = 1 ∧ 1 < sqFactorAbove (Dnat s x) s D₁ then
        W s x
      else 0) := by
    intro s hs x _
    have hrhs1_nonneg : 0 ≤ (C_tau * (2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ)) *
        (if x ∈ Ubase s then
          (∑ d ∈ D_mid_x s x, (ArithmeticFunction.moebius d : ℝ) ^ 2) * W s x
        else 0) := by
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact mul_nonneg (Finset.sum_nonneg fun d _ => sq_nonneg _) (hW_nonneg s x)
      · exact le_rfl
    have hrhs2_nonneg : 0 ≤
        (if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
            sqFactorBelow (Dnat s x) s D₁ = 1 ∧ 1 < sqFactorAbove (Dnat s x) s D₁ then
          W s x
        else 0) := by
      split_ifs
      · exact hW_nonneg s x
      · exact le_rfl
    by_cases hcond : x ∈ Ubase s ∧ x 0 * x 1 ≠ 0
    · by_cases hW0 : W s x = 0
      · simp only [hW0, mul_zero, ite_self, abs_zero, add_zero, le_refl]
      · rcases hcond with ⟨hx_base, hv⟩
        have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
        have hs2 : (s : ℝ) < 2 * T := Nat.lt_ceil.mp (Finset.mem_Ico.mp hs).2
        have hW_pos : 0 < W s x := lt_of_le_of_ne (hW_nonneg s x) (Ne.symm hW0)
        obtain ⟨y, z, r, D_int, u₁, u₂, w₁, w₂,
          hy, hz, _, hD_syz, _, _, _, _,
          hD_num, _, hD_le2X, hD_gt4, _, _, _, hdvd_int,
          _, hy1, hz1, _⟩ :=
          hsp.2 η s x hη_bnd hη_zero hs1 hs2 hx_base hW_pos
        let D : ℕ := Dnat s x
        have hs_ne : (s : ℚ) ^ 6 ≠ 0 := by positivity
        have hDnum_eq : Dnum x = D_int * (s : ℤ) ^ 6 := by
          apply Int.cast_injective (α := ℚ)
          rw [eq_div_iff hs_ne] at hD_num
          push_cast
          exact hD_num.symm
        have hdiv_eq : Dnum x / (s : ℤ) ^ 6 = D_int := by
          rw [hDnum_eq]
          exact Int.mul_ediv_cancel D_int (by positivity)
        have hD_cast : (D : ℤ) = D_int := by
          dsimp only [D, Dnat]
          rw [hdiv_eq]
          exact Int.toNat_of_nonneg (by omega)
        have hD_nat_gt4 : 4 < D := by omega
        have hD_nat_ge1 : 1 ≤ D := by omega
        have hD_real_le : (D : ℝ) ≤ 2 * X := by
          have : (D : ℝ) = (D_int : ℝ) := by exact_mod_cast hD_cast
          linarith
        have hD_syz_nat : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ) := by
          have : (D : ℚ) = (D_int : ℚ) := by exact_mod_cast hD_cast
          rw [this, hD_syz]
        have hy_pos : 0 < syzygyY (fun i => (x i : ℚ)) (s : ℚ) := by
          rw [← hy]; exact_mod_cast (show 0 < y by omega)
        have hz_pos : 0 < syzygyZ (fun i => (x i : ℚ)) (s : ℚ) := by
          rw [← hz]; exact_mod_cast (show 0 < z by omega)
        have hdvd_nat : ∀ d : ℕ, Nat.Coprime d (2 * s) →
            ((d : ℤ) ^ 2 ∣ Dnum x ↔ d ^ 2 ∣ D) := by
          intro d hd
          have hgcd : Int.gcd (d : ℤ) (2 * (s : ℤ)) = 1 := by
            have h2s : (2 * (s : ℤ)) = ((2 * s : ℕ) : ℤ) := by push_cast; rfl
            rw [h2s, Int.gcd_natCast_natCast]
            exact hd
          rw [hdvd_int (d : ℤ) hgcd, ← hD_cast]
          have hdsq : ((d : ℤ) ^ 2) = ((d ^ 2 : ℕ) : ℤ) := by push_cast; rfl
          rw [hdsq, Int.natCast_dvd_natCast]
        have hvalid_iff := isFundValid_iff_sqFactor_prod_eq_one hs1 hx_base hv D D₁
          hD_nat_gt4 hy_pos hz_pos hD_syz_nat hdvd_nat
        have hSle_iff : ∀ d : ℕ, d ∈ D_le_x s x ↔
            d ∈ Finset.Icc 1 ⌊D₁⌋₊ ∧ Nat.Coprime d (2 * s) ∧ d ^ 2 ∣ D := by
          intro d
          simp only [D_le_x, D_le, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hmem, hcop⟩, hd⟩
            exact ⟨hmem, hcop, (hdvd_nat d hcop).mp hd⟩
          · rintro ⟨hmem, hcop, hd⟩
            exact ⟨⟨hmem, hcop⟩, (hdvd_nat d hcop).mpr hd⟩
        have hSmid_iff : ∀ d : ℕ, d ∈ D_mid_x s x ↔
            d ∈ Finset.Ioc ⌊D₁⌋₊ ⌊D₁ ^ 2⌋₊ ∧ Nat.Coprime d (2 * s) ∧ d ^ 2 ∣ D := by
          intro d
          simp only [D_mid_x, D_mid, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hmem, hcop⟩, hd⟩
            exact ⟨hmem, hcop, (hdvd_nat d hcop).mp hd⟩
          · rintro ⟨hmem, hcop, hd⟩
            exact ⟨⟨hmem, hcop⟩, (hdvd_nat d hcop).mpr hd⟩
        have hmob := mobius_truncation_real D s D₁ hD_nat_ge1 hs1 hD₁_ge1
          (D_le_x s x) (D_mid_x s x)
          hSle_iff hSmid_iff (IsFundValid x (s : ℤ)) hvalid_iff
        have htau_D : ((Nat.divisors D).card : ℝ) ≤
            C_tau * (2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ) := by
          calc ((Nat.divisors D).card : ℝ)
              ≤ C_tau * (D : ℝ) ^ (1 / 1000 : ℝ) := hC_tau D hD_nat_ge1
            _ ≤ C_tau * (2 * X) ^ (1 / 1000 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg D) hD_real_le (by norm_num))
                  (by linarith)
            _ = C_tau * (2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ) := by
                rw [Real.mul_rpow (by norm_num) (le_of_lt hX_pos)]; ring
        have hmid_sum_nonneg : 0 ≤
            ∑ d ∈ D_mid_x s x, (ArithmeticFunction.moebius d : ℝ) ^ 2 :=
          Finset.sum_nonneg fun d _ => sq_nonneg _
        have habs_diff :
            |(if IsFundValid x (s : ℤ) then (1 : ℝ) else 0) -
              ∑ d ∈ D_le_x s x, (ArithmeticFunction.moebius d : ℝ)| ≤
            (C_tau * (2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ)) *
              (∑ d ∈ D_mid_x s x, (ArithmeticFunction.moebius d : ℝ) ^ 2) +
            (if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℝ) else 0) :=
          le_trans hmob (add_le_add (mul_le_mul_of_nonneg_right htau_D hmid_sum_nonneg) le_rfl)
        rw [if_pos ⟨hx_base, hv⟩, abs_mul, abs_of_nonneg (hW_nonneg s x), if_pos hx_base]
        have hlarge_ite :
            (if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℝ) else 0) * W s x =
            if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
                sqFactorBelow (Dnat s x) s D₁ = 1 ∧ 1 < sqFactorAbove (Dnat s x) s D₁ then
              W s x
            else 0 := by
          dsimp only [D]
          by_cases hR : sqFactorBelow (Dnat s x) s D₁ = 1 ∧ 1 < sqFactorAbove (Dnat s x) s D₁
          · simp [hx_base, hv, hR]
          · simp [hx_base, hv, hR]
        calc |(if IsFundValid x (s : ℤ) then (1 : ℝ) else 0) -
                ∑ d ∈ D_le_x s x, (ArithmeticFunction.moebius d : ℝ)| * W s x
            ≤ ((C_tau * (2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ)) *
                (∑ d ∈ D_mid_x s x, (ArithmeticFunction.moebius d : ℝ) ^ 2) +
              (if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℝ) else 0)) *
                W s x :=
              mul_le_mul_of_nonneg_right habs_diff (hW_nonneg s x)
          _ = (C_tau * (2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ)) *
                ((∑ d ∈ D_mid_x s x, (ArithmeticFunction.moebius d : ℝ) ^ 2) * W s x) +
              (if sqFactorBelow D s D₁ = 1 ∧ 1 < sqFactorAbove D s D₁ then (1 : ℝ) else 0) *
                W s x := by ring
          _ = _ := by rw [hlarge_ite]
    · rw [if_neg hcond, abs_zero]
      exact add_nonneg hrhs1_nonneg hrhs2_nonneg
  -- Sum the pointwise bound to bound |SMob_nondeg - Sfund X T η|
  have hnondeg_bound : |SMob_nondeg - Sfund X T η| ≤
      C_mid * (X ^ (1 / 1000 : ℝ) * Emid X T D₁ η) + Elarge X T D₁ η := by
    rw [abs_sub_comm]
    have hdiff_eq : Sfund X T η - SMob_nondeg =
        (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ x ∈ boxB,
          if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 then
            ((if IsFundValid x (s : ℤ) then (1 : ℝ) else 0) -
              ∑ d ∈ D_le_x s x, (ArithmeticFunction.moebius d : ℝ)) * W s x
          else 0 := by
      rw [hSfund_eq, hSMob_nondeg_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hcond : x ∈ Ubase s ∧ x 0 * x 1 ≠ 0
      · rw [if_pos hcond, if_pos hcond, if_pos hcond]; ring
      · rw [if_neg hcond, if_neg hcond, if_neg hcond, sub_zero]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ s ∈ S_s, ∑ x ∈ boxB,
            if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 then
              ((if IsFundValid x (s : ℤ) then (1 : ℝ) else 0) -
                ∑ d ∈ D_le_x s x, (ArithmeticFunction.moebius d : ℝ)) * W s x
            else 0|
        ≤ (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ x ∈ boxB,
            |if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 then
              ((if IsFundValid x (s : ℤ) then (1 : ℝ) else 0) -
                ∑ d ∈ D_le_x s x, (ArithmeticFunction.moebius d : ℝ)) * W s x
            else 0| := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (1 / 2 : ℝ) * ∑ s ∈ S_s, ∑ x ∈ boxB,
            ((C_tau * (2 : ℝ) ^ (1 / 1000 : ℝ) * X ^ (1 / 1000 : ℝ)) *
              (if x ∈ Ubase s then
                (∑ d ∈ D_mid_x s x, (ArithmeticFunction.moebius d : ℝ) ^ 2) * W s x
              else 0) +
            (if x ∈ Ubase s ∧ x 0 * x 1 ≠ 0 ∧
                sqFactorBelow (Dnat s x) s D₁ = 1 ∧ 1 < sqFactorAbove (Dnat s x) s D₁ then
              W s x
            else 0)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun x hx => hpt s hs x hx
      _ = C_mid * (X ^ (1 / 1000 : ℝ) * Emid X T D₁ η) + Elarge X T D₁ η := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hEmid_eq, hElarge_eq]
          dsimp only [C_mid]
          ring
  -- Nonnegativity of the three error terms
  have hterm1_nonneg : 0 ≤ X ^ (76 / 100 : ℝ) := Real.rpow_nonneg (le_of_lt hX_pos) _
  have hEmid_nonneg : 0 ≤ Emid X T D₁ η := by
    rw [hEmid_eq]
    refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact mul_nonneg (Finset.sum_nonneg fun d _ => sq_nonneg _) (hW_nonneg s x)
    · exact le_rfl
  have hterm2_nonneg : 0 ≤ X ^ (1 / 1000 : ℝ) * Emid X T D₁ η :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt hX_pos) _) hEmid_nonneg
  have hElarge_nonneg : 0 ≤ Elarge X T D₁ η := by
    rw [hElarge_eq]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun x _ => ?_)
    split_ifs
    · exact hW_nonneg s x
    · exact le_rfl
  -- Combine degenerate and nondegenerate bounds
  set C : ℝ := max C_deg (max C_mid 1)
  have hC1 : C_deg ≤ C := le_max_left _ _
  have hC2 : C_mid ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC3 : 1 ≤ C := le_max_of_le_right (le_max_right _ _)
  calc |SMob X T D₁ η - Sfund X T η|
      = |SMob_deg + (SMob_nondeg - Sfund X T η)| := by rw [hSMob_split, add_sub_assoc]
    _ ≤ |SMob_deg| + |SMob_nondeg - Sfund X T η| := abs_add_le _ _
    _ ≤ C_deg * X ^ (76 / 100 : ℝ) +
          (C_mid * (X ^ (1 / 1000 : ℝ) * Emid X T D₁ η) + Elarge X T D₁ η) :=
        add_le_add hdeg_bound hnondeg_bound
    _ ≤ C * X ^ (76 / 100 : ℝ) +
          (C * (X ^ (1 / 1000 : ℝ) * Emid X T D₁ η) + C * Elarge X T D₁ η) :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 hterm1_nonneg)
          (add_le_add (mul_le_mul_of_nonneg_right hC2 hterm2_nonneg)
            (le_mul_of_one_le_left hElarge_nonneg hC3))
    _ = C * (X ^ (76 / 100 : ℝ) +
          X ^ (1 / 1000 : ℝ) * Emid X T D₁ η +
          Elarge X T D₁ η) := by ring

end Cl3DhN2Lattice
end
