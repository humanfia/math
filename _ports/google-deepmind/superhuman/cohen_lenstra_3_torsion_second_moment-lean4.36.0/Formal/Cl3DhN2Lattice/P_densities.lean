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
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.L_zeta_moebius
import Formal.Cl3DhN2Lattice.L_local_order_membership
import Formal.Cl3DhN2Lattice.L_sigma_integral_red
import Formal.Cl3DhN2Lattice.L_Ip_inert
import Formal.Cl3DhN2Lattice.L_Ip_split_0
import Formal.Cl3DhN2Lattice.L_Ip_split_pos
import Formal.Cl3DhN2Lattice.L_Ip_ramified
import Formal.Cl3DhN2Lattice.D_syzygy

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma exists_mem_localFundDisc (p : ℕ) [Fact p.Prime] :
    ∃ D : PadicInt p, D ∈ localFundDisc p := by
  by_cases hp2 : p = 2
  · refine ⟨3, ?_⟩
    simp only [localFundDisc, hp2, ↓reduceIte, Set.mem_ofPred_eq]
    exact Or.inl ⟨0, by ring⟩
  · refine ⟨1, ?_⟩
    simp only [localFundDisc, hp2, ↓reduceIte, Set.mem_ofPred_eq]
    rintro ⟨x, hx⟩
    have hnorm : (1 : ℝ) = ((p : ℝ)⁻¹) ^ 2 * ‖x‖ := by
      have h := congr_arg norm hx
      simpa only [norm_one, norm_mul, norm_pow, PadicInt.norm_p] using h
    have hp : p.Prime := Fact.out
    have hp2_le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    have hpinv_le : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hp2_le
    have hx_le : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
    have hsq_le : ((p : ℝ)⁻¹) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    have hmul_le : ((p : ℝ)⁻¹) ^ 2 * ‖x‖ ≤ ((p : ℝ)⁻¹) ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hx_le
    linarith

private lemma totient_prime_pow_div {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k = 1 - (p : ℝ)⁻¹ := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Nat.totient_prime_pow hp (by omega : 0 < k)]
  have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpk, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one,
    mul_div_mul_left _ _ (pow_ne_zero _ hp_ne), sub_div, div_self hp_ne, one_div]

private lemma localIpENN_eq_of_mem_localFundDisc (p k : ℕ) [Fact p.Prime] (D : PadicInt p)
    (hD : D ∈ localFundDisc p) :
    localIpENN p k D =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k) := by
  have hp : p.Prime := Fact.out
  have hpart := (localOrder_mem_iff p D hD).2.2.1
  have hmem : D ∈ {D' : PadicInt p | IsLocalQuadInert p D'} ∪
      {D' : PadicInt p | IsLocalQuadSplit p D'} ∪
      {D' : PadicInt p | IsLocalQuadRamified p D'} := hpart ▸ hD
  rcases hmem with (hinert | hsplit) | hram
  · exact (Ip_inert_eq p k D hD hinert).1
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [(Ip_split_zero_eq p D hsplit).1]
      simp
    · rw [(Ip_split_pos_eq p k D hk hsplit).1]
      congr 1
      rw [mul_div_assoc, totient_prime_pow_div hp hk, mul_comm]
  · exact (Ip_ramified_eq p k D hram).1

private lemma totient_prod_prime_pow (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) (e : ℕ → ℕ) :
    Nat.totient (∏ p ∈ t, p ^ e p) = ∏ p ∈ t, Nat.totient (p ^ e p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp_not ih =>
    have hp : p.Prime := ht p (Finset.mem_insert_self p t)
    have ht' : ∀ q ∈ t, q.Prime := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, ← ih ht']
    apply Nat.totient_mul
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hq_prime : q.Prime := ht' q hq
    have hne : p ≠ q := fun h => hp_not (h ▸ hq)
    exact ((Nat.coprime_primes hp hq_prime).mpr hne).pow _ _

theorem sigmaLocal_eq :
    (∀ (p k : ℕ) [Fact p.Prime],
      sigmaLocal p k =
        (1 - 1 / (p : ℝ) ^ 2) ^ 2 * ((Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ (6 * k))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      sigmaLocal p 0 = (1 - 1 / (p : ℝ) ^ 2) ^ 2) ∧
    (∀ (p k : ℕ) [Fact p.Prime], 1 ≤ k →
      sigmaLocal p k =
        (1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (5 * k)) ∧
    (∀ s : ℕ, 1 ≤ s →
      HasProd (fun p : Nat.Primes => @sigmaLocal p.1 (padicValNat p.1 s) ⟨p.2⟩)
        ((36 / Real.pi ^ 4) * ((Nat.totient s : ℝ) / (s : ℝ) ^ 6))) ∧
    (∀ s : ℕ, 1 ≤ s →
      sigmaGlobal s = (36 / Real.pi ^ 4) * ((Nat.totient s : ℝ) / (s : ℝ) ^ 6)) := by
  have h1 : ∀ (p k : ℕ) [Fact p.Prime],
      sigmaLocal p k =
        (1 - 1 / (p : ℝ) ^ 2) ^ 2 * ((Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ (6 * k)) := by
    intro p k _
    have hp : p.Prime := Fact.out
    obtain ⟨D₀, hD₀⟩ := exists_mem_localFundDisc p
    obtain ⟨hpart, _, _, _, _, hopen_i, _, hopen_s, _, hopen_r, hmeas_eq⟩ :=
      (localOrder_mem_iff p D₀ hD₀).2.2
    have hD_meas : MeasurableSet (localFundDisc p) := by
      rw [hpart]
      exact ((hopen_i.union hopen_s).union hopen_r).measurableSet
    change localCpENN p * padicMeas p (localFundDisc p) = 1 - ((p : ENNReal) ^ 2)⁻¹ at hmeas_eq
    set c : ℝ := (1 - (p : ℝ)⁻¹ ^ 2) * (Nat.totient (p ^ k) : ℝ) / (p : ℝ) ^ k
    have hvalid : padicMeasPi p 4 (localValidSetPow p k) =
        ((p : ENNReal) ^ (5 * k))⁻¹ * (1 - ((p : ENNReal) ^ 2)⁻¹) * ENNReal.ofReal c := by
      rw [(sigmaLocal_eq_integral_Ip p k).1]
      have hlint :
          MeasureTheory.lintegral ((padicMeas p).restrict (localFundDisc p))
              (fun D : PadicInt p => localIpENN p k D) =
            ENNReal.ofReal c * padicMeas p (localFundDisc p) := by
        rw [MeasureTheory.lintegral_congr_ae
              ((MeasureTheory.ae_restrict_mem hD_meas).mono
                (fun D hD => localIpENN_eq_of_mem_localFundDisc p k D hD)),
            MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ]
      rw [hlint]
      calc ((p : ENNReal) ^ (5 * k))⁻¹ * localCpENN p *
              (ENNReal.ofReal c * padicMeas p (localFundDisc p))
          = ((p : ENNReal) ^ (5 * k))⁻¹ * (localCpENN p * padicMeas p (localFundDisc p)) *
              ENNReal.ofReal c := by ring
        _ = ((p : ENNReal) ^ (5 * k))⁻¹ * (1 - ((p : ENNReal) ^ 2)⁻¹) * ENNReal.ofReal c := by
              rw [hmeas_eq]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hsub_nonneg : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ ^ 2 := by
      have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      have hsq : (p : ℝ)⁻¹ ^ 2 ≤ 1 := by
        nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)]
      linarith
    have hc_nonneg : 0 ≤ c := by
      dsimp only [c]
      positivity
    have hpinv_sq_le : ((p : ENNReal) ^ 2)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one, sq]
      have hp1_enn : (1 : ENNReal) ≤ (p : ENNReal) := by exact_mod_cast hp.one_le
      simpa using mul_le_mul' hp1_enn hp1_enn
    rw [sigmaLocal, hvalid, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_sub_of_le hpinv_sq_le ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hc_nonneg]
    dsimp only [c]
    have h6 : (p : ℝ) ^ (6 * k) = (p : ℝ) ^ (5 * k) * (p : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    simp only [h6, inv_pow, div_eq_mul_inv, mul_inv]
    ring
  have h2 : ∀ (p : ℕ) [Fact p.Prime],
      sigmaLocal p 0 = (1 - 1 / (p : ℝ) ^ 2) ^ 2 := by
    intro p _
    rw [h1 p 0]
    simp
  have h3 : ∀ (p k : ℕ) [Fact p.Prime], 1 ≤ k →
      sigmaLocal p k =
        (1 - 1 / (p : ℝ) ^ 2) ^ 2 * (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (5 * k) := by
    intro p k _ hk
    have hp : p.Prime := Fact.out
    rw [h1 p k]
    have h6 : (p : ℝ) ^ (6 * k) = (p : ℝ) ^ k * (p : ℝ) ^ (5 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [h6, ← div_div, totient_prime_pow_div hp hk, ← one_div]
    ring
  have h4 : ∀ s : ℕ, 1 ≤ s →
      HasProd (fun p : Nat.Primes => @sigmaLocal p.1 (padicValNat p.1 s) ⟨p.2⟩)
        ((36 / Real.pi ^ 4) * ((Nat.totient s : ℝ) / (s : ℝ) ^ 6)) := by
    intro s hs
    have hs_ne : s ≠ 0 := by omega
    have hEuler :
        HasProd (fun p : Nat.Primes => 1 - 1 / (p.1 : ℝ) ^ 2) (6 / Real.pi ^ 2) :=
      hasSum_moebius_div_sq.2.2.1
    have hf :
        HasProd (fun p : Nat.Primes => (1 - 1 / (p.1 : ℝ) ^ 2) ^ 2) (36 / Real.pi ^ 4) := by
      have hmul := hEuler.mul hEuler
      have hfun :
          (fun p : Nat.Primes => (1 - 1 / (p.1 : ℝ) ^ 2) * (1 - 1 / (p.1 : ℝ) ^ 2)) =
            (fun p : Nat.Primes => (1 - 1 / (p.1 : ℝ) ^ 2) ^ 2) :=
        funext fun p => (sq _).symm
      have hval : (6 / Real.pi ^ 2) * (6 / Real.pi ^ 2) = 36 / Real.pi ^ 4 := by ring
      rwa [hfun, hval] at hmul
    let emb : {q : ℕ // q ∈ s.primeFactors} ↪ Nat.Primes :=
      ⟨fun q => ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩,
       fun _ _ h => Subtype.ext (congr_arg (fun r : Nat.Primes => r.1) h)⟩
    let S : Finset Nat.Primes := s.primeFactors.attach.map emb
    let g : Nat.Primes → ℝ := fun p =>
      (Nat.totient (p.1 ^ padicValNat p.1 s) : ℝ) / (p.1 : ℝ) ^ (6 * padicValNat p.1 s)
    have hg_one : ∀ p : Nat.Primes, p ∉ S → g p = 1 := by
      intro p hpS
      have hndvd : ¬ p.1 ∣ s := by
        intro hdvd
        apply hpS
        exact Finset.mem_map.mpr
          ⟨⟨p.1, Nat.mem_primeFactors.mpr ⟨p.2, hdvd, hs_ne⟩⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩
      have hval : padicValNat p.1 s = 0 := by
        have h := multiplicity_eq_zero_of_not_dvd hndvd
        simpa [padicValNat, Nat.factorization_def s p.2] using h
      simp [g, hval]
    have hprod_s : ∏ p ∈ s.primeFactors, p ^ padicValNat p s = s := by
      calc ∏ p ∈ s.primeFactors, p ^ padicValNat p s
          = ∏ p ∈ s.factorization.support, p ^ s.factorization p := by
              rw [Nat.support_factorization]
              refine Finset.prod_congr rfl fun p hp => ?_
              have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
              simp only [Nat.padicValNat_def, Nat.factorization_def s hpprime, hpprime]
        _ = s := Nat.prod_factorization_pow_eq_self hs_ne
    have hprod_phi :
        ∏ p ∈ s.primeFactors, Nat.totient (p ^ padicValNat p s) = Nat.totient s := by
      rw [← totient_prod_prime_pow s.primeFactors
            (fun _ h => Nat.prime_of_mem_primeFactors h) (fun p => padicValNat p s),
          hprod_s]
    have hprod_g_val : ∏ p ∈ S, g p = (Nat.totient s : ℝ) / (s : ℝ) ^ 6 := by
      rw [Finset.prod_map]
      change ∏ q ∈ s.primeFactors.attach,
          ((Nat.totient (q.1 ^ padicValNat q.1 s) : ℝ) / (q.1 : ℝ) ^ (6 * padicValNat q.1 s)) =
        (Nat.totient s : ℝ) / (s : ℝ) ^ 6
      rw [Finset.prod_attach s.primeFactors (fun p =>
            (Nat.totient (p ^ padicValNat p s) : ℝ) / (p : ℝ) ^ (6 * padicValNat p s)),
          Finset.prod_div_distrib]
      congr 1
      · rw [← Nat.cast_prod, hprod_phi]
      · calc ∏ p ∈ s.primeFactors, (p : ℝ) ^ (6 * padicValNat p s)
            = ∏ p ∈ s.primeFactors, ((p ^ padicValNat p s : ℕ) : ℝ) ^ 6 := by
                refine Finset.prod_congr rfl fun p _ => ?_
                rw [Nat.cast_pow, ← pow_mul, mul_comm]
          _ = (∏ p ∈ s.primeFactors, ((p ^ padicValNat p s : ℕ) : ℝ)) ^ 6 := by
                rw [← Finset.prod_pow]
          _ = (s : ℝ) ^ 6 := by
                rw [← Nat.cast_prod, hprod_s]
    have hprod_g : HasProd g ((Nat.totient s : ℝ) / (s : ℝ) ^ 6) := by
      rw [← hprod_g_val, HasProd]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop S] with T hST
      exact Finset.prod_subset hST fun p _ hp => hg_one p hp
    have heq : (fun p : Nat.Primes => @sigmaLocal p.1 (padicValNat p.1 s) ⟨p.2⟩) =
        (fun p : Nat.Primes => (1 - 1 / (p.1 : ℝ) ^ 2) ^ 2 * g p) :=
      funext fun p => @h1 p.1 (padicValNat p.1 s) ⟨p.2⟩
    rw [heq]
    exact hf.mul hprod_g
  have h5 : ∀ s : ℕ, 1 ≤ s →
      sigmaGlobal s = (36 / Real.pi ^ 4) * ((Nat.totient s : ℝ) / (s : ℝ) ^ 6) :=
    fun s hs => (h4 s hs).tprod_eq
  exact ⟨h1, h2, h3, h4, h5⟩

end Cl3DhN2Lattice
end
