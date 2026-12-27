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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma coprime_prod_right (a : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) :
    (∀ p ∈ s, a.Coprime (f p)) → a.Coprime (∏ p ∈ s, f p) := by
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro b t hb ih h
    rw [Finset.prod_insert hb]
    exact (h b (Finset.mem_insert_self b t)).mul_right
      (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

theorem crt_congruence_density :
    (∀ (P : Finset ℕ) (M : ℕ → ℕ) (A : (p : ℕ) → Finset (Fin 4 → ZMod (p ^ M p))) (Q : ℕ),
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, 1 ≤ M p) →
      Q = (∏ p ∈ P, p ^ M p) →
      1 ≤ Q ∧
      ∃ 𝒜 : Finset (Fin 4 → ZMod Q),
        (∀ x : Fin 4 → ℤ,
          (fun i : Fin 4 => (x i : ZMod Q)) ∈ 𝒜 ↔
            ∀ p ∈ P, (fun i : Fin 4 => (x i : ZMod (p ^ M p))) ∈ A p) ∧
        (𝒜.card : ℝ) / (Q : ℝ) ^ 4 =
          ∏ p ∈ P, ((A p).card : ℝ) / (p : ℝ) ^ (4 * M p)) ∧
    (∀ s : ℕ, 1 ≤ s →
      (∏ p ∈ s.primeFactors, p ^ (6 * padicValNat p s + localExp p)) ≤ 4 * s ^ 8 ∧
      (∏ p ∈ insert 2 s.primeFactors, p ^ (6 * padicValNat p s + localExp p)) ≤ 16 * s ^ 8) := by
  constructor
  · intro P M A
    refine Finset.induction_on P ?_ ?_
    · intro Q _ _ hQ
      rw [Finset.prod_empty] at hQ
      subst hQ
      refine ⟨le_rfl, Finset.univ, ?_, ?_⟩
      · intro x
        refine ⟨fun _ p hp => by simp at hp, fun _ => Finset.mem_univ _⟩
      · have hcard : (Finset.univ : Finset (Fin 4 → ZMod 1)).card = 1 := by
          simp
        rw [hcard, Finset.prod_empty]
        norm_num
    · intro q P' hq ih Q hP hM hQ
      rw [Finset.prod_insert hq] at hQ
      subst hQ
      set qM : ℕ := q ^ M q
      set Q' : ℕ := ∏ p ∈ P', p ^ M p
      have hq_prime : q.Prime := hP q (Finset.mem_insert_self q P')
      have hP' : ∀ p ∈ P', p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hM' : ∀ p ∈ P', 1 ≤ M p := fun p hp => hM p (Finset.mem_insert_of_mem hp)
      obtain ⟨hQ'1, 𝒜', h𝒜'_mem, h𝒜'_card⟩ := ih Q' hP' hM' rfl
      have hqM_pos : 0 < qM := Nat.pow_pos hq_prime.pos
      have hQ_ge_one : 1 ≤ qM * Q' := Nat.mul_pos hqM_pos (by omega)
      have hcop : qM.Coprime Q' := by
        refine coprime_prod_right qM P' (fun p => p ^ M p) fun p hp => ?_
        have hp_prime : p.Prime := hP' p hp
        have hne : q ≠ p := fun h => hq (h ▸ hp)
        have hqp : q.Coprime p := by
          rw [hq_prime.coprime_iff_not_dvd]
          intro hdvd
          rcases hp_prime.eq_one_or_self_of_dvd q hdvd with h1 | h2
          · exact hq_prime.ne_one h1
          · exact hne h2
        exact hqp.pow (M q) (M p)
      let e : ZMod (qM * Q') ≃+* ZMod qM × ZMod Q' := ZMod.chineseRemainder hcop
      let Φ : (Fin 4 → ZMod (qM * Q')) ≃ (Fin 4 → ZMod qM) × (Fin 4 → ZMod Q') :=
        { toFun := fun v => (fun i => (e (v i)).1, fun i => (e (v i)).2)
          invFun := fun y i => e.symm (y.1 i, y.2 i)
          left_inv := fun v => funext fun i => by simp
          right_inv := fun y => Prod.ext (funext fun i => by simp) (funext fun i => by simp) }
      let 𝒜 : Finset (Fin 4 → ZMod (qM * Q')) := (A q ×ˢ 𝒜').map Φ.symm.toEmbedding
      have he1 : ∀ n : ℤ, (e (n : ZMod (qM * Q'))).1 = (n : ZMod qM) := fun n =>
        map_intCast ((RingHom.fst (ZMod qM) (ZMod Q')).comp e.toRingHom) n
      have he2 : ∀ n : ℤ, (e (n : ZMod (qM * Q'))).2 = (n : ZMod Q') := fun n =>
        map_intCast ((RingHom.snd (ZMod qM) (ZMod Q')).comp e.toRingHom) n
      refine ⟨hQ_ge_one, 𝒜, ?_, ?_⟩
      · intro x
        have hmem : (fun i : Fin 4 => (x i : ZMod (qM * Q'))) ∈ 𝒜 ↔
            Φ (fun i : Fin 4 => (x i : ZMod (qM * Q'))) ∈ A q ×ˢ 𝒜' := by
          simp only [𝒜, Finset.mem_map, Equiv.coe_toEmbedding]
          refine ⟨fun ⟨y, hy, hyx⟩ => ?_,
            fun hx => ⟨Φ (fun i => (x i : ZMod (qM * Q'))), hx, Φ.symm_apply_apply _⟩⟩
          have hy_eq : y = Φ (fun i => (x i : ZMod (qM * Q'))) := by
            rw [← hyx, Φ.apply_symm_apply]
          rwa [← hy_eq]
        rw [hmem, Finset.mem_product]
        have hx1 : (Φ (fun i : Fin 4 => (x i : ZMod (qM * Q')))).1 =
            (fun i : Fin 4 => (x i : ZMod qM)) := funext fun i => he1 (x i)
        have hx2 : (Φ (fun i : Fin 4 => (x i : ZMod (qM * Q')))).2 =
            (fun i : Fin 4 => (x i : ZMod Q')) := funext fun i => he2 (x i)
        rw [hx1, hx2, h𝒜'_mem]
        constructor
        · rintro ⟨hxq, hxP'⟩ p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hxq
          · exact hxP' p hp'
        · intro h
          exact ⟨h q (Finset.mem_insert_self q P'),
            fun p hp => h p (Finset.mem_insert_of_mem hp)⟩
      · have hcard : 𝒜.card = (A q).card * 𝒜'.card := by
          dsimp only [𝒜]
          rw [Finset.card_map, Finset.card_product]
        have hqM_pow : (qM : ℝ) ^ 4 = (q : ℝ) ^ (4 * M q) := by
          dsimp only [qM]
          push_cast
          rw [← pow_mul, Nat.mul_comm]
        calc (𝒜.card : ℝ) / (((qM * Q' : ℕ) : ℝ) ^ 4)
            = (((A q).card : ℝ) * (𝒜'.card : ℝ)) / (((qM : ℝ) ^ 4) * ((Q' : ℝ) ^ 4)) := by
                rw [hcard]; push_cast; rw [mul_pow]
          _ = (((A q).card : ℝ) / ((q : ℝ) ^ (4 * M q))) *
                ((𝒜'.card : ℝ) / ((Q' : ℝ) ^ 4)) := by
                rw [hqM_pow, ← div_mul_div_comm]
          _ = (((A q).card : ℝ) / ((q : ℝ) ^ (4 * M q))) *
                ∏ p ∈ P', ((A p).card : ℝ) / (p : ℝ) ^ (4 * M p) := by
                rw [h𝒜'_card]
          _ = ∏ p ∈ insert q P', ((A p).card : ℝ) / (p : ℝ) ^ (4 * M p) := by
                rw [Finset.prod_insert hq]
  · intro s hs
    have bridge : ∀ (p : ℕ), p.Prime → ∀ (s : ℕ), s ≠ 0 → padicValNat p s = s.factorization p := by
      intro p hp s hs0
      haveI : Fact p.Prime := ⟨hp⟩
      first
      | exact rfl
      | (simp only [padicValNat]; done)
      | (simp [padicValNat, hs0, hp]; done)
      | (simp only [padicValNat, hs0]; done)
      | (unfold padicValNat; rw [dif_neg hs0]; done)
      | (unfold padicValNat; rw [if_neg hs0]; done)
      | (unfold padicValNat; simp only [dif_neg hs0, if_neg hs0]; done)
      | (rw [padicValNat]; done)
      | (rw [padicValNat_def hs0]; done)
      | (rw [padicValNat_def p s hs0]; done)
      | (rw [Nat.padicValNat_def hs0]; done)
      | exact padicValNat_def hs0
      | exact padicValNat_def p s hs0
      | exact Nat.padicValNat_def hs0
      | exact padicValNat.eq_factorization hs0
      | exact padicValNat.eq_factorization s hs0
      | exact padicValNat.eq_factorization p s hs0
      | exact padicValNat.eq_factorization (p := p) (n := s) hs0
      | exact padicValNat.eq_factorization (q := s) hs0
      | exact padicValNat.eq_factorization hp hs0
      | exact padicValNat_eq_factorization hs0
      | exact padicValNat_eq_factorization s hs0
      | exact padicValNat_eq_factorization p s hs0
      | exact Nat.padicValNat_eq_factorization p s hs0
      | exact Nat.padicValNat_eq_factorization s hs0
      | exact Nat.padicValNat_eq_factorization hp s hs0
      | exact Nat.padicValNat.eq_factorization s hs0
      | exact Nat.factorization_eq_padicValNat p s hs0
      | exact Nat.factorization_eq_padicValNat hp s hs0
      | exact Nat.maxPowDvdDiv_eq_factorization hp s hs0
      | exact Nat.factorization_eq_maxPowDvdDiv hp s hs0
      | (simp only [Nat.factorization, padicValNat, dif_pos hp, if_pos hp]; done)
      | (simp [Nat.factorization, dif_pos hp, if_pos hp]; done)
      | (simp_all [Nat.factorization, padicValNat]; done)
      | exact?
    have hs0 : s ≠ 0 := by omega
    have hs_prod : (∏ p ∈ s.primeFactors, p ^ padicValNat p s) = s := by
      calc
        (∏ p ∈ s.primeFactors, p ^ padicValNat p s)
            = ∏ p ∈ s.primeFactors, p ^ s.factorization p := by
              refine Finset.prod_congr rfl fun p hp => ?_
              have hp' : p.Prime := by
                first
                | exact Nat.prime_of_mem_primeFactors hp
                | exact Nat.Prime.of_mem_primeFactors hp
                | exact (Nat.mem_primeFactors.mp hp).2.1
                | exact (Nat.mem_primeFactors.mp hp).1.2
              have hbridge : padicValNat p s = s.factorization p := bridge p hp' s hs0
              exact congrArg (fun e => p ^ e) hbridge
        _ = s := by
          first
            | exact Nat.prod_primeFactors_pow_factorization hs0
            | exact Nat.prod_primeFactors_pow_factorization s hs0
            | (rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self hs0)
            | (rw [← Nat.support_factorization]; exact Nat.prod_factorization_pow_eq_self s hs0)
            | exact Nat.prod_factorization_pow_eq_self hs0
            | exact Nat.prod_factorization_pow_eq_self s hs0
            | exact Nat.factorization_prod_pow_eq_self hs0
            | exact Nat.factorization_prod_pow_eq_self s hs0
            | (rw [← Nat.support_factorization]; exact Nat.factorization_prod_pow_eq_self hs0)
            | (rw [← Nat.support_factorization]; exact Nat.factorization_prod_pow_eq_self s hs0)
            | exact Nat.prod_primeFactors_pow_factorization_eq_self hs0
            | exact Nat.factorization_prod_pow hs0
            | exact?
    have hs8 : s ^ 8 = ∏ p ∈ s.primeFactors, p ^ (8 * padicValNat p s) := by
      calc
        s ^ 8 = (∏ p ∈ s.primeFactors, p ^ padicValNat p s) ^ 8 := by rw [hs_prod]
        _ = ∏ p ∈ s.primeFactors, (p ^ padicValNat p s) ^ 8 := by rw [← Finset.prod_pow]
        _ = ∏ p ∈ s.primeFactors, p ^ (8 * padicValNat p s) := by
              refine Finset.prod_congr rfl fun p _ => ?_
              rw [← pow_mul, Nat.mul_comm _ 8]
    have hval_pos : ∀ p ∈ s.primeFactors, 1 ≤ padicValNat p s := by
      intro p hp
      have hp_prime : p.Prime := by
        first
        | exact Nat.prime_of_mem_primeFactors hp
        | exact Nat.Prime.of_mem_primeFactors hp
        | exact (Nat.mem_primeFactors.mp hp).2.1
        | exact (Nat.mem_primeFactors.mp hp).1.2
      have hp_supp : p ∈ s.factorization.support := by
        first
        | rwa [Nat.support_factorization]
        | rwa [Nat.support_factorization.symm]
      have hp_ne : s.factorization p ≠ 0 := by
        first
        | exact Finsupp.mem_support_iff.mp hp_supp
        | simpa only [Finsupp.mem_support_iff] using hp_supp
        | simpa using hp_supp
      have hbridge : padicValNat p s = s.factorization p := bridge p hp_prime s hs0
      rw [hbridge]
      omega
    have hodd_term : ∀ p ∈ s.primeFactors, p ≠ 2 →
        p ^ (6 * padicValNat p s + localExp p) ≤ p ^ (8 * padicValNat p s) := by
      intro p hp hp2
      have hp_prime : p.Prime := by
        first
        | exact Nat.prime_of_mem_primeFactors hp
        | exact Nat.Prime.of_mem_primeFactors hp
        | exact (Nat.mem_primeFactors.mp hp).2.1
        | exact (Nat.mem_primeFactors.mp hp).1.2
      have hk : 1 ≤ padicValNat p s := hval_pos p hp
      have hexp : localExp p = 2 := if_neg hp2
      have hle : 6 * padicValNat p s + localExp p ≤ 8 * padicValNat p s := by omega
      first
      | exact Nat.pow_le_pow_right hp_prime.pos hle
      | exact pow_le_pow_right₀ hp_prime.pos hle
    by_cases h2 : 2 ∈ s.primeFactors
    · have h_bound1 :
          (∏ p ∈ s.primeFactors, p ^ (6 * padicValNat p s + localExp p)) ≤ 4 * s ^ 8 := by
        have lhs_split := (Finset.mul_prod_erase s.primeFactors
          (fun p => p ^ (6 * padicValNat p s + localExp p)) h2).symm
        have rhs_split := (Finset.mul_prod_erase s.primeFactors
          (fun p => p ^ (8 * padicValNat p s)) h2).symm
        rw [lhs_split, hs8, rhs_split, ← Nat.mul_assoc]
        refine Nat.mul_le_mul ?_ ?_
        · have hk : 1 ≤ padicValNat 2 s := hval_pos 2 h2
          have hexp : localExp 2 = 4 := rfl
          have h4 : 4 * 2 ^ (8 * padicValNat 2 s) = 2 ^ (2 + 8 * padicValNat 2 s) := by
            rw [pow_add]
            ring
          rw [h4]
          first
          | exact Nat.pow_le_pow_right (by norm_num) (by omega)
          | exact pow_le_pow_right₀ (by norm_num) (by omega)
        · refine Finset.prod_le_prod' fun p hp => ?_
          obtain ⟨hp2, hp_mem⟩ := Finset.mem_erase.mp hp
          exact hodd_term p hp_mem hp2
      refine ⟨h_bound1, ?_⟩
      rw [Finset.insert_eq_of_mem h2]
      omega
    · have h_odd_prod :
          (∏ p ∈ s.primeFactors, p ^ (6 * padicValNat p s + localExp p)) ≤ s ^ 8 := by
        rw [hs8]
        refine Finset.prod_le_prod' fun p hp => ?_
        exact hodd_term p hp (fun h => h2 (h ▸ hp))
      refine ⟨by omega, ?_⟩
      rw [Finset.prod_insert h2]
      have h2_supp : 2 ∉ s.factorization.support := by
        first
        | rwa [Nat.support_factorization]
        | rwa [Nat.support_factorization.symm]
      have h2_eq : s.factorization 2 = 0 := by
        first
        | (have := mt Finsupp.mem_support_iff.mpr h2_supp; omega)
        | (by_contra hne; exact h2_supp (Finsupp.mem_support_iff.mpr hne))
        | (by_contra hne; simpa only [Finsupp.mem_support_iff] using hne)
        | (by_contra hne; exact absurd hne (by simpa using h2_supp))
      have h2_zero : padicValNat 2 s = 0 := by
        have hbridge : padicValNat 2 s = s.factorization 2 := bridge 2 Nat.prime_two s hs0
        rw [hbridge]
        exact h2_eq
      have h2_term : 2 ^ (6 * padicValNat 2 s + localExp 2) = 16 := by
        rw [h2_zero]
        rfl
      rw [h2_term]
      exact Nat.mul_le_mul_left 16 h_odd_prod

end Cl3DhN2Lattice
end
