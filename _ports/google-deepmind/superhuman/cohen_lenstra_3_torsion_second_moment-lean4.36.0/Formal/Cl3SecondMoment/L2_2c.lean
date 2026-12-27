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

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma card_int_finset_le_of_dvd_sub (A : Finset ℤ) (X : ℝ) (m : ℕ)
    (hX : 0 ≤ X) (hm : 0 < m)
    (hbound : ∀ x ∈ A, |(x : ℝ)| ≤ X)
    (hdvd : ∀ x ∈ A, ∀ y ∈ A, (m : ℤ) ∣ (x - y)) :
    (A.card : ℝ) ≤ 2 * X / (m : ℝ) + 1 := by
  by_cases hne : A.Nonempty
  · let xmin : ℤ := A.min' hne
    let xmax : ℤ := A.max' hne
    have hmin_mem : xmin ∈ A := A.min'_mem hne
    have hmax_mem : xmax ∈ A := A.max'_mem hne
    let M : ℕ := (xmax - xmin).toNat / m
    have hcard : A.card ≤ M + 1 := by
      calc A.card
          ≤ (Finset.range (M + 1)).card := by
            refine Finset.card_le_card_of_injOn (fun x => (x - xmin).toNat / m) ?_ ?_
            · intro x hx
              rw [Finset.mem_coe] at hx ⊢
              rw [Finset.mem_range]
              have hle : x ≤ xmax := A.le_max' x hx
              have hsub_le : (x - xmin).toNat ≤ (xmax - xmin).toNat :=
                Int.toNat_le_toNat (by omega)
              exact Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)
            · intro x hx y hy hxy
              rw [Finset.mem_coe] at hx hy
              dsimp only at hxy
              have hxmin_le_x : xmin ≤ x := A.min'_le x hx
              have hxmin_le_y : xmin ≤ y := A.min'_le y hy
              have hdx : m ∣ (x - xmin).toNat := by
                have h1 := hdvd x hx xmin hmin_mem
                rw [Int.natCast_dvd] at h1
                have h2 : (x - xmin).natAbs = (x - xmin).toNat := by omega
                rwa [← h2]
              have hdy : m ∣ (y - xmin).toNat := by
                have h1 := hdvd y hy xmin hmin_mem
                rw [Int.natCast_dvd] at h1
                have h2 : (y - xmin).natAbs = (y - xmin).toNat := by omega
                rwa [← h2]
              have heq_toNat : (x - xmin).toNat = (y - xmin).toNat := by
                rw [← Nat.mul_div_cancel' hdx, ← Nat.mul_div_cancel' hdy, hxy]
              omega
        _ = M + 1 := Finset.card_range (M + 1)
    have hmin_abs : |(xmin : ℝ)| ≤ X := hbound xmin hmin_mem
    have hmax_abs : |(xmax : ℝ)| ≤ X := hbound xmax hmax_mem
    have hxmin_le_xmax : xmin ≤ xmax := A.min'_le xmax hmax_mem
    have hdiff_le : ((xmax - xmin).toNat : ℝ) ≤ 2 * X := by
      have hcast : ((xmax - xmin).toNat : ℝ) = (xmax : ℝ) - (xmin : ℝ) := by
        have h1 : ((xmax - xmin).toNat : ℤ) = xmax - xmin := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      rw [hcast]
      linarith [(abs_le.mp hmin_abs).1, (abs_le.mp hmax_abs).2]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hM_le : (M : ℝ) ≤ 2 * X / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hmul : (M : ℝ) * (m : ℝ) = ((m * M : ℕ) : ℝ) := by push_cast; ring
      rw [hmul]
      have hnat : m * M ≤ (xmax - xmin).toNat := Nat.mul_div_le (xmax - xmin).toNat m
      exact le_trans (Nat.cast_le.mpr hnat) hdiff_le
    have hcard_real : (A.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private lemma card_int_finset_le_of_linear_cong (A : Finset ℤ) (X : ℝ) (m I a : ℕ)
    (hX : 0 ≤ X) (hm : 0 < m) (hcop : Nat.Coprime m I)
    (hbound : ∀ x ∈ A, |(x : ℝ)| ≤ X)
    (hcong : ∀ x ∈ A, (m : ℤ) ∣ (I : ℤ) * x + (a : ℤ)) :
    (A.card : ℝ) ≤ 2 * X / (m : ℝ) + 1 := by
  refine card_int_finset_le_of_dvd_sub A X m hX hm hbound ?_
  intro x hx y hy
  have h1 := hcong x hx
  have h2 := hcong y hy
  have hsub : (m : ℤ) ∣ (I : ℤ) * (x - y) := by
    have : (I : ℤ) * (x - y) = ((I : ℤ) * x + (a : ℤ)) - ((I : ℤ) * y + (a : ℤ)) := by ring
    rw [this]
    exact dvd_sub h1 h2
  rw [Int.natCast_dvd] at hsub ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hsub
  exact hcop.dvd_of_dvd_mul_left hsub

private lemma card_int_finset_le_of_zmod_image (A : Finset ℤ) (X : ℝ) (m : ℕ)
    (hX : 0 ≤ X) (hm : 0 < m)
    (hbound : ∀ x ∈ A, |(x : ℝ)| ≤ X) :
    (A.card : ℝ) ≤ ((A.image (fun x : ℤ => (x : ZMod m))).card : ℝ) * (2 * X / (m : ℝ) + 1) := by
  have hpart :
      A.card = ∑ r ∈ A.image (fun x : ℤ => (x : ZMod m)),
        (A.filter (fun x : ℤ => (x : ZMod m) = r)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun x : ℤ => (x : ZMod m))
      (s := A) (t := A.image (fun x : ℤ => (x : ZMod m)))
      (fun x hx => Finset.mem_image_of_mem _ hx))
  rw [hpart, Nat.cast_sum]
  calc ∑ r ∈ A.image (fun x : ℤ => (x : ZMod m)),
        ((A.filter (fun x : ℤ => (x : ZMod m) = r)).card : ℝ)
      ≤ ∑ _r ∈ A.image (fun x : ℤ => (x : ZMod m)), (2 * X / (m : ℝ) + 1) := by
        refine Finset.sum_le_sum ?_
        intro r _
        refine card_int_finset_le_of_dvd_sub _ X m hX hm ?_ ?_
        · intro x hx
          exact hbound x (Finset.mem_filter.mp hx).1
        · intro x hx y hy
          have hxr : (x : ZMod m) = r := (Finset.mem_filter.mp hx).2
          have hyr : (y : ZMod m) = r := (Finset.mem_filter.mp hy).2
          have hsub : ((x - y : ℤ) : ZMod m) = 0 := by
            push_cast
            rw [hxr, hyr, sub_self]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) m).mp hsub
    _ = ((A.image (fun x : ℤ => (x : ZMod m))).card : ℝ) * (2 * X / (m : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma squarefree_minFac_decomp (m : ℕ) (hm : 1 < m) (hsq : Squarefree m) :
    let p := m.minFac
    let m' := m / p
    p.Prime ∧ m = p * m' ∧ 0 < m' ∧ m' < m ∧ ¬ p ∣ m' ∧ Nat.Coprime p m' ∧
      Squarefree m' ∧ m.primeFactors = insert p m'.primeFactors ∧ p ∉ m'.primeFactors := by
  intro p m'
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ m := Nat.minFac_dvd m
  have hmul : m = p * m' := (Nat.mul_div_cancel' hpdvd).symm
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
  have hm'_lt : m' < m := Nat.div_lt_self (by omega) hp.one_lt
  have hndvd : ¬ p ∣ m' := by
    intro h
    have hpp : p * p ∣ m := by
      rw [hmul]
      exact Nat.mul_dvd_mul_left p h
    exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
  have hcop : Nat.Coprime p m' := (hp.coprime_iff_not_dvd).mpr hndvd
  have hsq' : Squarefree m' := hsq.squarefree_of_dvd (by rw [hmul]; exact dvd_mul_left m' p)
  have hpf : m.primeFactors = insert p m'.primeFactors := by
    conv_lhs => rw [hmul]
    rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
    simp
  have hnotmem : p ∉ m'.primeFactors := by
    intro hmem
    exact hndvd (Nat.dvd_of_mem_primeFactors hmem)
  exact ⟨hp, hmul, hm'_pos, hm'_lt, hndvd, hcop, hsq', hpf, hnotmem⟩

private lemma prod_primeFactors_eq_of_squarefree :
    ∀ m : ℕ, 0 < m → Squarefree m → ∏ p ∈ m.primeFactors, p = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hsq
    by_cases hm1 : m = 1
    · subst hm1
      simp
    · have hm_gt : 1 < m := by omega
      obtain ⟨_, hmul, hm'_pos, hm'_lt, _, _, hsq', hpf, hnotmem⟩ :=
        squarefree_minFac_decomp m hm_gt hsq
      rw [hpf, Finset.prod_insert hnotmem, ih (m / m.minFac) hm'_lt hm'_pos hsq']
      exact hmul.symm

private lemma card_zmod_image_le_six_pow :
    ∀ m : ℕ, 0 < m → Squarefree m →
      ∀ (A : Finset ℤ),
        (∀ p ∈ m.primeFactors, (A.image (fun x : ℤ => (x : ZMod p))).card ≤ 6) →
        (A.image (fun x : ℤ => (x : ZMod m))).card ≤ 6 ^ smallOmega m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hsq A hlocal
    by_cases hm1 : m = 1
    · subst hm1
      have hcard : (A.image (fun x : ℤ => (x : ZMod 1))).card ≤ 1 := by
        calc (A.image (fun x : ℤ => (x : ZMod 1))).card
            ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_le_univ _
          _ = 1 := by simp
      simpa [smallOmega] using hcard
    · have hm_gt : 1 < m := by omega
      obtain ⟨_, hmul, hm'_pos, hm'_lt, _, hcop, hsq', hpf, hnotmem⟩ :=
        squarefree_minFac_decomp m hm_gt hsq
      set p := m.minFac
      set m' := m / p
      have homega : smallOmega m = smallOmega m' + 1 := by
        simp only [smallOmega, hpf, Finset.card_insert_of_notMem hnotmem]
      have hpm : p ∣ m := by rw [hmul]; exact dvd_mul_right p m'
      have hm'm : m' ∣ m := by rw [hmul]; exact dvd_mul_left m' p
      let f : ZMod m → ZMod p × ZMod m' :=
        fun z => (ZMod.castHom hpm (ZMod p) z, ZMod.castHom hm'm (ZMod m') z)
      have hle_prod :
          (A.image (fun x : ℤ => (x : ZMod m))).card ≤
            ((A.image (fun x : ℤ => (x : ZMod p))) ×ˢ
              (A.image (fun x : ℤ => (x : ZMod m')))).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro z hz
          rw [Finset.mem_coe] at hz ⊢
          rcases Finset.mem_image.mp hz with ⟨x, hxA, rfl⟩
          rw [Finset.mem_product]
          refine ⟨?_, ?_⟩
          · dsimp only [f]
            rw [map_intCast]
            exact Finset.mem_image_of_mem _ hxA
          · dsimp only [f]
            rw [map_intCast]
            exact Finset.mem_image_of_mem _ hxA
        · intro z₁ hz₁ z₂ hz₂ hfz
          rw [Finset.mem_coe] at hz₁ hz₂
          rcases Finset.mem_image.mp hz₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hz₂ with ⟨x₂, _, rfl⟩
          have h1 : (x₁ : ZMod p) = (x₂ : ZMod p) := by
            have := congr_arg Prod.fst hfz
            dsimp only [f] at this
            simpa [map_intCast] using this
          have h2 : (x₁ : ZMod m') = (x₂ : ZMod m') := by
            have := congr_arg Prod.snd hfz
            dsimp only [f] at this
            simpa [map_intCast] using this
          have hd1 : (p : ℤ) ∣ (x₁ - x₂) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x₁ - x₂) p).mp
            push_cast
            rw [h1, sub_self]
          have hd2 : (m' : ℤ) ∣ (x₁ - x₂) := by
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x₁ - x₂) m').mp
            push_cast
            rw [h2, sub_self]
          rw [Int.natCast_dvd] at hd1 hd2
          have hdm : m ∣ (x₁ - x₂).natAbs := by
            rw [hmul]
            exact hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
          have hdmz : (m : ℤ) ∣ (x₁ - x₂) := Int.natCast_dvd.mpr hdm
          have hsub0 : ((x₁ - x₂ : ℤ) : ZMod m) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd (x₁ - x₂) m).mpr hdmz
          push_cast at hsub0
          exact sub_eq_zero.mp hsub0
      rw [Finset.card_product] at hle_prod
      have hp_bound : (A.image (fun x : ℤ => (x : ZMod p))).card ≤ 6 :=
        hlocal p (by rw [hpf]; exact Finset.mem_insert_self p m'.primeFactors)
      have hm'_bound : (A.image (fun x : ℤ => (x : ZMod m'))).card ≤ 6 ^ smallOmega m' := by
        refine ih m' hm'_lt hm'_pos hsq' A ?_
        intro q hq
        exact hlocal q (by rw [hpf]; exact Finset.mem_insert_of_mem hq)
      calc (A.image (fun x : ℤ => (x : ZMod m))).card
          ≤ 6 * 6 ^ smallOmega m' := le_trans hle_prod (Nat.mul_le_mul hp_bound hm'_bound)
        _ = 6 ^ (smallOmega m' + 1) := by ring
        _ = 6 ^ smallOmega m := by rw [homega]

private lemma sum_divisors_six_pow_smallOmega :
    ∀ m : ℕ, 0 < m → Squarefree m →
      ∑ d ∈ m.divisors, (6 : ℝ) ^ smallOmega d = (7 : ℝ) ^ smallOmega m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hsq
    by_cases hm1 : m = 1
    · subst hm1
      simp [smallOmega]
    · have hm_gt : 1 < m := by omega
      obtain ⟨hp, hmul, hm'_pos, hm'_lt, hndvd, _, hsq', hpf, hnotmem⟩ :=
        squarefree_minFac_decomp m hm_gt hsq
      set p := m.minFac
      set m' := m / p
      have homega : smallOmega m = smallOmega m' + 1 := by
        simp only [smallOmega, hpf, Finset.card_insert_of_notMem hnotmem]
      have hdiv_eq : m.divisors = m'.divisors ∪ m'.divisors.image (p * ·) := by
        ext k
        simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hk, _⟩
          by_cases hpk : p ∣ k
          · right
            rcases hpk with ⟨j, rfl⟩
            refine ⟨j, ⟨?_, by omega⟩, rfl⟩
            rw [hmul] at hk
            exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hk
          · left
            refine ⟨?_, by omega⟩
            rw [hmul] at hk
            exact ((hp.coprime_iff_not_dvd.mpr hpk).symm).dvd_of_dvd_mul_left hk
        · rintro (⟨hk, _⟩ | ⟨j, ⟨hj, _⟩, rfl⟩)
          · exact ⟨by rw [hmul]; exact dvd_mul_of_dvd_right hk p, by omega⟩
          · exact ⟨by rw [hmul]; exact Nat.mul_dvd_mul_left p hj, by omega⟩
      have hdisj : Disjoint m'.divisors (m'.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rcases Finset.mem_image.mp hk2 with ⟨j, _, rfl⟩
        have hkm' : p * j ∣ m' := (Nat.mem_divisors.mp hk1).1
        exact hndvd (dvd_trans (dvd_mul_right p j) hkm')
      rw [hdiv_eq, Finset.sum_union hdisj]
      rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp.pos hab)]
      have hterm :
          ∑ j ∈ m'.divisors, (6 : ℝ) ^ smallOmega (p * j) =
            6 * ∑ j ∈ m'.divisors, (6 : ℝ) ^ smallOmega j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjdvd : j ∣ m' := (Nat.mem_divisors.mp hj).1
        have hj0 : j ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hjdvd hm'_pos)
        have hpj : ¬ p ∣ j := fun h => hndvd (dvd_trans h hjdvd)
        have hpfj : (p * j).primeFactors = insert p j.primeFactors := by
          rw [Nat.primeFactors_mul hp.ne_zero hj0, hp.primeFactors]
          simp
        have hpnot : p ∉ j.primeFactors := fun h => hpj (Nat.dvd_of_mem_primeFactors h)
        have hom : smallOmega (p * j) = smallOmega j + 1 := by
          simp only [smallOmega, hpfj, Finset.card_insert_of_notMem hpnot]
        rw [hom, pow_succ']
      rw [hterm, ih m' hm'_lt hm'_pos hsq', homega, pow_succ']
      ring

private lemma sum_divisors_six_pow_smallOmega_div (m : ℕ) (hm : 0 < m) (hsq : Squarefree m) :
    ∑ d₂ ∈ m.divisors, (6 : ℝ) ^ smallOmega (m / d₂) = (7 : ℝ) ^ smallOmega m := by
  rw [← sum_divisors_six_pow_smallOmega m hm hsq]
  refine Finset.sum_bij (fun d₂ _ => m / d₂) ?_ ?_ ?_ ?_
  · intro d₂ hd₂
    rw [Nat.mem_divisors] at hd₂ ⊢
    exact ⟨Nat.div_dvd_of_dvd hd₂.1, hd₂.2⟩
  · intro a ha b hb hab
    have had : a ∣ m := (Nat.mem_divisors.mp ha).1
    have hbd : b ∣ m := (Nat.mem_divisors.mp hb).1
    have h1 : m / (m / a) = a := Nat.div_div_self had (by omega)
    have h2 : m / (m / b) = b := Nat.div_div_self hbd (by omega)
    rw [← h1, ← h2, hab]
  · intro d₁ hd₁
    have hd1d : d₁ ∣ m := (Nat.mem_divisors.mp hd₁).1
    refine ⟨m / d₁, ?_, Nat.div_div_self hd1d (by omega)⟩
    rw [Nat.mem_divisors]
    exact ⟨Nat.div_dvd_of_dvd hd1d, by omega⟩
  · intro _ _
    rfl

private lemma prod_primes_dvd_int (F : Finset ℕ) (z : ℤ)
    (hprime : ∀ p ∈ F, p.Prime)
    (hdvd : ∀ p ∈ F, (p : ℤ) ∣ z) :
    ((∏ p ∈ F, p : ℕ) : ℤ) ∣ z := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert p s hpnot ih =>
    rw [Finset.prod_insert hpnot]
    have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hs_dvd : ((∏ q ∈ s, q : ℕ) : ℤ) ∣ z :=
      ih hs_prime (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hp_dvd : (p : ℤ) ∣ z := hdvd p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [hp.coprime_iff_not_dvd]
      intro h
      rw [Prime.dvd_finsetProd_iff hp.prime] at h
      rcases h with ⟨q, hqs, hpq⟩
      have hq : q.Prime := hs_prime q hqs
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      subst this
      exact hpnot hqs
    rw [Int.natCast_dvd] at hp_dvd hs_dvd ⊢
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd

private lemma exists_subset_prod_between (P : Finset ℕ) (B : ℝ)
    (hB : 1 ≤ B)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ (p : ℝ) ≤ B)
    (hprod : B < ((∏ p ∈ P, p : ℕ) : ℝ)) :
    ∃ F ⊆ P, B < ((∏ p ∈ F, p : ℕ) : ℝ) ∧ ((∏ p ∈ F, p : ℕ) : ℝ) ≤ B ^ 2 := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.cast_one] at hprod
    linarith
  | insert p s hpnot ih =>
    by_cases hs : B < ((∏ q ∈ s, q : ℕ) : ℝ)
    · obtain ⟨F, hFs, hgt, hle⟩ := ih (fun q hq => hP q (Finset.mem_insert_of_mem hq)) hs
      exact ⟨F, Finset.Subset.trans hFs (Finset.subset_insert p s), hgt, hle⟩
    · refine ⟨insert p s, Finset.Subset.refl _, hprod, ?_⟩
      rw [Finset.prod_insert hpnot, Nat.cast_mul]
      have hp_le : (p : ℝ) ≤ B := (hP p (Finset.mem_insert_self p s)).2
      have hs_le : ((∏ q ∈ s, q : ℕ) : ℝ) ≤ B := not_lt.mp hs
      have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hs_nonneg : (0 : ℝ) ≤ ((∏ q ∈ s, q : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith

private def divPart (d I a₂ a₃ : ℕ) (c₂ c₃ : ℤ) : ℕ :=
  ∏ p ∈ d.primeFactors.filter
    (fun p => p ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))), p

private lemma divPart_dvd (d I a₂ a₃ : ℕ) (c₂ c₃ : ℤ) (hd : 0 < d) (hsq : Squarefree d) :
    divPart d I a₂ a₃ c₂ c₃ ∣ d := by
  unfold divPart
  conv_rhs => rw [← prod_primeFactors_eq_of_squarefree d hd hsq]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.filter_subset _ _)

private lemma divPart_dvd_left (d I a₂ a₃ : ℕ) (c₂ c₃ : ℤ) :
    (divPart d I a₂ a₃ c₂ c₃ : ℤ) ∣ (I : ℤ) * c₂ + (a₂ : ℤ) := by
  unfold divPart
  refine prod_primes_dvd_int _ _ ?_ ?_
  · intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  · intro p hp
    have hpg : p ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ)) :=
      (Finset.mem_filter.mp hp).2
    exact dvd_trans (Int.ofNat_dvd.mpr hpg) (Int.gcd_dvd_left _ _)

private lemma divPart_dvd_right (d I a₂ a₃ : ℕ) (c₂ c₃ : ℤ) :
    (divPart d I a₂ a₃ c₂ c₃ : ℤ) ∣ (I : ℤ) * c₃ + (a₃ : ℤ) := by
  unfold divPart
  refine prod_primes_dvd_int _ _ ?_ ?_
  · intro p hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  · intro p hp
    have hpg : p ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ)) :=
      (Finset.mem_filter.mp hp).2
    exact dvd_trans (Int.ofNat_dvd.mpr hpg) (Int.gcd_dvd_right _ _)

private lemma not_dvd_gcd_of_dvd_div_divPart (d I a₂ a₃ : ℕ) (c₂ c₃ : ℤ)
    (hd : 0 < d) (hsq : Squarefree d) (p : ℕ) (hp : p.Prime)
    (hpdvd : p ∣ d / divPart d I a₂ a₃ c₂ c₃) :
    ¬ (p ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) := by
  intro hpg
  have hd2_dvd : divPart d I a₂ a₃ c₂ c₃ ∣ d := divPart_dvd d I a₂ a₃ c₂ c₃ hd hsq
  have hp_dvd_d : p ∣ d := dvd_trans hpdvd (Nat.div_dvd_of_dvd hd2_dvd)
  have hp_mem : p ∈ d.primeFactors.filter
      (fun q => q ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) := by
    rw [Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hp_dvd_d, by omega⟩, hpg⟩
  have hp_dvd_d2 : p ∣ divPart d I a₂ a₃ c₂ c₃ := Finset.dvd_prod_of_mem _ hp_mem
  have hpp : p * p ∣ d := by
    rw [← Nat.div_mul_cancel hd2_dvd]
    exact Nat.mul_dvd_mul hpdvd hp_dvd_d2
  exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))

private lemma coprime_of_prime_ge_seven (m I : ℕ) (hI1 : 1 ≤ I) (hI6 : I ≤ 6)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ m → 7 ≤ p) :
    Nat.Coprime m I := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let p := (Nat.gcd m I).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpg : p ∣ Nat.gcd m I := Nat.minFac_dvd (Nat.gcd m I)
  have hpm : p ∣ m := dvd_trans hpg (Nat.gcd_dvd_left m I)
  have hpI : p ∣ I := dvd_trans hpg (Nat.gcd_dvd_right m I)
  have h7 : 7 ≤ p := hprimes p hp hpm
  have h6 : p ≤ I := Nat.le_of_dvd (by omega) hpI
  omega

private lemma crt_fiber_card_bound
    (Q d d₂ I a₂ a₃ : ℕ) (C₁ C₂ C₃ : ℝ)
    (hQ7 : 7 ≤ Q) (hQsq : Squarefree Q) (hQprimes : ∀ p : ℕ, p.Prime → p ∣ Q → 7 ≤ p)
    (hI1 : 1 ≤ I) (hI6 : I ≤ 6)
    (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (hC3 : 0 ≤ C₃)
    (hdQ : d ∣ Q) (hd2 : d₂ ∈ d.divisors)
    (S : Finset (ℤ × ℤ × ℤ))
    (hSbox : ∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃)
    (hScong : ∀ p : ℕ, p.Prime → p ∣ Q → ∀ c₂ c₃ : ℤ,
      ¬ (p ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) →
      ((S.filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
        (fun c => (c.1 : ZMod p))).card ≤ 6) :
    ((S.filter (fun c => divPart d I a₂ a₃ c.2.1 c.2.2 = d₂)).card : ℝ) ≤
      (6 : ℝ) ^ smallOmega (d / d₂) *
        (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) *
        (2 * C₂ / (d₂ : ℝ) + 1) *
        (2 * C₃ / (d₂ : ℝ) + 1) := by
  have hQpos : 0 < Q := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdQ hQpos
  have hd_sq : Squarefree d := hQsq.squarefree_of_dvd hdQ
  have hd2_dvd : d₂ ∣ d := (Nat.mem_divisors.mp hd2).1
  have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd2_dvd hd_pos
  have hd1_dvd : d / d₂ ∣ d := Nat.div_dvd_of_dvd hd2_dvd
  have hd1_pos : 0 < d / d₂ := Nat.pos_of_dvd_of_pos hd1_dvd hd_pos
  have hd1_sq : Squarefree (d / d₂) := hd_sq.squarefree_of_dvd hd1_dvd
  set Sd2 := S.filter (fun c => divPart d I a₂ a₃ c.2.1 c.2.2 = d₂)
  set Pd2 := Sd2.image (fun c => (c.2.1, c.2.2))
  have hpart :
      Sd2.card = ∑ u ∈ Pd2, (Sd2.filter (fun c => (c.2.1, c.2.2) = u)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := fun c : ℤ × ℤ × ℤ => (c.2.1, c.2.2))
      (s := Sd2) (t := Pd2)
      (fun c hc => Finset.mem_image_of_mem _ hc))
  have hfiber : ∀ u ∈ Pd2,
      ((Sd2.filter (fun c => (c.2.1, c.2.2) = u)).card : ℝ) ≤
        (6 : ℝ) ^ smallOmega (d / d₂) * (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨c₀, hc₀, hc₀_eq⟩
    have hc₀_d2 : divPart d I a₂ a₃ u.1 u.2 = d₂ := by
      have h1 := (Finset.mem_filter.mp hc₀).2
      have h2 : c₀.2.1 = u.1 := congr_arg Prod.fst hc₀_eq
      have h3 : c₀.2.2 = u.2 := congr_arg Prod.snd hc₀_eq
      rwa [← h2, ← h3]
    set S_u := S.filter (fun c => c.2.1 = u.1 ∧ c.2.2 = u.2)
    set A_u := S_u.image (fun c => c.1)
    have hcard_le : (Sd2.filter (fun c => (c.2.1, c.2.2) = u)).card ≤ A_u.card := by
      refine Finset.card_le_card_of_injOn (fun c => c.1) ?_ ?_
      · intro c hc
        rw [Finset.mem_coe] at hc ⊢
        rcases Finset.mem_filter.mp hc with ⟨hcSd2, hcu⟩
        have hcS : c ∈ S := (Finset.mem_filter.mp hcSd2).1
        have h1 : c.2.1 = u.1 := congr_arg Prod.fst hcu
        have h2 : c.2.2 = u.2 := congr_arg Prod.snd hcu
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hcS, h1, h2⟩)
      · intro x hx y hy hxy
        rw [Finset.mem_coe] at hx hy
        have hxu := (Finset.mem_filter.mp hx).2
        have hyu := (Finset.mem_filter.mp hy).2
        apply Prod.ext hxy
        exact Prod.ext (congr_arg Prod.fst (hxu.trans hyu.symm))
          (congr_arg Prod.snd (hxu.trans hyu.symm))
    have hA_bound : ∀ x ∈ A_u, |(x : ℝ)| ≤ C₁ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
      exact (hSbox c (Finset.mem_filter.mp hc).1).1
    have hA_zmod : (A_u.image (fun x : ℤ => (x : ZMod (d / d₂)))).card ≤ 6 ^ smallOmega (d / d₂) := by
      refine card_zmod_image_le_six_pow (d / d₂) hd1_pos hd1_sq A_u ?_
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_d1 : p ∣ d / d₂ := Nat.dvd_of_mem_primeFactors hp
      have hp_dvd_Q : p ∣ Q := dvd_trans hp_dvd_d1 (dvd_trans hd1_dvd hdQ)
      have hp_not_gcd : ¬ (p ∣ Int.gcd ((I : ℤ) * u.1 + (a₂ : ℤ)) ((I : ℤ) * u.2 + (a₃ : ℤ))) := by
        refine not_dvd_gcd_of_dvd_div_divPart d I a₂ a₃ u.1 u.2 hd_pos hd_sq p hp_prime ?_
        rwa [hc₀_d2]
      have himg : A_u.image (fun x : ℤ => (x : ZMod p)) =
          S_u.image (fun c => (c.1 : ZMod p)) := by
        simp only [A_u, Finset.image_image]
        rfl
      rw [himg]
      exact hScong p hp_prime hp_dvd_Q u.1 u.2 hp_not_gcd
    have hstep1 : (A_u.card : ℝ) ≤
        ((A_u.image (fun x : ℤ => (x : ZMod (d / d₂)))).card : ℝ) *
          (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) :=
      card_int_finset_le_of_zmod_image A_u C₁ (d / d₂) hC1 hd1_pos hA_bound
    have hstep2 : ((A_u.image (fun x : ℤ => (x : ZMod (d / d₂)))).card : ℝ) ≤
        (6 : ℝ) ^ smallOmega (d / d₂) := by exact_mod_cast hA_zmod
    have hpos_fac : 0 ≤ 2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1 := by positivity
    calc ((Sd2.filter (fun c => (c.2.1, c.2.2) = u)).card : ℝ)
        ≤ (A_u.card : ℝ) := Nat.cast_le.mpr hcard_le
      _ ≤ ((A_u.image (fun x : ℤ => (x : ZMod (d / d₂)))).card : ℝ) *
            (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) := hstep1
      _ ≤ (6 : ℝ) ^ smallOmega (d / d₂) * (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hstep2 hpos_fac
  have hSd2_le : (Sd2.card : ℝ) ≤
      (Pd2.card : ℝ) * ((6 : ℝ) ^ smallOmega (d / d₂) * (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1)) := by
    rw [hpart, Nat.cast_sum]
    calc ∑ u ∈ Pd2, ((Sd2.filter (fun c => (c.2.1, c.2.2) = u)).card : ℝ)
        ≤ ∑ _u ∈ Pd2, ((6 : ℝ) ^ smallOmega (d / d₂) * (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1)) :=
          Finset.sum_le_sum hfiber
      _ = (Pd2.card : ℝ) * ((6 : ℝ) ^ smallOmega (d / d₂) * (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hd2_cop : Nat.Coprime d₂ I := by
    refine coprime_of_prime_ge_seven d₂ I hI1 hI6 ?_
    intro p hp hpd2
    exact hQprimes p hp (dvd_trans hpd2 (dvd_trans hd2_dvd hdQ))
  have hPd2_sub : Pd2 ⊆ (Pd2.image Prod.fst) ×ˢ (Pd2.image Prod.snd) := by
    intro u hu
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem Prod.fst hu, Finset.mem_image_of_mem Prod.snd hu⟩
  have hPd2_card : Pd2.card ≤ (Pd2.image Prod.fst).card * (Pd2.image Prod.snd).card := by
    simpa [Finset.card_product] using Finset.card_le_card hPd2_sub
  have hB2 : ((Pd2.image Prod.fst).card : ℝ) ≤ 2 * C₂ / (d₂ : ℝ) + 1 := by
    refine card_int_finset_le_of_linear_cong _ C₂ d₂ I a₂ hC2 hd2_pos hd2_cop ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
      exact (hSbox c (Finset.mem_filter.mp hc).1).2.1
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
      have hcd2 : divPart d I a₂ a₃ c.2.1 c.2.2 = d₂ := (Finset.mem_filter.mp hc).2
      rw [← hcd2]
      exact divPart_dvd_left d I a₂ a₃ c.2.1 c.2.2
  have hB3 : ((Pd2.image Prod.snd).card : ℝ) ≤ 2 * C₃ / (d₂ : ℝ) + 1 := by
    refine card_int_finset_le_of_linear_cong _ C₃ d₂ I a₃ hC3 hd2_pos hd2_cop ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
      exact (hSbox c (Finset.mem_filter.mp hc).1).2.2
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
      have hcd2 : divPart d I a₂ a₃ c.2.1 c.2.2 = d₂ := (Finset.mem_filter.mp hc).2
      rw [← hcd2]
      exact divPart_dvd_right d I a₂ a₃ c.2.1 c.2.2
  have hPd2_real : (Pd2.card : ℝ) ≤ (2 * C₂ / (d₂ : ℝ) + 1) * (2 * C₃ / (d₂ : ℝ) + 1) := by
    calc (Pd2.card : ℝ)
        ≤ ((Pd2.image Prod.fst).card : ℝ) * ((Pd2.image Prod.snd).card : ℝ) := by
          exact_mod_cast hPd2_card
      _ ≤ (2 * C₂ / (d₂ : ℝ) + 1) * (2 * C₃ / (d₂ : ℝ) + 1) :=
          mul_le_mul hB2 hB3 (Nat.cast_nonneg _) (by positivity)
  have hfac_nonneg : 0 ≤ (6 : ℝ) ^ smallOmega (d / d₂) * (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) := by
    positivity
  calc (Sd2.card : ℝ)
      ≤ (Pd2.card : ℝ) * ((6 : ℝ) ^ smallOmega (d / d₂) * (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1)) := hSd2_le
    _ ≤ ((2 * C₂ / (d₂ : ℝ) + 1) * (2 * C₃ / (d₂ : ℝ) + 1)) *
          ((6 : ℝ) ^ smallOmega (d / d₂) * (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hPd2_real hfac_nonneg
    _ = (6 : ℝ) ^ smallOmega (d / d₂) *
          (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) *
          (2 * C₂ / (d₂ : ℝ) + 1) *
          (2 * C₃ / (d₂ : ℝ) + 1) := by ring

private lemma crt_total_card_bound
    (Q d I a₂ a₃ : ℕ) (C₁ C₂ C₃ : ℝ)
    (hQ7 : 7 ≤ Q) (hQsq : Squarefree Q) (hQprimes : ∀ p : ℕ, p.Prime → p ∣ Q → 7 ≤ p)
    (hI1 : 1 ≤ I) (hI6 : I ≤ 6)
    (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (hC3 : 0 ≤ C₃)
    (hdQ : d ∣ Q)
    (S : Finset (ℤ × ℤ × ℤ))
    (hSbox : ∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃)
    (hScong : ∀ p : ℕ, p.Prime → p ∣ Q → ∀ c₂ c₃ : ℤ,
      ¬ (p ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) →
      ((S.filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
        (fun c => (c.1 : ZMod p))).card ≤ 6) :
    (S.card : ℝ) ≤ ∑ d₂ ∈ d.divisors,
      (6 : ℝ) ^ smallOmega (d / d₂) *
        (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) *
        (2 * C₂ / (d₂ : ℝ) + 1) *
        (2 * C₃ / (d₂ : ℝ) + 1) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdQ (by omega)
  have hd_sq : Squarefree d := hQsq.squarefree_of_dvd hdQ
  have hpart :
      S.card = ∑ d₂ ∈ d.divisors,
        (S.filter (fun c => divPart d I a₂ a₃ c.2.1 c.2.2 = d₂)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro c _
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨divPart_dvd d I a₂ a₃ c.2.1 c.2.2 hd_pos hd_sq, by omega⟩
  rw [hpart, Nat.cast_sum]
  refine Finset.sum_le_sum ?_
  intro d₂ hd₂
  exact crt_fiber_card_bound Q d d₂ I a₂ a₃ C₁ C₂ C₃ hQ7 hQsq hQprimes hI1 hI6
    hC1 hC2 hC3 hdQ hd₂ S hSbox hScong

private lemma rpow_neg_quarter_eq_inv_sqrt_sqrt (x : ℝ) (hx : 0 ≤ x) :
    x ^ (-(1 / 4 : ℝ)) = (Real.sqrt (Real.sqrt x))⁻¹ := by
  rw [Real.rpow_neg hx]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

private lemma inv_sqrt_le_inv_sqrt_sqrt (x : ℝ) (hx : 1 ≤ x) :
    (Real.sqrt x)⁻¹ ≤ (Real.sqrt (Real.sqrt x))⁻¹ := by
  have hx_pos : 0 < x := by linarith
  have hq2_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hq4_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hq2_pos
  have hq4_ge1 : 1 ≤ Real.sqrt (Real.sqrt x) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  have hle : Real.sqrt (Real.sqrt x) ≤ Real.sqrt x := by
    have hsq : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (le_of_lt hq2_pos)
    nlinarith
  exact inv_anti₀ hq4_pos hle

private lemma caseA_bound (Q : ℕ) (C₁ C₂ C₃ : ℝ)
    (hQ7 : 7 ≤ Q) (hC2_ge : 2 ≤ C₂) (hC2_le : C₂ ≤ C₁) (hC3_ge : 0 ≤ C₃) (hC3_le : C₃ ≤ C₂)
    (hC2_lt : C₂ < Real.sqrt (Q : ℝ)) (hC1_lt : C₁ < 49 * (Q : ℝ))
    (S : Finset (ℤ × ℤ × ℤ))
    (hSbox : ∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃) :
    (S.card : ℝ) ≤ 891 * (Q : ℝ) ^ 2 := by
  have hQ_ge : (7 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ7
  have hQ_nn : (0 : ℝ) ≤ (Q : ℝ) := by linarith
  set q₂ : ℝ := Real.sqrt (Q : ℝ)
  have hq2_sq : q₂ ^ 2 = (Q : ℝ) := Real.sq_sqrt hQ_nn
  have hq2_gt1 : (1 : ℝ) < q₂ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  set S₁ := S.image (fun c => c.1)
  set S₂ := S.image (fun c => c.2.1)
  set S₃ := S.image (fun c => c.2.2)
  have hsub : S ⊆ S₁ ×ˢ (S₂ ×ˢ S₃) := by
    intro c hc
    rw [Finset.mem_product, Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hc,
      Finset.mem_image_of_mem _ hc, Finset.mem_image_of_mem _ hc⟩
  have hcard_prod : S.card ≤ S₁.card * (S₂.card * S₃.card) := by
    simpa [Finset.card_product] using Finset.card_le_card hsub
  have hS1 : (S₁.card : ℝ) ≤ 2 * C₁ + 1 := by
    have h := card_int_finset_le_of_dvd_sub S₁ C₁ 1 (by linarith) Nat.one_pos
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩; exact (hSbox c hc).1)
      (fun _ _ _ _ => one_dvd _)
    simpa using h
  have hS2 : (S₂.card : ℝ) ≤ 2 * C₂ + 1 := by
    have h := card_int_finset_le_of_dvd_sub S₂ C₂ 1 (by linarith) Nat.one_pos
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩; exact (hSbox c hc).2.1)
      (fun _ _ _ _ => one_dvd _)
    simpa using h
  have hS3 : (S₃.card : ℝ) ≤ 2 * C₃ + 1 := by
    have h := card_int_finset_le_of_dvd_sub S₃ C₃ 1 hC3_ge Nat.one_pos
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩; exact (hSbox c hc).2.2)
      (fun _ _ _ _ => one_dvd _)
    simpa using h
  have h1 : (S₁.card : ℝ) ≤ 99 * (Q : ℝ) := by linarith
  have h2 : (S₂.card : ℝ) ≤ 3 * q₂ := by linarith
  have h3 : (S₃.card : ℝ) ≤ 3 * q₂ := by linarith
  have h23 : (S₂.card : ℝ) * (S₃.card : ℝ) ≤ (3 * q₂) * (3 * q₂) :=
    mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)
  calc (S.card : ℝ)
      ≤ (S₁.card : ℝ) * ((S₂.card : ℝ) * (S₃.card : ℝ)) := by exact_mod_cast hcard_prod
    _ ≤ (99 * (Q : ℝ)) * ((3 * q₂) * (3 * q₂)) :=
        mul_le_mul h1 h23 (by positivity) (by positivity)
    _ = 891 * (Q : ℝ) * q₂ ^ 2 := by ring
    _ = 891 * (Q : ℝ) * (Q : ℝ) := by rw [hq2_sq]
    _ = 891 * (Q : ℝ) ^ 2 := by ring

private lemma caseB1_bound
    (Q I a₂ a₃ p : ℕ) (C₁ C₂ C₃ : ℝ)
    (hQ7 : 7 ≤ Q) (hQsq : Squarefree Q) (hQprimes : ∀ q : ℕ, q.Prime → q ∣ Q → 7 ≤ q)
    (hI1 : 1 ≤ I) (hI6 : I ≤ 6)
    (hC2_ge : 2 ≤ C₂) (hC2_le : C₂ ≤ C₁) (hC3_ge : 0 ≤ C₃) (hC3_le : C₃ ≤ C₂)
    (hB : Real.sqrt (Q : ℝ) ≤ C₂)
    (hp_mem : p ∈ Q.primeFactors) (hp_gt : C₂ < (p : ℝ))
    (S : Finset (ℤ × ℤ × ℤ))
    (hSbox : ∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃)
    (hScong : ∀ q : ℕ, q.Prime → q ∣ Q → ∀ c₂ c₃ : ℤ,
      ¬ (q ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) →
      ((S.filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
        (fun c => (c.1 : ZMod q))).card ≤ 6) :
    (S.card : ℝ) ≤
      135 * ((7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1)) := by
  have hQ_ge : (7 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ7
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hC2_nn : (0 : ℝ) ≤ C₂ := by linarith
  have hC1_nn : (0 : ℝ) ≤ C₁ := by linarith
  set q₂ : ℝ := Real.sqrt (Q : ℝ)
  have hq2_pos : 0 < q₂ := Real.sqrt_pos.mpr hQ_pos
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpQ : p ∣ Q := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hbound_p := crt_total_card_bound Q p I a₂ a₃ C₁ C₂ C₃ hQ7 hQsq hQprimes hI1 hI6
    hC1_nn hC2_nn hC3_ge hpQ S hSbox hScong
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm] at hbound_p
  have hdiv1 : p / 1 = p := Nat.div_one p
  have hdivp : p / p = 1 := Nat.div_self hp.pos
  have hom_p : smallOmega p = 1 := by simp [smallOmega, hp.primeFactors]
  have hom_1 : smallOmega 1 = 0 := by simp [smallOmega]
  rw [hdiv1, hdivp, hom_p, hom_1] at hbound_p
  simp only [pow_one, pow_zero, Nat.cast_one, div_one, one_mul] at hbound_p
  have hC1_fac : 2 * C₁ + 1 ≤ 3 * C₁ := by linarith
  have hC2_fac : 2 * C₂ + 1 ≤ 3 * C₂ := by linarith
  have hC3_fac : 2 * C₃ + 1 ≤ 2 * (C₃ + 1) := by linarith
  have hC2p_fac : 2 * C₂ / (p : ℝ) + 1 ≤ 3 := by
    have : C₂ / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (le_of_lt hp_gt)
    rw [mul_div_assoc]
    linarith
  have hC3p_fac : 2 * C₃ / (p : ℝ) + 1 ≤ 3 := by
    have : C₃ / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (le_of_lt (lt_of_le_of_lt hC3_le hp_gt))
    rw [mul_div_assoc]
    linarith
  have hterm1 :
      6 * (2 * C₁ / (p : ℝ) + 1) * (2 * C₂ + 1) * (2 * C₃ + 1) ≤
        108 * (q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) := by
    have hpinv : (p : ℝ)⁻¹ ≤ q₂⁻¹ := inv_anti₀ hq2_pos (le_of_lt (lt_of_le_of_lt hB hp_gt))
    have h1_le : (1 : ℝ) ≤ C₁ * q₂⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hq2_pos]
      linarith
    have hfac1 : 2 * C₁ / (p : ℝ) + 1 ≤ 3 * (C₁ * q₂⁻¹) := by
      rw [div_eq_mul_inv]
      have hmul : 2 * C₁ * (p : ℝ)⁻¹ ≤ 2 * C₁ * q₂⁻¹ :=
        mul_le_mul_of_nonneg_left hpinv (by positivity)
      have heq : 2 * C₁ * q₂⁻¹ = 2 * (C₁ * q₂⁻¹) := by ring
      linarith
    have hprod23 : (2 * C₂ + 1) * (2 * C₃ + 1) ≤ (3 * C₂) * (2 * (C₃ + 1)) :=
      mul_le_mul hC2_fac hC3_fac (by positivity) (by positivity)
    calc 6 * (2 * C₁ / (p : ℝ) + 1) * (2 * C₂ + 1) * (2 * C₃ + 1)
        = (6 * (2 * C₁ / (p : ℝ) + 1)) * ((2 * C₂ + 1) * (2 * C₃ + 1)) := by ring
      _ ≤ (6 * (3 * (C₁ * q₂⁻¹))) * ((3 * C₂) * (2 * (C₃ + 1))) :=
          mul_le_mul (by linarith) hprod23 (by positivity) (by positivity)
      _ = 108 * (q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) := by ring
  have hterm2 :
      (2 * C₁ + 1) * (2 * C₂ / (p : ℝ) + 1) * (2 * C₃ / (p : ℝ) + 1) ≤
        27 * (q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) := by
    have hprod23 : (2 * C₂ / (p : ℝ) + 1) * (2 * C₃ / (p : ℝ) + 1) ≤ 3 * 3 :=
      mul_le_mul hC2p_fac hC3p_fac (by positivity) (by norm_num)
    have h1 : (2 * C₁ + 1) * (2 * C₂ / (p : ℝ) + 1) * (2 * C₃ / (p : ℝ) + 1) ≤ 27 * C₁ := by
      calc (2 * C₁ + 1) * (2 * C₂ / (p : ℝ) + 1) * (2 * C₃ / (p : ℝ) + 1)
          = (2 * C₁ + 1) * ((2 * C₂ / (p : ℝ) + 1) * (2 * C₃ / (p : ℝ) + 1)) := by ring
        _ ≤ (3 * C₁) * (3 * 3) :=
            mul_le_mul hC1_fac hprod23 (by positivity) (by positivity)
        _ = 27 * C₁ := by ring
    have h2 : (1 : ℝ) ≤ q₂⁻¹ * C₂ * (C₃ + 1) := by
      have hqC2 : 1 ≤ q₂⁻¹ * C₂ := by
        rw [inv_mul_eq_div, one_le_div hq2_pos]
        exact hB
      have hC31 : (1 : ℝ) ≤ C₃ + 1 := by linarith
      nlinarith
    calc (2 * C₁ + 1) * (2 * C₂ / (p : ℝ) + 1) * (2 * C₃ / (p : ℝ) + 1)
        ≤ 27 * C₁ := h1
      _ = 27 * C₁ * 1 := by ring
      _ ≤ 27 * C₁ * (q₂⁻¹ * C₂ * (C₃ + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 27 * (q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) := by ring
  have hcomb : (S.card : ℝ) ≤ 135 * (q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) := by linarith
  have h7_ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ smallOmega Q := one_le_pow₀ (by norm_num)
  have hcoef : q₂⁻¹ ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [rpow_neg_quarter_eq_inv_sqrt_sqrt (Q : ℝ) (by linarith)]
    calc q₂⁻¹
        = 1 * q₂⁻¹ := by ring
      _ ≤ (7 : ℝ) ^ smallOmega Q * (Real.sqrt q₂)⁻¹ :=
          mul_le_mul h7_ge1 (inv_sqrt_le_inv_sqrt_sqrt (Q : ℝ) (by linarith))
            (by positivity) (by positivity)
  have hstep :
      q₂⁻¹ * C₁ * C₂ * (C₃ + 1) ≤
        (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1) := by
    calc q₂⁻¹ * C₁ * C₂ * (C₃ + 1)
        = q₂⁻¹ * (C₁ * C₂ * (C₃ + 1)) := by ring
      _ ≤ ((7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ))) * (C₁ * C₂ * (C₃ + 1)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1) := by ring
  linarith

private lemma caseB2_bound
    (Q I a₂ a₃ : ℕ) (C₁ C₂ C₃ : ℝ)
    (hQ7 : 7 ≤ Q) (hQsq : Squarefree Q) (hQprimes : ∀ q : ℕ, q.Prime → q ∣ Q → 7 ≤ q)
    (hI1 : 1 ≤ I) (hI6 : I ≤ 6)
    (hC2_ge : 2 ≤ C₂) (hC2_le : C₂ ≤ C₁) (hC3_ge : 0 ≤ C₃)
    (hB : Real.sqrt (Q : ℝ) ≤ C₂)
    (hsmallp : ∀ p ∈ Q.primeFactors, (p : ℝ) ≤ C₂)
    (S : Finset (ℤ × ℤ × ℤ))
    (hSbox : ∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃)
    (hScong : ∀ q : ℕ, q.Prime → q ∣ Q → ∀ c₂ c₃ : ℤ,
      ¬ (q ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) →
      ((S.filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
        (fun c => (c.1 : ZMod q))).card ≤ 6) :
    (S.card : ℝ) ≤
      18 * ((7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1)) := by
  have hQpos_nat : 0 < Q := by omega
  have hQ_ge : (7 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ7
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hC2_nn : (0 : ℝ) ≤ C₂ := by linarith
  have hC1_nn : (0 : ℝ) ≤ C₁ := by linarith
  set q₂ : ℝ := Real.sqrt (Q : ℝ)
  set q₄ : ℝ := Real.sqrt q₂
  have hq2_sq : q₂ ^ 2 = (Q : ℝ) := Real.sq_sqrt (le_of_lt hQ_pos)
  have hq2_pos : 0 < q₂ := Real.sqrt_pos.mpr hQ_pos
  have hq2_ge1 : (1 : ℝ) ≤ q₂ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hq4_sq : q₄ ^ 2 = q₂ := Real.sq_sqrt (le_of_lt hq2_pos)
  have hq4_pos : 0 < q₄ := Real.sqrt_pos.mpr hq2_pos
  have hq4_ge1 : (1 : ℝ) ≤ q₄ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq2_ge1
  have hex_d : ∃ d : ℕ, d ∣ Q ∧ q₄ ≤ (d : ℝ) ∧ (d : ℝ) ≤ C₂ := by
    by_cases hQle : (Q : ℝ) ≤ C₂
    · refine ⟨Q, dvd_refl Q, ?_, hQle⟩
      have h1 : q₄ ≤ q₂ := by nlinarith
      have h2 : q₂ ≤ (Q : ℝ) := by nlinarith
      linarith
    · push Not at hQle
      set B : ℝ := Real.sqrt C₂
      have hB_sq : B ^ 2 = C₂ := Real.sq_sqrt hC2_nn
      have hB_ge1 : (1 : ℝ) ≤ B := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have hq4_le_B : q₄ ≤ B := Real.sqrt_le_sqrt hB
      by_cases hbigp : ∃ p ∈ Q.primeFactors, B < (p : ℝ)
      · rcases hbigp with ⟨p, hp_mem, hp_gt⟩
        exact ⟨p, Nat.dvd_of_mem_primeFactors hp_mem, le_of_lt (lt_of_le_of_lt hq4_le_B hp_gt),
          hsmallp p hp_mem⟩
      · push Not at hbigp
        have hQprod : ((∏ p ∈ Q.primeFactors, p : ℕ) : ℝ) = (Q : ℝ) := by
          rw [prod_primeFactors_eq_of_squarefree Q hQpos_nat hQsq]
        have hB_lt_prod : B < ((∏ p ∈ Q.primeFactors, p : ℕ) : ℝ) := by
          rw [hQprod]
          have : B ≤ C₂ := by nlinarith
          linarith
        obtain ⟨F, hFsub, hFgt, hFle⟩ :=
          exists_subset_prod_between Q.primeFactors B hB_ge1
            (fun p hp => ⟨(Nat.prime_of_mem_primeFactors hp).one_le, hbigp p hp⟩)
            hB_lt_prod
        refine ⟨∏ p ∈ F, p, ?_, le_of_lt (lt_of_le_of_lt hq4_le_B hFgt), ?_⟩
        · rw [← prod_primeFactors_eq_of_squarefree Q hQpos_nat hQsq]
          exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hFsub
        · rwa [hB_sq] at hFle
  rcases hex_d with ⟨d, hdQ, hq4_le_d, hd_le_C2⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdQ hQpos_nat
  have hd_sq : Squarefree d := hQsq.squarefree_of_dvd hdQ
  have hcrt_d := crt_total_card_bound Q d I a₂ a₃ C₁ C₂ C₃ hQ7 hQsq hQprimes hI1 hI6
    hC1_nn hC2_nn hC3_ge hdQ S hSbox hScong
  have hterm_le : ∀ d₂ ∈ d.divisors,
      (6 : ℝ) ^ smallOmega (d / d₂) *
        (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) *
        (2 * C₂ / (d₂ : ℝ) + 1) *
        (2 * C₃ / (d₂ : ℝ) + 1) ≤
      (18 * C₁ * C₂ * (C₃ + 1) / (d : ℝ)) * (6 : ℝ) ^ smallOmega (d / d₂) := by
    intro d₂ hd₂
    have hd2_dvd : d₂ ∣ d := (Nat.mem_divisors.mp hd₂).1
    have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd2_dvd hd_pos
    have hd1_dvd : d / d₂ ∣ d := Nat.div_dvd_of_dvd hd2_dvd
    have hd1_pos : 0 < d / d₂ := Nat.pos_of_dvd_of_pos hd1_dvd hd_pos
    have hd2_pos_r : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr hd2_pos
    have hd1_pos_r : (0 : ℝ) < ((d / d₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hd1_pos
    have hd2_le_d : (d₂ : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hd_pos hd2_dvd)
    have hd1_le_d : ((d / d₂ : ℕ) : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hd_pos hd1_dvd)
    have h1 : 2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1 ≤ 3 * C₁ / ((d / d₂ : ℕ) : ℝ) := by
      have h1' : (1 : ℝ) ≤ C₁ / ((d / d₂ : ℕ) : ℝ) :=
        (one_le_div hd1_pos_r).mpr (by linarith)
      rw [mul_div_assoc, mul_div_assoc]
      linarith
    have h2 : 2 * C₂ / (d₂ : ℝ) + 1 ≤ 3 * C₂ / (d₂ : ℝ) := by
      have h2' : (1 : ℝ) ≤ C₂ / (d₂ : ℝ) :=
        (one_le_div hd2_pos_r).mpr (by linarith)
      rw [mul_div_assoc, mul_div_assoc]
      linarith
    have h3 : 2 * C₃ / (d₂ : ℝ) + 1 ≤ 2 * (C₃ + 1) := by
      have hd2_ge1 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd2_pos
      have : 2 * C₃ / (d₂ : ℝ) ≤ 2 * C₃ := div_le_self (by positivity) hd2_ge1
      linarith
    have hmul_d : ((d / d₂ : ℕ) : ℝ) * (d₂ : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd2_dvd
    have hprod12 :
        (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) * (2 * C₂ / (d₂ : ℝ) + 1) ≤
          (3 * C₁ / ((d / d₂ : ℕ) : ℝ)) * (3 * C₂ / (d₂ : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hprod123 :
        (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) * (2 * C₂ / (d₂ : ℝ) + 1) *
          (2 * C₃ / (d₂ : ℝ) + 1) ≤
        (3 * C₁ / ((d / d₂ : ℕ) : ℝ)) * (3 * C₂ / (d₂ : ℝ)) * (2 * (C₃ + 1)) :=
      mul_le_mul hprod12 h3 (by positivity) (by positivity)
    have hsimp :
        (3 * C₁ / ((d / d₂ : ℕ) : ℝ)) * (3 * C₂ / (d₂ : ℝ)) * (2 * (C₃ + 1)) =
          18 * C₁ * C₂ * (C₃ + 1) / (d : ℝ) := by
      rw [← hmul_d]
      field_simp
      ring
    rw [hsimp] at hprod123
    calc (6 : ℝ) ^ smallOmega (d / d₂) *
          (2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) *
          (2 * C₂ / (d₂ : ℝ) + 1) *
          (2 * C₃ / (d₂ : ℝ) + 1)
        = (6 : ℝ) ^ smallOmega (d / d₂) *
            ((2 * C₁ / ((d / d₂ : ℕ) : ℝ) + 1) * (2 * C₂ / (d₂ : ℝ) + 1) *
              (2 * C₃ / (d₂ : ℝ) + 1)) := by ring
      _ ≤ (6 : ℝ) ^ smallOmega (d / d₂) * (18 * C₁ * C₂ * (C₃ + 1) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod123 (by positivity)
      _ = (18 * C₁ * C₂ * (C₃ + 1) / (d : ℝ)) * (6 : ℝ) ^ smallOmega (d / d₂) := by ring
  have hsum_le :
      (S.card : ℝ) ≤ (18 * C₁ * C₂ * (C₃ + 1) / (d : ℝ)) * (7 : ℝ) ^ smallOmega d := by
    calc (S.card : ℝ)
        ≤ ∑ d₂ ∈ d.divisors,
            (18 * C₁ * C₂ * (C₃ + 1) / (d : ℝ)) * (6 : ℝ) ^ smallOmega (d / d₂) :=
          le_trans hcrt_d (Finset.sum_le_sum hterm_le)
      _ = (18 * C₁ * C₂ * (C₃ + 1) / (d : ℝ)) *
            ∑ d₂ ∈ d.divisors, (6 : ℝ) ^ smallOmega (d / d₂) := by
          rw [← Finset.mul_sum]
      _ = (18 * C₁ * C₂ * (C₃ + 1) / (d : ℝ)) * (7 : ℝ) ^ smallOmega d := by
          rw [sum_divisors_six_pow_smallOmega_div d hd_pos hd_sq]
  have hom_le : smallOmega d ≤ smallOmega Q :=
    Finset.card_le_card (Nat.primeFactors_mono hdQ hQpos_nat.ne')
  have h7d_le : (7 : ℝ) ^ smallOmega d ≤ (7 : ℝ) ^ smallOmega Q :=
    pow_le_pow_right₀ (by norm_num) hom_le
  have hd_inv_le : (d : ℝ)⁻¹ ≤ q₄⁻¹ := inv_anti₀ hq4_pos hq4_le_d
  rw [rpow_neg_quarter_eq_inv_sqrt_sqrt (Q : ℝ) (le_of_lt hQ_pos)]
  calc (S.card : ℝ)
      ≤ (18 * C₁ * C₂ * (C₃ + 1) / (d : ℝ)) * (7 : ℝ) ^ smallOmega d := hsum_le
    _ = (18 * C₁ * C₂ * (C₃ + 1) * (d : ℝ)⁻¹) * (7 : ℝ) ^ smallOmega d := by rw [div_eq_mul_inv]
    _ ≤ (18 * C₁ * C₂ * (C₃ + 1) * q₄⁻¹) * (7 : ℝ) ^ smallOmega Q := by
        refine mul_le_mul ?_ h7d_le (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hd_inv_le (by positivity)
    _ = 18 * ((7 : ℝ) ^ smallOmega Q * q₄⁻¹ * C₁ * C₂ * (C₃ + 1)) := by ring

private lemma caseC_bound
    (Q I a₂ a₃ : ℕ) (C₁ C₂ C₃ : ℝ)
    (hQ7 : 7 ≤ Q) (hQsq : Squarefree Q) (hQprimes : ∀ q : ℕ, q.Prime → q ∣ Q → 7 ≤ q)
    (hI1 : 1 ≤ I) (hI6 : I ≤ 6) (ha₂ : a₂ < I) (ha₃ : a₃ < I)
    (hC2_ge : 2 ≤ C₂) (hC2_le : C₂ ≤ C₁) (hC3_ge : 0 ≤ C₃) (hC3_le : C₃ ≤ C₂)
    (hregime : 24 ≤ C₂ ∨ (I = 1 ∧ a₂ = 0 ∧ a₃ = 0 ∧ C₃ = 0))
    (hC2_lt : C₂ < Real.sqrt (Q : ℝ)) (hC1_ge : 49 * (Q : ℝ) ≤ C₁)
    (S : Finset (ℤ × ℤ × ℤ))
    (hSbox : ∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃)
    (hScong : ∀ q : ℕ, q.Prime → q ∣ Q → ∀ c₂ c₃ : ℤ,
      ¬ (q ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) →
      ((S.filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
        (fun c => (c.1 : ZMod q))).card ≤ 6)
    (hSzero : (S.filter (fun c =>
      (I : ℤ) * c.2.1 + (a₂ : ℤ) = 0 ∧ (I : ℤ) * c.2.2 + (a₃ : ℤ) = 0)).card ≤ 2) :
    (S.card : ℝ) ≤
      2 * (Q : ℝ) ^ 2 +
        126 * ((7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1)) := by
  have hQpos_nat : 0 < Q := by omega
  have hQ_ge : (7 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ7
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hC2_nn : (0 : ℝ) ≤ C₂ := by linarith
  have hC1_nn : (0 : ℝ) ≤ C₁ := by linarith
  set q₂ : ℝ := Real.sqrt (Q : ℝ)
  have hq2_sq : q₂ ^ 2 = (Q : ℝ) := Real.sq_sqrt (le_of_lt hQ_pos)
  have hq2_pos : 0 < q₂ := Real.sqrt_pos.mpr hQ_pos
  set Ssmall := S.filter (fun c => (divPart Q I a₂ a₃ c.2.1 c.2.2 : ℝ) ≤ 7 * q₂)
  set Slarge := S.filter (fun c => ¬ ((divPart Q I a₂ a₃ c.2.1 c.2.2 : ℝ) ≤ 7 * q₂))
  have hsplit : S.card = Ssmall.card + Slarge.card := by
    have hunion : Ssmall ∪ Slarge = S := by
      ext c
      simp only [Ssmall, Slarge, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint Ssmall Slarge := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact (Finset.mem_filter.mp hc2).2 (Finset.mem_filter.mp hc1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hSlarge_sub :
      Slarge ⊆ S.filter (fun c =>
        (I : ℤ) * c.2.1 + (a₂ : ℤ) = 0 ∧ (I : ℤ) * c.2.2 + (a₃ : ℤ) = 0) := by
    intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hcS, hgt⟩
    push Not at hgt
    set d₂ := divPart Q I a₂ a₃ c.2.1 c.2.2
    have hc2_abs : |(c.2.1 : ℝ)| ≤ C₂ := (hSbox c hcS).2.1
    have hc3_abs : |(c.2.2 : ℝ)| ≤ C₃ := (hSbox c hcS).2.2
    have hlt2 : |(((I : ℤ) * c.2.1 + (a₂ : ℤ) : ℤ) : ℝ)| < (d₂ : ℝ) := by
      rcases hregime with h24 | ⟨hIeq, ha2_0, _, _⟩
      · have hI_le : (I : ℝ) ≤ 6 := by exact_mod_cast hI6
        have ha2_le : (a₂ : ℝ) ≤ 5 := by
          have : a₂ ≤ 5 := by omega
          exact_mod_cast this
        have hmul : (I : ℝ) * |(c.2.1 : ℝ)| ≤ 6 * C₂ :=
          mul_le_mul hI_le hc2_abs (abs_nonneg _) (by norm_num)
        have habs1 : |(I : ℝ) * (c.2.1 : ℝ)| = (I : ℝ) * |(c.2.1 : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg I)]
        have habs2 : |(a₂ : ℝ)| = (a₂ : ℝ) := abs_of_nonneg (Nat.cast_nonneg a₂)
        calc |(((I : ℤ) * c.2.1 + (a₂ : ℤ) : ℤ) : ℝ)|
            = |(I : ℝ) * (c.2.1 : ℝ) + (a₂ : ℝ)| := by push_cast; rfl
          _ ≤ |(I : ℝ) * (c.2.1 : ℝ)| + |(a₂ : ℝ)| := abs_add_le _ _
          _ = (I : ℝ) * |(c.2.1 : ℝ)| + (a₂ : ℝ) := by rw [habs1, habs2]
          _ ≤ 6 * C₂ + 5 := by linarith
          _ < 7 * q₂ := by linarith
          _ < (d₂ : ℝ) := hgt
      · rw [hIeq, ha2_0]
        have hcast : ((((1 : ℕ) : ℤ) * c.2.1 + ((0 : ℕ) : ℤ) : ℤ) : ℝ) = (c.2.1 : ℝ) := by
          push_cast; ring
        rw [hcast]
        calc |(c.2.1 : ℝ)| ≤ C₂ := hc2_abs
          _ < q₂ := hC2_lt
          _ < 7 * q₂ := by linarith
          _ < (d₂ : ℝ) := hgt
    have hlt3 : |(((I : ℤ) * c.2.2 + (a₃ : ℤ) : ℤ) : ℝ)| < (d₂ : ℝ) := by
      rcases hregime with h24 | ⟨hIeq, _, ha3_0, hC3_0⟩
      · have hI_le : (I : ℝ) ≤ 6 := by exact_mod_cast hI6
        have ha3_le : (a₃ : ℝ) ≤ 5 := by
          have : a₃ ≤ 5 := by omega
          exact_mod_cast this
        have hmul : (I : ℝ) * |(c.2.2 : ℝ)| ≤ 6 * C₂ :=
          mul_le_mul hI_le (le_trans hc3_abs hC3_le) (abs_nonneg _) (by norm_num)
        have habs1 : |(I : ℝ) * (c.2.2 : ℝ)| = (I : ℝ) * |(c.2.2 : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg I)]
        have habs2 : |(a₃ : ℝ)| = (a₃ : ℝ) := abs_of_nonneg (Nat.cast_nonneg a₃)
        calc |(((I : ℤ) * c.2.2 + (a₃ : ℤ) : ℤ) : ℝ)|
            = |(I : ℝ) * (c.2.2 : ℝ) + (a₃ : ℝ)| := by push_cast; rfl
          _ ≤ |(I : ℝ) * (c.2.2 : ℝ)| + |(a₃ : ℝ)| := abs_add_le _ _
          _ = (I : ℝ) * |(c.2.2 : ℝ)| + (a₃ : ℝ) := by rw [habs1, habs2]
          _ ≤ 6 * C₂ + 5 := by linarith
          _ < 7 * q₂ := by linarith
          _ < (d₂ : ℝ) := hgt
      · rw [hIeq, ha3_0]
        have hcast : ((((1 : ℕ) : ℤ) * c.2.2 + ((0 : ℕ) : ℤ) : ℤ) : ℝ) = (c.2.2 : ℝ) := by
          push_cast; ring
        rw [hcast]
        calc |(c.2.2 : ℝ)| ≤ C₃ := hc3_abs
          _ = 0 := hC3_0
          _ < 7 * q₂ := by positivity
          _ < (d₂ : ℝ) := hgt
    have hdvd_eq_zero : ∀ z : ℤ, (d₂ : ℤ) ∣ z → |(z : ℝ)| < (d₂ : ℝ) → z = 0 := by
      intro z hdz hlt
      by_contra hz0
      rcases hdz with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := by
        intro h
        rw [h, mul_zero] at hz0
        exact hz0 rfl
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hk0
      have hmul_abs : |(((d₂ : ℤ) * k : ℤ) : ℝ)| = (d₂ : ℝ) * |(k : ℝ)| := by
        push_cast
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d₂)]
      rw [hmul_abs] at hlt
      have : (d₂ : ℝ) ≤ (d₂ : ℝ) * |(k : ℝ)| := le_mul_of_one_le_right (Nat.cast_nonneg d₂) hk1
      linarith
    have hzero2 : (I : ℤ) * c.2.1 + (a₂ : ℤ) = 0 :=
      hdvd_eq_zero _ (divPart_dvd_left Q I a₂ a₃ c.2.1 c.2.2) hlt2
    have hzero3 : (I : ℤ) * c.2.2 + (a₃ : ℤ) = 0 :=
      hdvd_eq_zero _ (divPart_dvd_right Q I a₂ a₃ c.2.1 c.2.2) hlt3
    exact Finset.mem_filter.mpr ⟨hcS, hzero2, hzero3⟩
  have hSlarge_le : (Slarge.card : ℝ) ≤ 2 := by
    exact_mod_cast le_trans (Finset.card_le_card hSlarge_sub) hSzero
  set Dsmall : Finset ℕ := Q.divisors.filter (fun d₂ : ℕ => (d₂ : ℝ) ≤ 7 * q₂)
  have hSsmall_part :
      Ssmall.card = ∑ d₂ ∈ Dsmall,
        (Ssmall.filter (fun c => divPart Q I a₂ a₃ c.2.1 c.2.2 = d₂)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro c hc
    rw [Finset.mem_coe] at hc ⊢
    rcases Finset.mem_filter.mp hc with ⟨_, hle⟩
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨divPart_dvd Q I a₂ a₃ c.2.1 c.2.2 hQpos_nat hQsq, by omega⟩, hle⟩
  have hterm_small : ∀ d₂ ∈ Dsmall,
      ((Ssmall.filter (fun c => divPart Q I a₂ a₃ c.2.1 c.2.2 = d₂)).card : ℝ) ≤
        (126 * q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) * (6 : ℝ) ^ smallOmega (Q / d₂) := by
    intro d₂ hd₂
    rcases Finset.mem_filter.mp hd₂ with ⟨hd₂_div, hd₂_le⟩
    have hd₂_dvd : d₂ ∣ Q := (Nat.mem_divisors.mp hd₂_div).1
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂_dvd hQpos_nat
    have hd₁_dvd : Q / d₂ ∣ Q := Nat.div_dvd_of_dvd hd₂_dvd
    have hd₁_pos : 0 < Q / d₂ := Nat.pos_of_dvd_of_pos hd₁_dvd hQpos_nat
    have hd₁_pos_r : (0 : ℝ) < ((Q / d₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hd₁_pos
    have hsub_fib :
        Ssmall.filter (fun c => divPart Q I a₂ a₃ c.2.1 c.2.2 = d₂) ⊆
          S.filter (fun c => divPart Q I a₂ a₃ c.2.1 c.2.2 = d₂) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcSm, heq⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hcSm).1, heq⟩
    have hfib := crt_fiber_card_bound Q Q d₂ I a₂ a₃ C₁ C₂ C₃ hQ7 hQsq hQprimes
      hI1 hI6 hC1_nn hC2_nn hC3_ge (dvd_refl Q) hd₂_div S hSbox hScong
    have hmul_Q : ((Q / d₂ : ℕ) : ℝ) * (d₂ : ℝ) = (Q : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd₂_dvd
    have hd₁_ge : q₂ / 7 ≤ ((Q / d₂ : ℕ) : ℝ) := by
      have h1 : q₂ * q₂ = ((Q / d₂ : ℕ) : ℝ) * (d₂ : ℝ) := by
        rw [← sq, hq2_sq, hmul_Q]
      have h2 : q₂ * q₂ ≤ (7 * ((Q / d₂ : ℕ) : ℝ)) * q₂ := by
        have := mul_le_mul_of_nonneg_left hd₂_le (le_of_lt hd₁_pos_r)
        linarith
      have h3 : q₂ ≤ 7 * ((Q / d₂ : ℕ) : ℝ) := le_of_mul_le_mul_right h2 hq2_pos
      linarith
    have hd₁_inv_le : (((Q / d₂ : ℕ) : ℝ))⁻¹ ≤ 7 * q₂⁻¹ := by
      have hq7_pos : (0 : ℝ) < q₂ / 7 := by positivity
      have hinv1 : (((Q / d₂ : ℕ) : ℝ))⁻¹ ≤ (q₂ / 7)⁻¹ := inv_anti₀ hq7_pos hd₁_ge
      have hinv2 : (q₂ / 7)⁻¹ = 7 * q₂⁻¹ := by rw [inv_div, div_eq_mul_inv]
      rwa [hinv2] at hinv1
    have hd₁_le_C1 : ((Q / d₂ : ℕ) : ℝ) ≤ C₁ := by
      have : ((Q / d₂ : ℕ) : ℝ) ≤ (Q : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_dvd hQpos_nat hd₁_dvd)
      linarith
    have h1 : 2 * C₁ / ((Q / d₂ : ℕ) : ℝ) + 1 ≤ 21 * q₂⁻¹ * C₁ := by
      have ha : (1 : ℝ) ≤ C₁ / ((Q / d₂ : ℕ) : ℝ) := (one_le_div hd₁_pos_r).mpr hd₁_le_C1
      have h3c : 2 * C₁ / ((Q / d₂ : ℕ) : ℝ) + 1 ≤ 3 * (C₁ / ((Q / d₂ : ℕ) : ℝ)) := by
        rw [mul_div_assoc]
        linarith
      have hb : 3 * (C₁ / ((Q / d₂ : ℕ) : ℝ)) ≤ 21 * q₂⁻¹ * C₁ := by
        calc 3 * (C₁ / ((Q / d₂ : ℕ) : ℝ))
            = (3 * C₁) * (((Q / d₂ : ℕ) : ℝ))⁻¹ := by rw [div_eq_mul_inv]; ring
          _ ≤ (3 * C₁) * (7 * q₂⁻¹) := mul_le_mul_of_nonneg_left hd₁_inv_le (by positivity)
          _ = 21 * q₂⁻¹ * C₁ := by ring
      linarith
    have hd₂_ge1 : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂_pos
    have h2 : 2 * C₂ / (d₂ : ℝ) + 1 ≤ 3 * C₂ := by
      have : 2 * C₂ / (d₂ : ℝ) ≤ 2 * C₂ := div_le_self (by positivity) hd₂_ge1
      linarith
    have h3 : 2 * C₃ / (d₂ : ℝ) + 1 ≤ 2 * (C₃ + 1) := by
      have : 2 * C₃ / (d₂ : ℝ) ≤ 2 * C₃ := div_le_self (by positivity) hd₂_ge1
      linarith
    have hprod12 :
        (2 * C₁ / ((Q / d₂ : ℕ) : ℝ) + 1) * (2 * C₂ / (d₂ : ℝ) + 1) ≤
          (21 * q₂⁻¹ * C₁) * (3 * C₂) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hprod123 :
        (2 * C₁ / ((Q / d₂ : ℕ) : ℝ) + 1) * (2 * C₂ / (d₂ : ℝ) + 1) *
          (2 * C₃ / (d₂ : ℝ) + 1) ≤
        (21 * q₂⁻¹ * C₁) * (3 * C₂) * (2 * (C₃ + 1)) :=
      mul_le_mul hprod12 h3 (by positivity) (by positivity)
    calc ((Ssmall.filter (fun c => divPart Q I a₂ a₃ c.2.1 c.2.2 = d₂)).card : ℝ)
        ≤ ((S.filter (fun c => divPart Q I a₂ a₃ c.2.1 c.2.2 = d₂)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_fib)
      _ ≤ (6 : ℝ) ^ smallOmega (Q / d₂) *
            (2 * C₁ / ((Q / d₂ : ℕ) : ℝ) + 1) *
            (2 * C₂ / (d₂ : ℝ) + 1) *
            (2 * C₃ / (d₂ : ℝ) + 1) := hfib
      _ = (6 : ℝ) ^ smallOmega (Q / d₂) *
            ((2 * C₁ / ((Q / d₂ : ℕ) : ℝ) + 1) * (2 * C₂ / (d₂ : ℝ) + 1) *
              (2 * C₃ / (d₂ : ℝ) + 1)) := by ring
      _ ≤ (6 : ℝ) ^ smallOmega (Q / d₂) *
            ((21 * q₂⁻¹ * C₁) * (3 * C₂) * (2 * (C₃ + 1))) :=
          mul_le_mul_of_nonneg_left hprod123 (by positivity)
      _ = (126 * q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) * (6 : ℝ) ^ smallOmega (Q / d₂) := by ring
  have hSsmall_le :
      (Ssmall.card : ℝ) ≤
        126 * ((7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1)) := by
    rw [hSsmall_part, Nat.cast_sum, rpow_neg_quarter_eq_inv_sqrt_sqrt (Q : ℝ) (le_of_lt hQ_pos)]
    calc ∑ d₂ ∈ Dsmall,
          ((Ssmall.filter (fun c => divPart Q I a₂ a₃ c.2.1 c.2.2 = d₂)).card : ℝ)
        ≤ ∑ d₂ ∈ Dsmall,
            (126 * q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) * (6 : ℝ) ^ smallOmega (Q / d₂) :=
          Finset.sum_le_sum hterm_small
      _ ≤ ∑ d₂ ∈ Q.divisors,
            (126 * q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) * (6 : ℝ) ^ smallOmega (Q / d₂) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro _ _ _
          positivity
      _ = (126 * q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) *
            ∑ d₂ ∈ Q.divisors, (6 : ℝ) ^ smallOmega (Q / d₂) := by
          rw [← Finset.mul_sum]
      _ = (126 * q₂⁻¹ * C₁ * C₂ * (C₃ + 1)) * (7 : ℝ) ^ smallOmega Q := by
          rw [sum_divisors_six_pow_smallOmega_div Q hQpos_nat hQsq]
      _ = (126 * (7 : ℝ) ^ smallOmega Q * C₁ * C₂ * (C₃ + 1)) * q₂⁻¹ := by ring
      _ ≤ (126 * (7 : ℝ) ^ smallOmega Q * C₁ * C₂ * (C₃ + 1)) * (Real.sqrt q₂)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_sqrt_le_inv_sqrt_sqrt (Q : ℝ) (by linarith)) (by positivity)
      _ = 126 * ((7 : ℝ) ^ smallOmega Q * (Real.sqrt q₂)⁻¹ * C₁ * C₂ * (C₃ + 1)) := by ring
  have hS_add : (S.card : ℝ) = (Ssmall.card : ℝ) + (Slarge.card : ℝ) := by
    exact_mod_cast hsplit
  have h2_le : (2 : ℝ) ≤ 2 * (Q : ℝ) ^ 2 := by nlinarith
  linarith

theorem coset_nl_count_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : ℕ), 7 ≤ Q → Squarefree Q → (∀ p : ℕ, p.Prime → p ∣ Q → 7 ≤ p) →
      ∀ (I : ℕ), 1 ≤ I → I ≤ 6 →
      ∀ (a₁ a₂ a₃ : ℕ), a₁ < I → a₂ < I → a₃ < I →
      ∀ (C₁ C₂ C₃ : ℝ), 2 ≤ C₂ → C₂ ≤ C₁ → 0 ≤ C₃ → C₃ ≤ C₂ →
        (24 ≤ C₂ ∨ (I = 1 ∧ a₂ = 0 ∧ a₃ = 0 ∧ C₃ = 0)) →
      ∀ (S : Finset (ℤ × ℤ × ℤ)),
        (∀ c ∈ S, |(c.1 : ℝ)| ≤ C₁ ∧ |(c.2.1 : ℝ)| ≤ C₂ ∧ |(c.2.2 : ℝ)| ≤ C₃) →
        (∀ p : ℕ, p.Prime → p ∣ Q → ∀ c₂ c₃ : ℤ,
          ¬ (p ∣ Int.gcd ((I : ℤ) * c₂ + (a₂ : ℤ)) ((I : ℤ) * c₃ + (a₃ : ℤ))) →
          ((S.filter (fun c => c.2.1 = c₂ ∧ c.2.2 = c₃)).image
            (fun c => (c.1 : ZMod p))).card ≤ 6) →
        (S.filter (fun c =>
          (I : ℤ) * c.2.1 + (a₂ : ℤ) = 0 ∧ (I : ℤ) * c.2.2 + (a₃ : ℤ) = 0)).card ≤ 2 →
        (S.card : ℝ) ≤
          C * ((Q : ℝ) ^ 2 +
            (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1)) := by
  refine ⟨891, by norm_num, ?_⟩
  intro Q hQ7 hQsq hQprimes I hI1 hI6 a₁ a₂ a₃ _ ha₂ ha₃ C₁ C₂ C₃ hC2_ge hC2_le hC3_ge hC3_le
    hregime S hSbox hScong hSzero
  have hQ_ge : (7 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ7
  have hC2_nn : (0 : ℝ) ≤ C₂ := by linarith
  have hC1_nn : (0 : ℝ) ≤ C₁ := by linarith
  have hQ2_nn : 0 ≤ (Q : ℝ) ^ 2 := by positivity
  have hmain_nn : 0 ≤ (7 : ℝ) ^ smallOmega Q * (Q : ℝ) ^ (-(1 / 4 : ℝ)) * C₁ * C₂ * (C₃ + 1) := by
    rw [rpow_neg_quarter_eq_inv_sqrt_sqrt (Q : ℝ) (by linarith)]
    positivity
  by_cases hB : Real.sqrt (Q : ℝ) ≤ C₂
  · by_cases hB1 : ∃ p ∈ Q.primeFactors, C₂ < (p : ℝ)
    · rcases hB1 with ⟨p, hp_mem, hp_gt⟩
      have h := caseB1_bound Q I a₂ a₃ p C₁ C₂ C₃ hQ7 hQsq hQprimes hI1 hI6
        hC2_ge hC2_le hC3_ge hC3_le hB hp_mem hp_gt S hSbox hScong
      linarith
    · push Not at hB1
      have h := caseB2_bound Q I a₂ a₃ C₁ C₂ C₃ hQ7 hQsq hQprimes hI1 hI6
        hC2_ge hC2_le hC3_ge hB hB1 S hSbox hScong
      linarith
  · push Not at hB
    by_cases hA : C₁ < 49 * (Q : ℝ)
    · have h := caseA_bound Q C₁ C₂ C₃ hQ7 hC2_ge hC2_le hC3_ge hC3_le hB hA S hSbox
      linarith
    · push Not at hA
      have h := caseC_bound Q I a₂ a₃ C₁ C₂ C₃ hQ7 hQsq hQprimes hI1 hI6 ha₂ ha₃
        hC2_ge hC2_le hC3_ge hC3_le hregime hB hA S hSbox hScong hSzero
      linarith

end Cl3SecondMoment
end
