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
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid
import Formal.Cl3DhN2Lattice.L_disc_factor
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_prime_splitting
import Formal.Cl3DhN2Lattice.L_cox_ext_contr
import Formal.Cl3DhN2Lattice.L_syzygy_a
import Formal.Cl3DhN2Lattice.L_bijection_local_val
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma maxOrderConj_invol (D₀ : ℕ) (x : quadInt D₀) :
    maxOrderConj D₀ (maxOrderConj D₀ x) = x := by
  apply IsFractionRing.injective (quadInt D₀) (quadField D₀)
  rw [algebraMap_maxOrderConj, algebraMap_maxOrderConj]
  exact Subtype.ext (by simp [quadFieldConj])

private lemma ideal_map_maxOrderConj_invol (D₀ : ℕ) (I : Ideal (quadInt D₀)) :
    Ideal.map (maxOrderConj D₀).toRingHom (Ideal.map (maxOrderConj D₀).toRingHom I) = I := by
  rw [Ideal.map_map]
  have hid : (maxOrderConj D₀).toRingHom.comp (maxOrderConj D₀).toRingHom =
      RingHom.id (quadInt D₀) := by
    apply RingHom.ext
    intro x
    exact maxOrderConj_invol D₀ x
  rw [hid, Ideal.map_id]

private lemma ideal_map_maxOrderConj_ne_bot (D₀ : ℕ) {I : Ideal (quadInt D₀)} (hI : I ≠ ⊥) :
    Ideal.map (maxOrderConj D₀).toRingHom I ≠ ⊥ := by
  intro h
  apply hI
  have := congrArg (Ideal.map (maxOrderConj D₀).toRingHom) h
  rw [ideal_map_maxOrderConj_invol, Ideal.map_bot] at this
  exact this

private lemma maxIdealNorm_map_maxOrderConj (D₀ : ℕ) (I : Ideal (quadInt D₀)) :
    maxIdealNorm D₀ (Ideal.map (maxOrderConj D₀).toRingHom I) = maxIdealNorm D₀ I := by
  let e : quadInt D₀ ⧸ I ≃+* quadInt D₀ ⧸ Ideal.map (maxOrderConj D₀).toRingHom I :=
    Ideal.quotientEquiv I (Ideal.map (maxOrderConj D₀).toRingHom I) (maxOrderConj D₀) rfl
  exact Nat.card_congr e.toEquiv.symm

private lemma ideal_eq_of_associated {D₀ : ℕ} {I J : Ideal (quadInt D₀)}
    (h : Associated I J) : I = J :=
  le_antisymm (Ideal.dvd_iff_le.mp h.symm.dvd) (Ideal.dvd_iff_le.mp h.dvd)

private lemma quadInt_ideal_normalize_eq {D₀ : ℕ} (I : Ideal (quadInt D₀)) :
    normalize I = I :=
  ideal_eq_of_associated (normalize_associated I)

private lemma quadInt_ideal_multiplicity_eq_count {D₀ : ℕ}
    {P I : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP : P.IsPrime) (hI : I ≠ ⊥) :
    multiplicity P I = (UniqueFactorizationMonoid.normalizedFactors I).count P := (by
  have hPprime : Prime P := Ideal.prime_of_isPrime hP0 hP
  rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hPprime.irreducible,
    quadInt_ideal_normalize_eq]
  )

private lemma quadInt_ideal_multiplicity_top {D₀ : ℕ}
    {P : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP : P.IsPrime) :
    multiplicity P (⊤ : Ideal (quadInt D₀)) = 0 := by
  rw [quadInt_ideal_multiplicity_eq_count hP0 hP top_ne_bot,
    ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero]

private lemma quadInt_ideal_multiplicity_mul {D₀ : ℕ}
    {P I J : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP : P.IsPrime)
    (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    multiplicity P (I * J) = multiplicity P I + multiplicity P J := by
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  rw [quadInt_ideal_multiplicity_eq_count hP0 hP hIJ,
    quadInt_ideal_multiplicity_eq_count hP0 hP hI,
    quadInt_ideal_multiplicity_eq_count hP0 hP hJ,
    UniqueFactorizationMonoid.normalizedFactors_mul hI hJ,
    Multiset.count_add]

private lemma quadInt_ideal_multiplicity_pow {D₀ : ℕ}
    {P I : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP : P.IsPrime)
    (hI : I ≠ ⊥) (n : ℕ) :
    multiplicity P (I ^ n) = n * multiplicity P I := by
  have hIn : I ^ n ≠ ⊥ := pow_ne_zero n hI
  rw [quadInt_ideal_multiplicity_eq_count hP0 hP hIn,
    quadInt_ideal_multiplicity_eq_count hP0 hP hI,
    UniqueFactorizationMonoid.normalizedFactors_pow,
    Multiset.count_nsmul]

private lemma quadInt_ideal_multiplicity_prime {D₀ : ℕ}
    {P Q : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP : P.IsPrime)
    (hQ0 : Q ≠ ⊥) (hQ : Q.IsPrime) :
    multiplicity P Q = if P = Q then 1 else 0 := by
  have hQprime : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  rw [quadInt_ideal_multiplicity_eq_count hP0 hP hQ0,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hQprime.irreducible,
    quadInt_ideal_normalize_eq, Multiset.count_singleton]

private lemma quadInt_ideal_multiplicity_finset_prod {D₀ : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Ideal (quadInt D₀))
    {P : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP : P.IsPrime)
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    multiplicity P (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity P (f i) := by
  induction s using Finset.induction with
  | empty =>
    simpa [Ideal.one_eq_top] using quadInt_ideal_multiplicity_top hP0 hP
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [quadInt_ideal_multiplicity_mul hP0 hP ha0 hs0,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma quadInt_ideal_dvd_of_multiplicity_le {D₀ : ℕ}
    {I J : Ideal (quadInt D₀)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ P : Ideal (quadInt D₀), P ≠ ⊥ → P.IsPrime →
      multiplicity P I ≤ multiplicity P J) :
    I ∣ J := by
  refine (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hI hJ).mpr ?_
  rw [Multiset.le_iff_count]
  intro P
  by_cases hmem : P ∈ UniqueFactorizationMonoid.normalizedFactors I
  · have hirr : Irreducible P :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor P hmem
    have hPprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hP0 : P ≠ ⊥ := hPprime.ne_zero
    have hP : P.IsPrime := Ideal.isPrime_of_prime hPprime
    rw [← quadInt_ideal_multiplicity_eq_count hP0 hP hI,
      ← quadInt_ideal_multiplicity_eq_count hP0 hP hJ]
    exact h P hP0 hP
  · rw [Multiset.count_eq_zero.mpr hmem]
    exact Nat.zero_le _

private lemma quadInt_ideal_eq_of_multiplicity_eq {D₀ : ℕ}
    {I J : Ideal (quadInt D₀)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ P : Ideal (quadInt D₀), P ≠ ⊥ → P.IsPrime →
      multiplicity P I = multiplicity P J) :
    I = J := by
  have h1 : I ∣ J := quadInt_ideal_dvd_of_multiplicity_le hI hJ (fun P hP0 hP => (h P hP0 hP).le)
  have h2 : J ∣ I := quadInt_ideal_dvd_of_multiplicity_le hJ hI (fun P hP0 hP => (h P hP0 hP).ge)
  exact le_antisymm (Ideal.dvd_iff_le.mp h2) (Ideal.dvd_iff_le.mp h1)

private lemma quadInt_ideal_multiplicity_le_of_dvd {D₀ : ℕ}
    {P I J : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP : P.IsPrime)
    (hJ : J ≠ ⊥) (hdvd : I ∣ J) :
    multiplicity P I ≤ multiplicity P J := by
  rcases hdvd with ⟨K, rfl⟩
  have hI : I ≠ ⊥ := left_ne_zero_of_mul hJ
  have hK : K ≠ ⊥ := right_ne_zero_of_mul hJ
  rw [quadInt_ideal_multiplicity_mul hP0 hP hI hK]
  exact Nat.le_add_right _ _

private lemma quadInt_ideal_pow_dvd_iff_le_multiplicity {D₀ : ℕ}
    {P I : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP : P.IsPrime)
    (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ multiplicity P I := by
  constructor
  · intro hdvd
    have h := quadInt_ideal_multiplicity_le_of_dvd hP0 hP hI hdvd
    rw [quadInt_ideal_multiplicity_pow hP0 hP hP0 k,
      quadInt_ideal_multiplicity_prime hP0 hP hP0 hP, if_pos rfl, mul_one] at h
    exact h
  · intro hk
    apply quadInt_ideal_dvd_of_multiplicity_le (pow_ne_zero k hP0) hI
    intro Q hQ0 hQ
    rw [quadInt_ideal_multiplicity_pow hQ0 hQ hP0 k,
      quadInt_ideal_multiplicity_prime hQ0 hQ hP0 hP]
    split_ifs with hQP
    · subst hQP
      simpa using hk
    · simp

private lemma quadInt_ideal_multiplicity_map_conj {D₀ : ℕ}
    {P I : Ideal (quadInt D₀)} (hP0 : P ≠ ⊥) (hP : P.IsPrime) (hI : I ≠ ⊥) :
    multiplicity P (Ideal.map (maxOrderConj D₀).toRingHom I) =
      multiplicity (Ideal.map (maxOrderConj D₀).toRingHom P) I := by
  let σ := (maxOrderConj D₀).toRingHom
  have hPc0 : Ideal.map σ P ≠ ⊥ := ideal_map_maxOrderConj_ne_bot D₀ hP0
  have hPc : (Ideal.map σ P).IsPrime := Ideal.map_isPrime_of_equiv (maxOrderConj D₀)
  have hIc0 : Ideal.map σ I ≠ ⊥ := ideal_map_maxOrderConj_ne_bot D₀ hI
  have hiff : ∀ k : ℕ, P ^ k ∣ Ideal.map σ I ↔ (Ideal.map σ P) ^ k ∣ I := by
    intro k
    rw [Ideal.dvd_iff_le, Ideal.dvd_iff_le]
    constructor
    · intro hle
      have := Ideal.map_mono (f := σ) hle
      rwa [ideal_map_maxOrderConj_invol, Ideal.map_pow] at this
    · intro hle
      have := Ideal.map_mono (f := σ) hle
      rwa [Ideal.map_pow, ideal_map_maxOrderConj_invol] at this
  apply le_antisymm
  · exact (quadInt_ideal_pow_dvd_iff_le_multiplicity hPc0 hPc hI _).mp
      ((hiff _).mp ((quadInt_ideal_pow_dvd_iff_le_multiplicity hP0 hP hIc0 _).mpr le_rfl))
  · exact (quadInt_ideal_pow_dvd_iff_le_multiplicity hP0 hP hIc0 _).mp
      ((hiff _).mpr ((quadInt_ideal_pow_dvd_iff_le_multiplicity hPc0 hPc hI _).mpr le_rfl))

private lemma quadInt_padicValNat_norm_pos {D₀ p : ℕ} (hD₀ : IsNegFundDisc D₀)
    (hp : p.Prime) {P : Ideal (quadInt D₀)} (hP : P.IsPrime)
    (hle : Ideal.span {(p : quadInt D₀)} ≤ P) :
    1 ≤ padicValNat p (maxIdealNorm D₀ P) := (by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  have hp_ne : (p : quadInt D₀) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsp_ne : Ideal.span {(p : quadInt D₀)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact hp_ne
  rcases (quadInt_prime_splitting D₀ hD₀).1 p hp |>.1 with
    ⟨_, hsp_prime, hnorm, _⟩ |
    ⟨_, Q, hQ_prime, hsp_eq, hnorm, _, _⟩ |
    ⟨_, Q, hQ_prime, hQc_prime, _, hsp_eq, hnormQ, hnormQc⟩
  · have hmax : (Ideal.span {(p : quadInt D₀)}).IsMaximal := hsp_prime.isMaximal hsp_ne
    have hPQ : Ideal.span {(p : quadInt D₀)} = P := hmax.eq_of_le hP.ne_top hle
    rw [← hPQ, hnorm, Nat.multiplicity_prime_pow]
    omega
  · rw [hsp_eq] at hle hsp_ne
    have hQ0 : Q ≠ ⊥ := fun h => hsp_ne (by simp [h])
    have hQP_le : Q ≤ P := hP.le_of_pow_le hle
    have hPQ : Q = P := (hQ_prime.isMaximal hQ0).eq_of_le hP.ne_top hQP_le
    rw [← hPQ, hnorm, Nat.multiplicity_self hp.one_lt]
  · rw [hsp_eq] at hle hsp_ne
    have hQ0 : Q ≠ ⊥ := left_ne_zero_of_mul hsp_ne
    have hQc0 : Ideal.map (maxOrderConj D₀).toRingHom Q ≠ ⊥ := right_ne_zero_of_mul hsp_ne
    rcases hP.mul_le.mp hle with hQP_le | hQcP_le
    · have hPQ : Q = P := (hQ_prime.isMaximal hQ0).eq_of_le hP.ne_top hQP_le
      rw [← hPQ, hnormQ, Nat.multiplicity_self hp.one_lt]
    · have hPQ : Ideal.map (maxOrderConj D₀).toRingHom Q = P :=
        (hQc_prime.isMaximal hQc0).eq_of_le hP.ne_top hQcP_le
      rw [← hPQ, hnormQc, Nat.multiplicity_self hp.one_lt]
  )

private lemma quadOrder_elem_ne_zero_and_norm {D N : ℕ} (hD : IsNegDisc D)
    {a b : ℤ} {ξ : quadOrder D}
    (hξ : (ξ : ℂ) = ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2)
    (hnorm : a ^ 2 + (D : ℤ) * b ^ 2 = 4 * (N : ℤ))
    (hN : 0 < N) :
    ξ ≠ 0 ∧ idealNorm D (Ideal.span {ξ}) = N := by
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have h0c : ((a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 = 0 := by
      rw [← hξ, h0]; rfl
    have hsum : (a : ℂ) + (b : ℂ) * (Complex.I * (Real.sqrt D : ℂ)) = 0 :=
      div_eq_zero_iff.mp h0c |>.resolve_right (by norm_num)
    have hre : (a : ℝ) = 0 := by simpa using congrArg Complex.re hsum
    have him : (b : ℝ) * Real.sqrt D = 0 := by simpa using congrArg Complex.im hsum
    have ha : a = 0 := by exact_mod_cast hre
    have hsqrt : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hD.1)
    have hbR : (b : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right hsqrt
    have hb : b = 0 := by exact_mod_cast hbR
    subst ha hb
    omega
  refine ⟨hξ_ne, ?_⟩
  have h4 := (quadOrder_norm_eq_index D hD).2.1 ξ hξ_ne |>.2.2 a b hξ
  omega

private lemma syzygyNorm_half {D : ℚ} (a b : ℚ) :
    syzygyNorm (⟨a / 2, b / 2⟩ : SyzygyAlgebra D) = (a ^ 2 + D * b ^ 2) / 4 := by
  simp only [syzygyNorm, syzygyConj, QuadraticAlgebra.re_mul]
  ring

theorem orderValid_existsUnique_ideals
    (x : Fin 4 → ℤ) (s : ℤ) (hvalid : IsOrderValid x s)
    (D D₀ f y z : ℕ)
    (hD : (D : ℚ) = syzygyD (fun i => (x i : ℚ)) (s : ℚ))
    (hy : (y : ℚ) = syzygyY (fun i => (x i : ℚ)) (s : ℚ))
    (hz : (z : ℚ) = syzygyZ (fun i => (x i : ℚ)) (s : ℚ))
    (hDf : D = f ^ 2 * D₀)
    (hD₀ : IsNegFundDisc D₀)
    (hf : 1 ≤ f)
    (hf_odd : Odd f)
    (hgcd : Int.gcd (f : ℤ) (s * (y : ℤ) * (z : ℤ)) = 1) :
    ∃ α₁ α₂ γ β₁ β₂ : quadOrder D,
      (α₁ : ℂ) = ((syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
        (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (α₂ : ℂ) = ((syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
        (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (γ : ℂ) = ((syzygyR (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
        (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (β₁ : ℂ) = ((syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
        (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (β₂ : ℂ) = ((syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
        (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 ∧
      (∃! I : Ideal (quadOrder D) × Ideal (quadOrder D),
        IsPrimitiveIdeal D I.1 ∧ IsPrimitiveIdeal D I.2 ∧
        IsCoprimeIdeal D I.1 f ∧ IsCoprimeIdeal D I.2 f ∧
        idealNorm D I.1 = y ∧ idealNorm D I.2 = z ∧
        I.1 ^ 2 * Ideal.map (orderConj D).toRingHom I.2 = Ideal.span {α₁} ∧
        Ideal.map (orderConj D).toRingHom I.1 * I.2 ^ 2 = Ideal.span {α₂} ∧
        I.1 * I.2 = Ideal.span {γ} ∧
        I.1 ^ 3 = Ideal.span {β₁} ∧
        I.2 ^ 3 = Ideal.span {β₂}) ∧
      (∀ I : Ideal (quadOrder D) × Ideal (quadOrder D),
        (IsPrimitiveIdeal D I.1 ∧ IsPrimitiveIdeal D I.2 ∧
          IsCoprimeIdeal D I.1 f ∧ IsCoprimeIdeal D I.2 f ∧
          idealNorm D I.1 = y ∧ idealNorm D I.2 = z ∧
          I.1 ^ 2 * Ideal.map (orderConj D).toRingHom I.2 = Ideal.span {α₁} ∧
          Ideal.map (orderConj D).toRingHom I.1 * I.2 ^ 2 = Ideal.span {α₂} ∧
          I.1 * I.2 = Ideal.span {γ} ∧
          I.1 ^ 3 = Ideal.span {β₁} ∧
          I.2 ^ 3 = Ideal.span {β₂}) →
        IsInvertibleIdeal D I.1 ∧ IsInvertibleIdeal D I.2) := by
  classical
  -- Step 1: Unpack `IsOrderValid` and identify integer parameters
  have hvalid_orig : IsOrderValid x s := hvalid
  obtain ⟨hs_ge, hx01, y', z', r, D', u₁, u₂, w₁, w₂,
    hy', hz', hr, hD', hu₁, hu₂, hw₁, hw₂, hy'_pos, hz'_pos, hD'_gt, hD'_mod,
    hdvd_u₁, hdvd_u₂, hdvd_r, hdvd_w₁, hdvd_w₂, _⟩ := hvalid
  have hy_eq : (y : ℤ) = y' := by exact_mod_cast hy.trans hy'.symm
  have hz_eq : (z : ℤ) = z' := by exact_mod_cast hz.trans hz'.symm
  have hD_eqZ : (D : ℤ) = D' := by exact_mod_cast hD.trans hD'.symm
  subst hy_eq hz_eq hD_eqZ
  have hy_pos : 0 < y := by omega
  have hz_pos : 0 < z := by omega
  have hD_neg : IsNegDisc D := ⟨by omega, by omega⟩
  -- Step 2: Construct α₁, α₂, γ, β₁, β₂ in `quadOrder D`
  have hmem := (quadOrder_mem_iff D f D₀ hD_neg hD₀ hf hDf).2.1
  have hmod : ∀ a b : ℤ, (2 : ℤ) ∣ a - b * (D : ℤ) → a ≡ b * (D : ℤ) [ZMOD 2] :=
    fun a b h => Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp h)
  let α₁ : quadOrder D :=
    ⟨((u₁ : ℂ) + (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2,
      (hmem u₁ (x 0)).mpr (hmod u₁ (x 0) hdvd_u₁)⟩
  let α₂ : quadOrder D :=
    ⟨((u₂ : ℂ) + (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2,
      (hmem u₂ (x 1)).mpr (hmod u₂ (x 1) hdvd_u₂)⟩
  let γ : quadOrder D :=
    ⟨((r : ℂ) + (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2,
      (hmem r s).mpr (hmod r s hdvd_r)⟩
  let β₁ : quadOrder D :=
    ⟨((w₁ : ℂ) + (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2,
      (hmem w₁ (x 2)).mpr (hmod w₁ (x 2) hdvd_w₁)⟩
  let β₂ : quadOrder D :=
    ⟨((w₂ : ℂ) + (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2,
      (hmem w₂ (x 3)).mpr (hmod w₂ (x 3) hdvd_w₂)⟩
  have hα₁_coe : (α₁ : ℂ) = ((syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
      (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
    have hq : ((syzygyU1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) =
        syzygyU1 (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      simp [syzygyU1, syzygyY, syzygyZ]
    have hu₁c : (u₁ : ℂ) = syzygyU1 (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      rw [← hq, ← hu₁]; push_cast; rfl
    change ((u₁ : ℂ) + (x 0 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 = _
    rw [hu₁c]
  have hα₂_coe : (α₂ : ℂ) = ((syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
      (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
    have hq : ((syzygyU2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) =
        syzygyU2 (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      simp [syzygyU2, syzygyY, syzygyZ]
    have hu₂c : (u₂ : ℂ) = syzygyU2 (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      rw [← hq, ← hu₂]; push_cast; rfl
    change ((u₂ : ℂ) + (x 1 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 = _
    rw [hu₂c]
  have hγ_coe : (γ : ℂ) = ((syzygyR (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
      (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
    have hq : ((syzygyR (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) =
        syzygyR (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      simp [syzygyR]
    have hrc : (r : ℂ) = syzygyR (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      rw [← hq, ← hr]; push_cast; rfl
    change ((r : ℂ) + (s : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 = _
    rw [hrc]
  have hβ₁_coe : (β₁ : ℂ) = ((syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
      (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
    have hq : ((syzygyW1 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) =
        syzygyW1 (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      simp [syzygyW1]
    have hw₁c : (w₁ : ℂ) = syzygyW1 (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      rw [← hq, ← hw₁]; push_cast; rfl
    change ((w₁ : ℂ) + (x 2 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 = _
    rw [hw₁c]
  have hβ₂_coe : (β₂ : ℂ) = ((syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) : ℂ) +
      (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 := by
    have hq : ((syzygyW2 (fun i => (x i : ℚ)) (s : ℚ) : ℚ) : ℂ) =
        syzygyW2 (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      simp [syzygyW2]
    have hw₂c : (w₂ : ℂ) = syzygyW2 (fun i => ((x i : ℚ) : ℂ)) ((s : ℚ) : ℂ) := by
      rw [← hq, ← hw₂]; push_cast; rfl
    change ((w₂ : ℂ) + (x 3 : ℂ) * (Complex.I * (Real.sqrt D : ℂ))) / 2 = _
    rw [hw₂c]
  -- Step 3: Compute norms and nonzeroness of α₁, α₂, γ, β₁, β₂ via `syzygy_forward`
  have hsq_ne : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hfwd := syzygy_forward (fun i => (x i : ℚ)) (s : ℚ) hsq_ne
  have hnorm_α₁Z : u₁ ^ 2 + (D : ℤ) * x 0 ^ 2 = 4 * ((y ^ 2 * z : ℕ) : ℤ) := by
    have hq := hfwd.2.2.2.2.2.2.2.2.2.1
    rw [syzygyAlpha1, syzygyNorm_half, ← hu₁, ← hD, ← hy, ← hz] at hq
    have hq4 : ((u₁ : ℚ) ^ 2 + (D : ℚ) * (x 0 : ℚ) ^ 2) = 4 * ((y : ℚ) ^ 2 * (z : ℚ)) := by
      linarith
    exact_mod_cast hq4
  have hnorm_α₂Z : u₂ ^ 2 + (D : ℤ) * x 1 ^ 2 = 4 * ((y * z ^ 2 : ℕ) : ℤ) := by
    have hq := hfwd.2.2.2.2.2.2.2.2.2.2.1
    rw [syzygyAlpha2, syzygyNorm_half, ← hu₂, ← hD, ← hy, ← hz] at hq
    have hq4 : ((u₂ : ℚ) ^ 2 + (D : ℚ) * (x 1 : ℚ) ^ 2) = 4 * ((y : ℚ) * (z : ℚ) ^ 2) := by
      linarith
    exact_mod_cast hq4
  have hnorm_γZ : r ^ 2 + (D : ℤ) * s ^ 2 = 4 * ((y * z : ℕ) : ℤ) := by
    have hq := hfwd.2.2.2.2.2.2.2.2.2.2.2.1
    rw [syzygyGamma, syzygyNorm_half, ← hr, ← hD, ← hy, ← hz] at hq
    have hq4 : ((r : ℚ) ^ 2 + (D : ℚ) * (s : ℚ) ^ 2) = 4 * ((y : ℚ) * (z : ℚ)) := by
      linarith
    exact_mod_cast hq4
  have hnorm_β₁Z : w₁ ^ 2 + (D : ℤ) * x 2 ^ 2 = 4 * ((y ^ 3 : ℕ) : ℤ) := by
    have hq := hfwd.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [syzygyBeta1, syzygyNorm_half, ← hw₁, ← hD, ← hy] at hq
    have hq4 : ((w₁ : ℚ) ^ 2 + (D : ℚ) * (x 2 : ℚ) ^ 2) = 4 * (y : ℚ) ^ 3 := by
      linarith
    exact_mod_cast hq4
  have hnorm_β₂Z : w₂ ^ 2 + (D : ℤ) * x 3 ^ 2 = 4 * ((z ^ 3 : ℕ) : ℤ) := by
    have hq := hfwd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [syzygyBeta2, syzygyNorm_half, ← hw₂, ← hD, ← hz] at hq
    have hq4 : ((w₂ : ℚ) ^ 2 + (D : ℚ) * (x 3 : ℚ) ^ 2) = 4 * (z : ℚ) ^ 3 := by
      linarith
    exact_mod_cast hq4
  obtain ⟨hα₁_ne, hα₁_norm⟩ :=
    quadOrder_elem_ne_zero_and_norm hD_neg (show (α₁ : ℂ) = _ from rfl) hnorm_α₁Z (by positivity)
  obtain ⟨hα₂_ne, hα₂_norm⟩ :=
    quadOrder_elem_ne_zero_and_norm hD_neg (show (α₂ : ℂ) = _ from rfl) hnorm_α₂Z (by positivity)
  obtain ⟨hγ_ne, hγ_norm⟩ :=
    quadOrder_elem_ne_zero_and_norm hD_neg (show (γ : ℂ) = _ from rfl) hnorm_γZ (by positivity)
  obtain ⟨hβ₁_ne, hβ₁_norm⟩ :=
    quadOrder_elem_ne_zero_and_norm hD_neg (show (β₁ : ℂ) = _ from rfl) hnorm_β₁Z (by positivity)
  obtain ⟨hβ₂_ne, hβ₂_norm⟩ :=
    quadOrder_elem_ne_zero_and_norm hD_neg (show (β₂ : ℂ) = _ from rfl) hnorm_β₂Z (by positivity)
  -- Step 4: Coprimality facts
  have hcop : Nat.Coprime f (s * (y : ℤ) * (z : ℤ)).natAbs := by
    rw [Nat.Coprime]
    simpa [Int.gcd] using hgcd
  have hy_cop : Nat.Coprime y f := by
    have hdvd : y ∣ (s * (y : ℤ) * (z : ℤ)).natAbs := by
      have : (y : ℤ) ∣ s * (y : ℤ) * (z : ℤ) := ⟨s * (z : ℤ), by ring⟩
      simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr this
    exact (hcop.coprime_dvd_right hdvd).symm
  have hz_cop : Nat.Coprime z f := by
    have hdvd : z ∣ (s * (y : ℤ) * (z : ℤ)).natAbs := by
      have : (z : ℤ) ∣ s * (y : ℤ) * (z : ℤ) := ⟨s * (y : ℤ), by ring⟩
      simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr this
    exact (hcop.coprime_dvd_right hdvd).symm
  have hα₁_cop : Nat.Coprime (idealNorm D (Ideal.span {α₁})) f := by
    rw [hα₁_norm]; exact (hy_cop.pow_left 2).mul_left hz_cop
  have hα₂_cop : Nat.Coprime (idealNorm D (Ideal.span {α₂})) f := by
    rw [hα₂_norm]; exact hy_cop.mul_left (hz_cop.pow_left 2)
  have hγ_cop : Nat.Coprime (idealNorm D (Ideal.span {γ})) f := by
    rw [hγ_norm]; exact hy_cop.mul_left hz_cop
  have hβ₁_cop : Nat.Coprime (idealNorm D (Ideal.span {β₁})) f := by
    rw [hβ₁_norm]; exact hy_cop.pow_left 3
  have hβ₂_cop : Nat.Coprime (idealNorm D (Ideal.span {β₂})) f := by
    rw [hβ₂_norm]; exact hz_cop.pow_left 3
  -- Step 5: Obtain Cox extension-contraction homomorphism `ι : quadOrder D →+* quadInt D₀`
  obtain ⟨ι, hι, ⟨hext, hcontr, hext_mul, hcontr_mul⟩, hinv_of_cop, hcomap_prin, _⟩ :=
    cox_ideal_ext_contr_bijection D D₀ f hD_neg hD₀ hf hDf
  have hι_inj : Function.Injective ι := by
    intro a b hab
    apply Subtype.ext
    rw [← hι a, ← hι b, hab]
  have hspan_ne_bot : ∀ ξ : quadOrder D, ξ ≠ 0 → Ideal.span {ι ξ} ≠ ⊥ := by
    intro ξ hξ
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact fun h => hξ (hι_inj (h.trans (map_zero ι).symm))
  have hα₁'_ne : Ideal.span {ι α₁} ≠ ⊥ := hspan_ne_bot α₁ hα₁_ne
  have hα₂'_ne : Ideal.span {ι α₂} ≠ ⊥ := hspan_ne_bot α₂ hα₂_ne
  have hγ'_ne : Ideal.span {ι γ} ≠ ⊥ := hspan_ne_bot γ hγ_ne
  have hβ₁'_ne : Ideal.span {ι β₁} ≠ ⊥ := hspan_ne_bot β₁ hβ₁_ne
  have hβ₂'_ne : Ideal.span {ι β₂} ≠ ⊥ := hspan_ne_bot β₂ hβ₂_ne
  -- Step 6: Apply `bijection_local_valuations` to get local exponents at every prime `p`
  have hloc := bijection_local_valuations x s (y : ℤ) (z : ℤ) r D u₁ u₂ w₁ w₂ D₀ f
    (ι α₁) (ι α₂) (ι γ) (ι β₁) (ι β₂) hvalid_orig
    (by exact_mod_cast hy) (by exact_mod_cast hz) hr hD hu₁ hu₂ hw₁ hw₂
    hD₀ hf hf_odd hDf hcop
    (hι α₁) (hι α₂) (hι γ) (hι β₁) (hι β₂)
  let Sp : ∀ p : ℕ, p.Prime → Finset (Ideal (quadInt D₀)) :=
    fun p hp => (hloc p hp).choose
  let e1p : ∀ p : ℕ, p.Prime → Ideal (quadInt D₀) → ℕ :=
    fun p hp => (hloc p hp).choose_spec.choose
  let e2p : ∀ p : ℕ, p.Prime → Ideal (quadInt D₀) → ℕ :=
    fun p hp => (hloc p hp).choose_spec.choose_spec.choose
  have hloc_spec : ∀ (p : ℕ) (hp : p.Prime),
      (∀ P : Ideal (quadInt D₀),
        P ∈ Sp p hp ↔ P.IsPrime ∧ Ideal.span {(p : quadInt D₀)} ≤ P) ∧
      (∀ P : Ideal (quadInt D₀), P ∉ Sp p hp → e1p p hp P = 0 ∧ e2p p hp P = 0) ∧
      ((p ∣ f ∨ (Ideal.span {(p : quadInt D₀)}).IsPrime) →
        (∀ P ∈ Sp p hp, e1p p hp P = 0 ∧ e2p p hp P = 0) ∧
        padicValInt p (y : ℤ) = 0 ∧ padicValInt p (z : ℤ) = 0) ∧
      (¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ P ∈ Sp p hp, P ^ (e1p p hp P))) ∧
        ¬ (Ideal.span {(p : quadInt D₀)} ∣ (∏ P ∈ Sp p hp, P ^ (e2p p hp P))) ∧
        (∀ P ∈ Sp p hp, P ^ 2 = Ideal.span {(p : quadInt D₀)} →
          e1p p hp P ≤ 1 ∧ e2p p hp P ≤ 1) ∧
        (∀ P ∈ Sp p hp, P ≠ Ideal.map (maxOrderConj D₀).toRingHom P →
          min (e1p p hp P) (e1p p hp (Ideal.map (maxOrderConj D₀).toRingHom P)) = 0 ∧
          min (e2p p hp P) (e2p p hp (Ideal.map (maxOrderConj D₀).toRingHom P)) = 0)) ∧
      ((∑ P ∈ Sp p hp, padicValNat p (maxIdealNorm D₀ P) * e1p p hp P) =
          padicValInt p (y : ℤ) ∧
        (∑ P ∈ Sp p hp, padicValNat p (maxIdealNorm D₀ P) * e2p p hp P) =
          padicValInt p (z : ℤ)) ∧
      (∀ P ∈ Sp p hp,
        multiplicity P (Ideal.span {ι α₁}) =
          2 * e1p p hp P + e2p p hp (Ideal.map (maxOrderConj D₀).toRingHom P) ∧
        multiplicity P (Ideal.span {ι α₂}) =
          e1p p hp (Ideal.map (maxOrderConj D₀).toRingHom P) + 2 * e2p p hp P ∧
        multiplicity P (Ideal.span {ι γ}) = e1p p hp P + e2p p hp P ∧
        multiplicity P (Ideal.span {ι β₁}) = 3 * e1p p hp P ∧
        multiplicity P (Ideal.span {ι β₂}) = 3 * e2p p hp P) :=
    fun p hp => (hloc p hp).choose_spec.choose_spec.choose_spec
  -- Helper properties of local products
  let K1 : ℕ → Ideal (quadInt D₀) := fun p =>
    if hp : p.Prime then ∏ P ∈ Sp p hp, P ^ (e1p p hp P) else ⊤
  let K2 : ℕ → Ideal (quadInt D₀) := fun p =>
    if hp : p.Prime then ∏ P ∈ Sp p hp, P ^ (e2p p hp P) else ⊤
  have hSp_ne_bot : ∀ (p : ℕ) (hp : p.Prime) (P : Ideal (quadInt D₀)),
      P ∈ Sp p hp → P ≠ ⊥ := by
    intro p hp P hP hbot
    have hle := ((hloc_spec p hp).1 P).mp hP |>.2
    rw [hbot, le_bot_iff, Ideal.span_singleton_eq_bot] at hle
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hle
  have hK1_ne_bot : ∀ p : ℕ, K1 p ≠ ⊥ := by
    intro p
    dsimp [K1]
    split_ifs with hp
    · exact Finset.prod_ne_zero_iff.mpr (fun P hP => pow_ne_zero _ (hSp_ne_bot p hp P hP))
    · exact top_ne_bot
  have hK2_ne_bot : ∀ p : ℕ, K2 p ≠ ⊥ := by
    intro p
    dsimp [K2]
    split_ifs with hp
    · exact Finset.prod_ne_zero_iff.mpr (fun P hP => pow_ne_zero _ (hSp_ne_bot p hp P hP))
    · exact top_ne_bot
  have hmult_K1 : ∀ (p : ℕ) (hp : p.Prime) (Q : Ideal (quadInt D₀)),
      Q ≠ ⊥ → Q.IsPrime → multiplicity Q (K1 p) = e1p p hp Q := by
    intro p hp Q hQ0 hQ
    simp only [K1, dif_pos hp]
    rw [quadInt_ideal_multiplicity_finset_prod _ _ hQ0 hQ
      (fun P hP => pow_ne_zero _ (hSp_ne_bot p hp P hP))]
    have hterm : ∀ P ∈ Sp p hp,
        multiplicity Q (P ^ e1p p hp P) = if Q = P then e1p p hp P else 0 := by
      intro P hP
      have hP0 := hSp_ne_bot p hp P hP
      have hPp := ((hloc_spec p hp).1 P).mp hP |>.1
      rw [quadInt_ideal_multiplicity_pow hQ0 hQ hP0,
        quadInt_ideal_multiplicity_prime hQ0 hQ hP0 hPp]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hQS : Q ∈ Sp p hp
    · simp [Finset.sum_ite_eq, hQS]
    · simp [Finset.sum_ite_eq, hQS, ((hloc_spec p hp).2.1 Q hQS).1]
  have hmult_K2 : ∀ (p : ℕ) (hp : p.Prime) (Q : Ideal (quadInt D₀)),
      Q ≠ ⊥ → Q.IsPrime → multiplicity Q (K2 p) = e2p p hp Q := by
    intro p hp Q hQ0 hQ
    simp only [K2, dif_pos hp]
    rw [quadInt_ideal_multiplicity_finset_prod _ _ hQ0 hQ
      (fun P hP => pow_ne_zero _ (hSp_ne_bot p hp P hP))]
    have hterm : ∀ P ∈ Sp p hp,
        multiplicity Q (P ^ e2p p hp P) = if Q = P then e2p p hp P else 0 := by
      intro P hP
      have hP0 := hSp_ne_bot p hp P hP
      have hPp := ((hloc_spec p hp).1 P).mp hP |>.1
      rw [quadInt_ideal_multiplicity_pow hQ0 hQ hP0,
        quadInt_ideal_multiplicity_prime hQ0 hQ hP0 hPp]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hQS : Q ∈ Sp p hp
    · simp [Finset.sum_ite_eq, hQS]
    · simp [Finset.sum_ite_eq, hQS, ((hloc_spec p hp).2.1 Q hQS).2]
  have he_zero_of_not_dvd : ∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ y * z →
      ∀ Q : Ideal (quadInt D₀), e1p p hp Q = 0 ∧ e2p p hp Q = 0 := by
    intro p hp hndvd Q
    by_cases hQS : Q ∈ Sp p hp
    · have hny : ¬ p ∣ y := fun h => hndvd (dvd_mul_of_dvd_left h z)
      have hnz : ¬ p ∣ z := fun h => hndvd (dvd_mul_of_dvd_right h y)
      have hvy : padicValInt p (y : ℤ) = 0 := by
        rw [padicValInt, Int.natAbs_natCast, padicValNat.eq_zero_of_not_dvd hny]
      have hvz : padicValInt p (z : ℤ) = 0 := by
        rw [padicValInt, Int.natAbs_natCast, padicValNat.eq_zero_of_not_dvd hnz]
      have hsum1 := (hloc_spec p hp).2.2.2.2.1.1
      have hsum2 := (hloc_spec p hp).2.2.2.2.1.2
      rw [hvy, Finset.sum_eq_zero_iff] at hsum1
      rw [hvz, Finset.sum_eq_zero_iff] at hsum2
      have hQ_info := ((hloc_spec p hp).1 Q).mp hQS
      have hvp_pos := quadInt_padicValNat_norm_pos hD₀ hp hQ_info.1 hQ_info.2
      constructor
      · exact (mul_eq_zero.mp (hsum1 Q hQS)).resolve_left (by omega)
      · exact (mul_eq_zero.mp (hsum2 Q hQS)).resolve_left (by omega)
    · exact (hloc_spec p hp).2.1 Q hQS
  -- Step 7: Define the maximal-order ideals `J₁` and `J₂`
  let J₁ : Ideal (quadInt D₀) := ∏ p ∈ (y * z).primeFactors, K1 p
  let J₂ : Ideal (quadInt D₀) := ∏ p ∈ (y * z).primeFactors, K2 p
  have hJ₁_ne_bot : J₁ ≠ ⊥ := Finset.prod_ne_zero_iff.mpr (fun p _ => hK1_ne_bot p)
  have hJ₂_ne_bot : J₂ ≠ ⊥ := Finset.prod_ne_zero_iff.mpr (fun p _ => hK2_ne_bot p)
  -- Key characterization of prime lying under `Q` and multiplicities of `J₁, J₂`
  have hSp_disj : ∀ (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (Q : Ideal (quadInt D₀)),
      Q ∈ Sp p hp → Q ∈ Sp q hq → p = q := by
    intro p q hp hq Q hQp hQq
    have hQp' := ((hloc_spec p hp).1 Q).mp hQp
    have hQq' := ((hloc_spec q hq).1 Q).mp hQq
    by_contra hne
    have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
    have hbez : (Nat.gcdA p q : quadInt D₀) * (p : quadInt D₀) +
        (Nat.gcdB p q : quadInt D₀) * (q : quadInt D₀) = 1 := by
      have hZ : (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q = 1 := by
        simpa [hcop_pq.gcd_eq_one] using (Nat.gcd_eq_gcd_ab p q).symm
      have hcast := congrArg (Int.cast (R := quadInt D₀)) hZ
      push_cast at hcast
      simpa [mul_comm] using hcast
    have hpQ : (p : quadInt D₀) ∈ Q := hQp'.2 (Ideal.subset_span (Set.mem_singleton _))
    have hqQ : (q : quadInt D₀) ∈ Q := hQq'.2 (Ideal.subset_span (Set.mem_singleton _))
    have h1Q : (1 : quadInt D₀) ∈ Q := by
      rw [← hbez]
      exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hqQ)
    exact hQp'.1.ne_top (Ideal.eq_top_of_isUnit_mem Q h1Q isUnit_one)
  have hmult_J₁_of_mem : ∀ (q : ℕ) (hq : q.Prime) (Q : Ideal (quadInt D₀)),
      Q ∈ Sp q hq → multiplicity Q J₁ = e1p q hq Q := by
    intro q hq Q hQq
    have hQ0 := hSp_ne_bot q hq Q hQq
    have hQp := ((hloc_spec q hq).1 Q).mp hQq |>.1
    rw [quadInt_ideal_multiplicity_finset_prod _ _ hQ0 hQp (fun p _ => hK1_ne_bot p)]
    have hterm : ∀ p ∈ (y * z).primeFactors,
        multiplicity Q (K1 p) = if p = q then e1p q hq Q else 0 := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      rw [hmult_K1 p hp Q hQ0 hQp]
      split_ifs with hpq
      · subst hpq; rfl
      · have hnot : Q ∉ Sp p hp := fun hQp_mem => hpq (hSp_disj p q hp hq Q hQp_mem hQq)
        exact ((hloc_spec p hp).2.1 Q hnot).1
    rw [Finset.sum_congr rfl hterm]
    by_cases hq_mem : q ∈ (y * z).primeFactors
    · simp [Finset.sum_ite_eq', hq_mem]
    · simp only [Finset.sum_ite_eq', hq_mem, ↓reduceIte]
      have hndvd : ¬ q ∣ y * z := fun hd =>
        hq_mem (Nat.mem_primeFactors.mpr ⟨hq, hd, by positivity⟩)
      exact (he_zero_of_not_dvd q hq hndvd Q).1.symm
  have hmult_J₂_of_mem : ∀ (q : ℕ) (hq : q.Prime) (Q : Ideal (quadInt D₀)),
      Q ∈ Sp q hq → multiplicity Q J₂ = e2p q hq Q := by
    intro q hq Q hQq
    have hQ0 := hSp_ne_bot q hq Q hQq
    have hQp := ((hloc_spec q hq).1 Q).mp hQq |>.1
    rw [quadInt_ideal_multiplicity_finset_prod _ _ hQ0 hQp (fun p _ => hK2_ne_bot p)]
    have hterm : ∀ p ∈ (y * z).primeFactors,
        multiplicity Q (K2 p) = if p = q then e2p q hq Q else 0 := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      rw [hmult_K2 p hp Q hQ0 hQp]
      split_ifs with hpq
      · subst hpq; rfl
      · have hnot : Q ∉ Sp p hp := fun hQp_mem => hpq (hSp_disj p q hp hq Q hQp_mem hQq)
        exact ((hloc_spec p hp).2.1 Q hnot).2
    rw [Finset.sum_congr rfl hterm]
    by_cases hq_mem : q ∈ (y * z).primeFactors
    · simp [Finset.sum_ite_eq', hq_mem]
    · simp only [Finset.sum_ite_eq', hq_mem, ↓reduceIte]
      have hndvd : ¬ q ∣ y * z := fun hd =>
        hq_mem (Nat.mem_primeFactors.mpr ⟨hq, hd, by positivity⟩)
      exact (he_zero_of_not_dvd q hq hndvd Q).2.symm
  have hexists_Sp : ∀ Q : Ideal (quadInt D₀), Q ≠ ⊥ → Q.IsPrime →
      ∃ (q : ℕ) (hq : q.Prime), Q ∈ Sp q hq := by
    intro Q hQ0 hQp
    obtain ⟨q, ⟨hq, hcomap⟩, _⟩ := (quadInt_prime_splitting D₀ hD₀).2.1 Q hQ0 hQp
    refine ⟨q, hq, ((hloc_spec q hq).1 Q).mpr ⟨hQp, ?_⟩⟩
    rw [Ideal.span_singleton_le_iff_mem]
    have hqZ : (q : ℤ) ∈ Ideal.comap (algebraMap ℤ (quadInt D₀)) Q := by
      rw [hcomap]; exact Ideal.subset_span (Set.mem_singleton _)
    simpa using hqZ
  have hconj_mem_Sp : ∀ (q : ℕ) (hq : q.Prime) (Q : Ideal (quadInt D₀)),
      Q ∈ Sp q hq → Ideal.map (maxOrderConj D₀).toRingHom Q ∈ Sp q hq := by
    intro q hq Q hQq
    have hQq' := ((hloc_spec q hq).1 Q).mp hQq
    have : Q.IsPrime := hQq'.1
    refine ((hloc_spec q hq).1 _).mpr ⟨Ideal.map_isPrime_of_equiv (maxOrderConj D₀), ?_⟩
    rw [Ideal.span_singleton_le_iff_mem]
    have hqQ : (q : quadInt D₀) ∈ Q := hQq'.2 (Ideal.subset_span (Set.mem_singleton _))
    have hmem_map := Ideal.mem_map_of_mem (maxOrderConj D₀).toRingHom hqQ
    simpa [map_natCast] using hmem_map
  -- Step 8: Five ideal identities in `quadInt D₀`
  let J₁c := Ideal.map (maxOrderConj D₀).toRingHom J₁
  let J₂c := Ideal.map (maxOrderConj D₀).toRingHom J₂
  have hJ₁c_ne_bot : J₁c ≠ ⊥ := ideal_map_maxOrderConj_ne_bot D₀ hJ₁_ne_bot
  have hJ₂c_ne_bot : J₂c ≠ ⊥ := ideal_map_maxOrderConj_ne_bot D₀ hJ₂_ne_bot
  have hJ_α₁ : J₁ ^ 2 * J₂c = Ideal.span {ι α₁} := by
    apply quadInt_ideal_eq_of_multiplicity_eq (mul_ne_zero (pow_ne_zero 2 hJ₁_ne_bot) hJ₂c_ne_bot)
      hα₁'_ne
    intro Q hQ0 hQp
    obtain ⟨q, hq, hQq⟩ := hexists_Sp Q hQ0 hQp
    rw [quadInt_ideal_multiplicity_mul hQ0 hQp (pow_ne_zero 2 hJ₁_ne_bot) hJ₂c_ne_bot,
      quadInt_ideal_multiplicity_pow hQ0 hQp hJ₁_ne_bot 2,
      quadInt_ideal_multiplicity_map_conj hQ0 hQp hJ₂_ne_bot,
      hmult_J₁_of_mem q hq Q hQq,
      hmult_J₂_of_mem q hq _ (hconj_mem_Sp q hq Q hQq)]
    exact ((hloc_spec q hq).2.2.2.2.2 Q hQq).1.symm
  have hJ_α₂ : J₁c * J₂ ^ 2 = Ideal.span {ι α₂} := by
    apply quadInt_ideal_eq_of_multiplicity_eq (mul_ne_zero hJ₁c_ne_bot (pow_ne_zero 2 hJ₂_ne_bot))
      hα₂'_ne
    intro Q hQ0 hQp
    obtain ⟨q, hq, hQq⟩ := hexists_Sp Q hQ0 hQp
    rw [quadInt_ideal_multiplicity_mul hQ0 hQp hJ₁c_ne_bot (pow_ne_zero 2 hJ₂_ne_bot),
      quadInt_ideal_multiplicity_pow hQ0 hQp hJ₂_ne_bot 2,
      quadInt_ideal_multiplicity_map_conj hQ0 hQp hJ₁_ne_bot,
      hmult_J₁_of_mem q hq _ (hconj_mem_Sp q hq Q hQq),
      hmult_J₂_of_mem q hq Q hQq]
    exact ((hloc_spec q hq).2.2.2.2.2 Q hQq).2.1.symm
  have hJ_γ : J₁ * J₂ = Ideal.span {ι γ} := by
    apply quadInt_ideal_eq_of_multiplicity_eq (mul_ne_zero hJ₁_ne_bot hJ₂_ne_bot) hγ'_ne
    intro Q hQ0 hQp
    obtain ⟨q, hq, hQq⟩ := hexists_Sp Q hQ0 hQp
    rw [quadInt_ideal_multiplicity_mul hQ0 hQp hJ₁_ne_bot hJ₂_ne_bot,
      hmult_J₁_of_mem q hq Q hQq, hmult_J₂_of_mem q hq Q hQq]
    exact ((hloc_spec q hq).2.2.2.2.2 Q hQq).2.2.1.symm
  have hJ_β₁ : J₁ ^ 3 = Ideal.span {ι β₁} := by
    apply quadInt_ideal_eq_of_multiplicity_eq (pow_ne_zero 3 hJ₁_ne_bot) hβ₁'_ne
    intro Q hQ0 hQp
    obtain ⟨q, hq, hQq⟩ := hexists_Sp Q hQ0 hQp
    rw [quadInt_ideal_multiplicity_pow hQ0 hQp hJ₁_ne_bot 3,
      hmult_J₁_of_mem q hq Q hQq]
    exact ((hloc_spec q hq).2.2.2.2.2 Q hQq).2.2.2.1.symm
  have hJ_β₂ : J₂ ^ 3 = Ideal.span {ι β₂} := by
    apply quadInt_ideal_eq_of_multiplicity_eq (pow_ne_zero 3 hJ₂_ne_bot) hβ₂'_ne
    intro Q hQ0 hQp
    obtain ⟨q, hq, hQq⟩ := hexists_Sp Q hQ0 hQp
    rw [quadInt_ideal_multiplicity_pow hQ0 hQp hJ₂_ne_bot 3,
      hmult_J₂_of_mem q hq Q hQq]
    exact ((hloc_spec q hq).2.2.2.2.2 Q hQq).2.2.2.2.symm
  -- Step 9: Norms, coprimality, and primitivity of `J₁` and `J₂`
  have hnorm_mul := (quadInt_prime_splitting D₀ hD₀).2.2.1.2
  have hnorm_cube : ∀ J : Ideal (quadInt D₀), J ≠ ⊥ →
      maxIdealNorm D₀ (J ^ 3) = (maxIdealNorm D₀ J) ^ 3 := by
    intro J hJ
    rw [show J ^ 3 = J * (J * J) by ring,
      hnorm_mul J (J * J) hJ (mul_ne_zero hJ hJ),
      hnorm_mul J J hJ hJ]
    ring
  have hJ₁_norm : maxIdealNorm D₀ J₁ = y := by
    have hcop_b1 : IsCoprimeIdeal D (Ideal.span {β₁}) f :=
      ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hβ₁_ne, hβ₁_cop⟩
    have hmap_b1 : Ideal.map ι (Ideal.span {β₁}) = Ideal.span {ι β₁} := by
      rw [Ideal.map_span, Set.image_singleton]
    have h3 : (maxIdealNorm D₀ J₁) ^ 3 = y ^ 3 := by
      rw [← hnorm_cube J₁ hJ₁_ne_bot, hJ_β₁, ← hmap_b1, (hext _ hcop_b1).2.2.2, hβ₁_norm]
    exact Nat.pow_left_injective (by norm_num : 3 ≠ 0) h3
  have hJ₂_norm : maxIdealNorm D₀ J₂ = z := by
    have hcop_b2 : IsCoprimeIdeal D (Ideal.span {β₂}) f :=
      ⟨by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hβ₂_ne, hβ₂_cop⟩
    have hmap_b2 : Ideal.map ι (Ideal.span {β₂}) = Ideal.span {ι β₂} := by
      rw [Ideal.map_span, Set.image_singleton]
    have h3 : (maxIdealNorm D₀ J₂) ^ 3 = z ^ 3 := by
      rw [← hnorm_cube J₂ hJ₂_ne_bot, hJ_β₂, ← hmap_b2, (hext _ hcop_b2).2.2.2, hβ₂_norm]
    exact Nat.pow_left_injective (by norm_num : 3 ≠ 0) h3
  have hJ₁_cop : IsCoprimeMaxIdeal D₀ J₁ f := ⟨hJ₁_ne_bot, by rw [hJ₁_norm]; exact hy_cop⟩
  have hJ₂_cop : IsCoprimeMaxIdeal D₀ J₂ f := ⟨hJ₂_ne_bot, by rw [hJ₂_norm]; exact hz_cop⟩
  have hJ₁c_cop : IsCoprimeMaxIdeal D₀ J₁c f :=
    ⟨hJ₁c_ne_bot, by rw [maxIdealNorm_map_maxOrderConj, hJ₁_norm]; exact hy_cop⟩
  have hJ₂c_cop : IsCoprimeMaxIdeal D₀ J₂c f :=
    ⟨hJ₂c_ne_bot, by rw [maxIdealNorm_map_maxOrderConj, hJ₂_norm]; exact hz_cop⟩
  have hJ₁_prim : IsPrimitiveMaxIdeal D₀ J₁ := by
    intro m hm hle
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    rcases hpm with ⟨k, rfl⟩
    have hle_p : J₁ ≤ Ideal.span {(p : quadInt D₀)} := by
      refine hle.trans ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(k : quadInt D₀), by push_cast; rfl⟩
    have hdvd_p : Ideal.span {(p : quadInt D₀)} ∣ J₁ := Ideal.dvd_iff_le.mpr hle_p
    have hsp_ne : Ideal.span {(p : quadInt D₀)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
    have hdvd_K1 : Ideal.span {(p : quadInt D₀)} ∣ K1 p := by
      apply quadInt_ideal_dvd_of_multiplicity_le hsp_ne (hK1_ne_bot p)
      intro Q hQ0 hQp
      by_cases hQS : Q ∈ Sp p hp
      · rw [hmult_K1 p hp Q hQ0 hQp, ← hmult_J₁_of_mem p hp Q hQS]
        exact quadInt_ideal_multiplicity_le_of_dvd hQ0 hQp hJ₁_ne_bot hdvd_p
      · have hnot_dvd : ¬ Q ∣ Ideal.span {(p : quadInt D₀)} := by
          rw [Ideal.dvd_iff_le]
          exact fun h => hQS (((hloc_spec p hp).1 Q).mpr ⟨hQp, h⟩)
        have hzero : multiplicity Q (Ideal.span {(p : quadInt D₀)}) = 0 := by
          by_contra hpos
          have h1 : 1 ≤ multiplicity Q (Ideal.span {(p : quadInt D₀)}) := by omega
          have := (quadInt_ideal_pow_dvd_iff_le_multiplicity hQ0 hQp hsp_ne 1).mpr h1
          rw [pow_one] at this
          exact hnot_dvd this
        rw [hzero]
        exact Nat.zero_le _
    simp only [K1, dif_pos hp] at hdvd_K1
    exact (hloc_spec p hp).2.2.2.1.1 hdvd_K1
  have hJ₂_prim : IsPrimitiveMaxIdeal D₀ J₂ := by
    intro m hm hle
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    rcases hpm with ⟨k, rfl⟩
    have hle_p : J₂ ≤ Ideal.span {(p : quadInt D₀)} := by
      refine hle.trans ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨(k : quadInt D₀), by push_cast; rfl⟩
    have hdvd_p : Ideal.span {(p : quadInt D₀)} ∣ J₂ := Ideal.dvd_iff_le.mpr hle_p
    have hsp_ne : Ideal.span {(p : quadInt D₀)} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
    have hdvd_K2 : Ideal.span {(p : quadInt D₀)} ∣ K2 p := by
      apply quadInt_ideal_dvd_of_multiplicity_le hsp_ne (hK2_ne_bot p)
      intro Q hQ0 hQp
      by_cases hQS : Q ∈ Sp p hp
      · rw [hmult_K2 p hp Q hQ0 hQp, ← hmult_J₂_of_mem p hp Q hQS]
        exact quadInt_ideal_multiplicity_le_of_dvd hQ0 hQp hJ₂_ne_bot hdvd_p
      · have hnot_dvd : ¬ Q ∣ Ideal.span {(p : quadInt D₀)} := by
          rw [Ideal.dvd_iff_le]
          exact fun h => hQS (((hloc_spec p hp).1 Q).mpr ⟨hQp, h⟩)
        have hzero : multiplicity Q (Ideal.span {(p : quadInt D₀)}) = 0 := by
          by_contra hpos
          have h1 : 1 ≤ multiplicity Q (Ideal.span {(p : quadInt D₀)}) := by omega
          have := (quadInt_ideal_pow_dvd_iff_le_multiplicity hQ0 hQp hsp_ne 1).mpr h1
          rw [pow_one] at this
          exact hnot_dvd this
        rw [hzero]
        exact Nat.zero_le _
    simp only [K2, dif_pos hp] at hdvd_K2
    exact (hloc_spec p hp).2.2.2.1.2.1 hdvd_K2
  -- Step 10: Contract `J₁, J₂` to `quadOrder D`
  let I₁ : Ideal (quadOrder D) := Ideal.comap ι J₁
  let I₂ : Ideal (quadOrder D) := Ideal.comap ι J₂
  have hI₁_props := hcontr J₁ hJ₁_cop
  have hI₂_props := hcontr J₂ hJ₂_cop
  have hI₁_prim : IsPrimitiveIdeal D I₁ := by
    intro m hm hle
    apply hJ₁_prim m hm
    calc J₁ = Ideal.map ι I₁ := hI₁_props.2.1.symm
      _ ≤ Ideal.map ι (Ideal.span {(m : quadOrder D)}) := Ideal.map_mono hle
      _ = Ideal.span {(m : quadInt D₀)} := by
          rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hI₂_prim : IsPrimitiveIdeal D I₂ := by
    intro m hm hle
    apply hJ₂_prim m hm
    calc J₂ = Ideal.map ι I₂ := hI₂_props.2.1.symm
      _ ≤ Ideal.map ι (Ideal.span {(m : quadOrder D)}) := Ideal.map_mono hle
      _ = Ideal.span {(m : quadInt D₀)} := by
          rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hJ₁_sq_cop : IsCoprimeMaxIdeal D₀ (J₁ ^ 2) f := by
    rw [sq]; exact (hcontr_mul J₁ J₁ hJ₁_cop hJ₁_cop).1
  have hI₁_sq_eq : Ideal.comap ι (J₁ ^ 2) = I₁ ^ 2 := by
    rw [sq, sq]; exact (hcontr_mul J₁ J₁ hJ₁_cop hJ₁_cop).2
  have hJ₂_sq_cop : IsCoprimeMaxIdeal D₀ (J₂ ^ 2) f := by
    rw [sq]; exact (hcontr_mul J₂ J₂ hJ₂_cop hJ₂_cop).1
  have hI₂_sq_eq : Ideal.comap ι (J₂ ^ 2) = I₂ ^ 2 := by
    rw [sq, sq]; exact (hcontr_mul J₂ J₂ hJ₂_cop hJ₂_cop).2
  have hI_α₁ : I₁ ^ 2 * Ideal.map (orderConj D).toRingHom I₂ = Ideal.span {α₁} := by
    rw [← hI₁_sq_eq, ← hI₂_props.2.2.1, ← (hcontr_mul (J₁ ^ 2) J₂c hJ₁_sq_cop hJ₂c_cop).2,
      hJ_α₁, hcomap_prin α₁ hα₁_cop]
  have hI_α₂ : Ideal.map (orderConj D).toRingHom I₁ * I₂ ^ 2 = Ideal.span {α₂} := by
    rw [← hI₁_props.2.2.1, ← hI₂_sq_eq, ← (hcontr_mul J₁c (J₂ ^ 2) hJ₁c_cop hJ₂_sq_cop).2,
      hJ_α₂, hcomap_prin α₂ hα₂_cop]
  have hI_γ : I₁ * I₂ = Ideal.span {γ} := by
    rw [← (hcontr_mul J₁ J₂ hJ₁_cop hJ₂_cop).2, hJ_γ, hcomap_prin γ hγ_cop]
  have hI_β₁ : I₁ ^ 3 = Ideal.span {β₁} := by
    rw [pow_succ, ← hI₁_sq_eq, ← (hcontr_mul (J₁ ^ 2) J₁ hJ₁_sq_cop hJ₁_cop).2,
      ← pow_succ, hJ_β₁, hcomap_prin β₁ hβ₁_cop]
  have hI_β₂ : I₂ ^ 3 = Ideal.span {β₂} := by
    rw [pow_succ, ← hI₂_sq_eq, ← (hcontr_mul (J₂ ^ 2) J₂ hJ₂_sq_cop hJ₂_cop).2,
      ← pow_succ, hJ_β₂, hcomap_prin β₂ hβ₂_cop]
  -- Step 11: Assemble existence, uniqueness, and invertibility
  refine ⟨α₁, α₂, γ, β₁, β₂, hα₁_coe, hα₂_coe, hγ_coe, hβ₁_coe, hβ₂_coe, ?_, ?_⟩
  · refine ⟨(I₁, I₂),
      ⟨hI₁_prim, hI₂_prim, hI₁_props.1, hI₂_props.1,
        hI₁_props.2.2.2.trans hJ₁_norm, hI₂_props.2.2.2.trans hJ₂_norm,
        hI_α₁, hI_α₂, hI_γ, hI_β₁, hI_β₂⟩,
      ?_⟩
    rintro ⟨A₁, A₂⟩ ⟨_, _, hA₁_cop, hA₂_cop, _, _, _, _, _, hA₁_cube, hA₂_cube⟩
    have hA₁_ext_cop := (hext A₁ hA₁_cop).1
    have hA₂_ext_cop := (hext A₂ hA₂_cop).1
    have hmap_A₁ : Ideal.map ι A₁ = J₁ := by
      apply quadInt_ideal_eq_of_multiplicity_eq hA₁_ext_cop.1 hJ₁_ne_bot
      intro Q hQ0 hQp
      have hcube : (Ideal.map ι A₁) ^ 3 = J₁ ^ 3 := by
        rw [← Ideal.map_pow, hA₁_cube, Ideal.map_span, Set.image_singleton, hJ_β₁]
      have hm := congrArg (multiplicity Q) hcube
      rw [quadInt_ideal_multiplicity_pow hQ0 hQp hA₁_ext_cop.1 3,
        quadInt_ideal_multiplicity_pow hQ0 hQp hJ₁_ne_bot 3] at hm
      omega
    have hmap_A₂ : Ideal.map ι A₂ = J₂ := by
      apply quadInt_ideal_eq_of_multiplicity_eq hA₂_ext_cop.1 hJ₂_ne_bot
      intro Q hQ0 hQp
      have hcube : (Ideal.map ι A₂) ^ 3 = J₂ ^ 3 := by
        rw [← Ideal.map_pow, hA₂_cube, Ideal.map_span, Set.image_singleton, hJ_β₂]
      have hm := congrArg (multiplicity Q) hcube
      rw [quadInt_ideal_multiplicity_pow hQ0 hQp hA₂_ext_cop.1 3,
        quadInt_ideal_multiplicity_pow hQ0 hQp hJ₂_ne_bot 3] at hm
      omega
    ext1
    · calc A₁ = Ideal.comap ι (Ideal.map ι A₁) := (hext A₁ hA₁_cop).2.1.symm
        _ = Ideal.comap ι J₁ := by rw [hmap_A₁]
    · calc A₂ = Ideal.comap ι (Ideal.map ι A₂) := (hext A₂ hA₂_cop).2.1.symm
        _ = Ideal.comap ι J₂ := by rw [hmap_A₂]
  · intro I hI
    exact ⟨(hinv_of_cop I.1 hI.2.2.1).2.1, (hinv_of_cop I.2 hI.2.2.2.1).2.1⟩

end Cl3DhN2Lattice
end
