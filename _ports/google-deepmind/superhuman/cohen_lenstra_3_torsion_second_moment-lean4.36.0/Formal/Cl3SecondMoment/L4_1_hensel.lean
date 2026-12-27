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
import Formal.Cl3SecondMoment.D_v1_zero_tuple
import Formal.Cl3SecondMoment.L1_unit_cube_roots
import Formal.Cl3SecondMoment.L4_1_red
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_rank2_pair

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

private lemma natCard_le_of_injective {α β : Type*} [Finite β]
    (f : α → β) (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  have : Finite α := Finite.of_injective f hf
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

private lemma natCard_eq_zero_of_isEmpty {α : Type*} [IsEmpty α] : Nat.card α = 0 :=
  Nat.eq_zero_of_le_zero <|
    (natCard_le_of_injective (fun x : α => (isEmptyElim x : Fin 0))
      (fun x => isEmptyElim x)).trans_eq (Nat.card_fin 0)

private lemma natCard_le_one_of_subsingleton {α : Type*} [Subsingleton α] : Nat.card α ≤ 1 :=
  (natCard_le_of_injective (fun _ : α => (0 : Fin 1))
    (fun _ _ _ => Subsingleton.elim _ _)).trans_eq (Nat.card_fin 1)

private lemma natCard_le_mul_of_fiber_bound {α β : Type*} [Finite α] [Finite β]
    (g : α → β) (M : ℕ) (hM : ∀ b : β, Nat.card { a : α // g a = b } ≤ M) :
    Nat.card α ≤ Nat.card β * M := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc Fintype.card α
      = Fintype.card (Σ b : β, { a : α // g a = b }) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv g)).symm
    _ = ∑ b : β, Fintype.card { a : α // g a = b } := Fintype.card_sigma
    _ ≤ ∑ _b : β, M := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Nat.card_eq_fintype_card]
        exact hM b
    _ = Fintype.card β * M := by simp

private lemma zmod_intCast_eq_iff_dvd_sub {n : ℕ} {x y : ℤ} :
    (x : ZMod n) = (y : ZMod n) ↔ (n : ℤ) ∣ x - y := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma isUnit_intCast_zmod_prime_pow {p e : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) : IsUnit (x : ZMod (p ^ e)) := by
  have hcop : Nat.Coprime x.natAbs (p ^ e) := by
    refine Nat.Coprime.pow_right e ?_
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    exact hx (Int.natCast_dvd.mpr hd)
  have hu : IsUnit ((x.natAbs : ℕ) : ZMod (p ^ e)) :=
    (ZMod.isUnit_iff_coprime x.natAbs (p ^ e)).mpr hcop
  rcases Int.natAbs_eq x with h | h
  · rw [h, Int.cast_natCast]
    exact hu
  · rw [h, Int.cast_neg, Int.cast_natCast]
    rcases hu with ⟨u, hu⟩
    rw [← hu]
    exact IsUnit.of_mul_eq_one (-((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)))
      (by rw [neg_mul_neg, ← Units.val_mul, mul_inv_cancel, Units.val_one])

private lemma isUnit_natCast_zmod_prime_pow {p e : ℕ} (hp : p.Prime) {m : ℕ}
    (hm : ¬ p ∣ m) : IsUnit (m : ZMod (p ^ e)) := by
  have hcop : Nat.Coprime m (p ^ e) :=
    Nat.Coprime.pow_right e (hp.coprime_iff_not_dvd.mpr hm).symm
  exact (ZMod.isUnit_iff_coprime m (p ^ e)).mpr hcop

private lemma isUnit_of_sq_eq_unit {R : Type*} [CommRing R] {a : R} {u : Rˣ}
    (ha : a ^ 2 = (u : R)) : IsUnit a :=
  IsUnit.of_mul_eq_one (a * ((u⁻¹ : Rˣ) : R))
    (by rw [← mul_assoc, ← sq, ha, ← Units.val_mul, mul_inv_cancel, Units.val_one])

private lemma pow_dvd_of_pow_add_dvd_pow_mul {p : ℕ} (hp : p.Prime) {m n : ℕ} {E : ℤ}
    (h : (p : ℤ) ^ (m + n) ∣ (p : ℤ) ^ m * E) : (p : ℤ) ^ n ∣ E := by
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero))).mp h

private lemma pow_dvd_left_of_not_dvd {p : ℕ} (hp : p.Prime) {n : ℕ} {A F : ℤ}
    (h : (p : ℤ) ^ n ∣ A * F) (hF : ¬ (p : ℤ) ∣ F) : (p : ℤ) ^ n ∣ A := by
  have hcop : Nat.Coprime (p ^ n) F.natAbs :=
    Nat.Coprime.pow_left n (hp.coprime_iff_not_dvd.mpr fun hd => hF (Int.natCast_dvd.mpr hd))
  rw [← Int.natCast_pow, Int.natCast_dvd] at h ⊢
  rw [Int.natAbs_mul] at h
  exact hcop.dvd_of_dvd_mul_right h

private lemma prime_dvd_of_dvd_sq {p : ℕ} (hp : p.Prime) {x : ℤ}
    (h : (p : ℤ) ∣ x ^ 2) : (p : ℤ) ∣ x := by
  rw [Int.natCast_dvd] at h ⊢
  rw [Int.natAbs_pow] at h
  exact hp.dvd_of_dvd_pow h

private lemma prime_not_dvd_mul_int {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) : ¬ (p : ℤ) ∣ x * y := by
  intro h
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  rcases hp.dvd_mul.mp h with h1 | h2
  · exact hx (Int.natCast_dvd.mpr h1)
  · exact hy (Int.natCast_dvd.mpr h2)

private lemma prod_prime_pow_dvd_of_dvd {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ^ f p ∣ m) :
    (∏ p ∈ s, p ^ f p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ f p) (∏ q ∈ s, q ^ f q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hpq : p ≠ q := fun h => hp (h ▸ hq)
      exact ((Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hpq).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd p (Finset.mem_insert_self p s))
      (ih hs_prime fun q hq => hdvd q (Finset.mem_insert_of_mem hq))

private lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) {q : ℤ} (hq : q ≠ 0) :
    ∃ q' : ℤ, q = (p : ℤ) ^ (q.natAbs.factorization p) * q' ∧ ¬ (p : ℤ) ∣ q' := by
  set k := q.natAbs.factorization p
  have hna : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hq
  have hdvd : p ^ k ∣ q.natAbs := Nat.ordProj_dvd q.natAbs p
  have hdvdZ : ((p : ℤ) ^ k) ∣ q := by
    rw [← Int.natCast_pow]
    exact Int.natCast_dvd.mpr hdvd
  rcases hdvdZ with ⟨q', hq'⟩
  refine ⟨q', hq', ?_⟩
  intro hpq'
  rcases hpq' with ⟨r, hr⟩
  have hpow1 : (p : ℤ) ^ (k + 1) ∣ q := by
    refine ⟨r, ?_⟩
    rw [hq', hr, pow_succ]
    ring
  have hpow1_nat : p ^ (k + 1) ∣ q.natAbs := by
    rw [← Int.natCast_dvd, Int.natCast_pow]
    exact hpow1
  have hle := (hp.pow_dvd_iff_le_factorization hna).mp hpow1_nat
  omega

private lemma zmod_mul_injective {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    Function.Injective (fun x : ZMod (d * m) =>
      (ZMod.castHom (dvd_mul_right d m) (ZMod d) x,
       (⟨x.val / d, Nat.div_lt_of_lt_mul (by
         have : NeZero (d * m) := ⟨Nat.mul_ne_zero hd.ne' hm.ne'⟩
         exact ZMod.val_lt x)⟩ : Fin m))) := by
  have : NeZero (d * m) := ⟨Nat.mul_ne_zero hd.ne' hm.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  intro x y hxy
  have h1 : ZMod.castHom (dvd_mul_right d m) (ZMod d) x =
            ZMod.castHom (dvd_mul_right d m) (ZMod d) y := congrArg Prod.fst hxy
  have h2 : x.val / d = y.val / d := congrArg (fun p => p.2.val) hxy
  have hmod : x.val % d = y.val % d := by
    have hx : (ZMod.castHom (dvd_mul_right d m) (ZMod d) x).val = x.val % d := by
      calc (ZMod.castHom (dvd_mul_right d m) (ZMod d) x).val
          = (ZMod.castHom (dvd_mul_right d m) (ZMod d) (x.val : ZMod (d * m))).val := by
              rw [ZMod.natCast_zmod_val]
        _ = ((x.val : ZMod d)).val := by rw [map_natCast]
        _ = x.val % d := ZMod.val_natCast d x.val
    have hy : (ZMod.castHom (dvd_mul_right d m) (ZMod d) y).val = y.val % d := by
      calc (ZMod.castHom (dvd_mul_right d m) (ZMod d) y).val
          = (ZMod.castHom (dvd_mul_right d m) (ZMod d) (y.val : ZMod (d * m))).val := by
              rw [ZMod.natCast_zmod_val]
        _ = ((y.val : ZMod d)).val := by rw [map_natCast]
        _ = y.val % d := ZMod.val_natCast d y.val
    rw [← hx, ← hy, h1]
  have hval : x.val = y.val := by
    rw [← Nat.div_add_mod x.val d, ← Nat.div_add_mod y.val d, h2, hmod]
  exact ZMod.val_injective (d * m) hval

private lemma zmod_eq_mul_injective {n d m : ℕ} (hn : n = d * m) (hd : 0 < d) (hm : 0 < m) :
    Function.Injective (fun x : ZMod n =>
      (ZMod.castHom (hn ▸ dvd_mul_right d m) (ZMod d) x,
       (⟨x.val / d, Nat.div_lt_of_lt_mul (by
         have : NeZero n := ⟨by rw [hn]; exact Nat.mul_ne_zero hd.ne' hm.ne'⟩
         rw [← hn]
         exact ZMod.val_lt x)⟩ : Fin m))) := by
  subst hn
  exact zmod_mul_injective hd hm

private lemma isV1ZeroTuple_swap01 {B : ℝ} {d2 d3 d4 m2 m3 m4 : ℕ} {q2 q3 q4 : ℤ}
    (ht : IsV1ZeroTuple B ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩) :
    IsV1ZeroTuple B ⟨d3, d2, d4, m3, m2, m4, q3, q2, q4⟩ := by
  let t : V1ZeroTuple := ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩
  let t' : V1ZeroTuple := ⟨d3, d2, d4, m3, m2, m4, q3, q2, q4⟩
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hd : ∀ i : Fin 3, t'.d i = t.d (σ i) := fun i => by fin_cases i <;> rfl
  have hm : ∀ i : Fin 3, t'.m i = t.m (σ i) := fun i => by fin_cases i <;> rfl
  have hq : ∀ i : Fin 3, t'.q i = t.q (σ i) := fun i => by fin_cases i <;> rfl
  have hX : ∀ i : Fin 3, t'.X i = t.X (σ i) := fun i => by fin_cases i <;> rfl
  refine
    { d_pos := fun j => by rw [hd]; exact ht.d_pos (σ j)
      m_pos := fun j => by rw [hm]; exact ht.m_pos (σ j)
      q_ne_zero := fun j => by rw [hq]; exact ht.q_ne_zero (σ j)
      d_squarefree := fun j => by rw [hd]; exact ht.d_squarefree (σ j)
      d_coprime := fun j k hjk => by rw [hd, hd]; exact ht.d_coprime _ _ (σ.injective.ne hjk)
      d_m_coprime := fun j k => by rw [hd, hm]; exact ht.d_m_coprime _ _
      q_dm_coprime := fun j k l h1 h2 h3 => by
        rw [hq, hd, hm, hd, hm]
        exact ht.q_dm_coprime _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)
      ddmm_lt := fun j k l h1 h2 h3 => by
        rw [hd, hd, hm, hm]
        exact ht.ddmm_lt _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)
      ddq_lt := fun j k l h1 h2 h3 => by
        rw [hd, hd, hq]
        exact ht.ddq_lt _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)
      qq_dvd := fun j k l h1 h2 h3 => by
        rw [hq, hq, hX, hX, hX]
        exact ht.qq_dvd _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)
      qprod_sq_dvd := fun j k l h1 h2 h3 => by
        rw [hX, hX, hX]
        have h := ht.qprod_sq_dvd _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)
        have hprod : t'.q2 * t'.q3 * t'.q4 = t.q2 * t.q3 * t.q4 := by
          dsimp [t, t']
          ring
        rwa [hprod] }

private lemma card_m4_le_card_X4_mul {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (A4 : ℤ) (hA4 : ¬ (p : ℤ) ∣ A4) (P : ℕ → Prop)
    (hPm : ∀ m4, P m4 → ¬ p ∣ m4) :
    Nat.card { r : ZMod (p ^ e) // ∃ m4 : ℕ, (m4 : ZMod (p ^ e)) = r ∧ P m4 } ≤
      Nat.card { v : ZMod (p ^ e) //
        ∃ m4 : ℕ, ((A4 * (m4 : ℤ) ^ 3 : ℤ) : ZMod (p ^ e)) = v ∧ P m4 } *
        (if p = 2 then 1 else 3) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let S := { r : ZMod (p ^ e) // ∃ m4 : ℕ, (m4 : ZMod (p ^ e)) = r ∧ P m4 }
  let T := { v : ZMod (p ^ e) // ∃ m4 : ℕ, ((A4 * (m4 : ℤ) ^ 3 : ℤ) : ZMod (p ^ e)) = v ∧ P m4 }
  let uA4 : (ZMod (p ^ e))ˣ := (isUnit_intCast_zmod_prime_pow hp hA4).unit
  let g : S → T := fun r =>
    ⟨(A4 : ZMod (p ^ e)) * r.1 ^ 3, by
      rcases r.2 with ⟨m4, hm4, hP⟩
      refine ⟨m4, ?_, hP⟩
      rw [← hm4]
      push_cast
      rfl⟩
  refine natCard_le_mul_of_fiber_bound g (if p = 2 then 1 else 3) fun v => ?_
  have hv_unit : IsUnit v.1 := by
    rcases v.2 with ⟨m4, hm4, hP⟩
    rw [← hm4]
    push_cast
    exact (isUnit_intCast_zmod_prime_pow hp hA4).mul
      ((isUnit_natCast_zmod_prime_pow hp (hPm m4 hP)).pow 3)
  let uv : (ZMod (p ^ e))ˣ := hv_unit.unit
  let U : (ZMod (p ^ e))ˣ := uA4⁻¹ * uv
  have hfib_inj : Function.Injective (fun r : { a : S // g a = v } =>
      (⟨(by
          rcases r.1.2 with ⟨m4, hm4, hP⟩
          rw [← hm4]
          exact isUnit_natCast_zmod_prime_pow hp (hPm m4 hP) : IsUnit r.1.1).unit,
        by
          apply Units.ext
          push_cast
          have hgr : (A4 : ZMod (p ^ e)) * r.1.1 ^ 3 = v.1 := congrArg Subtype.val r.2
          have h1 : (uA4 : ZMod (p ^ e)) * r.1.1 ^ 3 = (uv : ZMod (p ^ e)) := by
            simpa [uA4, uv] using hgr
          calc r.1.1 ^ 3
              = (uA4⁻¹ : (ZMod (p ^ e))ˣ) * ((uA4 : ZMod (p ^ e)) * r.1.1 ^ 3) := by
                  rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = (uA4⁻¹ : (ZMod (p ^ e))ˣ) * (uv : ZMod (p ^ e)) := by rw [h1]⟩ :
        { x : (ZMod (p ^ e))ˣ // x ^ 3 = U })) := by
    intro r₁ r₂ h
    have hval : r₁.1.1 = r₂.1.1 := by
      have h' := congrArg (fun x => (x.1 : ZMod (p ^ e))) h
      simpa using h'
    exact Subtype.ext (Subtype.ext hval)
  calc Nat.card { a : S // g a = v }
      ≤ Nat.card { x : (ZMod (p ^ e))ˣ // x ^ 3 = U } := natCard_le_of_injective _ hfib_inj
    _ ≤ (if p = 2 then 1 else 3) := by
        have hcr := card_unit_cube_roots_prime_pow hp he U
        split_ifs with hp2
        · exact (hcr.2.1 hp2).le
        · exact hcr.1

private lemma local_bound_of_le
    (B : ℝ) (d2 d3 d4 m2 m3 : ℕ) (q2 q3 q4 : ℤ)
    (hq2 : q2 ≠ 0) (hq3 : q3 ≠ 0) (hq4 : q4 ≠ 0)
    (p : ℕ) (hp : p.Prime) (hp_dvd : (p : ℤ) ∣ q2 * q3)
    (hle : q2.natAbs.factorization p ≤ q3.natAbs.factorization p) :
    Nat.card { r : ZMod (p ^ (q2.natAbs.factorization p + q3.natAbs.factorization p)) //
        ∃ m4 : ℕ,
          (m4 : ZMod (p ^ (q2.natAbs.factorization p + q3.natAbs.factorization p))) = r ∧
          IsV1ZeroTuple B ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩ } ≤
      (if p = 2 then 8 else 6) := by
  set a := q2.natAbs.factorization p
  set b := q3.natAbs.factorization p
  set c := q4.natAbs.factorization p
  let P : ℕ → Prop := fun m4 => IsV1ZeroTuple B ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩
  have : NeZero (p ^ (a + b)) := ⟨pow_ne_zero (a + b) hp.ne_zero⟩
  by_cases hne : ∃ m4 : ℕ, P m4
  swap
  · have : IsEmpty { r : ZMod (p ^ (a + b)) // ∃ m4 : ℕ, (m4 : ZMod (p ^ (a + b))) = r ∧ P m4 } :=
      ⟨fun ⟨_, m4, _, hP⟩ => hne ⟨m4, hP⟩⟩
    rw [natCard_eq_zero_of_isEmpty]
    split_ifs <;> omega
  rcases hne with ⟨m4₀, hm4₀⟩
  have hab : 1 ≤ a + b := by
    have hd : p ∣ q2.natAbs * q3.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp hp_dvd
    have h1 : 1 ≤ (q2.natAbs * q3.natAbs).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization
        (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hq2) (Int.natAbs_ne_zero.mpr hq3)), pow_one]
      exact hd
    rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hq2) (Int.natAbs_ne_zero.mpr hq3)] at h1
    simpa [a, b] using h1
  have hb : 1 ≤ b := by omega
  have hp_dvd_q3 : p ∣ q3.natAbs := by
    have h1 : p ^ 1 ∣ q3.natAbs :=
      (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hq3)).mpr hb
    simpa using h1
  -- From p ∣ |q3|, get p ∤ d2, m2, d4, and for any valid m4, p ∤ m4
  have hcop_q3 : ∀ m4, P m4 → Nat.Coprime q3.natAbs (d2 * m2 * d4 * m4) := fun m4 hP =>
    hP.q_dm_coprime 1 0 2 (by decide) (by decide) (by decide)
  have hndvd_from_q3 : ∀ m4, P m4 → ¬ p ∣ d2 * m2 * d4 * m4 := by
    intro m4 hP hd
    have h1 : p ∣ Nat.gcd q3.natAbs (d2 * m2 * d4 * m4) := Nat.dvd_gcd hp_dvd_q3 hd
    rw [(hcop_q3 m4 hP).gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hp_ndvd_d2 : ¬ p ∣ d2 := fun h =>
    hndvd_from_q3 m4₀ hm4₀ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hp_ndvd_m2 : ¬ p ∣ m2 := fun h =>
    hndvd_from_q3 m4₀ hm4₀ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hp_ndvd_d4 : ¬ p ∣ d4 := fun h =>
    hndvd_from_q3 m4₀ hm4₀ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hp_ndvd_m4 : ∀ m4, P m4 → ¬ p ∣ m4 := fun m4 hP h =>
    hndvd_from_q3 m4 hP (dvd_mul_of_dvd_right h _)
  -- Factor q2, q3, q4 as prime powers times coprime parts
  rcases exists_prime_pow_mul_not_dvd hp hq2 with ⟨q2s, hq2_eq, hq2s_ndvd⟩
  rcases exists_prime_pow_mul_not_dvd hp hq3 with ⟨q3s, hq3_eq, hq3s_ndvd⟩
  rcases exists_prime_pow_mul_not_dvd hp hq4 with ⟨q4s, hq4_eq, hq4s_ndvd⟩
  set X2s : ℤ := (d2 : ℤ) * (m2 : ℤ) ^ 3 * q2s ^ 2
  set X3s : ℤ := (d3 : ℤ) * (m3 : ℤ) ^ 3 * q3s ^ 2
  set A4 : ℤ := (d4 : ℤ) * q4s ^ 2
  have hp_ndvd_d4Z : ¬ (p : ℤ) ∣ (d4 : ℤ) := fun h => hp_ndvd_d4 (Int.natCast_dvd_natCast.mp h)
  have hp_ndvd_d2Z : ¬ (p : ℤ) ∣ (d2 : ℤ) := fun h => hp_ndvd_d2 (Int.natCast_dvd_natCast.mp h)
  have hp_ndvd_m2Z : ¬ (p : ℤ) ∣ (m2 : ℤ) := fun h => hp_ndvd_m2 (Int.natCast_dvd_natCast.mp h)
  have hA4_ndvd : ¬ (p : ℤ) ∣ A4 :=
    prime_not_dvd_mul_int hp hp_ndvd_d4Z (fun h => hq4s_ndvd (prime_dvd_of_dvd_sq hp h))
  have hX2s_ndvd : ¬ (p : ℤ) ∣ X2s := by
    refine prime_not_dvd_mul_int hp
      (prime_not_dvd_mul_int hp hp_ndvd_d2Z ?_)
      (fun h => hq2s_ndvd (prime_dvd_of_dvd_sq hp h))
    intro h
    rw [Int.natCast_dvd, Int.natAbs_pow] at h
    exact hp_ndvd_m2 (hp.dvd_of_dvd_pow h)
  have hX4s_ndvd : ∀ m4, P m4 → ¬ (p : ℤ) ∣ A4 * (m4 : ℤ) ^ 3 := by
    intro m4 hP
    refine prime_not_dvd_mul_int hp hA4_ndvd ?_
    intro h
    rw [Int.natCast_dvd, Int.natAbs_pow] at h
    exact hp_ndvd_m4 m4 hP (hp.dvd_of_dvd_pow h)
  -- Express X2, X3, X4 in terms of X2s, X3s, A4
  have hX2_eq : ∀ m4, v1ZeroX2 ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩ = (p : ℤ) ^ (2 * a) * X2s := by
    intro m4
    simp only [v1ZeroX2, X2s]
    rw [hq2_eq, mul_pow, ← pow_mul, mul_comm a 2]
    ring
  have hX3_eq : ∀ m4, v1ZeroX3 ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩ = (p : ℤ) ^ (2 * b) * X3s := by
    intro m4
    simp only [v1ZeroX3, X3s]
    rw [hq3_eq, mul_pow, ← pow_mul, mul_comm b 2]
    ring
  have hX4_eq : ∀ m4, v1ZeroX4 ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩ =
      (p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) := by
    intro m4
    simp only [v1ZeroX4, A4]
    rw [hq4_eq, mul_pow, ← pow_mul, mul_comm c 2]
    ring
  -- Reduce to counting T = { v : ZMod (p ^ (a + b)) // ∃ m4, ((A4 * m4^3 : ℤ) : ZMod ...) = v ∧ P m4 }
  let T := { v : ZMod (p ^ (a + b)) //
    ∃ m4 : ℕ, ((A4 * (m4 : ℤ) ^ 3 : ℤ) : ZMod (p ^ (a + b))) = v ∧ P m4 }
  suffices hT : Nat.card T ≤ (if p = 2 then 8 else 2) by
    calc Nat.card { r : ZMod (p ^ (a + b)) //
            ∃ m4 : ℕ, (m4 : ZMod (p ^ (a + b))) = r ∧ P m4 }
        ≤ Nat.card T * (if p = 2 then 1 else 3) :=
          card_m4_le_card_X4_mul hp hab A4 hA4_ndvd P hp_ndvd_m4
      _ ≤ (if p = 2 then 8 else 2) * (if p = 2 then 1 else 3) :=
          Nat.mul_le_mul_right _ hT
      _ = (if p = 2 then 8 else 6) := by split_ifs <;> rfl
  -- Helper divisibilities from qq_dvd and qprod_sq_dvd
  have hqq201 : ∀ m4, P m4 →
      (p : ℤ) ^ (a + b) ∣
        (p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) - (p : ℤ) ^ (2 * a) * X2s - (p : ℤ) ^ (2 * b) * X3s := by
    intro m4 hP
    have h := hP.qq_dvd 2 0 1 (by decide) (by decide) (by decide)
    change q2 * q3 ∣ v1ZeroX4 _ - v1ZeroX2 _ - v1ZeroX3 _ at h
    rw [hX4_eq, hX2_eq, hX3_eq] at h
    refine dvd_trans ?_ h
    rw [hq2_eq, hq3_eq]
    exact ⟨q2s * q3s, by rw [pow_add]; ring⟩
  have hqq012 : ∀ m4, P m4 →
      (p : ℤ) ^ (b + c) ∣
        (p : ℤ) ^ (2 * a) * X2s - (p : ℤ) ^ (2 * b) * X3s - (p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) := by
    intro m4 hP
    have h := hP.qq_dvd 0 1 2 (by decide) (by decide) (by decide)
    change q3 * q4 ∣ v1ZeroX2 _ - v1ZeroX3 _ - v1ZeroX4 _ at h
    rw [hX4_eq, hX2_eq, hX3_eq] at h
    refine dvd_trans ?_ h
    rw [hq3_eq, hq4_eq]
    exact ⟨q3s * q4s, by rw [pow_add]; ring⟩
  have hqsq201 : ∀ m4, P m4 →
      (p : ℤ) ^ (2 * (a + b + c)) ∣
        4 * ((p : ℤ) ^ (2 * a) * X2s) * ((p : ℤ) ^ (2 * b) * X3s) -
          ((p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) - (p : ℤ) ^ (2 * a) * X2s -
            (p : ℤ) ^ (2 * b) * X3s) ^ 2 := by
    intro m4 hP
    have h := hP.qprod_sq_dvd 2 0 1 (by decide) (by decide) (by decide)
    change (q2 * q3 * q4) ^ 2 ∣
      4 * v1ZeroX2 _ * v1ZeroX3 _ - (v1ZeroX4 _ - v1ZeroX2 _ - v1ZeroX3 _) ^ 2 at h
    rw [hX4_eq, hX2_eq, hX3_eq] at h
    refine dvd_trans ?_ h
    rw [hq2_eq, hq3_eq, hq4_eq]
    exact ⟨(q2s * q3s * q4s) ^ 2, by rw [show 2 * (a + b + c) = 2 * a + 2 * b + 2 * c by omega,
      pow_add, pow_add, pow_mul, pow_mul, pow_mul]; ring⟩
  have hqsq012 : ∀ m4, P m4 →
      (p : ℤ) ^ (2 * (a + b + c)) ∣
        4 * ((p : ℤ) ^ (2 * b) * X3s) * ((p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3)) -
          ((p : ℤ) ^ (2 * a) * X2s - (p : ℤ) ^ (2 * b) * X3s -
            (p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3)) ^ 2 := by
    intro m4 hP
    have h := hP.qprod_sq_dvd 0 1 2 (by decide) (by decide) (by decide)
    change (q2 * q3 * q4) ^ 2 ∣
      4 * v1ZeroX3 _ * v1ZeroX4 _ - (v1ZeroX2 _ - v1ZeroX3 _ - v1ZeroX4 _) ^ 2 at h
    rw [hX4_eq, hX2_eq, hX3_eq] at h
    refine dvd_trans ?_ h
    rw [hq2_eq, hq3_eq, hq4_eq]
    exact ⟨(q2s * q3s * q4s) ^ 2, by rw [show 2 * (a + b + c) = 2 * a + 2 * b + 2 * c by omega,
      pow_add, pow_add, pow_mul, pow_mul, pow_mul]; ring⟩
  -- Case 0: a = 0
  by_cases ha0 : a = 0
  · have hc0 : c = 0 := by
      by_contra hc_ne
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc_ne
      have h1 := hqq201 m4₀ hm4₀
      rw [ha0, zero_add, mul_zero, pow_zero, one_mul] at h1
      have hp_dvd_diff : (p : ℤ) ∣
          (p : ℤ) ^ (2 * c) * (A4 * (m4₀ : ℤ) ^ 3) - X2s - (p : ℤ) ^ (2 * b) * X3s :=
        dvd_trans (dvd_pow_self (p : ℤ) (by omega : b ≠ 0)) h1
      have hp_dvd_X4 : (p : ℤ) ∣ (p : ℤ) ^ (2 * c) * (A4 * (m4₀ : ℤ) ^ 3) :=
        dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega : 2 * c ≠ 0)) _
      have hp_dvd_X3 : (p : ℤ) ∣ (p : ℤ) ^ (2 * b) * X3s :=
        dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega : 2 * b ≠ 0)) _
      have hp_dvd_X2 : (p : ℤ) ∣ X2s := by
        have hsub := dvd_sub (dvd_sub hp_dvd_X4 hp_dvd_X3) hp_dvd_diff
        have heq : (p : ℤ) ^ (2 * c) * (A4 * (m4₀ : ℤ) ^ 3) - (p : ℤ) ^ (2 * b) * X3s -
            ((p : ℤ) ^ (2 * c) * (A4 * (m4₀ : ℤ) ^ 3) - X2s - (p : ℤ) ^ (2 * b) * X3s) = X2s := by
          ring
        rwa [heq] at hsub
      exact hX2s_ndvd hp_dvd_X2
    have : Subsingleton T := by
      refine ⟨fun v₁ v₂ => Subtype.ext ?_⟩
      have hv_eq : ∀ v : T, v.1 = (X2s : ZMod (p ^ (a + b))) := by
        intro v
        rcases v.2 with ⟨m4, hm4, hP⟩
        have h1 := hqq201 m4 hP
        rw [ha0, hc0, mul_zero, pow_zero, one_mul, one_mul, zero_add] at h1
        have h2 : (p : ℤ) ^ b ∣ (p : ℤ) ^ (2 * b) * X3s :=
          dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : b ≤ 2 * b)) _
        have h3 : (p : ℤ) ^ (a + b) ∣ A4 * (m4 : ℤ) ^ 3 - X2s := by
          rw [ha0, zero_add]
          have := dvd_add h1 h2
          simpa using this
        rw [← hm4]
        exact zmod_intCast_eq_iff_dvd_sub.mpr (by rw [Nat.cast_pow]; exact h3)
      rw [hv_eq v₁, hv_eq v₂]
    have hle1 : Nat.card T ≤ 1 := natCard_le_one_of_subsingleton
    split_ifs <;> omega
  -- Now 1 ≤ a ≤ b
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hp_dvd_q2 : p ∣ q2.natAbs := by
    have h1 : p ^ 1 ∣ q2.natAbs :=
      (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hq2)).mpr ha1
    simpa using h1
  have hcop_q2 : Nat.Coprime q2.natAbs (d3 * m3 * d4 * m4₀) :=
    hm4₀.q_dm_coprime 0 1 2 (by decide) (by decide) (by decide)
  have hndvd_from_q2 : ¬ p ∣ d3 * m3 * d4 * m4₀ := by
    intro hd
    have h1 : p ∣ Nat.gcd q2.natAbs (d3 * m3 * d4 * m4₀) := Nat.dvd_gcd hp_dvd_q2 hd
    rw [hcop_q2.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hp_ndvd_d3 : ¬ p ∣ d3 := fun h =>
    hndvd_from_q2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hp_ndvd_m3 : ¬ p ∣ m3 := fun h =>
    hndvd_from_q2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hX3s_ndvd : ¬ (p : ℤ) ∣ X3s := by
    refine prime_not_dvd_mul_int hp
      (prime_not_dvd_mul_int hp (fun h => hp_ndvd_d3 (Int.natCast_dvd_natCast.mp h)) ?_)
      (fun h => hq3s_ndvd (prime_dvd_of_dvd_sq hp h))
    intro h
    rw [Int.natCast_dvd, Int.natAbs_pow] at h
    exact hp_ndvd_m3 (hp.dvd_of_dvd_pow h)
  -- Eliminate c < a
  have hca : a ≤ c := by
    by_contra hlt
    push Not at hlt
    have h1 := hqq201 m4₀ hm4₀
    have hpow : (p : ℤ) ^ (2 * c + 1) ∣
        (p : ℤ) ^ (2 * c) * (A4 * (m4₀ : ℤ) ^ 3) - (p : ℤ) ^ (2 * a) * X2s -
          (p : ℤ) ^ (2 * b) * X3s :=
      dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * c + 1 ≤ a + b)) h1
    have hd2 : (p : ℤ) ^ (2 * c + 1) ∣ (p : ℤ) ^ (2 * a) * X2s :=
      dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : 2 * c + 1 ≤ 2 * a)) _
    have hd3 : (p : ℤ) ^ (2 * c + 1) ∣ (p : ℤ) ^ (2 * b) * X3s :=
      dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : 2 * c + 1 ≤ 2 * b)) _
    have hd4 : (p : ℤ) ^ (2 * c + 1) ∣ (p : ℤ) ^ (2 * c) * (A4 * (m4₀ : ℤ) ^ 3) := by
      have := dvd_add (dvd_add hpow hd3) hd2
      simpa [sub_add_cancel] using this
    have hp_dvd_X4s : (p : ℤ) ∣ A4 * (m4₀ : ℤ) ^ 3 := by
      simpa [pow_one] using pow_dvd_of_pow_add_dvd_pow_mul hp hd4
    exact hX4s_ndvd m4₀ hm4₀ hp_dvd_X4s
  -- Eliminate a < b ∧ a < c
  have hcases : (a = b ∧ b = c) ∨ (a = b ∧ a < c) ∨ (a = c ∧ a < b) := by
    by_cases hab_eq : a = b
    · by_cases hac_eq : a = c
      · exact Or.inl ⟨hab_eq, by omega⟩
      · exact Or.inr (Or.inl ⟨hab_eq, by omega⟩)
    · by_cases hac_eq : a = c
      · exact Or.inr (Or.inr ⟨hac_eq, by omega⟩)
      · exfalso
        have h1 := hqq012 m4₀ hm4₀
        have hpow : (p : ℤ) ^ (2 * a + 1) ∣
            (p : ℤ) ^ (2 * a) * X2s - (p : ℤ) ^ (2 * b) * X3s -
              (p : ℤ) ^ (2 * c) * (A4 * (m4₀ : ℤ) ^ 3) :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * a + 1 ≤ b + c)) h1
        have hd3 : (p : ℤ) ^ (2 * a + 1) ∣ (p : ℤ) ^ (2 * b) * X3s :=
          dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : 2 * a + 1 ≤ 2 * b)) _
        have hd4 : (p : ℤ) ^ (2 * a + 1) ∣ (p : ℤ) ^ (2 * c) * (A4 * (m4₀ : ℤ) ^ 3) :=
          dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : 2 * a + 1 ≤ 2 * c)) _
        have hd2 : (p : ℤ) ^ (2 * a + 1) ∣ (p : ℤ) ^ (2 * a) * X2s := by
          have := dvd_add (dvd_add hpow hd4) hd3
          simpa [sub_add_cancel] using this
        have hp_dvd_X2s : (p : ℤ) ∣ X2s := by
          simpa [pow_one] using pow_dvd_of_pow_add_dvd_pow_mul hp hd2
        exact hX2s_ndvd hp_dvd_X2s
  -- Split into Cases 1, 2, 3
  rcases hcases with ⟨hab_eq, hbc_eq⟩ | ⟨hab_eq, hac_lt⟩ | ⟨hac_eq, hab_lt⟩
  · -- Case 1: a = b = c ≥ 1
    have hcong : ∀ m4, P m4 →
        (p : ℤ) ^ (a + b) ∣ 4 * X2s * X3s - (A4 * (m4 : ℤ) ^ 3 - X2s - X3s) ^ 2 := by
      intro m4 hP
      have h := hqsq201 m4 hP
      rw [show 2 * (a + b + c) = 4 * a + (a + b) by omega] at h
      have heq : 4 * ((p : ℤ) ^ (2 * a) * X2s) * ((p : ℤ) ^ (2 * b) * X3s) -
            ((p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) - (p : ℤ) ^ (2 * a) * X2s -
              (p : ℤ) ^ (2 * b) * X3s) ^ 2 =
          (p : ℤ) ^ (4 * a) * (4 * X2s * X3s - (A4 * (m4 : ℤ) ^ 3 - X2s - X3s) ^ 2) := by
        rw [show 2 * b = 2 * a by omega, show 2 * c = 2 * a by omega,
            show 4 * a = 2 * a + 2 * a by omega, pow_add]
        ring
      rw [heq] at h
      exact pow_dvd_of_pow_add_dvd_pow_mul hp h
    by_cases hp2 : p = 2
    · exfalso
      have h1 := hcong m4₀ hm4₀
      simp only [hp2, Nat.cast_ofNat] at h1
      have h2 : (2 : ℤ) ∣ 4 * X2s * X3s - (A4 * (m4₀ : ℤ) ^ 3 - X2s - X3s) ^ 2 :=
        dvd_trans (dvd_pow_self (2 : ℤ) (by omega : a + b ≠ 0)) h1
      have h3 : (2 : ℤ) ∣ (A4 * (m4₀ : ℤ) ^ 3 - X2s - X3s) ^ 2 := by
        have h4 : (2 : ℤ) ∣ 4 * X2s * X3s := ⟨2 * X2s * X3s, by ring⟩
        have := dvd_sub h4 h2
        simpa using this
      have h4 : (2 : ℤ) ∣ A4 * (m4₀ : ℤ) ^ 3 - X2s - X3s :=
        prime_dvd_of_dvd_sq Nat.prime_two h3
      have hm2a : ¬ (2 : ℤ) ∣ X2s := by simpa [hp2] using hX2s_ndvd
      have hm3a : ¬ (2 : ℤ) ∣ X3s := by simpa [hp2] using hX3s_ndvd
      have hm4a : ¬ (2 : ℤ) ∣ A4 * (m4₀ : ℤ) ^ 3 := by simpa [hp2] using hX4s_ndvd m4₀ hm4₀
      rw [Int.dvd_iff_emod_eq_zero] at h4 hm2a hm3a hm4a
      omega
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      have hp_ndvd4 : ¬ (p : ℤ) ∣ 4 := by
        intro h
        have h' : p ∣ 4 := Int.natCast_dvd_natCast.mp h
        have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by exact h')
        exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2) hp.two_le)
      have hW_ndvd : ¬ (p : ℤ) ∣ 4 * X2s * X3s :=
        prime_not_dvd_mul_int hp (prime_not_dvd_mul_int hp hp_ndvd4 hX2s_ndvd) hX3s_ndvd
      let uW : (ZMod (p ^ (a + b)))ˣ := (isUnit_intCast_zmod_prime_pow hp hW_ndvd).unit
      have hsq : ∀ v : T, (v.1 - (X2s : ZMod (p ^ (a + b))) - (X3s : ZMod (p ^ (a + b)))) ^ 2 =
          (uW : ZMod (p ^ (a + b))) := by
        intro v
        rcases v.2 with ⟨m4, hm4, hP⟩
        have h1 := hcong m4 hP
        have h2 : ((4 * X2s * X3s : ℤ) : ZMod (p ^ (a + b))) =
            (((A4 * (m4 : ℤ) ^ 3 - X2s - X3s) ^ 2 : ℤ) : ZMod (p ^ (a + b))) :=
          zmod_intCast_eq_iff_dvd_sub.mpr (by rw [Nat.cast_pow]; exact h1)
        rw [← hm4]
        simpa [uW, Int.cast_pow, Int.cast_sub] using h2.symm
      have hinj : Function.Injective (fun v : T =>
          (⟨(isUnit_of_sq_eq_unit (hsq v)).unit, by
              apply Units.ext
              simpa using hsq v⟩ : { x : (ZMod (p ^ (a + b)))ˣ // x ^ 2 = uW })) := by
        intro v₁ v₂ h
        have h' : v₁.1 - (X2s : ZMod (p ^ (a + b))) - (X3s : ZMod (p ^ (a + b))) =
            v₂.1 - (X2s : ZMod (p ^ (a + b))) - (X3s : ZMod (p ^ (a + b))) := by
          have := congrArg (fun x => (x.1 : ZMod (p ^ (a + b)))) h
          simpa using this
        exact Subtype.ext (by linear_combination h')
      rw [if_neg hp2]
      calc Nat.card T
          ≤ Nat.card { x : (ZMod (p ^ (a + b)))ˣ // x ^ 2 = uW } :=
            natCard_le_of_injective _ hinj
        _ ≤ 2 := (card_unit_cube_roots_prime_pow hp hab uW).2.2.2.2 hp_gt2
  · -- Case 2: 1 ≤ a = b < c
    set k := c - a
    have hk : 1 ≤ k := by omega
    have hu_ex : (p : ℤ) ^ k ∣ X2s - X3s := by
      have h1 := hqq012 m4₀ hm4₀
      rw [show b + c = 2 * a + k by omega] at h1
      have heq : (p : ℤ) ^ (2 * a) * X2s - (p : ℤ) ^ (2 * b) * X3s -
            (p : ℤ) ^ (2 * c) * (A4 * (m4₀ : ℤ) ^ 3) =
          (p : ℤ) ^ (2 * a) * (X2s - X3s - (p : ℤ) ^ (2 * k) * (A4 * (m4₀ : ℤ) ^ 3)) := by
        rw [show 2 * b = 2 * a by omega, show 2 * c = 2 * a + 2 * k by omega, pow_add]
        ring
      rw [heq] at h1
      have h2 := pow_dvd_of_pow_add_dvd_pow_mul hp h1
      have h3 : (p : ℤ) ^ k ∣ (p : ℤ) ^ (2 * k) * (A4 * (m4₀ : ℤ) ^ 3) :=
        dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : k ≤ 2 * k)) _
      have := dvd_add h2 h3
      simpa [sub_add_cancel] using this
    rcases hu_ex with ⟨u, hu⟩
    have hh_dvd : ∀ m4, P m4 →
        (p : ℤ) ^ (2 * a) ∣ (u - (p : ℤ) ^ k * (A4 * (m4 : ℤ) ^ 3)) ^ 2 -
          4 * X3s * (A4 * (m4 : ℤ) ^ 3) := by
      intro m4 hP
      have h := hqsq012 m4 hP
      rw [show 2 * (a + b + c) = (2 * a + 2 * c) + 2 * a by omega] at h
      have heq : 4 * ((p : ℤ) ^ (2 * b) * X3s) * ((p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3)) -
            ((p : ℤ) ^ (2 * a) * X2s - (p : ℤ) ^ (2 * b) * X3s -
              (p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3)) ^ 2 =
          (p : ℤ) ^ (2 * a + 2 * c) *
            (4 * X3s * (A4 * (m4 : ℤ) ^ 3) - (u - (p : ℤ) ^ k * (A4 * (m4 : ℤ) ^ 3)) ^ 2) := by
        have hdiff : (p : ℤ) ^ (2 * a) * X2s - (p : ℤ) ^ (2 * b) * X3s -
              (p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) =
            (p : ℤ) ^ (a + c) * (u - (p : ℤ) ^ k * (A4 * (m4 : ℤ) ^ 3)) := by
          have h1 : (p : ℤ) ^ (2 * a) * X2s - (p : ℤ) ^ (2 * b) * X3s =
              (p : ℤ) ^ (2 * a) * (X2s - X3s) := by
            rw [show 2 * b = 2 * a by omega]; ring
          rw [h1, hu, show 2 * c = (a + c) + k by omega, pow_add,
              show a + c = 2 * a + k by omega, pow_add]
          ring
        rw [hdiff, mul_pow, ← pow_mul, show (a + c) * 2 = 2 * a + 2 * c by omega,
            show 2 * b = 2 * a by omega, pow_add]
        ring
      rw [heq] at h
      have h' := pow_dvd_of_pow_add_dvd_pow_mul hp h
      exact dvd_neg.mp (by simpa [neg_sub] using h')
    by_cases hp2 : p = 2
    · rw [if_pos hp2]
      by_cases ha_eq1 : a = 1
      · have hle4 : Nat.card T ≤ Nat.card (ZMod (p ^ (a + b))) :=
          natCard_le_of_injective Subtype.val Subtype.val_injective
        rw [Nat.card_zmod, hp2, show a + b = 2 by omega] at hle4
        omega
      · have ha2 : 2 ≤ a := by omega
        -- Deduce 2 ∣ u
        have hu_even : (2 : ℤ) ∣ u := by
          have h1 := hh_dvd m4₀ hm4₀
          simp only [hp2, Nat.cast_ofNat] at h1
          have h2 : (4 : ℤ) ∣ (u - (2 : ℤ) ^ k * (A4 * (m4₀ : ℤ) ^ 3)) ^ 2 -
              4 * X3s * (A4 * (m4₀ : ℤ) ^ 3) :=
            dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ (2 * a) from by
              simpa using pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ 2 * a)) h1
          have h3 : (2 : ℤ) ∣ (u - (2 : ℤ) ^ k * (A4 * (m4₀ : ℤ) ^ 3)) ^ 2 := by
            have h4 : (4 : ℤ) ∣ 4 * X3s * (A4 * (m4₀ : ℤ) ^ 3) :=
              ⟨X3s * (A4 * (m4₀ : ℤ) ^ 3), by ring⟩
            exact dvd_trans (by norm_num : (2 : ℤ) ∣ 4) (by simpa [sub_add_cancel] using dvd_add h2 h4)
          have h4 := prime_dvd_of_dvd_sq Nat.prime_two h3
          have h5 : (2 : ℤ) ∣ (2 : ℤ) ^ k * (A4 * (m4₀ : ℤ) ^ 3) :=
            dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega : k ≠ 0)) _
          simpa [sub_add_cancel] using dvd_add h4 h5
        rcases hu_even with ⟨u1, hu1⟩
        have hht_dvd : ∀ m4, P m4 →
            (2 : ℤ) ^ (2 * a - 2) ∣
              (u1 - (2 : ℤ) ^ (k - 1) * (A4 * (m4 : ℤ) ^ 3)) ^ 2 - X3s * (A4 * (m4 : ℤ) ^ 3) := by
          intro m4 hP
          have h := hh_dvd m4 hP
          simp only [hp2, Nat.cast_ofNat] at h
          rw [hu1, show 2 * a = 2 + (2 * a - 2) by omega] at h
          have heq : (2 * u1 - (2 : ℤ) ^ k * (A4 * (m4 : ℤ) ^ 3)) ^ 2 -
                4 * X3s * (A4 * (m4 : ℤ) ^ 3) =
              (2 : ℤ) ^ 2 *
                ((u1 - (2 : ℤ) ^ (k - 1) * (A4 * (m4 : ℤ) ^ 3)) ^ 2 - X3s * (A4 * (m4 : ℤ) ^ 3)) := by
            rw [show (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) by
              rw [← pow_succ', Nat.sub_add_cancel hk]]
            ring
          rw [heq] at h
          exact pow_dvd_of_pow_add_dvd_pow_mul Nat.prime_two h
        have hdiff_dvd : ∀ m4₁ m4₂, P m4₁ → P m4₂ →
            (2 : ℤ) ^ (2 * a - 2) ∣ A4 * (m4₁ : ℤ) ^ 3 - A4 * (m4₂ : ℤ) ^ 3 := by
          intro m4₁ m4₂ hP₁ hP₂
          set x := A4 * (m4₁ : ℤ) ^ 3
          set y := A4 * (m4₂ : ℤ) ^ 3
          have hsub := dvd_sub (hht_dvd m4₁ hP₁) (hht_dvd m4₂ hP₂)
          have hfac : ((u1 - (2 : ℤ) ^ (k - 1) * x) ^ 2 - X3s * x) -
              ((u1 - (2 : ℤ) ^ (k - 1) * y) ^ 2 - X3s * y) =
              (x - y) * (-(2 * (2 : ℤ) ^ (k - 1) * u1) +
                ((2 : ℤ) ^ (k - 1)) ^ 2 * (x + y) - X3s) := by ring
          rw [hfac] at hsub
          refine pow_dvd_left_of_not_dvd Nat.prime_two hsub ?_
          intro hF
          have hx_odd : ¬ (2 : ℤ) ∣ x := by simpa [hp2] using hX4s_ndvd m4₁ hP₁
          have hy_odd : ¬ (2 : ℤ) ∣ y := by simpa [hp2] using hX4s_ndvd m4₂ hP₂
          have hX3_odd : ¬ (2 : ℤ) ∣ X3s := by simpa [hp2] using hX3s_ndvd
          have hxy_even : (2 : ℤ) ∣ x + y := by
            rw [Int.dvd_iff_emod_eq_zero] at hx_odd hy_odd ⊢
            omega
          have ht1 : (2 : ℤ) ∣ -(2 * (2 : ℤ) ^ (k - 1) * u1) :=
            ⟨-((2 : ℤ) ^ (k - 1) * u1), by ring⟩
          have ht2 : (2 : ℤ) ∣ ((2 : ℤ) ^ (k - 1)) ^ 2 * (x + y) :=
            dvd_mul_of_dvd_right hxy_even _
          have hX3_even : (2 : ℤ) ∣ X3s := by
            have := dvd_sub (dvd_add ht1 ht2) hF
            simpa using this
          exact hX3_odd hX3_even
        set d := 2 ^ (2 * a - 2)
        have hne_mul : p ^ (a + b) = d * 4 := by
          rw [hp2, show a + b = (2 * a - 2) + 2 by omega, pow_add]
          rfl
        have hd_pos : 0 < d := pow_pos (by norm_num) _
        have hinj : Function.Injective (fun v : T =>
            (⟨v.1.val / d, Nat.div_lt_of_lt_mul (by
              rw [← hne_mul]
              exact ZMod.val_lt v.1)⟩ : Fin 4)) := by
          intro v₁ v₂ hdiv
          have hcast : ZMod.castHom (hne_mul ▸ dvd_mul_right d 4) (ZMod d) v₁.1 =
              ZMod.castHom (hne_mul ▸ dvd_mul_right d 4) (ZMod d) v₂.1 := by
            rcases v₁.2 with ⟨m4₁, hm4₁, hP₁⟩
            rcases v₂.2 with ⟨m4₂, hm4₂, hP₂⟩
            rw [← hm4₁, ← hm4₂, map_intCast, map_intCast]
            exact zmod_intCast_eq_iff_dvd_sub.mpr
              (by simpa [d] using hdiff_dvd m4₁ m4₂ hP₁ hP₂)
          exact Subtype.ext (zmod_eq_mul_injective hne_mul hd_pos (by norm_num)
            (Prod.ext hcast hdiv))
        calc Nat.card T
            ≤ Nat.card (Fin 4) := natCard_le_of_injective _ hinj
          _ = 4 := Nat.card_fin 4
          _ ≤ 8 := by norm_num
    · -- Case 2a: p > 2
      rw [if_neg hp2]
      have hp_ndvd4 : ¬ (p : ℤ) ∣ 4 := by
        intro h
        have h' : p ∣ 4 := Int.natCast_dvd_natCast.mp h
        have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by exact h')
        exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2) hp.two_le)
      have : Subsingleton T := by
        refine ⟨fun v₁ v₂ => Subtype.ext ?_⟩
        rcases v₁.2 with ⟨m4₁, hm4₁, hP₁⟩
        rcases v₂.2 with ⟨m4₂, hm4₂, hP₂⟩
        set x := A4 * (m4₁ : ℤ) ^ 3
        set y := A4 * (m4₂ : ℤ) ^ 3
        have hsub_dvd := dvd_sub (hh_dvd m4₁ hP₁) (hh_dvd m4₂ hP₂)
        have hfac : ((u - (p : ℤ) ^ k * x) ^ 2 - 4 * X3s * x) -
            ((u - (p : ℤ) ^ k * y) ^ 2 - 4 * X3s * y) =
            (x - y) * (-2 * (p : ℤ) ^ k * u + (p : ℤ) ^ (2 * k) * (x + y) - 4 * X3s) := by
          rw [show 2 * k = k + k by omega, pow_add]
          ring
        rw [hfac] at hsub_dvd
        have hdvd_xy : (p : ℤ) ^ (2 * a) ∣ x - y := by
          refine pow_dvd_left_of_not_dvd hp hsub_dvd ?_
          intro hF
          have ht1 : (p : ℤ) ∣ -2 * (p : ℤ) ^ k * u := by
            have := dvd_pow_self (p : ℤ) (by omega : k ≠ 0)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _
          have ht2 : (p : ℤ) ∣ (p : ℤ) ^ (2 * k) * (x + y) :=
            dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (by omega : 2 * k ≠ 0)) _
          have h4X3 : (p : ℤ) ∣ 4 * X3s := by
            have := dvd_sub (dvd_add ht1 ht2) hF
            simpa using this
          exact prime_not_dvd_mul_int hp hp_ndvd4 hX3s_ndvd h4X3
        have hdvd_xy' : (p : ℤ) ^ (a + b) ∣ x - y := by
          rwa [show a + b = 2 * a by omega]
        rw [← hm4₁, ← hm4₂]
        exact zmod_intCast_eq_iff_dvd_sub.mpr (by rw [Nat.cast_pow]; exact hdvd_xy')
      have hle1 : Nat.card T ≤ 1 := natCard_le_one_of_subsingleton
      omega
  · -- Case 3: 1 ≤ a = c < b
    set k := b - a
    have hk : 1 ≤ k := by omega
    have hz_ex : ∀ m4, P m4 → ∃ z : ℤ,
        A4 * (m4 : ℤ) ^ 3 = X2s + (p : ℤ) ^ k * z ∧
        (p : ℤ) ^ (2 * a) ∣ 4 * X2s * X3s - (z - (p : ℤ) ^ k * X3s) ^ 2 := by
      intro m4 hP
      have h1 := hqq201 m4 hP
      rw [show a + b = 2 * a + k by omega] at h1
      have heq : (p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) - (p : ℤ) ^ (2 * a) * X2s -
            (p : ℤ) ^ (2 * b) * X3s =
          (p : ℤ) ^ (2 * a) *
            (A4 * (m4 : ℤ) ^ 3 - X2s - (p : ℤ) ^ (2 * k) * X3s) := by
        rw [show 2 * c = 2 * a by omega, show 2 * b = 2 * a + 2 * k by omega, pow_add]
        ring
      rw [heq] at h1
      have h2 := pow_dvd_of_pow_add_dvd_pow_mul hp h1
      have h3 : (p : ℤ) ^ k ∣ (p : ℤ) ^ (2 * k) * X3s :=
        dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega : k ≤ 2 * k)) _
      have h4 : (p : ℤ) ^ k ∣ A4 * (m4 : ℤ) ^ 3 - X2s := by
        have := dvd_add h2 h3
        simpa [sub_add_cancel] using this
      rcases h4 with ⟨z, hz⟩
      refine ⟨z, by linarith, ?_⟩
      have hq := hqsq201 m4 hP
      rw [show 2 * (a + b + c) = (2 * a + 2 * b) + 2 * a by omega] at hq
      have hqeq : 4 * ((p : ℤ) ^ (2 * a) * X2s) * ((p : ℤ) ^ (2 * b) * X3s) -
            ((p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) - (p : ℤ) ^ (2 * a) * X2s -
              (p : ℤ) ^ (2 * b) * X3s) ^ 2 =
          (p : ℤ) ^ (2 * a + 2 * b) * (4 * X2s * X3s - (z - (p : ℤ) ^ k * X3s) ^ 2) := by
        have hdiff : (p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) - (p : ℤ) ^ (2 * a) * X2s -
              (p : ℤ) ^ (2 * b) * X3s =
            (p : ℤ) ^ (a + b) * (z - (p : ℤ) ^ k * X3s) := by
          have h1' : (p : ℤ) ^ (2 * c) * (A4 * (m4 : ℤ) ^ 3) - (p : ℤ) ^ (2 * a) * X2s =
              (p : ℤ) ^ (2 * a) * (A4 * (m4 : ℤ) ^ 3 - X2s) := by
            rw [show 2 * c = 2 * a by omega]; ring
          rw [h1', hz, show 2 * b = (a + b) + k by omega, pow_add,
              show a + b = 2 * a + k by omega, pow_add]
          ring
        rw [hdiff, mul_pow, ← pow_mul, show (a + b) * 2 = 2 * a + 2 * b by omega, pow_add]
        ring
      rw [hqeq] at hq
      exact pow_dvd_of_pow_add_dvd_pow_mul hp hq
    -- Inject T into ZT := { w : ZMod (p^(2a)) // ∃ z, (z : ZMod (p^(2a))) = w ∧ ... }
    have : NeZero (p ^ (2 * a)) := ⟨pow_ne_zero (2 * a) hp.ne_zero⟩
    let ZT := { w : ZMod (p ^ (2 * a)) //
      ∃ z : ℤ, (z : ZMod (p ^ (2 * a))) = w ∧
        (p : ℤ) ^ (2 * a) ∣ 4 * X2s * X3s - (z - (p : ℤ) ^ k * X3s) ^ 2 }
    have hT_le_ZT : Nat.card T ≤ Nat.card ZT := by
      let φ : T → ZT := fun v =>
        let m4 := Classical.choose v.2
        let hm4 := Classical.choose_spec v.2
        let z := Classical.choose (hz_ex m4 hm4.2)
        let hz := Classical.choose_spec (hz_ex m4 hm4.2)
        ⟨(z : ZMod (p ^ (2 * a))), ⟨z, rfl, hz.2⟩⟩
      refine natCard_le_of_injective φ fun v₁ v₂ hφ => Subtype.ext ?_
      set m4₁ := Classical.choose v₁.2
      have hm4₁ := Classical.choose_spec v₁.2
      set z₁ := Classical.choose (hz_ex m4₁ hm4₁.2)
      have hz₁ := Classical.choose_spec (hz_ex m4₁ hm4₁.2)
      set m4₂ := Classical.choose v₂.2
      have hm4₂ := Classical.choose_spec v₂.2
      set z₂ := Classical.choose (hz_ex m4₂ hm4₂.2)
      have hz₂ := Classical.choose_spec (hz_ex m4₂ hm4₂.2)
      have hz_eq : (z₁ : ZMod (p ^ (2 * a))) = (z₂ : ZMod (p ^ (2 * a))) :=
        congrArg Subtype.val hφ
      have hz_dvd : (p : ℤ) ^ (2 * a) ∣ z₁ - z₂ := by
        have h := zmod_intCast_eq_iff_dvd_sub.mp hz_eq
        rwa [Nat.cast_pow] at h
      have hpow : (p : ℤ) ^ (a + b) = (p : ℤ) ^ k * (p : ℤ) ^ (2 * a) := by
        rw [← pow_add, show k + 2 * a = a + b by omega]
      have hX_dvd : (p : ℤ) ^ (a + b) ∣ A4 * (m4₁ : ℤ) ^ 3 - A4 * (m4₂ : ℤ) ^ 3 := by
        rw [hpow, hz₁.1, hz₂.1]
        have heq : X2s + (p : ℤ) ^ k * z₁ - (X2s + (p : ℤ) ^ k * z₂) =
            (p : ℤ) ^ k * (z₁ - z₂) := by ring
        rw [heq]
        exact mul_dvd_mul_left _ hz_dvd
      rw [← hm4₁.1, ← hm4₂.1]
      exact zmod_intCast_eq_iff_dvd_sub.mpr (by rw [Nat.cast_pow]; exact hX_dvd)
    refine le_trans hT_le_ZT ?_
    by_cases hp2 : p = 2
    · rw [if_pos hp2]
      by_cases ha_eq1 : a = 1
      · calc Nat.card ZT
            ≤ Nat.card (ZMod (p ^ (2 * a))) :=
              natCard_le_of_injective Subtype.val Subtype.val_injective
          _ = 4 := by rw [Nat.card_zmod, hp2, ha_eq1]; norm_num
          _ ≤ 8 := by norm_num
      · have ha2 : 2 ≤ a := by omega
        set d := 2 ^ (2 * a - 2)
        have hd_pos : 0 < d := pow_pos (by norm_num) _
        have : NeZero d := ⟨hd_pos.ne'⟩
        have : NeZero (d * 2) := ⟨Nat.mul_ne_zero hd_pos.ne' (by norm_num)⟩
        have hW1_ndvd : ¬ (2 : ℤ) ∣ X2s * X3s :=
          prime_not_dvd_mul_int Nat.prime_two
            (by simpa [hp2] using hX2s_ndvd) (by simpa [hp2] using hX3s_ndvd)
        let uW1 : (ZMod d)ˣ :=
          (isUnit_intCast_zmod_prime_pow (e := 2 * a - 2) Nat.prime_two hW1_ndvd).unit
        let Sq := { x : (ZMod d)ˣ // x ^ 2 = uW1 }
        have hz1_ex : ∀ w : ZT, ∃ z1 : ℤ,
            ((2 * z1 : ℤ) : ZMod (p ^ (2 * a))) = w.1 ∧
            (2 : ℤ) ^ (2 * a - 2) ∣
              X2s * X3s - (z1 - (2 : ℤ) ^ (k - 1) * X3s) ^ 2 := by
          intro w
          rcases w.2 with ⟨z, hz_eq, hz_dvd⟩
          simp only [hp2, Nat.cast_ofNat] at hz_dvd
          have hz_even : (2 : ℤ) ∣ z := by
            have h4 : (4 : ℤ) ∣ 4 * X2s * X3s - (z - (2 : ℤ) ^ k * X3s) ^ 2 :=
              dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ (2 * a) from by
                simpa using pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ 2 * a)) hz_dvd
            have h2sq : (2 : ℤ) ∣ (z - (2 : ℤ) ^ k * X3s) ^ 2 := by
              have h4x : (4 : ℤ) ∣ 4 * X2s * X3s := ⟨X2s * X3s, by ring⟩
              exact dvd_trans (by norm_num : (2 : ℤ) ∣ 4) (by simpa using dvd_sub h4x h4)
            have h2d := prime_dvd_of_dvd_sq Nat.prime_two h2sq
            have h2k : (2 : ℤ) ∣ (2 : ℤ) ^ k * X3s :=
              dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega : k ≠ 0)) _
            simpa [sub_add_cancel] using dvd_add h2d h2k
          rcases hz_even with ⟨z1, rfl⟩
          refine ⟨z1, hz_eq, ?_⟩
          rw [show 2 * a = 2 + (2 * a - 2) by omega] at hz_dvd
          have heq : 4 * X2s * X3s - (2 * z1 - (2 : ℤ) ^ k * X3s) ^ 2 =
              (2 : ℤ) ^ 2 * (X2s * X3s - (z1 - (2 : ℤ) ^ (k - 1) * X3s) ^ 2) := by
            rw [show (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) by
              rw [← pow_succ', Nat.sub_add_cancel hk]]
            ring
          rw [heq] at hz_dvd
          exact pow_dvd_of_pow_add_dvd_pow_mul Nat.prime_two hz_dvd
        let ψ : ZT → Sq × Fin 2 := fun w =>
          let z1 := Classical.choose (hz1_ex w)
          let hz1 := Classical.choose_spec (hz1_ex w)
          let u1 : ZMod (d * 2) := (z1 : ZMod (d * 2))
          let y1 : ZMod d := ((z1 - (2 : ℤ) ^ (k - 1) * X3s : ℤ) : ZMod d)
          have hy1_sq : y1 ^ 2 = (uW1 : ZMod d) := by
            have h : ((X2s * X3s : ℤ) : ZMod d) =
                (((z1 - (2 : ℤ) ^ (k - 1) * X3s) ^ 2 : ℤ) : ZMod d) :=
              zmod_intCast_eq_iff_dvd_sub.mpr
                (by rw [show (d : ℤ) = (2 : ℤ) ^ (2 * a - 2) by simp [d]]; exact hz1.2)
            simpa [y1, uW1, Int.cast_pow] using h.symm
          (⟨(isUnit_of_sq_eq_unit hy1_sq).unit, by
              apply Units.ext
              simpa using hy1_sq⟩,
           ⟨u1.val / d, Nat.div_lt_of_lt_mul (ZMod.val_lt u1)⟩)
        have hψ_inj : Function.Injective ψ := by
          intro w₁ w₂ hψ
          set z1₁ := Classical.choose (hz1_ex w₁)
          have hz1₁ := Classical.choose_spec (hz1_ex w₁)
          set z1₂ := Classical.choose (hz1_ex w₂)
          have hz1₂ := Classical.choose_spec (hz1_ex w₂)
          have hc_eq : ZMod.castHom (dvd_mul_right d 2) (ZMod d) (z1₁ : ZMod (d * 2)) =
              ZMod.castHom (dvd_mul_right d 2) (ZMod d) (z1₂ : ZMod (d * 2)) := by
            rw [map_intCast, map_intCast]
            have h1 := congrArg (fun p => (p.1.1 : ZMod d)) hψ
            simpa [ψ, z1₁, z1₂] using h1
          have hdiv_eq :
              (⟨(z1₁ : ZMod (d * 2)).val / d,
                  Nat.div_lt_of_lt_mul (ZMod.val_lt _)⟩ : Fin 2) =
              ⟨(z1₂ : ZMod (d * 2)).val / d,
                  Nat.div_lt_of_lt_mul (ZMod.val_lt _)⟩ :=
            congrArg Prod.snd hψ
          have hu1_eq : (z1₁ : ZMod (d * 2)) = (z1₂ : ZMod (d * 2)) :=
            zmod_mul_injective hd_pos (by norm_num) (Prod.ext hc_eq hdiv_eq)
          have hdvd_z1 : ((d * 2 : ℕ) : ℤ) ∣ z1₁ - z1₂ :=
            zmod_intCast_eq_iff_dvd_sub.mp hu1_eq
          have hdvd_2z1 : (p : ℤ) ^ (2 * a) ∣ 2 * z1₁ - 2 * z1₂ := by
            have hpow_eq : (p : ℤ) ^ (2 * a) = 2 * ((d * 2 : ℕ) : ℤ) := by
              simp only [hp2, Nat.cast_ofNat]
              rw [show 2 * a = (2 * a - 2) + 2 by omega, pow_add]
              push_cast [d]
              ring
            rw [hpow_eq, show 2 * z1₁ - 2 * z1₂ = 2 * (z1₁ - z1₂) by ring]
            exact mul_dvd_mul_left 2 hdvd_z1
          apply Subtype.ext
          rw [← hz1₁.1, ← hz1₂.1]
          exact zmod_intCast_eq_iff_dvd_sub.mpr (by rw [Nat.cast_pow]; exact hdvd_2z1)
        calc Nat.card ZT
            ≤ Nat.card (Sq × Fin 2) := natCard_le_of_injective ψ hψ_inj
          _ = Nat.card Sq * 2 := by rw [Nat.card_prod, Nat.card_fin]
          _ ≤ 4 * 2 := Nat.mul_le_mul_right 2
              ((card_unit_cube_roots_prime_pow Nat.prime_two (by omega : 1 ≤ 2 * a - 2) uW1).2.2.2.1 rfl)
          _ = 8 := by norm_num
    · -- Case 3a: p > 2
      rw [if_neg hp2]
      have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      have hp_ndvd4 : ¬ (p : ℤ) ∣ 4 := by
        intro h
        have h' : p ∣ 4 := Int.natCast_dvd_natCast.mp h
        have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by exact h')
        exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h2) hp.two_le)
      have hW_ndvd : ¬ (p : ℤ) ∣ 4 * X2s * X3s :=
        prime_not_dvd_mul_int hp (prime_not_dvd_mul_int hp hp_ndvd4 hX2s_ndvd) hX3s_ndvd
      let uW : (ZMod (p ^ (2 * a)))ˣ := (isUnit_intCast_zmod_prime_pow hp hW_ndvd).unit
      have hsq : ∀ w : ZT, (w.1 - (((p : ℤ) ^ k * X3s : ℤ) : ZMod (p ^ (2 * a)))) ^ 2 =
          (uW : ZMod (p ^ (2 * a))) := by
        intro w
        rcases w.2 with ⟨z, hz_eq, hz_dvd⟩
        have h : ((4 * X2s * X3s : ℤ) : ZMod (p ^ (2 * a))) =
            (((z - (p : ℤ) ^ k * X3s) ^ 2 : ℤ) : ZMod (p ^ (2 * a))) :=
          zmod_intCast_eq_iff_dvd_sub.mpr (by rw [Nat.cast_pow]; exact hz_dvd)
        rw [← hz_eq]
        simpa [uW, Int.cast_pow, Int.cast_sub] using h.symm
      have hinj : Function.Injective (fun w : ZT =>
          (⟨(isUnit_of_sq_eq_unit (hsq w)).unit, by
              apply Units.ext
              simpa using hsq w⟩ : { x : (ZMod (p ^ (2 * a)))ˣ // x ^ 2 = uW })) := by
        intro w₁ w₂ h
        have h' : w₁.1 - (((p : ℤ) ^ k * X3s : ℤ) : ZMod (p ^ (2 * a))) =
            w₂.1 - (((p : ℤ) ^ k * X3s : ℤ) : ZMod (p ^ (2 * a))) := by
          have := congrArg (fun x => (x.1 : ZMod (p ^ (2 * a)))) h
          simpa using this
        exact Subtype.ext (by linear_combination h')
      calc Nat.card ZT
          ≤ Nat.card { x : (ZMod (p ^ (2 * a)))ˣ // x ^ 2 = uW } :=
            natCard_le_of_injective _ hinj
        _ ≤ 2 := (card_unit_cube_roots_prime_pow hp (by omega : 1 ≤ 2 * a) uW).2.2.2.2 hp_gt2

theorem v1_zero_m4_residue_classes
    (B : ℝ) (d2 d3 d4 m2 m3 : ℕ) (q2 q3 q4 : ℤ)
    (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3) (hd4 : 1 ≤ d4) (hm2 : 1 ≤ m2) (hm3 : 1 ≤ m3)
    (hq2 : q2 ≠ 0) (hq3 : q3 ≠ 0) (hq4 : q4 ≠ 0) :
    (Nat.card { r : ZMod (q2 * q3).natAbs //
        ∃ m4 : ℕ, (m4 : ZMod (q2 * q3).natAbs) = r ∧
          IsV1ZeroTuple B ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩ } : ℝ) ≤
      (4 / 3 : ℝ) * (6 : ℝ) ^ smallOmega (q2 * q3).natAbs ∧
    (∀ p : ℕ, p.Prime → (p : ℤ) ∣ q2 * q3 →
      Nat.card { r : ZMod (p ^ (q2.natAbs.factorization p + q3.natAbs.factorization p)) //
          ∃ m4 : ℕ,
            (m4 : ZMod (p ^ (q2.natAbs.factorization p + q3.natAbs.factorization p))) = r ∧
            IsV1ZeroTuple B ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩ } ≤
        (if p = 2 then 8 else 6)) := by
  have hlocal : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ q2 * q3 →
      Nat.card { r : ZMod (p ^ (q2.natAbs.factorization p + q3.natAbs.factorization p)) //
          ∃ m4 : ℕ,
            (m4 : ZMod (p ^ (q2.natAbs.factorization p + q3.natAbs.factorization p))) = r ∧
            IsV1ZeroTuple B ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩ } ≤
        (if p = 2 then 8 else 6) := by
    intro p hp hp_dvd
    by_cases hle : q2.natAbs.factorization p ≤ q3.natAbs.factorization p
    · exact local_bound_of_le B d2 d3 d4 m2 m3 q2 q3 q4 hq2 hq3 hq4 p hp hp_dvd hle
    · have hle' : q3.natAbs.factorization p ≤ q2.natAbs.factorization p := by omega
      have hswap := local_bound_of_le B d3 d2 d4 m3 m2 q3 q2 q4 hq3 hq2 hq4 p hp
        (by rwa [mul_comm]) hle'
      have hcomm : q2.natAbs.factorization p + q3.natAbs.factorization p =
          q3.natAbs.factorization p + q2.natAbs.factorization p := Nat.add_comm _ _
      rw [hcomm]
      have heq : { r : ZMod (p ^ (q3.natAbs.factorization p + q2.natAbs.factorization p)) //
            ∃ m4 : ℕ,
              (m4 : ZMod (p ^ (q3.natAbs.factorization p + q2.natAbs.factorization p))) = r ∧
              IsV1ZeroTuple B ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩ } ≃
          { r : ZMod (p ^ (q3.natAbs.factorization p + q2.natAbs.factorization p)) //
            ∃ m4 : ℕ,
              (m4 : ZMod (p ^ (q3.natAbs.factorization p + q2.natAbs.factorization p))) = r ∧
              IsV1ZeroTuple B ⟨d3, d2, d4, m3, m2, m4, q3, q2, q4⟩ } :=
        Equiv.subtypeEquivRight fun r =>
          ⟨fun ⟨m4, hm4, ht⟩ => ⟨m4, hm4, isV1ZeroTuple_swap01 ht⟩,
           fun ⟨m4, hm4, ht⟩ => ⟨m4, hm4, isV1ZeroTuple_swap01 ht⟩⟩
      rwa [Nat.card_congr heq]
  refine ⟨?_, hlocal⟩
  -- Part 1: CRT product over prime factors of N := (q2 * q3).natAbs
  set N := (q2 * q3).natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hq2 hq3)
  have : NeZero N := ⟨hN⟩
  let P : ℕ → Prop := fun m4 => IsV1ZeroTuple B ⟨d2, d3, d4, m2, m3, m4, q2, q3, q4⟩
  let S_N := { r : ZMod N // ∃ m4 : ℕ, (m4 : ZMod N) = r ∧ P m4 }
  let e_p : ℕ → ℕ := fun p => q2.natAbs.factorization p + q3.natAbs.factorization p
  let S_p : ℕ → Type := fun p =>
    { r : ZMod (p ^ e_p p) // ∃ m4 : ℕ, (m4 : ZMod (p ^ e_p p)) = r ∧ P m4 }
  have he_eq : ∀ p : ℕ, N.factorization p = e_p p := by
    intro p
    show (q2 * q3).natAbs.factorization p = _
    rw [Int.natAbs_mul,
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr hq2) (Int.natAbs_ne_zero.mpr hq3)]
    rfl
  have hdvd_N : ∀ p : ℕ, p ^ e_p p ∣ N := fun p => by
    rw [← he_eq p]
    exact Nat.ordProj_dvd N p
  let Φ : S_N → ∀ p : N.primeFactors, S_p p.1 := fun r p =>
    ⟨ZMod.castHom (hdvd_N p.1) (ZMod (p.1 ^ e_p p.1)) r.1, by
      rcases r.2 with ⟨m4, hm4, hP⟩
      refine ⟨m4, ?_, hP⟩
      rw [← hm4, map_natCast]⟩
  have hΦ_inj : Function.Injective Φ := by
    intro r₁ r₂ hΦ
    set x : ℤ := (r₁.1.val : ℤ) - (r₂.1.val : ℤ)
    have hprod_eq : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
      have h := Nat.prod_factorization_pow_eq_self hN
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h
    have hdvd_x : N ∣ x.natAbs := by
      rw [← hprod_eq]
      refine prod_prime_pow_dvd_of_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) ?_
      intro p hp
      have hproj : ZMod.castHom (hdvd_N p) (ZMod (p ^ e_p p)) r₁.1 =
          ZMod.castHom (hdvd_N p) (ZMod (p ^ e_p p)) r₂.1 :=
        congrArg Subtype.val (congrFun hΦ ⟨p, hp⟩)
      have hcast : ∀ r : ZMod N,
          ZMod.castHom (hdvd_N p) (ZMod (p ^ e_p p)) r = ((r.val : ℤ) : ZMod (p ^ e_p p)) := by
        intro r
        calc ZMod.castHom (hdvd_N p) (ZMod (p ^ e_p p)) r
            = ZMod.castHom (hdvd_N p) (ZMod (p ^ e_p p)) (r.val : ZMod N) := by
                rw [ZMod.natCast_zmod_val]
          _ = (r.val : ZMod (p ^ e_p p)) := map_natCast _ _
          _ = ((r.val : ℤ) : ZMod (p ^ e_p p)) := by rw [Int.cast_natCast]
      rw [hcast, hcast] at hproj
      have hdZ : ((p ^ e_p p : ℕ) : ℤ) ∣ x := zmod_intCast_eq_iff_dvd_sub.mp hproj
      rw [he_eq p]
      exact Int.natCast_dvd.mp hdZ
    have hdZ_N : (N : ℤ) ∣ x := Int.natCast_dvd.mpr hdvd_x
    have hmod_N : ((r₁.1.val : ℤ) : ZMod N) = ((r₂.1.val : ℤ) : ZMod N) :=
      zmod_intCast_eq_iff_dvd_sub.mpr hdZ_N
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod_N
    exact Subtype.ext hmod_N
  have : ∀ p : N.primeFactors, Finite (S_p p.1) := fun p => by
    have : NeZero (p.1 ^ e_p p.1) :=
      ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    infer_instance
  have hcard_le : Nat.card S_N ≤ ∏ p ∈ N.primeFactors, (if p = 2 then 8 else 6) := by
    calc Nat.card S_N
        ≤ Nat.card (∀ p : N.primeFactors, S_p p.1) := natCard_le_of_injective Φ hΦ_inj
      _ = ∏ p : N.primeFactors, Nat.card (S_p p.1) := by
          let : ∀ p : N.primeFactors, Fintype (S_p p.1) := fun p => Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_pi]
          exact Finset.prod_congr rfl fun p _ => (Nat.card_eq_fintype_card).symm
      _ = ∏ p ∈ N.primeFactors, Nat.card (S_p p) :=
          Finset.prod_coe_sort N.primeFactors (fun p => Nat.card (S_p p))
      _ ≤ ∏ p ∈ N.primeFactors, (if p = 2 then 8 else 6) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          exact hlocal p (Nat.prime_of_mem_primeFactors hp)
            (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
  have hcast_le : (Nat.card S_N : ℝ) ≤
      ∏ p ∈ N.primeFactors, (if p = 2 then (8 : ℝ) else 6) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcard_le
    push_cast at h
    refine le_trans h (le_of_eq ?_)
    refine Finset.prod_congr rfl fun p _ => ?_
    split_ifs <;> norm_num
  refine le_trans hcast_le ?_
  unfold smallOmega
  by_cases h2 : 2 ∈ N.primeFactors
  · rw [← Finset.mul_prod_erase N.primeFactors (fun p => if p = 2 then (8 : ℝ) else 6) h2,
        if_pos rfl]
    have hprod_rest : ∏ p ∈ N.primeFactors.erase 2, (if p = 2 then (8 : ℝ) else 6) =
        (6 : ℝ) ^ (N.primeFactors.erase 2).card := by
      calc ∏ p ∈ N.primeFactors.erase 2, (if p = 2 then (8 : ℝ) else 6)
          = ∏ _p ∈ N.primeFactors.erase 2, (6 : ℝ) := by
              refine Finset.prod_congr rfl fun p hp => ?_
              rw [if_neg (Finset.ne_of_mem_erase hp)]
        _ = (6 : ℝ) ^ (N.primeFactors.erase 2).card := Finset.prod_const _
    rw [hprod_rest]
    have hcard_erase : N.primeFactors.card = (N.primeFactors.erase 2).card + 1 :=
      (Finset.card_erase_add_one h2).symm
    rw [hcard_erase, pow_succ]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (N.primeFactors.erase 2).card]
  · have hprod_all : ∏ p ∈ N.primeFactors, (if p = 2 then (8 : ℝ) else 6) =
        (6 : ℝ) ^ N.primeFactors.card := by
      calc ∏ p ∈ N.primeFactors, (if p = 2 then (8 : ℝ) else 6)
          = ∏ _p ∈ N.primeFactors, (6 : ℝ) := by
              refine Finset.prod_congr rfl fun p hp => ?_
              rw [if_neg (show p ≠ 2 from fun h => h2 (h ▸ hp))]
        _ = (6 : ℝ) ^ N.primeFactors.card := Finset.prod_const _
    rw [hprod_all]
    have hnn : (0 : ℝ) ≤ (6 : ℝ) ^ N.primeFactors.card := by positivity
    linarith

end Cl3SecondMoment
end
