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
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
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

/-- Local predicate for tight `P₁` primes (Proposition 5.9): odd `p` with
`(e, a, extra) = (1, 1, 0)` and some permutation `{j, k, ℓ} = {2, 3, 4}` having
`b_j = f_j = 1` and `b_k = b_ℓ = f_k = f_ℓ = 0`. -/
def IsTypeP1 (p : ℕ) (τ : LocalType) : Prop :=
  p % 2 = 1 ∧ τ.e = 1 ∧ τ.a = 1 ∧ τ.extra = 0 ∧
    ((τ.b2 = 1 ∧ τ.b3 = 0 ∧ τ.b4 = 0 ∧ τ.f2 = 1 ∧ τ.f3 = 0 ∧ τ.f4 = 0) ∨
     (τ.b2 = 0 ∧ τ.b3 = 1 ∧ τ.b4 = 0 ∧ τ.f2 = 0 ∧ τ.f3 = 1 ∧ τ.f4 = 0) ∨
     (τ.b2 = 0 ∧ τ.b3 = 0 ∧ τ.b4 = 1 ∧ τ.f2 = 0 ∧ τ.f3 = 0 ∧ τ.f4 = 1))

instance instDecidableIsTypeP1 (p : ℕ) (τ : LocalType) : Decidable (IsTypeP1 p τ) := by
  unfold IsTypeP1
  infer_instance

/-- Local predicate for tight `P₂` primes (Proposition 5.9): odd `p` with
`τ = (2, 0, (0, 0, 0), (1, 1, 1), 0)`. -/
def IsTypeP2 (p : ℕ) (τ : LocalType) : Prop :=
  p % 2 = 1 ∧ τ = ⟨2, 0, 0, 0, 0, 1, 1, 1, 0⟩

instance instDecidableIsTypeP2 (p : ℕ) (τ : LocalType) : Decidable (IsTypeP2 p τ) := by
  unfold IsTypeP2
  infer_instance

/-- Local predicate for tight `P₂D` primes (Proposition 5.9): odd `p` with
`(e, a, extra) = (2, 0, 0)`, `b = (0, 0, 0)`, and `f` a permutation of `(1, 1, 2)`. -/
def IsTypeP2D (p : ℕ) (τ : LocalType) : Prop :=
  p % 2 = 1 ∧ τ.e = 2 ∧ τ.a = 0 ∧ τ.extra = 0 ∧
    τ.b2 = 0 ∧ τ.b3 = 0 ∧ τ.b4 = 0 ∧
    ((τ.f2 = 2 ∧ τ.f3 = 1 ∧ τ.f4 = 1) ∨
     (τ.f2 = 1 ∧ τ.f3 = 2 ∧ τ.f4 = 1) ∨
     (τ.f2 = 1 ∧ τ.f3 = 1 ∧ τ.f4 = 2))

instance instDecidableIsTypeP2D (p : ℕ) (τ : LocalType) : Decidable (IsTypeP2D p τ) := by
  unfold IsTypeP2D
  infer_instance

/-- Local predicate for tight `Q₃*` primes (Proposition 5.9): `p ≥ 7`,
`(e, a, extra) = (3, 1, 0)`, `f = (1, 1, 1)`, and `b ∈ {1, 2, 3}³`. -/
def IsTypeQ3Star (p : ℕ) (τ : LocalType) : Prop :=
  7 ≤ p ∧ τ.e = 3 ∧ τ.a = 1 ∧ τ.extra = 0 ∧
    τ.f2 = 1 ∧ τ.f3 = 1 ∧ τ.f4 = 1 ∧
    (1 ≤ τ.b2 ∧ τ.b2 ≤ 3) ∧ (1 ≤ τ.b3 ∧ τ.b3 ≤ 3) ∧ (1 ≤ τ.b4 ∧ τ.b4 ≤ 3)

instance instDecidableIsTypeQ3Star (p : ℕ) (τ : LocalType) : Decidable (IsTypeQ3Star p τ) := by
  unfold IsTypeQ3Star
  infer_instance

/-- For a Type-`P₁` local type `τ`, the distinguished coordinate `j ∈ Fin 3` (`0 ↦ 2`, `1 ↦ 3`,
`2 ↦ 4`) satisfying `b_j = f_j = 1`. -/
def LocalType.typeP1Index (τ : LocalType) : Fin 3 :=
  if τ.f2 = 1 then 0 else if τ.f3 = 1 then 1 else 2

/-- For a Type-`P₁` local type `τ`, the ordered complementary pair `(k, ℓ)` (`k < ℓ`) in
`Fin 3 \ {j}` satisfying `b_k = b_ℓ = f_k = f_ℓ = 0`. -/
def LocalType.typeP1Pair (τ : LocalType) : Fin 3 × Fin 3 :=
  if τ.f2 = 1 then (1, 2) else if τ.f3 = 1 then (0, 2) else (0, 1)

/-- For a Type-`P₂D` local type `τ`, the distinguished coordinate `j ∈ Fin 3` (`0 ↦ 2`, `1 ↦ 3`,
`2 ↦ 4`) satisfying `f_j = 2`. -/
def LocalType.typeP2DIndex (τ : LocalType) : Fin 3 :=
  if τ.f2 = 2 then 0 else if τ.f3 = 2 then 1 else 2

/-- For a Type-`P₂D` local type `τ`, the ordered complementary pair `(k, ℓ)` (`k < ℓ`) in
`Fin 3 \ {j}` satisfying `f_k = f_ℓ = 1`. -/
def LocalType.typeP2DPair (τ : LocalType) : Fin 3 × Fin 3 :=
  if τ.f2 = 2 then (1, 2) else if τ.f3 = 2 then (0, 2) else (0, 1)

theorem IsTypeP1.spec {p : ℕ} {τ : LocalType} (h : IsTypeP1 p τ) :
    τ.bF τ.typeP1Index = 1 ∧ τ.fF τ.typeP1Index = 1 ∧
    τ.bF τ.typeP1Pair.1 = 0 ∧ τ.fF τ.typeP1Pair.1 = 0 ∧
    τ.bF τ.typeP1Pair.2 = 0 ∧ τ.fF τ.typeP1Pair.2 = 0 ∧
    τ.typeP1Pair.1 < τ.typeP1Pair.2 ∧
    τ.typeP1Index ≠ τ.typeP1Pair.1 ∧ τ.typeP1Index ≠ τ.typeP1Pair.2 := by
  rcases h with ⟨_, _, _, _, ⟨hb2, hb3, hb4, hf2, hf3, hf4⟩ |
    ⟨hb2, hb3, hb4, hf2, hf3, hf4⟩ | ⟨hb2, hb3, hb4, hf2, hf3, hf4⟩⟩
  · have hi : τ.typeP1Index = 0 := by unfold LocalType.typeP1Index; rw [if_pos hf2]
    have hp' : τ.typeP1Pair = (1, 2) := by unfold LocalType.typeP1Pair; rw [if_pos hf2]
    rw [hi, hp']
    exact ⟨hb2, hf2, hb3, hf3, hb4, hf4, by decide, by decide, by decide⟩
  · have hi : τ.typeP1Index = 1 := by
      unfold LocalType.typeP1Index; rw [if_neg (by omega), if_pos hf3]
    have hp' : τ.typeP1Pair = (0, 2) := by
      unfold LocalType.typeP1Pair; rw [if_neg (by omega), if_pos hf3]
    rw [hi, hp']
    exact ⟨hb3, hf3, hb2, hf2, hb4, hf4, by decide, by decide, by decide⟩
  · have hi : τ.typeP1Index = 2 := by
      unfold LocalType.typeP1Index; rw [if_neg (by omega), if_neg (by omega)]
    have hp' : τ.typeP1Pair = (0, 1) := by
      unfold LocalType.typeP1Pair; rw [if_neg (by omega), if_neg (by omega)]
    rw [hi, hp']
    exact ⟨hb4, hf4, hb2, hf2, hb3, hf3, by decide, by decide, by decide⟩

theorem IsTypeP2D.spec {p : ℕ} {τ : LocalType} (h : IsTypeP2D p τ) :
    τ.fF τ.typeP2DIndex = 2 ∧
    τ.fF τ.typeP2DPair.1 = 1 ∧
    τ.fF τ.typeP2DPair.2 = 1 ∧
    τ.typeP2DPair.1 < τ.typeP2DPair.2 ∧
    τ.typeP2DIndex ≠ τ.typeP2DPair.1 ∧ τ.typeP2DIndex ≠ τ.typeP2DPair.2 := by
  rcases h with ⟨_, _, _, _, _, _, _, ⟨hf2, hf3, hf4⟩ | ⟨hf2, hf3, hf4⟩ | ⟨hf2, hf3, hf4⟩⟩
  · have hi : τ.typeP2DIndex = 0 := by unfold LocalType.typeP2DIndex; rw [if_pos hf2]
    have hp' : τ.typeP2DPair = (1, 2) := by unfold LocalType.typeP2DPair; rw [if_pos hf2]
    rw [hi, hp']
    exact ⟨hf2, hf3, hf4, by decide, by decide, by decide⟩
  · have hi : τ.typeP2DIndex = 1 := by
      unfold LocalType.typeP2DIndex; rw [if_neg (by omega), if_pos hf3]
    have hp' : τ.typeP2DPair = (0, 2) := by
      unfold LocalType.typeP2DPair; rw [if_neg (by omega), if_pos hf3]
    rw [hi, hp']
    exact ⟨hf3, hf2, hf4, by decide, by decide, by decide⟩
  · have hi : τ.typeP2DIndex = 2 := by
      unfold LocalType.typeP2DIndex; rw [if_neg (by omega), if_neg (by omega)]
    have hp' : τ.typeP2DPair = (0, 1) := by
      unfold LocalType.typeP2DPair; rw [if_neg (by omega), if_neg (by omega)]
    rw [hi, hp']
    exact ⟨hf4, hf2, hf3, by decide, by decide, by decide⟩

theorem IsTypeP1.eMid_eq_zero {p : ℕ} {τ : LocalType} (h : IsTypeP1 p τ) : τ.eMid = 0 := by
  rcases h with ⟨_, he, ha, _, _⟩
  have h2 : τ.e2 = 0 := by unfold LocalType.e2; omega
  have h3 : τ.e3 = 0 := by unfold LocalType.e3; omega
  have h4 : τ.e4 = 0 := by unfold LocalType.e4; omega
  simp [LocalType.eMid, median3, h2, h3, h4]

theorem IsTypeP2.eMid_eq_zero {p : ℕ} {τ : LocalType} (h : IsTypeP2 p τ) : τ.eMid = 0 := by
  rw [h.2]
  rfl

theorem IsTypeP2D.eMid_eq_zero {p : ℕ} {τ : LocalType} (h : IsTypeP2D p τ) : τ.eMid = 0 := by
  rcases h with ⟨_, he, ha, _, _, _, _, hf⟩
  have h2 : τ.e2 = 0 := by unfold LocalType.e2; omega
  have h3 : τ.e3 = 0 := by unfold LocalType.e3; omega
  have h4 : τ.e4 = 0 := by unfold LocalType.e4; omega
  simp [LocalType.eMid, median3, h2, h3, h4]

theorem IsTypeQ3Star.eMid_eq_zero {p : ℕ} {τ : LocalType} (h : IsTypeQ3Star p τ) : τ.eMid = 0 := by
  rcases h with ⟨_, he, ha, _, hf2, hf3, hf4, _⟩
  have h2 : τ.e2 = 0 := by unfold LocalType.e2; omega
  have h3 : τ.e3 = 0 := by unfold LocalType.e3; omega
  have h4 : τ.e4 = 0 := by unfold LocalType.e4; omega
  simp [LocalType.eMid, median3, h2, h3, h4]

/-- Finite set of Type-`P₁` primes in `𝒫_bad(𝒮)` (Proposition 5.9). -/
def BadPrimeSpec.primesP1 (S : BadPrimeSpec) : Finset ℕ :=
  S.primes.filter (fun p => IsTypeP1 p (S.tau p))

/-- Finite set of Type-`P₂` primes in `𝒫_bad(𝒮)` (Proposition 5.9). -/
def BadPrimeSpec.primesP2 (S : BadPrimeSpec) : Finset ℕ :=
  S.primes.filter (fun p => IsTypeP2 p (S.tau p))

/-- Finite set of Type-`P₂D` primes in `𝒫_bad(𝒮)` (Proposition 5.9). -/
def BadPrimeSpec.primesP2D (S : BadPrimeSpec) : Finset ℕ :=
  S.primes.filter (fun p => IsTypeP2D p (S.tau p))

/-- Finite set of Type-`Q₃*` primes in `𝒫_bad(𝒮)` (Proposition 5.9). -/
def BadPrimeSpec.primesQ3Star (S : BadPrimeSpec) : Finset ℕ :=
  S.primes.filter (fun p => IsTypeQ3Star p (S.tau p))

theorem BadPrimeSpec.mem_primesP1_iff (S : BadPrimeSpec) (p : ℕ) :
    p ∈ S.primesP1 ↔ p ∈ S.primes ∧ IsTypeP1 p (S.tau p) :=
  Finset.mem_filter

theorem BadPrimeSpec.mem_primesP2_iff (S : BadPrimeSpec) (p : ℕ) :
    p ∈ S.primesP2 ↔ p ∈ S.primes ∧ IsTypeP2 p (S.tau p) :=
  Finset.mem_filter

theorem BadPrimeSpec.mem_primesP2D_iff (S : BadPrimeSpec) (p : ℕ) :
    p ∈ S.primesP2D ↔ p ∈ S.primes ∧ IsTypeP2D p (S.tau p) :=
  Finset.mem_filter

theorem BadPrimeSpec.mem_primesQ3Star_iff (S : BadPrimeSpec) (p : ℕ) :
    p ∈ S.primesQ3Star ↔ p ∈ S.primes ∧ IsTypeQ3Star p (S.tau p) :=
  Finset.mem_filter

theorem BadPrimeSpec.disjoint_primesP1_primesP2 (S : BadPrimeSpec) :
    Disjoint S.primesP1 S.primesP2 := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have he1 : (S.tau p).e = 1 := (Finset.mem_filter.mp h1).2.2.1
  have htau2 : S.tau p = ⟨2, 0, 0, 0, 0, 1, 1, 1, 0⟩ := (Finset.mem_filter.mp h2).2.2
  rw [htau2] at he1
  simp at he1

theorem BadPrimeSpec.disjoint_primesP1_primesP2D (S : BadPrimeSpec) :
    Disjoint S.primesP1 S.primesP2D := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have he1 : (S.tau p).e = 1 := (Finset.mem_filter.mp h1).2.2.1
  have he2 : (S.tau p).e = 2 := (Finset.mem_filter.mp h2).2.2.1
  omega

theorem BadPrimeSpec.disjoint_primesP2_primesP2D (S : BadPrimeSpec) :
    Disjoint S.primesP2 S.primesP2D := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have htau1 : S.tau p = ⟨2, 0, 0, 0, 0, 1, 1, 1, 0⟩ := (Finset.mem_filter.mp h1).2.2
  have hf := (Finset.mem_filter.mp h2).2.2.2.2.2.2.2.2
  rw [htau1] at hf
  simp at hf

theorem BadPrimeSpec.disjoint_primesP1_primesQ3Star (S : BadPrimeSpec) :
    Disjoint S.primesP1 S.primesQ3Star := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have he1 : (S.tau p).e = 1 := (Finset.mem_filter.mp h1).2.2.1
  have he2 : (S.tau p).e = 3 := (Finset.mem_filter.mp h2).2.2.1
  omega

theorem BadPrimeSpec.disjoint_primesP2_primesQ3Star (S : BadPrimeSpec) :
    Disjoint S.primesP2 S.primesQ3Star := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have htau1 : S.tau p = ⟨2, 0, 0, 0, 0, 1, 1, 1, 0⟩ := (Finset.mem_filter.mp h1).2.2
  have he2 : (S.tau p).e = 3 := (Finset.mem_filter.mp h2).2.2.1
  rw [htau1] at he2
  simp at he2

theorem BadPrimeSpec.disjoint_primesP2D_primesQ3Star (S : BadPrimeSpec) :
    Disjoint S.primesP2D S.primesQ3Star := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have he1 : (S.tau p).e = 2 := (Finset.mem_filter.mp h1).2.2.1
  have he2 : (S.tau p).e = 3 := (Finset.mem_filter.mp h2).2.2.1
  omega

/-- Squarefree product `P₁(𝒮) := ∏_{p ∈ primesP1(𝒮)} p` (Proposition 5.9). -/
def BadPrimeSpec.P1 (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primesP1, p

/-- Squarefree product `P₂(𝒮) := ∏_{p ∈ primesP2(𝒮)} p` (Proposition 5.9). -/
def BadPrimeSpec.P2 (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primesP2, p

/-- Squarefree product `P₂D(𝒮) := ∏_{p ∈ primesP2D(𝒮)} p` (Proposition 5.9). -/
def BadPrimeSpec.P2D (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primesP2D, p

/-- Squarefree product `Q₃*(𝒮) := ∏_{p ∈ primesQ3Star(𝒮)} p` (Proposition 5.9). -/
def BadPrimeSpec.Q3Star (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primesQ3Star, p

/-- Squarefree product `P_lin(𝒮) := P₁(𝒮) P₂(𝒮) P₂D(𝒮)` (Proposition 5.9). -/
def BadPrimeSpec.Plin (S : BadPrimeSpec) : ℕ :=
  S.P1 * S.P2 * S.P2D

/-- Refined modulus `M_ref := M_mid P_lin(𝒮)` (Proposition 5.9). -/
def BadPrimeSpec.Mref (S : BadPrimeSpec) (M1 : ℤ) : ℕ :=
  S.Mmid M1 * S.Plin

theorem BadPrimeSpec.P1_pos (S : BadPrimeSpec) : 0 < S.P1 := by
  unfold BadPrimeSpec.P1
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (S.prime_of_mem_primes (Finset.mem_filter.mp hp).1).ne_zero)

theorem BadPrimeSpec.P2_pos (S : BadPrimeSpec) : 0 < S.P2 := by
  unfold BadPrimeSpec.P2
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (S.prime_of_mem_primes (Finset.mem_filter.mp hp).1).ne_zero)

theorem BadPrimeSpec.P2D_pos (S : BadPrimeSpec) : 0 < S.P2D := by
  unfold BadPrimeSpec.P2D
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (S.prime_of_mem_primes (Finset.mem_filter.mp hp).1).ne_zero)

theorem BadPrimeSpec.Q3Star_pos (S : BadPrimeSpec) : 0 < S.Q3Star := by
  unfold BadPrimeSpec.Q3Star
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (S.prime_of_mem_primes (Finset.mem_filter.mp hp).1).ne_zero)

theorem BadPrimeSpec.Plin_pos (S : BadPrimeSpec) : 0 < S.Plin :=
  Nat.mul_pos (Nat.mul_pos S.P1_pos S.P2_pos) S.P2D_pos

/-- The prime-to-`p` factor `∏_{q ∈ 𝒫_bad \ {p}} q^{f_{j,q} + extra_q}` of `F_j(1, 𝒮)`
(`0 ↦ 2`, `1 ↦ 3`, `2 ↦ 4`). For `p ∈ S.primesP2`, this equals `F_j(1, 𝒮) / p`. -/
def BadPrimeSpec.FFPrimeTo (S : BadPrimeSpec) (p : ℕ) (i : Fin 3) : ℕ :=
  ∏ q ∈ S.primes.erase p, q ^ ((S.tau q).fF i + (S.tau q).extra)

theorem BadPrimeSpec.FF_one_eq_mul_FFPrimeTo (S : BadPrimeSpec) {p : ℕ} (hp : p ∈ S.primes)
    (i : Fin 3) :
    S.FF 1 i = p ^ ((S.tau p).fF i + (S.tau p).extra) * S.FFPrimeTo p i := by
  rw [S.FF_eq, _root_.one_mul]
  unfold BadPrimeSpec.FFPrimeTo
  exact (Finset.mul_prod_erase S.primes
    (fun q => q ^ ((S.tau q).fF i + (S.tau q).extra)) hp).symm

theorem BadPrimeSpec.FF_one_eq_p_mul_FFPrimeTo_of_mem_primesP2 (S : BadPrimeSpec) {p : ℕ}
    (hp : p ∈ S.primesP2) (i : Fin 3) :
    S.FF 1 i = p * S.FFPrimeTo p i := by
  have hp_mem : p ∈ S.primes := (Finset.mem_filter.mp hp).1
  have htau : S.tau p = ⟨2, 0, 0, 0, 0, 1, 1, 1, 0⟩ := (Finset.mem_filter.mp hp).2.2
  have hexp : (S.tau p).fF i + (S.tau p).extra = 1 := by
    rw [htau]
    rcases i with ⟨_ | _ | n, hi⟩ <;> rfl
  rw [S.FF_one_eq_mul_FFPrimeTo hp_mem i, hexp, _root_.pow_one]

theorem BadPrimeSpec.not_dvd_FFPrimeTo (S : BadPrimeSpec) {p : ℕ} (hp : p.Prime) (i : Fin 3) :
    ¬ p ∣ S.FFPrimeTo p i := by
  unfold BadPrimeSpec.FFPrimeTo
  have hgen : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ q ≠ p) →
      ¬ p ∣ ∏ q ∈ s, q ^ ((S.tau q).fF i + (S.tau q).extra) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      intro _ hdvd
      simp only [Finset.prod_empty] at hdvd
      exact hp.not_dvd_one hdvd
    | cons q s hqs ih =>
      intro hpred hdvd
      rw [Finset.prod_cons, hp.dvd_mul] at hdvd
      rcases hdvd with hdvd_q | hdvd_s
      · have hqp := hpred q (Finset.mem_cons_self q s)
        have hdvd' : p ∣ q := hp.dvd_of_dvd_pow hdvd_q
        exact hqp.2 ((Nat.prime_dvd_prime_iff_eq hp hqp.1).mp hdvd').symm
      · exact ih (fun r hr => hpred r (Finset.mem_cons_of_mem hr)) hdvd_s
  exact hgen _ (fun q hq => ⟨S.prime_of_mem_primes (Finset.mem_of_mem_erase hq),
    Finset.ne_of_mem_erase hq⟩)

/-- Shorthand `P₁(𝒮)` for the datum `d`. -/
def Rank2Datum.P1 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.P1

/-- Shorthand `P₂(𝒮)` for the datum `d`. -/
def Rank2Datum.P2 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.P2

/-- Shorthand `P₂D(𝒮)` for the datum `d`. -/
def Rank2Datum.P2D {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.P2D

/-- Shorthand `Q₃*(𝒮)` for the datum `d`. -/
def Rank2Datum.Q3Star {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.Q3Star

/-- Shorthand `P_lin(𝒮)` for the datum `d`. -/
def Rank2Datum.Plin {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.Plin

/-- Shorthand `M_ref` for the datum `d`. -/
def Rank2Datum.Mref {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.Mref d.M1

/-- Local cube-root count `#{r ∈ (ℤ / pℤ)ˣ : r³ ≡ C (mod p)}` at a prime `p`. -/
def rho3PrimeCount (p : ℕ) (C : ℤ) : ℕ :=
  Nat.card {r : (ZMod p)ˣ // (r : ZMod p) ^ 3 = (C : ZMod p)}

theorem rho3PrimeCount_eq_card_filter (p : ℕ) [NeZero p] (C : ℤ) :
    rho3PrimeCount p C =
      (Finset.univ.filter (fun r : (ZMod p)ˣ => (r : ZMod p) ^ 3 = (C : ZMod p))).card := by
  unfold rho3PrimeCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For `m ∈ ℤ_{≥ 1}` and `C ∈ ℤ`, the multiplicative cubic-root counting function
`ρ₃(m; C) := ∏_{p ∣ m, p ≡ 1 (mod 3)} #{r ∈ (ℤ / pℤ)ˣ : r³ ≡ C (mod p)}`
(Proposition 5.9). -/
def rho3Count (m : ℕ) (C : ℤ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => p % 3 = 1), rho3PrimeCount p C

@[simp]
theorem rho3Count_one (C : ℤ) : rho3Count 1 C = 1 := by
  simp [rho3Count]

/-- Local parameters specifying a refined lattice `Λ_u' ⊂ ℤ³` attached to `(𝒮, v₁, q₂, q₃, q₄)`
(Proposition 5.9), with `M₁ = q₂ q₃ q₄ - v₁³` and `M_mid = 𝒮.Mmid M₁`:
- `(λ_{3,p}, λ_{4,p}) ∈ ((ℤ / p^{v_p(M_mid)}ℤ)ˣ)²` for `p ∣ M_mid`;
- `μ_p ∈ 𝔽_pˣ` for `p ∣ P₁(𝒮)`;
- `θ_{3,p}, θ_{4,p} ∈ 𝔽_pˣ` with `θ_{3,p}³ = q₃ q₂⁻¹`, `θ_{4,p} = v₁ (q₂ θ_{3,p})⁻¹`,
  and `c_p = (1, θ_{3,p}⁻¹, θ_{4,p}⁻¹)` for `p ∣ P₂(𝒮)`;
- `ν_p ∈ 𝔽_pˣ` for `p ∣ P₂D(𝒮)`. -/
@[ext]
structure RefinedLattice (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ) where
  /-- Local ratio `λ_{3,p} ∈ (ℤ / p^{v_p(M_mid)}ℤ)ˣ` for `p ∣ M_mid`. -/
  lam3 : ∀ p ∈ (S.Mmid (q2 * q3 * q4 - v1 ^ 3)).primeFactors,
    (ZMod (p ^ ((S.Mmid (q2 * q3 * q4 - v1 ^ 3)).factorization p)))ˣ
  /-- Local ratio `λ_{4,p} ∈ (ℤ / p^{v_p(M_mid)}ℤ)ˣ` for `p ∣ M_mid`. -/
  lam4 : ∀ p ∈ (S.Mmid (q2 * q3 * q4 - v1 ^ 3)).primeFactors,
    (ZMod (p ^ ((S.Mmid (q2 * q3 * q4 - v1 ^ 3)).factorization p)))ˣ
  /-- Local ratio `μ_p ∈ (ℤ / pℤ)ˣ` for `p ∣ P₁(𝒮)`. -/
  mu : ∀ p ∈ S.primesP1, (ZMod p)ˣ
  /-- Local cubic root `θ_{3,p} ∈ (ℤ / pℤ)ˣ` for `p ∣ P₂(𝒮)`. -/
  theta3 : ∀ p ∈ S.primesP2, (ZMod p)ˣ
  /-- Local parameter `θ_{4,p} ∈ (ℤ / pℤ)ˣ` for `p ∣ P₂(𝒮)`. -/
  theta4 : ∀ p ∈ S.primesP2, (ZMod p)ˣ
  /-- Cubic equation `θ_{3,p}³ = q₃ q₂⁻¹` in `𝔽_p` for `p ∣ P₂(𝒮)`. -/
  theta3_cube : ∀ p (hp : p ∈ S.primesP2),
    (theta3 p hp : ZMod p) ^ 3 = (q3 : ZMod p) * (q2 : ZMod p)⁻¹
  /-- Defining relation `θ_{4,p} = v₁ (q₂ θ_{3,p})⁻¹` in `𝔽_p` for `p ∣ P₂(𝒮)`. -/
  theta4_eq : ∀ p (hp : p ∈ S.primesP2),
    (theta4 p hp : ZMod p) = (v1 : ZMod p) * ((q2 : ZMod p) * (theta3 p hp : ZMod p))⁻¹
  /-- Local ratio `ν_p ∈ (ℤ / pℤ)ˣ` for `p ∣ P₂D(𝒮)`. -/
  nu : ∀ p ∈ S.primesP2D, (ZMod p)ˣ

/-- Extensionality for `RefinedLattice` from its independent parameters
`(lam3, lam4, mu, theta3, nu)` (since `theta4` is uniquely determined by `theta3`). -/
theorem RefinedLattice.ext_of_params {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    {L₁ L₂ : RefinedLattice S v1 q2 q3 q4}
    (hlam3 : L₁.lam3 = L₂.lam3) (hlam4 : L₁.lam4 = L₂.lam4)
    (hmu : L₁.mu = L₂.mu) (htheta3 : L₁.theta3 = L₂.theta3)
    (hnu : L₁.nu = L₂.nu) : L₁ = L₂ := by
  refine RefinedLattice.ext hlam3 hlam4 hmu htheta3 ?_ hnu
  funext p hp
  apply Units.ext
  rw [L₁.theta4_eq p hp, L₂.theta4_eq p hp, htheta3]

/-- Local normal vector `c_p = (1, θ_{3,p}⁻¹, θ_{4,p}⁻¹) ∈ ((ℤ / pℤ)ˣ)³` for `p ∣ P₂(𝒮)`
(`0 ↦ 1`, `1 ↦ θ_{3,p}⁻¹`, `2 ↦ θ_{4,p}⁻¹`). -/
def RefinedLattice.cP2 {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) (p : ℕ) (hp : p ∈ S.primesP2) (i : Fin 3) :
    (ZMod p)ˣ :=
  match i.val with
  | 0 => 1
  | 1 => (L.theta3 p hp)⁻¹
  | _ => (L.theta4 p hp)⁻¹

@[simp] theorem RefinedLattice.cP2_zero {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) (p : ℕ) (hp : p ∈ S.primesP2) :
    L.cP2 p hp 0 = 1 := rfl

@[simp] theorem RefinedLattice.cP2_one {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) (p : ℕ) (hp : p ∈ S.primesP2) :
    L.cP2 p hp 1 = (L.theta3 p hp)⁻¹ := rfl

@[simp] theorem RefinedLattice.cP2_two {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) (p : ℕ) (hp : p ∈ S.primesP2) :
    L.cP2 p hp 2 = (L.theta4 p hp)⁻¹ := rfl

/-- For `p ∣ P₂(𝒮)`, `q₂ θ_{3,p}³ = q₃` in `𝔽_p`. -/
theorem RefinedLattice.theta3_cube_mul {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) {p : ℕ} (hp : p ∈ S.primesP2) :
    (q2 : ZMod p) * (L.theta3 p hp : ZMod p) ^ 3 = (q3 : ZMod p) := by
  have : Fact p.Prime := ⟨S.prime_of_mem_primes (Finset.mem_filter.mp hp).1⟩
  have hcube := L.theta3_cube p hp
  have hq2 : (q2 : ZMod p) ≠ 0 := by
    intro h0
    simp [h0] at hcube
  rw [hcube, _root_.mul_left_comm, ← _root_.div_eq_mul_inv, _root_.div_self hq2, _root_.mul_one]

/-- For `p ∣ P₂(𝒮)`, `q₂ θ_{3,p} θ_{4,p} = v₁` in `𝔽_p`. -/
theorem RefinedLattice.theta4_mul {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) {p : ℕ} (hp : p ∈ S.primesP2) :
    (q2 : ZMod p) * (L.theta3 p hp : ZMod p) * (L.theta4 p hp : ZMod p) = (v1 : ZMod p) := by
  have : Fact p.Prime := ⟨S.prime_of_mem_primes (Finset.mem_filter.mp hp).1⟩
  have h4 := L.theta4_eq p hp
  have hqθ : (q2 : ZMod p) * (L.theta3 p hp : ZMod p) ≠ 0 := by
    intro h0
    simp [h0] at h4
  rw [h4, _root_.mul_left_comm, ← _root_.div_eq_mul_inv, _root_.div_self hqθ, _root_.mul_one]

/-- The refined integer lattice `Λ_u' ⊂ ℤ³` specified by `L : RefinedLattice S v1 q2 q3 q4`
(Proposition 5.9), modeled as a `ℤ`-submodule of `Fin 3 → ℤ` (`0 ↦ u₂`, `1 ↦ u₃`, `2 ↦ u₄`):
- for `p ∣ M_mid`: `u₃ ≡ λ_{3,p} u₂` and `u₄ ≡ λ_{4,p} u₂ (mod p^{v_p(M_mid)})`;
- for `p ∣ P₁(𝒮)` with complementary pair `(k, ℓ)`: `u_ℓ ≡ μ_p u_k (mod p)`;
- for `p ∣ P₂(𝒮)`: `∑_j c_{p,j} (F_j(1, 𝒮) / p) u_j ≡ 0 (mod p)`;
- for `p ∣ P₂D(𝒮)` with complementary pair `(k, ℓ)`: `u_ℓ ≡ ν_p u_k (mod p)`. -/
def RefinedLattice.lattice {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) : Submodule ℤ (Fin 3 → ℤ) where
  carrier :=
    {u : Fin 3 → ℤ |
      (∀ p (hp : p ∈ (S.Mmid (q2 * q3 * q4 - v1 ^ 3)).primeFactors),
        let m := (S.Mmid (q2 * q3 * q4 - v1 ^ 3)).factorization p
        (u 1 : ZMod (p ^ m)) = (L.lam3 p hp : ZMod (p ^ m)) * (u 0 : ZMod (p ^ m)) ∧
        (u 2 : ZMod (p ^ m)) = (L.lam4 p hp : ZMod (p ^ m)) * (u 0 : ZMod (p ^ m))) ∧
      (∀ p (hp : p ∈ S.primesP1),
        let pair := (S.tau p).typeP1Pair
        (u pair.2 : ZMod p) = (L.mu p hp : ZMod p) * (u pair.1 : ZMod p)) ∧
      (∀ p (hp : p ∈ S.primesP2),
        ∑ i : Fin 3,
          ((L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) * (u i : ZMod p)) = 0) ∧
      (∀ p (hp : p ∈ S.primesP2D),
        let pair := (S.tau p).typeP2DPair
        (u pair.2 : ZMod p) = (L.nu p hp : ZMod p) * (u pair.1 : ZMod p))}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      dsimp only
      simp
    · intro p hp
      dsimp only
      simp
    · intro p hp
      simp
    · intro p hp
      dsimp only
      simp
  add_mem' := fun {u v} hu hv => by
    rcases hu with ⟨hu1, hu2, hu3, hu4⟩
    rcases hv with ⟨hv1, hv2, hv3, hv4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      dsimp only
      rcases hu1 p hp with ⟨hu1a, hu1b⟩
      rcases hv1 p hp with ⟨hv1a, hv1b⟩
      constructor
      · simp only [Pi.add_apply, Int.cast_add, hu1a, hv1a]
        ring
      · simp only [Pi.add_apply, Int.cast_add, hu1b, hv1b]
        ring
    · intro p hp
      dsimp only
      have hu' := hu2 p hp
      have hv' := hv2 p hp
      dsimp only at hu' hv'
      simp only [Pi.add_apply, Int.cast_add, hu', hv']
      ring
    · intro p hp
      have hu' := hu3 p hp
      have hv' := hv3 p hp
      have hsum :
          (∑ i : Fin 3,
            ((L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) *
              ((u + v) i : ZMod p))) =
          (∑ i : Fin 3,
            ((L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) * (u i : ZMod p))) +
          (∑ i : Fin 3,
            ((L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) * (v i : ZMod p))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Int.cast_add]
        ring
      rw [hsum, hu', hv', _root_.add_zero]
    · intro p hp
      dsimp only
      have hu' := hu4 p hp
      have hv' := hv4 p hp
      dsimp only at hu' hv'
      simp only [Pi.add_apply, Int.cast_add, hu', hv']
      ring
  smul_mem' := fun a {u} hu => by
    rcases hu with ⟨hu1, hu2, hu3, hu4⟩
    have hcast : ∀ (k : ℕ) (i : Fin 3),
        ((a • u) i : ZMod k) = (a : ZMod k) * (u i : ZMod k) := by
      intro k i
      simp [Pi.smul_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      dsimp only
      rcases hu1 p hp with ⟨hu1a, hu1b⟩
      constructor
      · rw [hcast, hcast, hu1a]
        ring
      · rw [hcast, hcast, hu1b]
        ring
    · intro p hp
      dsimp only
      have hu' := hu2 p hp
      dsimp only at hu'
      rw [hcast, hcast, hu']
      ring
    · intro p hp
      have hu' := hu3 p hp
      have hsum :
          (∑ i : Fin 3,
            ((L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) *
              ((a • u) i : ZMod p))) =
          (a : ZMod p) *
            ∑ i : Fin 3,
              ((L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) * (u i : ZMod p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcast]
        ring
      rw [hsum, hu']
      ring
    · intro p hp
      dsimp only
      have hu' := hu4 p hp
      dsimp only at hu'
      rw [hcast, hcast, hu']
      ring

theorem RefinedLattice.mem_lattice_iff {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) (u : Fin 3 → ℤ) :
    u ∈ L.lattice ↔
      (∀ p (hp : p ∈ (S.Mmid (q2 * q3 * q4 - v1 ^ 3)).primeFactors),
        let m := (S.Mmid (q2 * q3 * q4 - v1 ^ 3)).factorization p
        (u 1 : ZMod (p ^ m)) = (L.lam3 p hp : ZMod (p ^ m)) * (u 0 : ZMod (p ^ m)) ∧
        (u 2 : ZMod (p ^ m)) = (L.lam4 p hp : ZMod (p ^ m)) * (u 0 : ZMod (p ^ m))) ∧
      (∀ p (hp : p ∈ S.primesP1),
        let pair := (S.tau p).typeP1Pair
        (u pair.2 : ZMod p) = (L.mu p hp : ZMod p) * (u pair.1 : ZMod p)) ∧
      (∀ p (hp : p ∈ S.primesP2),
        ∑ i : Fin 3,
          ((L.cP2 p hp i : ZMod p) * (S.FFPrimeTo p i : ZMod p) * (u i : ZMod p)) = 0) ∧
      (∀ p (hp : p ∈ S.primesP2D),
        let pair := (S.tau p).typeP2DPair
        (u pair.2 : ZMod p) = (L.nu p hp : ZMod p) * (u pair.1 : ZMod p)) :=
  Iff.rfl

/-- Standard `ℤ`-linear inclusion `ℤ³ → ℝ³`. -/
def intVecToReal : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℝ) where
  toFun u i := (u i : ℝ)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp [Pi.smul_apply, zsmul_eq_mul]

theorem intVecToReal_injective : Function.Injective intVecToReal := by
  intro u v h
  ext i
  exact Int.cast_injective (congrFun h i)

/-- Real embedding of the refined lattice `Λ_u' ⊂ ℤ³` into `ℝ³` via `ℤ³ → ℝ³`. -/
def RefinedLattice.realLattice {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (L : RefinedLattice S v1 q2 q3 q4) : Submodule ℤ (Fin 3 → ℝ) :=
  L.lattice.map intVecToReal

end Cl3SecondMoment
end
