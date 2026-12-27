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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- `Fin 3`-indexed accessor for `(b₂, b₃, b₄)` (`0 ↦ b₂`, `1 ↦ b₃`, `2 ↦ b₄`). -/
def LocalType.bF (τ : LocalType) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => τ.b2
  | 1 => τ.b3
  | _ => τ.b4

/-- `Fin 3`-indexed accessor for `(f₂, f₃, f₄)` (`0 ↦ f₂`, `1 ↦ f₃`, `2 ↦ f₄`). -/
def LocalType.fF (τ : LocalType) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => τ.f2
  | 1 => τ.f3
  | _ => τ.f4

/-- `Fin 3`-indexed accessor for `(e₂, e₃, e₄)` (`0 ↦ e₂`, `1 ↦ e₃`, `2 ↦ e₄`). -/
def LocalType.eF (τ : LocalType) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => τ.e2
  | 1 => τ.e3
  | _ => τ.e4

@[simp] theorem LocalType.bF_zero (τ : LocalType) : τ.bF 0 = τ.b2 := rfl
@[simp] theorem LocalType.bF_one (τ : LocalType) : τ.bF 1 = τ.b3 := rfl
@[simp] theorem LocalType.bF_two (τ : LocalType) : τ.bF 2 = τ.b4 := rfl

@[simp] theorem LocalType.fF_zero (τ : LocalType) : τ.fF 0 = τ.f2 := rfl
@[simp] theorem LocalType.fF_one (τ : LocalType) : τ.fF 1 = τ.f3 := rfl
@[simp] theorem LocalType.fF_two (τ : LocalType) : τ.fF 2 = τ.f4 := rfl

@[simp] theorem LocalType.eF_zero (τ : LocalType) : τ.eF 0 = τ.e2 := rfl
@[simp] theorem LocalType.eF_one (τ : LocalType) : τ.eF 1 = τ.e3 := rfl
@[simp] theorem LocalType.eF_two (τ : LocalType) : τ.eF 2 = τ.e4 := rfl

/-- Predicate asserting that a local-type tuple `τ` satisfies the candidate exponent bounds
`1 ≤ e` and `a, b₂, b₃, b₄, f₂, f₃, f₄ ≤ e` (Definition 5.1). -/
structure LocalType.IsCandidate (τ : LocalType) : Prop where
  e_pos : 1 ≤ τ.e
  a_le : τ.a ≤ τ.e
  b2_le : τ.b2 ≤ τ.e
  b3_le : τ.b3 ≤ τ.e
  b4_le : τ.b4 ≤ τ.e
  f2_le : τ.f2 ≤ τ.e
  f3_le : τ.f3 ≤ τ.e
  f4_le : τ.f4 ≤ τ.e

/-- Unfolding characterization of `LocalType.IsCandidate`. -/
theorem LocalType.isCandidate_iff (τ : LocalType) :
    τ.IsCandidate ↔
      1 ≤ τ.e ∧ τ.a ≤ τ.e ∧ τ.b2 ≤ τ.e ∧ τ.b3 ≤ τ.e ∧ τ.b4 ≤ τ.e ∧
        τ.f2 ≤ τ.e ∧ τ.f3 ≤ τ.e ∧ τ.f4 ≤ τ.e :=
  ⟨fun h => ⟨h.e_pos, h.a_le, h.b2_le, h.b3_le, h.b4_le, h.f2_le, h.f3_le, h.f4_le⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

instance LocalType.instDecidableIsCandidate (τ : LocalType) : Decidable τ.IsCandidate :=
  decidable_of_iff _ (LocalType.isCandidate_iff τ).symm

/-- Every valid local type at a prime `p` satisfies `LocalType.IsCandidate`. -/
theorem LocalType.IsValid.isCandidate {τ : LocalType} {p : ℕ} (h : τ.IsValid p) :
    τ.IsCandidate :=
  ⟨h.e_pos, h.a_le, h.b2_le, h.b3_le, h.b4_le, h.f2_le, h.f3_le, h.f4_le⟩

/-- A candidate bad-prime specification `𝒮` (Definition 5.1): a finite set of primes `𝒫_bad`
equipped with a tuple `τ_p` for each `p ∈ 𝒫_bad` satisfying `1 ≤ e_p` and
`a_p, b_{j,p}, f_{j,p} ≤ e_p` (`j = 2, 3, 4`). Modeled via its finite graph
`entries : Finset (ℕ × LocalType)` with distinct prime first projections. -/
@[ext]
structure BadPrimeSpec where
  /-- Finite set of `(p, τ_p)` pairs for `p ∈ 𝒫_bad`. -/
  entries : Finset (ℕ × LocalType)
  /-- Uniqueness of `τ_p` for each prime `p`. -/
  nodup_primes : ∀ ⦃p : ℕ⦄ ⦃τ₁ τ₂ : LocalType⦄,
    (p, τ₁) ∈ entries → (p, τ₂) ∈ entries → τ₁ = τ₂
  /-- Every first coordinate `p` is prime. -/
  prime_of_mem : ∀ ⦃x : ℕ × LocalType⦄, x ∈ entries → x.1.Prime
  /-- Every tuple `τ_p` satisfies the candidate bounds `1 ≤ e_p` and `a_p, b_{j,p}, f_{j,p} ≤ e_p`. -/
  candidate_of_mem : ∀ ⦃x : ℕ × LocalType⦄, x ∈ entries → x.2.IsCandidate

instance : DecidableEq BadPrimeSpec :=
  fun S₁ S₂ => decidable_of_iff (S₁.entries = S₂.entries) BadPrimeSpec.ext_iff.symm

instance : EmptyCollection BadPrimeSpec where
  emptyCollection :=
    { entries := ∅
      nodup_primes := by intro _ _ _ h; simp at h
      prime_of_mem := by intro _ h; simp at h
      candidate_of_mem := by intro _ h; simp at h }

instance : Inhabited BadPrimeSpec := ⟨∅⟩

/-- The finite set of bad primes `𝒫_bad` of a candidate bad-prime specification `𝒮`. -/
def BadPrimeSpec.primes (S : BadPrimeSpec) : Finset ℕ :=
  S.entries.image Prod.fst

/-- Lookup of the local-type tuple `τ_p` at `p` in `𝒮` (returning a dummy tuple if
`p ∉ S.primes`). -/
def BadPrimeSpec.tau (S : BadPrimeSpec) (p : ℕ) : LocalType :=
  open scoped Classical in
  if h : ∃ τ, (p, τ) ∈ S.entries then h.choose else ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem BadPrimeSpec.mem_primes_iff (S : BadPrimeSpec) (p : ℕ) :
    p ∈ S.primes ↔ ∃ τ, (p, τ) ∈ S.entries :=
  ⟨fun hp => by
    rcases Finset.mem_image.mp hp with ⟨⟨q, τ⟩, hmem, rfl⟩
    exact ⟨τ, hmem⟩,
   fun ⟨τ, hmem⟩ => Finset.mem_image.mpr ⟨(p, τ), hmem, rfl⟩⟩

theorem BadPrimeSpec.tau_eq_of_mem_entries {S : BadPrimeSpec} {p : ℕ} {τ : LocalType}
    (h : (p, τ) ∈ S.entries) : S.tau p = τ := by
  unfold BadPrimeSpec.tau
  split_ifs with hex
  · exact S.nodup_primes hex.choose_spec h
  · exact absurd ⟨τ, h⟩ hex

theorem BadPrimeSpec.mem_entries_tau {S : BadPrimeSpec} {p : ℕ} (hp : p ∈ S.primes) :
    (p, S.tau p) ∈ S.entries := by
  rcases (S.mem_primes_iff p).mp hp with ⟨τ, hτ⟩
  rwa [S.tau_eq_of_mem_entries hτ]

theorem BadPrimeSpec.mem_entries_iff (S : BadPrimeSpec) (p : ℕ) (τ : LocalType) :
    (p, τ) ∈ S.entries ↔ p ∈ S.primes ∧ S.tau p = τ :=
  ⟨fun h => ⟨(S.mem_primes_iff p).mpr ⟨τ, h⟩, S.tau_eq_of_mem_entries h⟩,
   fun ⟨hp, hτ⟩ => hτ ▸ S.mem_entries_tau hp⟩

theorem BadPrimeSpec.prime_of_mem_primes {S : BadPrimeSpec} {p : ℕ} (hp : p ∈ S.primes) :
    p.Prime :=
  S.prime_of_mem (S.mem_entries_tau hp)

theorem BadPrimeSpec.isCandidate_tau {S : BadPrimeSpec} {p : ℕ} (hp : p ∈ S.primes) :
    (S.tau p).IsCandidate :=
  S.candidate_of_mem (S.mem_entries_tau hp)

theorem BadPrimeSpec.entries_eq_image_primes (S : BadPrimeSpec) :
    S.entries = S.primes.image (fun p => (p, S.tau p)) := by
  ext ⟨p, τ⟩
  rw [S.mem_entries_iff, Finset.mem_image]
  exact ⟨fun ⟨hp, hτ⟩ => ⟨p, hp, Prod.ext rfl hτ⟩,
         fun ⟨q, hq, heq⟩ => by
           cases Prod.ext_iff.mp heq with
           | intro h1 h2 =>
             subst h1
             exact ⟨hq, h2⟩⟩

/-- Two candidate bad-prime specifications are equal if they have the same prime set `𝒫_bad` and
agree on `τ_p` for every `p ∈ 𝒫_bad`. -/
theorem BadPrimeSpec.ext_primes {S₁ S₂ : BadPrimeSpec} (hP : S₁.primes = S₂.primes)
    (htau : ∀ p ∈ S₁.primes, S₁.tau p = S₂.tau p) : S₁ = S₂ := by
  ext ⟨p, τ⟩
  rw [S₁.mem_entries_iff, S₂.mem_entries_iff]
  exact ⟨fun ⟨hp, h⟩ => ⟨hP ▸ hp, (htau p hp).symm.trans h⟩,
         fun ⟨hp, h⟩ => ⟨hP.symm ▸ hp, (htau p (hP.symm ▸ hp)).trans h⟩⟩

/-- Construct a candidate bad-prime specification from a finite set of primes `P` and a local-type
assignment `tau : ℕ → LocalType` satisfying `LocalType.IsCandidate` on `P`. -/
def BadPrimeSpec.ofPrimes (P : Finset ℕ) (tau : ℕ → LocalType)
    (hP : ∀ p ∈ P, p.Prime) (htau : ∀ p ∈ P, (tau p).IsCandidate) : BadPrimeSpec where
  entries := P.image (fun p => (p, tau p))
  nodup_primes := by
    intro p τ₁ τ₂ h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨q₁, _, heq₁⟩
    rcases Finset.mem_image.mp h₂ with ⟨q₂, _, heq₂⟩
    have hp₁ : q₁ = p := (Prod.ext_iff.mp heq₁).1
    have hp₂ : q₂ = p := (Prod.ext_iff.mp heq₂).1
    have hτ₁ : tau q₁ = τ₁ := (Prod.ext_iff.mp heq₁).2
    have hτ₂ : tau q₂ = τ₂ := (Prod.ext_iff.mp heq₂).2
    rw [← hτ₁, ← hτ₂, hp₁, hp₂]
  prime_of_mem := by
    rintro ⟨p, τ⟩ hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, heq⟩
    have hpq : q = p := (Prod.ext_iff.mp heq).1
    exact hpq ▸ hP q hq
  candidate_of_mem := by
    rintro ⟨p, τ⟩ hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, heq⟩
    have hτq : tau q = τ := (Prod.ext_iff.mp heq).2
    exact hτq ▸ htau q hq

@[simp]
theorem BadPrimeSpec.ofPrimes_primes (P : Finset ℕ) (tau : ℕ → LocalType)
    (hP : ∀ p ∈ P, p.Prime) (htau : ∀ p ∈ P, (tau p).IsCandidate) :
    (BadPrimeSpec.ofPrimes P tau hP htau).primes = P := by
  ext p
  rw [BadPrimeSpec.mem_primes_iff]
  simp only [BadPrimeSpec.ofPrimes, Finset.mem_image]
  refine ⟨fun ⟨τ, q, hq, heq⟩ => ?_, fun hp => ⟨tau p, p, hp, rfl⟩⟩
  have hpq : q = p := (Prod.ext_iff.mp heq).1
  exact hpq ▸ hq

@[simp]
theorem BadPrimeSpec.ofPrimes_tau (P : Finset ℕ) (tau : ℕ → LocalType)
    (hP : ∀ p ∈ P, p.Prime) (htau : ∀ p ∈ P, (tau p).IsCandidate)
    {p : ℕ} (hp : p ∈ P) :
    (BadPrimeSpec.ofPrimes P tau hP htau).tau p = tau p :=
  BadPrimeSpec.tau_eq_of_mem_entries (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

/-- Predicate asserting that every local-type tuple in `𝒮` is valid at its prime `p`
(Definition 5.1). -/
def BadPrimeSpec.IsValid (S : BadPrimeSpec) : Prop :=
  ∀ p ∈ S.primes, (S.tau p).IsValid p

/-- The bad modulus `M_bad(𝒮) := ∏_{p ∈ 𝒫_bad} p^{e_p}` (Definition 5.1). -/
def BadPrimeSpec.Mbad (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primes, p ^ (S.tau p).e

theorem BadPrimeSpec.Mbad_ne_zero (S : BadPrimeSpec) : S.Mbad ≠ 0 := by
  unfold BadPrimeSpec.Mbad
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact _root_.pow_ne_zero _ (S.prime_of_mem_primes hp).ne_zero

theorem BadPrimeSpec.Mbad_pos (S : BadPrimeSpec) : 0 < S.Mbad :=
  Nat.pos_of_ne_zero S.Mbad_ne_zero

/-- The good-1 modulus `M_good := |M₁| / M_bad(𝒮)` for `M₁ ∈ ℤ \ {0}` (Definition 5.1). -/
def BadPrimeSpec.Mgood (S : BadPrimeSpec) (M1 : ℤ) : ℕ :=
  M1.natAbs / S.Mbad

/-- Rescaling factor `F₂(g₀, 𝒮) := g₀ ∏_{p ∈ 𝒫_bad} p^{f_{2,p} + extra_p}` (Definition 5.1). -/
def BadPrimeSpec.F2 (S : BadPrimeSpec) (g0 : ℕ) : ℕ :=
  g0 * ∏ p ∈ S.primes, p ^ ((S.tau p).f2 + (S.tau p).extra)

/-- Rescaling factor `F₃(g₀, 𝒮) := g₀ ∏_{p ∈ 𝒫_bad} p^{f_{3,p} + extra_p}` (Definition 5.1). -/
def BadPrimeSpec.F3 (S : BadPrimeSpec) (g0 : ℕ) : ℕ :=
  g0 * ∏ p ∈ S.primes, p ^ ((S.tau p).f3 + (S.tau p).extra)

/-- Rescaling factor `F₄(g₀, 𝒮) := g₀ ∏_{p ∈ 𝒫_bad} p^{f_{4,p} + extra_p}` (Definition 5.1). -/
def BadPrimeSpec.F4 (S : BadPrimeSpec) (g0 : ℕ) : ℕ :=
  g0 * ∏ p ∈ S.primes, p ^ ((S.tau p).f4 + (S.tau p).extra)

/-- `Fin 3`-indexed accessor for `(F₂(g₀, 𝒮), F₃(g₀, 𝒮), F₄(g₀, 𝒮))`
(`0 ↦ F₂`, `1 ↦ F₃`, `2 ↦ F₄`). -/
def BadPrimeSpec.FF (S : BadPrimeSpec) (g0 : ℕ) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => S.F2 g0
  | 1 => S.F3 g0
  | _ => S.F4 g0

@[simp] theorem BadPrimeSpec.FF_zero (S : BadPrimeSpec) (g0 : ℕ) : S.FF g0 0 = S.F2 g0 := rfl
@[simp] theorem BadPrimeSpec.FF_one (S : BadPrimeSpec) (g0 : ℕ) : S.FF g0 1 = S.F3 g0 := rfl
@[simp] theorem BadPrimeSpec.FF_two (S : BadPrimeSpec) (g0 : ℕ) : S.FF g0 2 = S.F4 g0 := rfl

theorem BadPrimeSpec.FF_eq (S : BadPrimeSpec) (g0 : ℕ) (i : Fin 3) :
    S.FF g0 i = g0 * ∏ p ∈ S.primes, p ^ ((S.tau p).fF i + (S.tau p).extra) := by
  rcases i with ⟨_ | _ | n, hi⟩ <;> rfl

theorem BadPrimeSpec.FF_pos (S : BadPrimeSpec) {g0 : ℕ} (hg0 : 1 ≤ g0) (i : Fin 3) :
    1 ≤ S.FF g0 i := by
  rw [S.FF_eq, Nat.one_le_iff_ne_zero]
  refine _root_.mul_ne_zero (by omega) ?_
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact _root_.pow_ne_zero _ (S.prime_of_mem_primes hp).ne_zero

/-- Least common multiple `F_lcm(g₀, 𝒮) := lcm(F₂, F₃, F₄)` (Definition 5.1). -/
def BadPrimeSpec.Flcm (S : BadPrimeSpec) (g0 : ℕ) : ℕ :=
  Nat.lcm (S.F2 g0) (Nat.lcm (S.F3 g0) (S.F4 g0))

/-- Median modulus `M_mid := M_good ∏_{p ∈ 𝒫_bad} p^{e_{mid,p}}` (Definition 5.1). -/
def BadPrimeSpec.Mmid (S : BadPrimeSpec) (M1 : ℤ) : ℕ :=
  S.Mgood M1 * ∏ p ∈ S.primes, p ^ (S.tau p).eMid

/-- `p`-adic valuation `v_p(|x|) ∈ ℕ ∪ {+∞}` of an integer `x : ℤ`, with `v_p(0) = ⊤` and
`v_p(|x|) = x.natAbs.factorization p` for `x ≠ 0`. -/
def intPadicVal (p : ℕ) (x : ℤ) : WithTop ℕ :=
  if x = 0 then ⊤ else (x.natAbs.factorization p : WithTop ℕ)

/-- Truncated `p`-adic valuation `min(e, v_p(|x|)) ∈ ℕ` of an integer `x : ℤ` (equal to `e` when
`x = 0` since `v_p(0) = +∞`). -/
def truncValNat (p e : ℕ) (x : ℤ) : ℕ :=
  if x = 0 then e else min e (x.natAbs.factorization p)

@[simp]
theorem intPadicVal_zero (p : ℕ) : intPadicVal p 0 = ⊤ :=
  rfl

theorem intPadicVal_of_ne_zero {p : ℕ} {x : ℤ} (hx : x ≠ 0) :
    intPadicVal p x = (x.natAbs.factorization p : WithTop ℕ) :=
  if_neg hx

@[simp]
theorem truncValNat_zero (p e : ℕ) : truncValNat p e 0 = e :=
  rfl

theorem truncValNat_of_ne_zero {p e : ℕ} {x : ℤ} (hx : x ≠ 0) :
    truncValNat p e x = min e (x.natAbs.factorization p) :=
  if_neg hx

theorem truncValNat_le (p e : ℕ) (x : ℤ) : truncValNat p e x ≤ e := by
  unfold truncValNat
  split_ifs
  · exact le_rfl
  · exact _root_.min_le_left _ _

theorem coe_truncValNat (p e : ℕ) (x : ℤ) :
    (truncValNat p e x : WithTop ℕ) = min (e : WithTop ℕ) (intPadicVal p x) := by
  unfold truncValNat intPadicVal
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [if_neg hx, if_neg hx]
    rcases le_total e (x.natAbs.factorization p) with h | h
    · rw [_root_.min_eq_left h, _root_.min_eq_left (by simpa using h)]
    · rw [_root_.min_eq_right h, _root_.min_eq_right (by simpa using h)]

theorem intPadicVal_eq_zero_iff {p : ℕ} (hp : p.Prime) (x : ℤ) :
    intPadicVal p x = 0 ↔ ¬ (p : ℤ) ∣ x := by
  unfold intPadicVal
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [if_neg hx]
    have hxabs : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
    have hcast : ((x.natAbs.factorization p : ℕ) : WithTop ℕ) = 0 ↔
        x.natAbs.factorization p = 0 := by
      simp
    rw [hcast]
    have hsupp : x.natAbs.factorization.support = x.natAbs.primeFactors := by simp
    have hiff : x.natAbs.factorization p ≠ 0 ↔ (p : ℤ) ∣ x := by
      rw [← Finsupp.mem_support_iff, hsupp, Nat.mem_primeFactors]
      simp [hp, hxabs, ← Int.natAbs_dvd_natAbs]
    exact ⟨fun h0 hdvd => (hiff.mpr hdvd) h0,
           fun hndvd => Classical.byContradiction fun hne => hndvd (hiff.mp hne)⟩

/-- Common divisor `g := gcd(|n₂|, |n₃|, |n₄|)` attached to a rank-2 3-torsion datum
(Definition 5.1). -/
def Rank2Datum.g {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  Nat.gcd d.n2.natAbs (Nat.gcd d.n3.natAbs d.n4.natAbs)

/-- A prime `p ∣ M₁` is `good-1` for a datum `d` if `p > 2`, `v_p(|M₁|) = 1`, and
`v_p(v₁) = v_p(|q₂|) = v_p(|q₃|) = v_p(|q₄|) = 0` (Definition 5.1). -/
def Rank2Datum.IsGood1Prime {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ∣ d.M1 ∧ 2 < p ∧ intPadicVal p d.M1 = 1 ∧
    intPadicVal p d.v1 = 0 ∧ intPadicVal p d.q2 = 0 ∧
    intPadicVal p d.q3 = 0 ∧ intPadicVal p d.q4 = 0

instance Rank2Datum.instDecidableIsGood1Prime {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) :
    Decidable (d.IsGood1Prime p) := by
  unfold Rank2Datum.IsGood1Prime
  infer_instance

/-- A prime `p ∣ M₁` is `bad` for a datum `d` if it is not `good-1` (Definition 5.1). -/
def Rank2Datum.IsBadPrime {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) : Prop :=
  p.Prime ∧ (p : ℤ) ∣ d.M1 ∧ ¬ d.IsGood1Prime p

instance Rank2Datum.instDecidableIsBadPrime {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) :
    Decidable (d.IsBadPrime p) := by
  unfold Rank2Datum.IsBadPrime
  infer_instance

/-- Explicit divisibility characterization of `Rank2Datum.IsGood1Prime`. -/
theorem Rank2Datum.isGood1Prime_iff {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) :
    d.IsGood1Prime p ↔
      p.Prime ∧ 2 < p ∧ d.M1 ≠ 0 ∧ d.M1.natAbs.factorization p = 1 ∧
        ¬ (p : ℤ) ∣ d.v1 ∧ ¬ (p : ℤ) ∣ d.q2 ∧ ¬ (p : ℤ) ∣ d.q3 ∧ ¬ (p : ℤ) ∣ d.q4 := by
  unfold Rank2Datum.IsGood1Prime
  constructor
  · rintro ⟨hp, _, hp2, hM1v, hv1, hq2, hq3, hq4⟩
    have hM1 : d.M1 ≠ 0 := by
      intro h0
      rw [h0] at hM1v
      simp [intPadicVal] at hM1v
    have hfac : d.M1.natAbs.factorization p = 1 := by
      rw [intPadicVal_of_ne_zero hM1] at hM1v
      simpa using hM1v
    exact ⟨hp, hp2, hM1, hfac,
      (intPadicVal_eq_zero_iff hp d.v1).mp hv1,
      (intPadicVal_eq_zero_iff hp d.q2).mp hq2,
      (intPadicVal_eq_zero_iff hp d.q3).mp hq3,
      (intPadicVal_eq_zero_iff hp d.q4).mp hq4⟩
  · rintro ⟨hp, hp2, hM1, hfac, hv1, hq2, hq3, hq4⟩
    have hsupp : p ∈ d.M1.natAbs.factorization.support :=
      Finsupp.mem_support_iff.mpr (by omega)
    have hpf : p ∈ d.M1.natAbs.primeFactors := by simpa using hsupp
    have hdvd : (p : ℤ) ∣ d.M1 := by
      have hdvd_nat : p ∣ d.M1.natAbs := (Nat.mem_primeFactors.mp hpf).2.1
      simpa [← Int.natAbs_dvd_natAbs] using hdvd_nat
    have hM1v : intPadicVal p d.M1 = 1 := by
      rw [intPadicVal_of_ne_zero hM1, hfac]
      simp
    exact ⟨hp, hdvd, hp2, hM1v,
      (intPadicVal_eq_zero_iff hp d.v1).mpr hv1,
      (intPadicVal_eq_zero_iff hp d.q2).mpr hq2,
      (intPadicVal_eq_zero_iff hp d.q3).mpr hq3,
      (intPadicVal_eq_zero_iff hp d.q4).mpr hq4⟩

/-- Finite set of `good-1` primes dividing `M₁` of a datum `d` (Definition 5.1). -/
def Rank2Datum.good1Primes {pair : Rank2Pair} (d : Rank2Datum pair) : Finset ℕ :=
  d.M1.natAbs.primeFactors.filter (fun p : ℕ => d.IsGood1Prime p)

/-- Finite set `𝒫_bad` of `bad` primes dividing `M₁` of a datum `d` (Definition 5.1). -/
def Rank2Datum.badPrimes {pair : Rank2Pair} (d : Rank2Datum pair) : Finset ℕ :=
  d.M1.natAbs.primeFactors.filter (fun p : ℕ => ¬ d.IsGood1Prime p)

theorem Rank2Datum.mem_good1Primes_iff {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) :
    p ∈ d.good1Primes ↔ d.IsGood1Prime p := by
  unfold Rank2Datum.good1Primes
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rcases (d.isGood1Prime_iff p).mp h with ⟨_, _, _, hfac, _⟩
  have hsupp : p ∈ d.M1.natAbs.factorization.support :=
    Finsupp.mem_support_iff.mpr (by omega)
  simpa using hsupp

theorem Rank2Datum.mem_badPrimes_iff {pair : Rank2Pair} (d : Rank2Datum pair)
    (hM1 : d.M1 ≠ 0) (p : ℕ) :
    p ∈ d.badPrimes ↔ d.IsBadPrime p := by
  unfold Rank2Datum.badPrimes Rank2Datum.IsBadPrime
  rw [Finset.mem_filter, Nat.mem_primeFactors]
  have hne : d.M1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM1
  have hdvd_iff : p ∣ d.M1.natAbs ↔ (p : ℤ) ∣ d.M1 := by
    simp [← Int.natAbs_dvd_natAbs]
  exact ⟨fun ⟨⟨hp, hdvd, _⟩, hng⟩ => ⟨hp, hdvd_iff.mp hdvd, hng⟩,
         fun ⟨hp, hdvd, hng⟩ => ⟨⟨hp, hdvd_iff.mpr hdvd, hne⟩, hng⟩⟩

/-- Prime-to-`M₁` factor `g₀ := ∏_{p ∣ g, p ∤ M₁} p^{v_p(g)}` of `g = gcd(|n₂|, |n₃|, |n₄|)`
(Definition 5.1). -/
def Rank2Datum.g0 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  ∏ p ∈ d.g.primeFactors.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ d.M1)), p ^ (d.g.factorization p)

theorem Rank2Datum.g0_pos {pair : Rank2Pair} (d : Rank2Datum pair) : 1 ≤ d.g0 := by
  unfold Rank2Datum.g0
  rw [Nat.one_le_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro p hp
  exact _root_.pow_ne_zero _ (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.ne_zero

/-- Local-type tuple `τ_p` of a datum `d` at a prime `p`:
`e_p = v_p(|M₁|)`, `a_p = min(e_p, v_p(v₁))`, `b_{j,p} = min(e_p, v_p(|q_j|))`,
`f_{j,p} = min(e_p, v_p(|n_j|))`, and `extra_p = max(0, v_p(g) - e_p)` (Definition 5.1). -/
def Rank2Datum.localTypeAt {pair : Rank2Pair} (d : Rank2Datum pair) (p : ℕ) : LocalType :=
  let e := d.M1.natAbs.factorization p
  { e := e
    a := truncValNat p e d.v1
    b2 := truncValNat p e d.q2
    b3 := truncValNat p e d.q3
    b4 := truncValNat p e d.q4
    f2 := truncValNat p e d.n2
    f3 := truncValNat p e d.n3
    f4 := truncValNat p e d.n4
    extra := d.g.factorization p - e }

private lemma badPrimes_prime {pair : Rank2Pair} (d : Rank2Datum pair) :
    ∀ p ∈ d.badPrimes, p.Prime := by
  intro p hp
  exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1

private lemma badPrimes_localType_isCandidate {pair : Rank2Pair} (d : Rank2Datum pair) :
    ∀ p ∈ d.badPrimes, (d.localTypeAt p).IsCandidate := by
  intro p hp
  have hpf : p ∈ d.M1.natAbs.primeFactors := (Finset.mem_filter.mp hp).1
  have hsupp : p ∈ d.M1.natAbs.factorization.support := by simpa using hpf
  have he_ne : d.M1.natAbs.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hsupp
  exact
    { e_pos := by dsimp only [Rank2Datum.localTypeAt]; omega
      a_le := truncValNat_le _ _ _
      b2_le := truncValNat_le _ _ _
      b3_le := truncValNat_le _ _ _
      b4_le := truncValNat_le _ _ _
      f2_le := truncValNat_le _ _ _
      f3_le := truncValNat_le _ _ _
      f4_le := truncValNat_le _ _ _ }

/-- The bad-prime specification `𝒮` attached to a datum `d` (Definition 5.1). -/
def Rank2Datum.badPrimeSpec {pair : Rank2Pair} (d : Rank2Datum pair) : BadPrimeSpec :=
  BadPrimeSpec.ofPrimes d.badPrimes d.localTypeAt
    (badPrimes_prime d) (badPrimes_localType_isCandidate d)

@[simp]
theorem Rank2Datum.badPrimeSpec_primes {pair : Rank2Pair} (d : Rank2Datum pair) :
    d.badPrimeSpec.primes = d.badPrimes :=
  BadPrimeSpec.ofPrimes_primes _ _ _ _

@[simp]
theorem Rank2Datum.badPrimeSpec_tau {pair : Rank2Pair} (d : Rank2Datum pair)
    {p : ℕ} (hp : p ∈ d.badPrimes) :
    d.badPrimeSpec.tau p = d.localTypeAt p :=
  BadPrimeSpec.ofPrimes_tau _ _ _ _ hp

/-- The bad-prime data `(g₀, 𝒮)` attached to a datum `d` (Definition 5.1). -/
def Rank2Datum.badPrimeData {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ × BadPrimeSpec :=
  (d.g0, d.badPrimeSpec)

/-- Shorthand `M_bad(𝒮)` for the datum's bad-prime specification `𝒮 = d.badPrimeSpec`. -/
def Rank2Datum.Mbad {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.Mbad

/-- Shorthand `M_good` for the datum `d`. -/
def Rank2Datum.Mgood {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.Mgood d.M1

/-- Shorthand `F₂(g₀, 𝒮)` for the datum `d`. -/
def Rank2Datum.F2 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.F2 d.g0

/-- Shorthand `F₃(g₀, 𝒮)` for the datum `d`. -/
def Rank2Datum.F3 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.F3 d.g0

/-- Shorthand `F₄(g₀, 𝒮)` for the datum `d`. -/
def Rank2Datum.F4 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.F4 d.g0

/-- `Fin 3`-indexed accessor `(F₂, F₃, F₄)` for the datum `d` (`0 ↦ F₂`, `1 ↦ F₃`, `2 ↦ F₄`). -/
def Rank2Datum.FF {pair : Rank2Pair} (d : Rank2Datum pair) (i : Fin 3) : ℕ :=
  d.badPrimeSpec.FF d.g0 i

@[simp] theorem Rank2Datum.FF_zero {pair : Rank2Pair} (d : Rank2Datum pair) : d.FF 0 = d.F2 := rfl
@[simp] theorem Rank2Datum.FF_one {pair : Rank2Pair} (d : Rank2Datum pair) : d.FF 1 = d.F3 := rfl
@[simp] theorem Rank2Datum.FF_two {pair : Rank2Pair} (d : Rank2Datum pair) : d.FF 2 = d.F4 := rfl

/-- Shorthand `F_lcm(g₀, 𝒮)` for the datum `d`. -/
def Rank2Datum.Flcm {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.Flcm d.g0

/-- Shorthand `M_mid` for the datum `d`. -/
def Rank2Datum.Mmid {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.Mmid d.M1

/-- `Fin 3`-indexed rescaled vector `u := (n₂ / F₂, n₃ / F₃, n₄ / F₄) ∈ ℤ³` attached to a datum `d`
(`0 ↦ n₂ / F₂`, `1 ↦ n₃ / F₃`, `2 ↦ n₄ / F₄`, compatible with `IsPrimVec` and `Fin 3 → ℝ`
lattices; Definition 5.1). -/
def Rank2Datum.uF {pair : Rank2Pair} (d : Rank2Datum pair) (i : Fin 3) : ℤ :=
  d.nF i / (d.FF i : ℤ)

@[simp]
theorem Rank2Datum.uF_zero {pair : Rank2Pair} (d : Rank2Datum pair) :
    d.uF 0 = d.n2 / (d.F2 : ℤ) := rfl

@[simp]
theorem Rank2Datum.uF_one {pair : Rank2Pair} (d : Rank2Datum pair) :
    d.uF 1 = d.n3 / (d.F3 : ℤ) := rfl

@[simp]
theorem Rank2Datum.uF_two {pair : Rank2Pair} (d : Rank2Datum pair) :
    d.uF 2 = d.n4 / (d.F4 : ℤ) := rfl

/-- Triple representation `u := (n₂ / F₂, n₃ / F₃, n₄ / F₄) ∈ ℤ × ℤ × ℤ` of the rescaled vector
attached to a datum `d` (Definition 5.1). -/
def Rank2Datum.uVec {pair : Rank2Pair} (d : Rank2Datum pair) : ℤ × ℤ × ℤ :=
  (d.n2 / (d.F2 : ℤ), d.n3 / (d.F3 : ℤ), d.n4 / (d.F4 : ℤ))

/-- Predicate asserting that a non-degenerate datum `d` realizes `(g₀, 𝒮, v₁, q₂, q₃, q₄)`
(Definition 5.1), i.e. `d` is non-degenerate, its bad-prime data `(d.g0, d.badPrimeSpec)` equals
`(g₀, 𝒮)`, and `(d.v1, d.q2, d.q3, d.q4) = (v₁, q₂, q₃, q₄)`. -/
def Rank2Datum.Realizes {pair : Rank2Pair} (d : Rank2Datum pair)
    (g0 : ℕ) (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ) : Prop :=
  d.IsNondeg ∧ d.g0 = g0 ∧ d.badPrimeSpec = S ∧
    d.v1 = v1 ∧ d.q2 = q2 ∧ d.q3 = q3 ∧ d.q4 = q4

theorem Rank2Datum.realizes_iff {pair : Rank2Pair} (d : Rank2Datum pair)
    (g0 : ℕ) (S : BadPrimeSpec) (v1 q2 q3 q4 : ℤ) :
    d.Realizes g0 S v1 q2 q3 q4 ↔
      d.IsNondeg ∧ d.badPrimeData = (g0, S) ∧
        d.v1 = v1 ∧ d.q2 = q2 ∧ d.q3 = q3 ∧ d.q4 = q4 :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, Prod.ext h2 h3, h4⟩,
   fun ⟨h1, h23, h4⟩ => ⟨h1, (Prod.ext_iff.mp h23).1, (Prod.ext_iff.mp h23).2, h4⟩⟩

/-- Every non-degenerate datum realizes its own `(g₀, 𝒮, v₁, q₂, q₃, q₄)` parameters. -/
theorem Rank2Datum.realizes_self {pair : Rank2Pair} {d : Rank2Datum pair} (hd : d.IsNondeg) :
    d.Realizes d.g0 d.badPrimeSpec d.v1 d.q2 d.q3 d.q4 :=
  ⟨hd, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- If `d` realizes `(g₀, 𝒮, v₁, q₂, q₃, q₄)`, then `d.M1 = q₂ q₃ q₄ - v₁³`. -/
theorem Rank2Datum.Realizes.M1_eq {pair : Rank2Pair} {d : Rank2Datum pair}
    {g0 : ℕ} {S : BadPrimeSpec} {v1 q2 q3 q4 : ℤ}
    (h : d.Realizes g0 S v1 q2 q3 q4) :
    d.M1 = q2 * q3 * q4 - v1 ^ 3 := by
  rcases h with ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  rfl

end Cl3SecondMoment
end
