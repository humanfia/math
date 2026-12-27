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
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_bad_data
import Formal.Cl3SecondMoment.D_refined_lattice
import Formal.Cl3SecondMoment.D_arith_funcs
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

/-- The effective threshold $B_1 := \exp(2^{100})$ (Section 7.1). -/
def thresholdB1 : ℝ :=
  Real.exp ((2 : ℝ) ^ (100 : ℕ))

theorem thresholdB1_pos : 0 < thresholdB1 :=
  Real.exp_pos _

theorem one_lt_thresholdB1 : 1 < thresholdB1 := by
  unfold thresholdB1
  rw [Real.one_lt_exp_iff]
  first | positivity | norm_num
def BadPrimeSpec.A0 (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primes, p ^ (S.tau p).a

/-- Bad-prime divisor $B_2(\mathcal{S}) := \prod_{p \in \mathcal{P}_{\mathrm{bad}}} p^{b_{2,p}}$
(Section 7.1). -/
def BadPrimeSpec.B2 (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primes, p ^ (S.tau p).b2

/-- Bad-prime divisor $B_3(\mathcal{S}) := \prod_{p \in \mathcal{P}_{\mathrm{bad}}} p^{b_{3,p}}$
(Section 7.1). -/
def BadPrimeSpec.B3 (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primes, p ^ (S.tau p).b3

/-- Bad-prime divisor $B_4(\mathcal{S}) := \prod_{p \in \mathcal{P}_{\mathrm{bad}}} p^{b_{4,p}}$
(Section 7.1). -/
def BadPrimeSpec.B4 (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primes, p ^ (S.tau p).b4

/-- `Fin 3`-indexed accessor for $(B_2(\mathcal{S}), B_3(\mathcal{S}), B_4(\mathcal{S}))$
(`0 ↦ B₂`, `1 ↦ B₃`, `2 ↦ B₄`). -/
def BadPrimeSpec.BF (S : BadPrimeSpec) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => S.B2
  | 1 => S.B3
  | _ => S.B4

@[simp] theorem BadPrimeSpec.BF_zero (S : BadPrimeSpec) : S.BF 0 = S.B2 := rfl
@[simp] theorem BadPrimeSpec.BF_one (S : BadPrimeSpec) : S.BF 1 = S.B3 := rfl
@[simp] theorem BadPrimeSpec.BF_two (S : BadPrimeSpec) : S.BF 2 = S.B4 := rfl

theorem BadPrimeSpec.BF_eq (S : BadPrimeSpec) (i : Fin 3) :
    S.BF i = ∏ p ∈ S.primes, p ^ (S.tau p).bF i := by
  rcases i with ⟨_ | _ | n, hi⟩ <;> rfl

/-- Extra-valuation divisor
$E_{\mathrm{ext}}(\mathcal{S}) := \prod_{p \in \mathcal{P}_{\mathrm{bad}}} p^{\mathrm{extra}_p}$
(Section 7.1). -/
def BadPrimeSpec.Eext (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primes, p ^ (S.tau p).extra

/-- Combined extra divisor $D_0(g_0, \mathcal{S}) := g_0 E_{\mathrm{ext}}(\mathcal{S})$
(Section 7.1). -/
def BadPrimeSpec.D0 (S : BadPrimeSpec) (g0 : ℕ) : ℕ :=
  g0 * S.Eext

/-- Large-extra divisor
$g_{\mathrm{ext}}(\mathcal{S}) := \prod_{p \in \mathcal{P}_{\mathrm{bad}},\, \mathrm{extra}_p > e_p} p^{\mathrm{extra}_p}$
(Section 7.1). -/
def BadPrimeSpec.gExt (S : BadPrimeSpec) : ℕ :=
  ∏ p ∈ S.primes.filter (fun p => (S.tau p).e < (S.tau p).extra), p ^ (S.tau p).extra

private lemma prod_prime_pow_pos {S : BadPrimeSpec} {s : Finset ℕ} (hs : s ⊆ S.primes)
    (k : ℕ → ℕ) : 0 < ∏ p ∈ s, p ^ k p :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ hp =>
    _root_.pow_ne_zero _ (S.prime_of_mem_primes (hs hp)).ne_zero)

theorem BadPrimeSpec.A0_pos (S : BadPrimeSpec) : 0 < S.A0 :=
  prod_prime_pow_pos Finset.Subset.rfl _

theorem BadPrimeSpec.B2_pos (S : BadPrimeSpec) : 0 < S.B2 :=
  prod_prime_pow_pos Finset.Subset.rfl _

theorem BadPrimeSpec.B3_pos (S : BadPrimeSpec) : 0 < S.B3 :=
  prod_prime_pow_pos Finset.Subset.rfl _

theorem BadPrimeSpec.B4_pos (S : BadPrimeSpec) : 0 < S.B4 :=
  prod_prime_pow_pos Finset.Subset.rfl _

theorem BadPrimeSpec.BF_pos (S : BadPrimeSpec) (i : Fin 3) : 0 < S.BF i := by
  rw [S.BF_eq]
  exact prod_prime_pow_pos Finset.Subset.rfl _

theorem BadPrimeSpec.Eext_pos (S : BadPrimeSpec) : 0 < S.Eext :=
  prod_prime_pow_pos Finset.Subset.rfl _

theorem BadPrimeSpec.D0_pos (S : BadPrimeSpec) {g0 : ℕ} (hg0 : 1 ≤ g0) : 0 < S.D0 g0 :=
  Nat.mul_pos (by omega) S.Eext_pos

theorem BadPrimeSpec.gExt_pos (S : BadPrimeSpec) : 0 < S.gExt :=
  prod_prime_pow_pos (Finset.filter_subset _ _) _

theorem BadPrimeSpec.gExt_dvd_Eext (S : BadPrimeSpec) : S.gExt ∣ S.Eext :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- Shorthand `A₀(𝒮)` for the datum `d`. -/
def Rank2Datum.A0 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.A0

/-- Shorthand `B₂(𝒮)` for the datum `d`. -/
def Rank2Datum.B2 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.B2

/-- Shorthand `B₃(𝒮)` for the datum `d`. -/
def Rank2Datum.B3 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.B3

/-- Shorthand `B₄(𝒮)` for the datum `d`. -/
def Rank2Datum.B4 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.B4

/-- `Fin 3`-indexed accessor `(B₂, B₃, B₄)` for the datum `d` (`0 ↦ B₂`, `1 ↦ B₃`, `2 ↦ B₄`). -/
def Rank2Datum.BF {pair : Rank2Pair} (d : Rank2Datum pair) (i : Fin 3) : ℕ :=
  d.badPrimeSpec.BF i

@[simp] theorem Rank2Datum.BF_zero {pair : Rank2Pair} (d : Rank2Datum pair) : d.BF 0 = d.B2 := rfl
@[simp] theorem Rank2Datum.BF_one {pair : Rank2Pair} (d : Rank2Datum pair) : d.BF 1 = d.B3 := rfl
@[simp] theorem Rank2Datum.BF_two {pair : Rank2Pair} (d : Rank2Datum pair) : d.BF 2 = d.B4 := rfl

/-- Shorthand `E_ext(𝒮)` for the datum `d`. -/
def Rank2Datum.Eext {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.Eext

/-- Shorthand `D₀(g₀, 𝒮)` for the datum `d`. -/
def Rank2Datum.D0 {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.D0 d.g0

/-- Shorthand `g_ext(𝒮)` for the datum `d`. -/
def Rank2Datum.gExt {pair : Rank2Pair} (d : Rank2Datum pair) : ℕ :=
  d.badPrimeSpec.gExt

/-- The $48$ valid local types with $(e, a, \mathrm{extra}) = (6, 2, 0)$ excluded for odd primes
$p > 2$ by Lemma 5.4: $(e, a, \mathrm{extra}) = (6, 2, 0)$ and some permutation
$\{j, k, \ell\} = \{2, 3, 4\}$ with $(f_j, f_k, f_\ell) = (1, 2, 2)$, $b_j = 0$, and
$b_k, b_\ell \in \{3, 4, 5, 6\}$ ($3 \times 4 \times 4 = 48$ types; equivalently, the valid
local types with $(e, a, \mathrm{extra}) = (6, 2, 0)$ and $s_3(\tau) \le 1$). -/
def IsLemma54ExcludedType (τ : LocalType) : Prop :=
  τ.e = 6 ∧ τ.a = 2 ∧ τ.extra = 0 ∧
    ((τ.f2 = 1 ∧ τ.f3 = 2 ∧ τ.f4 = 2 ∧ τ.b2 = 0 ∧
        (3 ≤ τ.b3 ∧ τ.b3 ≤ 6) ∧ (3 ≤ τ.b4 ∧ τ.b4 ≤ 6)) ∨
     (τ.f2 = 2 ∧ τ.f3 = 1 ∧ τ.f4 = 2 ∧ τ.b3 = 0 ∧
        (3 ≤ τ.b2 ∧ τ.b2 ≤ 6) ∧ (3 ≤ τ.b4 ∧ τ.b4 ≤ 6)) ∨
     (τ.f2 = 2 ∧ τ.f3 = 2 ∧ τ.f4 = 1 ∧ τ.b4 = 0 ∧
        (3 ≤ τ.b2 ∧ τ.b2 ≤ 6) ∧ (3 ≤ τ.b3 ∧ τ.b3 ≤ 6)))

instance instDecidableIsLemma54ExcludedType (τ : LocalType) :
    Decidable (IsLemma54ExcludedType τ) := by
  unfold IsLemma54ExcludedType
  infer_instance

/-- Explicit finite set of the $48$ local types with $(e, a, \mathrm{extra}) = (6, 2, 0)$
excluded for odd primes $p > 2$ by Lemma 5.4. -/
def lemma54ExcludedFinset : Finset LocalType :=
  let R : Finset ℕ := {3, 4, 5, 6}
  ((R ×ˢ R).image (fun x => ⟨6, 2, 0, x.1, x.2, 1, 2, 2, 0⟩) ∪
   (R ×ˢ R).image (fun x => ⟨6, 2, x.1, 0, x.2, 2, 1, 2, 0⟩)) ∪
  (R ×ˢ R).image (fun x => ⟨6, 2, x.1, x.2, 0, 2, 2, 1, 0⟩)

theorem mem_lemma54ExcludedFinset_iff (τ : LocalType) :
    τ ∈ lemma54ExcludedFinset ↔ IsLemma54ExcludedType τ := by
  unfold lemma54ExcludedFinset IsLemma54ExcludedType
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ((⟨x, y, ⟨hx, hy⟩, rfl⟩ | ⟨x, y, ⟨hx, hy⟩, rfl⟩) | ⟨x, y, ⟨hx, hy⟩, rfl⟩)
    · refine ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩⟩ <;> dsimp only <;> omega
    · refine ⟨rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩)⟩ <;> dsimp only <;> omega
    · refine ⟨rfl, rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩)⟩ <;> dsimp only <;> omega
  · rcases τ with ⟨e, a, b2, b3, b4, f2, f3, f4, extra⟩
    dsimp only
    rintro ⟨rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, hb3, hb4⟩ |
      ⟨rfl, rfl, rfl, rfl, hb2, hb4⟩ |
      ⟨rfl, rfl, rfl, rfl, hb2, hb3⟩⟩
    · exact Or.inl (Or.inl ⟨b3, b4, ⟨by omega, by omega⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨b2, b4, ⟨by omega, by omega⟩, rfl⟩)
    · exact Or.inr ⟨b2, b3, ⟨by omega, by omega⟩, rfl⟩

theorem card_lemma54ExcludedFinset : lemma54ExcludedFinset.card = 48 := by
  unfold lemma54ExcludedFinset
  dsimp only
  have hR : (({3, 4, 5, 6} : Finset ℕ) ×ˢ ({3, 4, 5, 6} : Finset ℕ)).card = 16 := by
    decide
  have hd12 : Disjoint
      ((({3, 4, 5, 6} : Finset ℕ) ×ˢ ({3, 4, 5, 6} : Finset ℕ)).image
        (fun x => (⟨6, 2, 0, x.1, x.2, 1, 2, 2, 0⟩ : LocalType)))
      ((({3, 4, 5, 6} : Finset ℕ) ×ˢ ({3, 4, 5, 6} : Finset ℕ)).image
        (fun x => (⟨6, 2, x.1, 0, x.2, 2, 1, 2, 0⟩ : LocalType))) := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    have hf := congrArg LocalType.f2 h
    simp at hf
  have hd123 : Disjoint
      ((({3, 4, 5, 6} : Finset ℕ) ×ˢ ({3, 4, 5, 6} : Finset ℕ)).image
        (fun x => (⟨6, 2, 0, x.1, x.2, 1, 2, 2, 0⟩ : LocalType)) ∪
       (({3, 4, 5, 6} : Finset ℕ) ×ˢ ({3, 4, 5, 6} : Finset ℕ)).image
        (fun x => (⟨6, 2, x.1, 0, x.2, 2, 1, 2, 0⟩ : LocalType)))
      ((({3, 4, 5, 6} : Finset ℕ) ×ˢ ({3, 4, 5, 6} : Finset ℕ)).image
        (fun x => (⟨6, 2, x.1, x.2, 0, 2, 2, 1, 0⟩ : LocalType))) := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · rcases Finset.mem_image.mp h1a with ⟨_, _, h⟩
      have hf := congrArg LocalType.f4 h
      simp at hf
    · rcases Finset.mem_image.mp h1b with ⟨_, _, h⟩
      have hf := congrArg LocalType.f4 h
      simp at hf
  have hi1 : Function.Injective
      (fun x : ℕ × ℕ => (⟨6, 2, 0, x.1, x.2, 1, 2, 2, 0⟩ : LocalType)) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
  have hi2 : Function.Injective
      (fun x : ℕ × ℕ => (⟨6, 2, x.1, 0, x.2, 2, 1, 2, 0⟩ : LocalType)) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
  have hi3 : Function.Injective
      (fun x : ℕ × ℕ => (⟨6, 2, x.1, x.2, 0, 2, 2, 1, 0⟩ : LocalType)) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
    Finset.card_image_of_injective _ hi1, Finset.card_image_of_injective _ hi2,
    Finset.card_image_of_injective _ hi3, hR]

theorem IsLemma54ExcludedType.isValid {p : ℕ} (hp : p.Prime) {τ : LocalType}
    (h : IsLemma54ExcludedType τ) : τ.IsValid p := by
  rcases h with ⟨he, ha, hex,
    ⟨hf2, hf3, hf4, hb2, hb3, hb4⟩ |
    ⟨hf2, hf3, hf4, hb3, hb2, hb4⟩ |
    ⟨hf2, hf3, hf4, hb4, hb2, hb3⟩⟩ <;>
  · refine
      { prime := hp
        e_pos := by omega
        a_le := by omega
        b2_le := by omega
        b3_le := by omega
        b4_le := by omega
        f2_le := by omega
        f3_le := by omega
        f4_le := by omega
        extra_imp := by omega
        m_le := by unfold LocalType.m LocalType.bs; omega
        eq_of_m_lt := by unfold LocalType.m LocalType.bs; omega
        cond2_2 := by omega
        cond2_3 := by omega
        cond2_4 := by omega
        odd_prime := fun _ heq => by
          have := congrArg Prod.fst heq
          dsimp only at this
          omega }

theorem IsLemma54ExcludedType.s2_eq_four {τ : LocalType}
    (h : IsLemma54ExcludedType τ) : τ.s2 = 4 := by
  rcases h with ⟨he, ha, hex,
    ⟨hf2, hf3, hf4, _⟩ | ⟨hf2, hf3, hf4, _⟩ | ⟨hf2, hf3, hf4, _⟩⟩ <;>
  · simp only [LocalType.s2, LocalType.fMid, LocalType.eMid,
      LocalType.e2, LocalType.e3, LocalType.e4, median3,
      he, ha, hex, hf2, hf3, hf4]
    decide

theorem IsLemma54ExcludedType.s3_eq_one {τ : LocalType}
    (h : IsLemma54ExcludedType τ) : τ.s3 = 1 := by
  rcases h with ⟨he, ha, hex,
    ⟨hf2, hf3, hf4, _⟩ | ⟨hf2, hf3, hf4, _⟩ | ⟨hf2, hf3, hf4, _⟩⟩ <;>
  · simp only [LocalType.s3, LocalType.eMid,
      LocalType.e2, LocalType.e3, LocalType.e4, median3,
      he, ha, hex, hf2, hf3, hf4]
    decide

theorem isLemma54ExcludedType_iff_f_perm {p : ℕ} {τ : LocalType}
    (hv : τ.IsValid p) (he : τ.e = 6) (ha : τ.a = 2) (hex : τ.extra = 0) :
    IsLemma54ExcludedType τ ↔
      (τ.f2 = 1 ∧ τ.f3 = 2 ∧ τ.f4 = 2) ∨
      (τ.f2 = 2 ∧ τ.f3 = 1 ∧ τ.f4 = 2) ∨
      (τ.f2 = 2 ∧ τ.f3 = 2 ∧ τ.f4 = 1) := by
  constructor
  · rintro ⟨_, _, _,
      ⟨hf2, hf3, hf4, _⟩ | ⟨hf2, hf3, hf4, _⟩ | ⟨hf2, hf3, hf4, _⟩⟩
    · exact Or.inl ⟨hf2, hf3, hf4⟩
    · exact Or.inr (Or.inl ⟨hf2, hf3, hf4⟩)
    · exact Or.inr (Or.inr ⟨hf2, hf3, hf4⟩)
  · have hb2 := hv.b2_le
    have hb3 := hv.b3_le
    have hb4 := hv.b4_le
    have hc2 := hv.cond2_2
    have hc3 := hv.cond2_3
    have hc4 := hv.cond2_4
    rintro (⟨hf2, hf3, hf4⟩ | ⟨hf2, hf3, hf4⟩ | ⟨hf2, hf3, hf4⟩)
    · refine ⟨he, ha, hex, Or.inl ⟨hf2, hf3, hf4, ?_, ?_, ?_⟩⟩ <;> omega
    · refine ⟨he, ha, hex, Or.inr (Or.inl ⟨hf2, hf3, hf4, ?_, ?_, ?_⟩)⟩ <;> omega
    · refine ⟨he, ha, hex, Or.inr (Or.inr ⟨hf2, hf3, hf4, ?_, ?_, ?_⟩)⟩ <;> omega

private lemma median3_ge_of_two_ge {x y z c : ℕ}
    (h : (c ≤ x ∧ c ≤ y) ∨ (c ≤ x ∧ c ≤ z) ∨ (c ≤ y ∧ c ≤ z)) :
    c ≤ median3 x y z := by
  unfold median3
  omega

theorem isLemma54ExcludedType_iff_s3_le_one {p : ℕ} {τ : LocalType}
    (hv : τ.IsValid p) (he : τ.e = 6) (ha : τ.a = 2) (hex : τ.extra = 0) :
    IsLemma54ExcludedType τ ↔ τ.s3 ≤ 1 := by
  refine ⟨fun h => by rw [h.s3_eq_one], fun hs3 => ?_⟩
  rw [isLemma54ExcludedType_iff_f_perm hv he ha hex]
  have hs3' : τ.f2 + τ.f3 + τ.f4 + 2 * τ.eMid ≤ 5 := by
    unfold LocalType.s3 at hs3
    omega
  have he2_ge : (τ.f2 = 0 → 4 ≤ τ.e2) ∧ (τ.f2 ≤ 1 → 2 ≤ τ.e2) := by
    unfold LocalType.e2; omega
  have he3_ge : (τ.f3 = 0 → 4 ≤ τ.e3) ∧ (τ.f3 ≤ 1 → 2 ≤ τ.e3) := by
    unfold LocalType.e3; omega
  have he4_ge : (τ.f4 = 0 → 4 ≤ τ.e4) ∧ (τ.f4 ≤ 1 → 2 ≤ τ.e4) := by
    unfold LocalType.e4; omega
  have hnot_two_zero : ¬ ((τ.f2 = 0 ∧ τ.f3 = 0) ∨ (τ.f2 = 0 ∧ τ.f4 = 0) ∨
      (τ.f3 = 0 ∧ τ.f4 = 0)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have : 4 ≤ τ.eMid := median3_ge_of_two_ge (Or.inl ⟨he2_ge.1 h1, he3_ge.1 h2⟩)
      omega
    · have : 4 ≤ τ.eMid := median3_ge_of_two_ge (Or.inr (Or.inl ⟨he2_ge.1 h1, he4_ge.1 h2⟩))
      omega
    · have : 4 ≤ τ.eMid := median3_ge_of_two_ge (Or.inr (Or.inr ⟨he3_ge.1 h1, he4_ge.1 h2⟩))
      omega
  have hnot_two_le1 : ¬ ((τ.f2 ≤ 1 ∧ τ.f3 ≤ 1) ∨ (τ.f2 ≤ 1 ∧ τ.f4 ≤ 1) ∨
      (τ.f3 ≤ 1 ∧ τ.f4 ≤ 1)) := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have : 2 ≤ τ.eMid := median3_ge_of_two_ge (Or.inl ⟨he2_ge.2 h1, he3_ge.2 h2⟩)
      omega
    · have : 2 ≤ τ.eMid := median3_ge_of_two_ge (Or.inr (Or.inl ⟨he2_ge.2 h1, he4_ge.2 h2⟩))
      omega
    · have : 2 ≤ τ.eMid := median3_ge_of_two_ge (Or.inr (Or.inr ⟨he3_ge.2 h1, he4_ge.2 h2⟩))
      omega
  have hc2 := hv.cond2_2
  have hc3 := hv.cond2_3
  have hc4 := hv.cond2_4
  by_cases hf2 : τ.f2 ≤ 1
  · have hf3 : 2 ≤ τ.f3 := by omega
    have hf4 : 2 ≤ τ.f4 := by omega
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · by_cases hf3 : τ.f3 ≤ 1
    · have hf2' : 2 ≤ τ.f2 := by omega
      have hf4 : 2 ≤ τ.f4 := by omega
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · have hf2' : 2 ≤ τ.f2 := by omega
      have hf3' : 2 ≤ τ.f3 := by omega
      have hf4 : τ.f4 ≤ 1 := by omega
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)

/-- A local type $\tau$ is admissible at a prime $p$ (Section 7.1) if:
(i) $\tau$ is valid at $p$;
(ii) if $p > 2$, $\tau$ is not among the $48$ types with $(e, a, \mathrm{extra}) = (6, 2, 0)$
of Lemma 5.4;
(iii) if $p \ge 7$, $\tau$ does not satisfy $(e, a, \mathrm{extra}) = (3, 1, 0)$,
$f = (1, 1, 1)$, and $\min(b_2, b_3, b_4) \ge 2$. -/
def IsAdmissibleLocalType (p : ℕ) (τ : LocalType) : Prop :=
  τ.IsValid p ∧
    (2 < p → ¬ IsLemma54ExcludedType τ) ∧
    (7 ≤ p → ¬ (τ.e = 3 ∧ τ.a = 1 ∧ τ.extra = 0 ∧
      τ.f2 = 1 ∧ τ.f3 = 1 ∧ τ.f4 = 1 ∧ 2 ≤ min τ.b2 (min τ.b3 τ.b4)))

theorem IsAdmissibleLocalType.isValid {p : ℕ} {τ : LocalType}
    (h : IsAdmissibleLocalType p τ) : τ.IsValid p :=
  h.1

theorem IsAdmissibleLocalType.prime {p : ℕ} {τ : LocalType}
    (h : IsAdmissibleLocalType p τ) : p.Prime :=
  h.1.prime

theorem isAdmissibleLocalType_iff (p : ℕ) (τ : LocalType) :
    IsAdmissibleLocalType p τ ↔
      τ.IsValid p ∧
        (2 < p → ¬ IsLemma54ExcludedType τ) ∧
        (7 ≤ p → ¬ (τ.e = 3 ∧ τ.a = 1 ∧ τ.extra = 0 ∧
          τ.f2 = 1 ∧ τ.f3 = 1 ∧ τ.f4 = 1 ∧ 2 ≤ τ.b2 ∧ 2 ≤ τ.b3 ∧ 2 ≤ τ.b4)) := by
  unfold IsAdmissibleLocalType
  have hmin : 2 ≤ min τ.b2 (min τ.b3 τ.b4) ↔ 2 ≤ τ.b2 ∧ 2 ≤ τ.b3 ∧ 2 ≤ τ.b4 := by
    omega
  simp only [hmin]

/-- A bad-prime specification $\mathcal{S}$ is admissible if every $(p, \tau_p) \in \mathcal{S}$
has $\tau_p$ admissible at $p$ (Section 7.1). -/
def IsAdmissibleSpec (S : BadPrimeSpec) : Prop :=
  ∀ p ∈ S.primes, IsAdmissibleLocalType p (S.tau p)

theorem isAdmissibleSpec_iff_entries (S : BadPrimeSpec) :
    IsAdmissibleSpec S ↔ ∀ x ∈ S.entries, IsAdmissibleLocalType x.1 x.2 := by
  unfold IsAdmissibleSpec
  constructor
  · rintro h ⟨p, τ⟩ hx
    rcases (S.mem_entries_iff p τ).mp hx with ⟨hp, rfl⟩
    exact h p hp
  · intro h p hp
    exact h (p, S.tau p) (S.mem_entries_tau hp)

theorem IsAdmissibleSpec.isValid {S : BadPrimeSpec} (hS : IsAdmissibleSpec S) :
    S.IsValid :=
  fun p hp => (hS p hp).isValid

theorem isAdmissibleSpec_empty : IsAdmissibleSpec ∅ := by
  rw [isAdmissibleSpec_iff_entries]
  intro x hx
  change x ∈ (∅ : Finset (ℕ × LocalType)) at hx
  simp at hx

/-- Local predicate indicating whether $(p, \tau)$ is a tight linear-congruence prime
contributing to $P_{\mathrm{lin}} = P_1 P_2 P_{2D}$ (i.e. Type $P_1$, $P_2$, or $P_{2D}$). -/
def IsTypePlin (p : ℕ) (τ : LocalType) : Prop :=
  IsTypeP1 p τ ∨ IsTypeP2 p τ ∨ IsTypeP2D p τ

instance instDecidableIsTypePlin (p : ℕ) (τ : LocalType) :
    Decidable (IsTypePlin p τ) := by
  unfold IsTypePlin
  infer_instance

theorem not_isTypeQ3Star_of_isTypePlin {p : ℕ} {τ : LocalType}
    (h : IsTypePlin p τ) : ¬ IsTypeQ3Star p τ := by
  intro hq
  have he3 : τ.e = 3 := hq.2.1
  rcases h with h1 | h2 | h2d
  · have : τ.e = 1 := h1.2.1; omega
  · rw [h2.2] at he3; simp at he3
  · have : τ.e = 2 := h2d.2.1; omega

private lemma prime_dvd_prod_primes_iff {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime)
    {p : ℕ} (hp : p.Prime) :
    p ∣ ∏ q ∈ s, q ↔ p ∈ s := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using hp.not_dvd_one
  | cons q s hqs ih =>
    have hq : q.Prime := hs q (Finset.mem_cons_self q s)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_cons_of_mem hr)
    rw [Finset.prod_cons, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp hq,
      ih hs', Finset.mem_cons]

theorem BadPrimeSpec.dvd_P1_iff (S : BadPrimeSpec) {p : ℕ} (hp : p.Prime) :
    p ∣ S.P1 ↔ p ∈ S.primes ∧ IsTypeP1 p (S.tau p) := by
  unfold BadPrimeSpec.P1
  rw [prime_dvd_prod_primes_iff
      (fun q hq => S.prime_of_mem_primes ((S.mem_primesP1_iff q).mp hq).1) hp,
    S.mem_primesP1_iff]

theorem BadPrimeSpec.dvd_P2_iff (S : BadPrimeSpec) {p : ℕ} (hp : p.Prime) :
    p ∣ S.P2 ↔ p ∈ S.primes ∧ IsTypeP2 p (S.tau p) := by
  unfold BadPrimeSpec.P2
  rw [prime_dvd_prod_primes_iff
      (fun q hq => S.prime_of_mem_primes ((S.mem_primesP2_iff q).mp hq).1) hp,
    S.mem_primesP2_iff]

theorem BadPrimeSpec.dvd_P2D_iff (S : BadPrimeSpec) {p : ℕ} (hp : p.Prime) :
    p ∣ S.P2D ↔ p ∈ S.primes ∧ IsTypeP2D p (S.tau p) := by
  unfold BadPrimeSpec.P2D
  rw [prime_dvd_prod_primes_iff
      (fun q hq => S.prime_of_mem_primes ((S.mem_primesP2D_iff q).mp hq).1) hp,
    S.mem_primesP2D_iff]

theorem BadPrimeSpec.dvd_Q3Star_iff (S : BadPrimeSpec) {p : ℕ} (hp : p.Prime) :
    p ∣ S.Q3Star ↔ p ∈ S.primes ∧ IsTypeQ3Star p (S.tau p) := by
  unfold BadPrimeSpec.Q3Star
  rw [prime_dvd_prod_primes_iff
      (fun q hq => S.prime_of_mem_primes ((S.mem_primesQ3Star_iff q).mp hq).1) hp,
    S.mem_primesQ3Star_iff]

theorem BadPrimeSpec.dvd_Plin_iff (S : BadPrimeSpec) {p : ℕ} (hp : p.Prime) :
    p ∣ S.Plin ↔ p ∈ S.primes ∧ IsTypePlin p (S.tau p) := by
  unfold BadPrimeSpec.Plin IsTypePlin
  rw [hp.dvd_mul, hp.dvd_mul, S.dvd_P1_iff hp, S.dvd_P2_iff hp, S.dvd_P2D_iff hp]
  tauto

/-- Refined local saving exponent
$s_2^*(p, \tau) := s_2(\tau) + \mathbf{1}_{p \mid P_{\mathrm{lin}}} + \frac{1}{4}\mathbf{1}_{p \mid Q_{3*}} \in \mathbb{R}$
(Section 7.1). -/
def s2Star (p : ℕ) (τ : LocalType) : ℝ :=
  (τ.s2 : ℝ) + (if IsTypePlin p τ then (1 : ℝ) else 0) +
    (if IsTypeQ3Star p τ then (1 / 4 : ℝ) else 0)

/-- Refined local saving exponent
$s_3^*(p, \tau) := s_3(\tau) + \mathbf{1}_{p \mid P_{\mathrm{lin}}} + \frac{1}{4}\mathbf{1}_{p \mid Q_{3*}} \in \mathbb{R}$
(Section 7.1). -/
def s3Star (p : ℕ) (τ : LocalType) : ℝ :=
  (τ.s3 : ℝ) + (if IsTypePlin p τ then (1 : ℝ) else 0) +
    (if IsTypeQ3Star p τ then (1 / 4 : ℝ) else 0)

theorem s2Star_tau_eq (S : BadPrimeSpec) {p : ℕ} (hp : p ∈ S.primes) :
    s2Star p (S.tau p) =
      ((S.tau p).s2 : ℝ) + (if p ∣ S.Plin then (1 : ℝ) else 0) +
        (1 / 4 : ℝ) * (if p ∣ S.Q3Star then (1 : ℝ) else 0) := by
  have hpr : p.Prime := S.prime_of_mem_primes hp
  have hlin : p ∣ S.Plin ↔ IsTypePlin p (S.tau p) := by
    rw [S.dvd_Plin_iff hpr]
    exact and_iff_right hp
  have hq3 : p ∣ S.Q3Star ↔ IsTypeQ3Star p (S.tau p) := by
    rw [S.dvd_Q3Star_iff hpr]
    exact and_iff_right hp
  unfold s2Star
  by_cases h1 : IsTypePlin p (S.tau p)
  · by_cases h2 : IsTypeQ3Star p (S.tau p)
    · exact absurd h2 (not_isTypeQ3Star_of_isTypePlin h1)
    · rw [if_pos h1, if_neg h2, if_pos (hlin.mpr h1), if_neg (fun h => h2 (hq3.mp h))]
      ring
  · by_cases h2 : IsTypeQ3Star p (S.tau p)
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hlin.mp h)), if_pos (hq3.mpr h2)]
      ring
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hlin.mp h)),
        if_neg (fun h => h2 (hq3.mp h))]
      ring

theorem s3Star_tau_eq (S : BadPrimeSpec) {p : ℕ} (hp : p ∈ S.primes) :
    s3Star p (S.tau p) =
      ((S.tau p).s3 : ℝ) + (if p ∣ S.Plin then (1 : ℝ) else 0) +
        (1 / 4 : ℝ) * (if p ∣ S.Q3Star then (1 : ℝ) else 0) := by
  have hpr : p.Prime := S.prime_of_mem_primes hp
  have hlin : p ∣ S.Plin ↔ IsTypePlin p (S.tau p) := by
    rw [S.dvd_Plin_iff hpr]
    exact and_iff_right hp
  have hq3 : p ∣ S.Q3Star ↔ IsTypeQ3Star p (S.tau p) := by
    rw [S.dvd_Q3Star_iff hpr]
    exact and_iff_right hp
  unfold s3Star
  by_cases h1 : IsTypePlin p (S.tau p)
  · by_cases h2 : IsTypeQ3Star p (S.tau p)
    · exact absurd h2 (not_isTypeQ3Star_of_isTypePlin h1)
    · rw [if_pos h1, if_neg h2, if_pos (hlin.mpr h1), if_neg (fun h => h2 (hq3.mp h))]
      ring
  · by_cases h2 : IsTypeQ3Star p (S.tau p)
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (hlin.mp h)), if_pos (hq3.mpr h2)]
      ring
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (hlin.mp h)),
        if_neg (fun h => h2 (hq3.mp h))]
      ring

end Cl3SecondMoment
end
