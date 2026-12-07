import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingTight__degree_exists.Extract
set_option linter.unusedVariables false

/-!
# `Submission.FoolingTight.degree_exists`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingTight__degree_exists`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingTight__degree_exists/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingTight__degree_exists
open Finset
attribute [local instance] rowSlotFintype colSlotFintype rowSlotDecEq colSlotDecEq

/-! ### Order facts for `Fin n` -/

lemma sMin_fin (n : ℕ) [NeZero n] : sMin (Fin n) = 0 := by
  apply le_antisymm
  · exact sMin_le (Fin n) 0
  · exact Fin.zero_le _

lemma sMax_fin_val (n : ℕ) [NeZero n] : (sMax (Fin n)).val = n - 1 := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have htop : (⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ : Fin n) = sMax (Fin n) := by
    apply le_antisymm
    · apply le_sMax
    · apply Finset.max'_le
      intro y _
      exact Nat.le_sub_one_of_lt y.isLt
  rw [← htop]

end Submission.Obl.FoolingTight__degree_exists

open Imo2025P6
open Submission.Obl.FoolingTight__degree_exists

theorem Submission.FoolingTight.degree_exists : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∃ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 ∧ (∀ z ∈ S, z ∉ all_black) ∧ (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) ∧ (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) ∧ (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) ∧ (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) := by
  intro n _ hn all_black hcard hrow hcol
  classical
  -- build the permutation `σ` of the black cells
  have hsurj : ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ all_black := by
    intro r
    have hinj : Function.Injective (fun p : {p // p ∈ all_black} => p.1.1) := by
      intro p q hpq
      have h1 : p.1.1 = q.1.1 := hpq
      have h2 : p.1 = q.1 := hrow p.1 p.2 q.1 q.2 (congrArg Fin.val h1)
      exact Subtype.ext h2
    have hcard' : Fintype.card {p // p ∈ all_black} = Fintype.card (Fin n) := by
      rw [Fintype.card_coe, hcard, Fintype.card_fin]
    have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard'⟩
    obtain ⟨p, hp⟩ := hbij.2 r
    exact ⟨p.1.2, by rw [← hp]; exact p.2⟩
  let σfun : Fin n → Fin n := fun r => (hsurj r).choose
  have hσmem : ∀ r, (r, σfun r) ∈ all_black := by
    intro r
    have := (hsurj r).choose_spec
    exact this
  have hσinj : Function.Injective σfun := by
    intro r r' h
    have h1 : (r, σfun r) ∈ all_black := hσmem r
    have h2 : (r', σfun r') ∈ all_black := hσmem r'
    have h3 : (r, σfun r) = (r', σfun r') := hcol _ h1 _ h2 (by rw [h])
    exact congrArg Prod.fst h3
  have hσcard : Fintype.card (Fin n) = Fintype.card (Fin n) := rfl
  let σ : Fin n ≃ Fin n := Equiv.ofBijective σfun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσinj, hσcard⟩)
  have hσapply : ∀ r, σ r = σfun r := fun r => rfl
  have hσmem' : ∀ r, (r, σ r) ∈ all_black := by
    intro r; rw [hσapply]; exact hσmem r
  -- the column of the black cell in a given row is `σ r`
  have hcell : ∀ (r c : Fin n), (r, c) ∈ all_black → c = σ r := by
    intro r c hrc
    have h1 : (r, σ r) ∈ all_black := hσmem' r
    have h2 : (r, c) = (r, σ r) := hrow _ hrc _ h1 (by simp)
    exact congrArg Prod.snd h2
  -- the abstract degree set
  obtain ⟨S, hScard, hwhite, hleft, hright, habove, hbelow⟩ :=
    exists_degree_set_abstract (σ := σ) hσcard
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cardinality
    rw [hScard, Fintype.card_fin]
    omega
  · -- white cells
    intro z hzS hzB
    have hz : z.2 = σ z.1 := hcell z.1 z.2 hzB
    exact hwhite z hzS hz
  · -- one cell strictly left in each row
    intro r c hrc hc0
    have hc : c = σ r := hcell r c hrc
    have hcmin : c ≠ sMin (Fin n) := by
      rw [sMin_fin]
      intro h0
      rw [h0] at hc0
      simpa using hc0
    have h := hleft r c hc.symm hcmin
    simpa using h
  · -- one cell strictly right in each row
    intro r c hrc hcmax
    have hc : c = σ r := hcell r c hrc
    have hcmax' : c ≠ sMax (Fin n) := by
      intro h
      have hv : c.val = n - 1 := by rw [h, sMax_fin_val]
      omega
    have h := hright r c hc.symm hcmax'
    simpa using h
  · -- one cell strictly above in each column
    intro r c hrc hr0
    have hc : c = σ r := hcell r c hrc
    have hrmin : r ≠ sMin (Fin n) := by
      rw [sMin_fin]
      intro h0
      rw [h0] at hr0
      simpa using hr0
    have h := habove r c hc.symm hrmin
    simpa using h
  · -- one cell strictly below in each column
    intro r c hrc hrmax
    have hc : c = σ r := hcell r c hrc
    have hrmax' : r ≠ sMax (Fin n) := by
      intro h
      have hv : r.val = n - 1 := by rw [h, sMax_fin_val]
      omega
    have h := hbelow r c hc.symm hrmax'
    simpa using h
