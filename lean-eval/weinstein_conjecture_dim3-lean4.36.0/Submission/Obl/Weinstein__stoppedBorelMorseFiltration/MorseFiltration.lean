-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, MorseFiltration.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, MorseFiltration.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellPairs

/-! Relative cycles through the finite sublevel filtration of a Morse function. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration

open Set
open Submission.Lib.ModTwoRectangleHomology.BoxShell
open Submission.Lib.ModTwoRectangleHomology.ReducedChains
attribute [local instance] chainGroup chainModule

variable {X : Type*} [TopologicalSpace X]

/-- All degree-k relative cycles carried by U bound in U modulo A. -/
abbrev ExactPair (U A : Set X) (k : ℕ) : Prop := pairCycles U A k ≤ pairBounds U A k

theorem bounds_iff {U A : Set X} {k : ℕ} (z : C X (k+1)) :
    z ∈ pairBounds U A k ↔ ∃ b ∈ carrier U (k+2), z - d X (k+1) b ∈ carrier A (k+1) := by
  constructor
  · intro hz
    obtain ⟨_,⟨b,hb,rfl⟩,u,hu,h⟩ := Submodule.mem_sup.mp hz
    refine ⟨b,hb,?_⟩
    rw [← h,add_sub_cancel_left]
    exact hu
  · rintro ⟨b,hb,hu⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨b,hb,rfl⟩,_,hu,add_sub_cancel _ _⟩

theorem exactPair_self (A : Set X) (k : ℕ) : ExactPair A A k :=
  fun _ hz => (le_sup_right : carrier A (k+1) ≤ pairBounds A A k) hz.1

theorem attach {A P U : Set X} (ha : A ⊆ P) (hp : P ⊆ U) {k : ℕ}
    (h₁ : ExactPair U P k) (h₂ : ExactPair P A k) : ExactPair U A k := by
  intro z hz
  obtain ⟨b,hb,hu⟩ := (bounds_iff z).mp (h₁ ⟨hz.1,carrier_mono ha _ hz.2⟩)
  have hc : d X k (z-d X (k+1) b) ∈ carrier A k := by
    rw [map_sub,d_d,sub_zero]; exact hz.2
  obtain ⟨c,hc',hv⟩ := (bounds_iff _).mp (h₂ ⟨hu,hc⟩)
  refine (bounds_iff _).mpr ⟨b+c,(carrier U _).add_mem hb (carrier_mono hp _ hc'),?_⟩
  rwa [map_add,sub_add_eq_sub_sub]

/-- An individual nonboundary remains a nonboundary after crossing a layer
with zero relative group one degree higher. -/
theorem reflects {A P U : Set X} (ha : A ⊆ P) {k : ℕ}
    (hc : ExactPair U P (k+1)) {z : C X (k+1)} (hz : z ∈ carrier P (k+1))
    (hb : z ∈ pairBounds U A k) : z ∈ pairBounds P A k := by
  obtain ⟨b,hb',hd⟩ := (bounds_iff _).mp hb
  have hp' := (carrier P _).sub_mem hz (carrier_mono ha _ hd)
  rw [sub_sub_cancel] at hp'
  obtain ⟨c,_,hc'⟩ := (bounds_iff b).mp (hc ⟨hb',hp'⟩)
  refine (bounds_iff _).mpr ⟨b-d X (k+2) c,hc',?_⟩
  rwa [map_sub,d_d,sub_zero]

/-- A class in a critical layer lifts to a cycle relative to the bottom of
the filtration when the preceding layer has zero homology a degree lower. -/
theorem lift_cycle {A P U : Set X} (hp : P ⊆ U) {k : ℕ}
    (hl : ExactPair P A k) {z : C X (k+2)} (hz : z ∈ pairCycles U P (k+1)) :
    ∃ c ∈ pairCycles U A (k+1), c-z ∈ carrier P (k+2) := by
  obtain ⟨b,hb,hw⟩ := (bounds_iff _).mp
    (hl (show d X (k+1) z ∈ pairCycles P A k from ⟨hz.2,by
      change d X k (d X (k+1) z) ∈ carrier A k
      rw [d_d]; exact Submodule.zero_mem _⟩))
  refine ⟨z-b,⟨(carrier U _).sub_mem hz.1 (carrier_mono hp _ hb),?_⟩,?_⟩
  · change d X (k+1) (z-b) ∈ carrier A (k+1)
    rwa [map_sub]
  · simpa only [sub_sub_cancel_left] using (carrier P _).neg_mem hb

/-- One nonzero critical layer forces a nonzero global class if the
preceding layers vanish in degree k-1 and the following ones in k+1.
The cycle already has support in the distinguished upper sublevel. -/
theorem surviving_cycle (S : ℕ → Set X) (hS : Monotone S) {k i N : ℕ} (hi : i < N)
    (hlo : ∀ j < i, ExactPair (S (j+1)) (S j) k)
    (hcell : ¬ExactPair (S (i+1)) (S i) (k+1))
    (hhi : ∀ j, i < j → j < N → ExactPair (S (j+1)) (S j) (k+2)) :
    ∃ z ∈ pairCycles (S (i+1)) (S 0) (k+1), z ∉ pairBounds (S N) (S 0) (k+1) := by
  have low (j : ℕ) (hj : j ≤ i) : ExactPair (S j) (S 0) k := by
    induction j with
    | zero => exact exactPair_self _ _
    | succ j ih => exact attach (hS (Nat.zero_le j)) (hS (Nat.le_succ _)) (hlo j hj) (ih (by omega))
  obtain ⟨z,hz,hb⟩ := IsConcreteLE.not_le_iff_exists.mp hcell
  obtain ⟨c,hc,hd⟩ := lift_cycle (hS (Nat.le_succ _)) (low i le_rfl) hz
  have hc' : c ∉ pairBounds (S (i+1)) (S 0) (k+1) := by
    intro hb'
    have hm : pairBounds (S (i+1)) (S 0) (k+1) ≤ pairBounds (S (i+1)) (S i) (k+1) :=
      sup_le_sup_left (carrier_mono (hS (Nat.zero_le _)) _) _
    have e : c-z ∈ pairBounds (S (i+1)) (S i) (k+1) :=
      (le_sup_right : carrier (S i) (k+2) ≤ pairBounds (S (i+1)) (S i) (k+1)) hd
    exact hb (by simpa only [sub_sub_cancel] using (pairBounds _ _ _).sub_mem (hm hb') e)
  refine ⟨c,hc,?_⟩
  have survives (j : ℕ) (hj : i+1 ≤ j) (hn : j ≤ N) :
      c ∉ pairBounds (S j) (S 0) (k+1) := by
    induction j, hj using Nat.le_induction with
    | base => exact hc'
    | succ j hj ih =>
      exact fun h => ih (by omega) (reflects (hS (Nat.zero_le j))
        (hhi j hj hn) (carrier_mono (hS hj) _ hc.1) h)
  exact survives N hi le_rfl

/-- A nonzero sublevel pair contains a nonzero critical layer in the same degree. -/
theorem exists_layer (S : ℕ → Set X) (hS : Monotone S) {k i j : ℕ}
    (hij : i ≤ j) (h : ¬ExactPair (S j) (S i) k) :
    ∃ r, i ≤ r ∧ r < j ∧ ¬ExactPair (S (r+1)) (S r) k := by
  by_contra! hn
  apply h
  clear h
  induction j, hij using Nat.le_induction with
  | base => exact exactPair_self _ _
  | succ j hij ih =>
    apply attach (hS hij) (hS (Nat.le_succ j)) (hn _ hij (Nat.lt_succ_self _))
    exact ih (fun r hr hj => hn r hr (Nat.lt_succ_of_lt hj))

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseFiltration
