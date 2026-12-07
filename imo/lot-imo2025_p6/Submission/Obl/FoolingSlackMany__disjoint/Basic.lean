import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.FoolingSlackMore__rigid_top_dec_cut
import Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict
import Submission.Obl.FoolingSlackMore__rigid_top_dec_card_sum
import Submission.Obl.FoolingSlackMore__rigid_top_dec_card_vflags
import Submission.Obl.FoolingSlackMore__rigid_top_dec_card_hflags
import Submission.Obl.FoolingSlackMore__rigid_top_dec_card_center
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

/-!
# o092 `FoolingSlackMany.disjoint` — basic set-up

The star-at-a-cut construction for two disjoint maximum chains.  This file builds the cut
(from the accepted `CutSetup` of o195, whose internal lemmas are slack-free), the two chain
sets, the off-chain set, the star `S0` and its coin set, and proves the star's whiteness and
cardinality `|S0| + coin = 2 n - 3` using the accepted count modules o203/o204/o205/o206.
-/

namespace Submission.Obl.FoolingSlackMany__disjoint

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox Separated)
open Submission.Obl.FoolingSlackMore__rigid_top_dec_cut (CutSetup)

variable {n : ℕ}

/-! ## The two chains as finsets -/

/-- The set of cells of the increasing chain. -/
def Iset (c : CutSetup n) : Finset (Point n) :=
  Finset.univ.image (fun i : Fin c.L => (c.row i, c.col i))

/-- The set of cells of the decreasing chain. -/
def Jset (c : CutSetup n) : Finset (Point n) :=
  Finset.univ.image (fun j : Fin c.D => (c.row2 j, c.col2 j))

/-- The union of the two chains. -/
def chainSet (c : CutSetup n) : Finset (Point n) := Iset c ∪ Jset c

/-- The black cells lying on neither chain. -/
def offSet (c : CutSetup n) : Finset (Point n) :=
  c.black.filter (fun x => x ∉ Iset c ∧ x ∉ Jset c)

lemma Iset_inj (c : CutSetup n) {i j : Fin c.L}
    (h : (c.row i, c.col i) = (c.row j, c.col j)) : i = j := by
  have hr : c.row i = c.row j := congrArg Prod.fst h
  have hrv : (c.row i).val = (c.row j).val := congrArg Fin.val hr
  exact Fin.ext (by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h' := c.hIrow i j hlt
      rw [hr] at h'
      exact absurd h' (lt_irrefl _)
    · have h' := c.hIrow j i hlt
      rw [hr] at h'
      exact absurd h' (lt_irrefl _))

lemma Jset_inj (c : CutSetup n) {i j : Fin c.D}
    (h : (c.row2 i, c.col2 i) = (c.row2 j, c.col2 j)) : i = j := by
  have hr : c.row2 i = c.row2 j := congrArg Prod.fst h
  have hrv : (c.row2 i).val = (c.row2 j).val := congrArg Fin.val hr
  exact Fin.ext (by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h' := c.hJrow i j hlt
      rw [hr] at h'
      exact absurd h' (lt_irrefl _)
    · have h' := c.hJrow j i hlt
      rw [hr] at h'
      exact absurd h' (lt_irrefl _))

lemma Iset_card (c : CutSetup n) : (Iset c).card = c.L := by
  rw [Iset, Finset.card_image_of_injOn]
  · simp
  · intro i _ j _ h
    exact Iset_inj c h

lemma Jset_card (c : CutSetup n) : (Jset c).card = c.D := by
  rw [Jset, Finset.card_image_of_injOn]
  · simp
  · intro i _ j _ h
    exact Jset_inj c h

lemma Iset_subset (c : CutSetup n) : Iset c ⊆ c.black := by
  intro x hx
  simp only [Iset, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, rfl⟩ := hx
  exact c.hI i

lemma Jset_subset (c : CutSetup n) : Jset c ⊆ c.black := by
  intro x hx
  simp only [Jset, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨j, rfl⟩ := hx
  exact c.hJ j

lemma Iset_disjoint_Jset (c : CutSetup n) : Disjoint (Iset c) (Jset c) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [Iset, Finset.mem_image, Finset.mem_univ, true_and] at hx
  simp only [Jset, Finset.mem_image, Finset.mem_univ, true_and] at hy
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact c.hdisj i j (hi.trans hj.symm)

lemma chainSet_subset (c : CutSetup n) : chainSet c ⊆ c.black := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact Iset_subset c h
  · exact Jset_subset c h

lemma chainSet_card (c : CutSetup n) : (chainSet c).card = c.L + c.D := by
  rw [chainSet, Finset.card_union_of_disjoint (Iset_disjoint_Jset c), Iset_card, Jset_card]

lemma offSet_eq (c : CutSetup n) : offSet c = c.black \ chainSet c := by
  ext x
  simp only [offSet, chainSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or]

lemma offSet_card (c : CutSetup n) : (offSet c).card = n - (c.L + c.D) := by
  have hsub : chainSet c ⊆ c.black := chainSet_subset c
  rw [offSet_eq, Finset.card_sdiff_of_subset hsub, c.hcard, chainSet_card]

lemma offSet_subset (c : CutSetup n) : offSet c ⊆ c.black := by
  intro x hx
  simp only [offSet, Finset.mem_filter] at hx
  exact hx.1

lemma offSet_not_chain (c : CutSetup n) {x : Point n} (hx : x ∈ offSet c) :
    x ∉ Iset c ∧ x ∉ Jset c := by
  simp only [offSet, Finset.mem_filter] at hx
  exact hx.2

lemma chainSet_black (c : CutSetup n) {x : Point n} (hx : x ∈ chainSet c) : x ∈ c.black :=
  chainSet_subset c hx

/-! ## The star of the cut -/

/-- `z` is a vertical flag: the vertical neighbour of a black cell `x`, on the side of `x`
away from the cut row `u`. -/
def Vf (c : CutSetup n) (z : Point n) : Prop :=
  ∃ x ∈ c.black, x.2 = z.2 ∧
    ((x.1.val < c.u ∧ z.1.val + 1 = x.1.val) ∨
     (c.u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))

/-- `z` is a horizontal flag: the horizontal neighbour of a black cell `x`, on the side of `x`
away from the cut column `v`. -/
def Hf (c : CutSetup n) (z : Point n) : Prop :=
  ∃ x ∈ c.black, x.1 = z.1 ∧
    ((x.2.val < c.v ∧ z.2.val + 1 = x.2.val) ∨
     (c.v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))

/-- `z` is the centre cell `(u-1, v-1)` of the cut. -/
def Cf (c : CutSetup n) (z : Point n) : Prop := z.1.val + 1 = c.u ∧ z.2.val + 1 = c.v

/-- The star: the centre together with all vertical and horizontal flags. -/
noncomputable def Star (c : CutSetup n) : Finset (Point n) := by
  classical
  exact Finset.univ.filter (fun z => Cf c z ∨ Vf c z ∨ Hf c z)

/-- The coin cells: star cells that are simultaneously a vertical and a horizontal flag. -/
noncomputable def Coin (c : CutSetup n) : Finset (Point n) := by
  classical
  exact Finset.univ.filter (fun z => Vf c z ∧ Hf c z)

lemma star_mem (c : CutSetup n) (z : Point n) :
    z ∈ Star c ↔ Cf c z ∨ Vf c z ∨ Hf c z := by
  simp [Star]

lemma coin_mem (c : CutSetup n) (z : Point n) :
    z ∈ Coin c ↔ Vf c z ∧ Hf c z := by
  simp [Coin]

lemma cf_not_vf (c : CutSetup n) {z : Point n} (h : Cf c z) : ¬ Vf c z := by
  obtain ⟨h1, h2⟩ := h
  rintro ⟨x, -, -, hcase | hcase⟩
  · omega
  · omega

lemma cf_not_hf (c : CutSetup n) {z : Point n} (h : Cf c z) : ¬ Hf c z := by
  obtain ⟨h1, h2⟩ := h
  rintro ⟨x, -, -, hcase | hcase⟩
  · omega
  · omega

/-! ## The star is white and has `2 n - 3 - coin` cells -/

theorem star_white_and_card (c : CutSetup n) (hcutJ : ∀ j : Fin c.D, (c.row2 j).val < c.u ↔ c.v ≤ (c.col2 j).val) :
    (∀ z ∈ Star c, z ∉ c.black) ∧ (Star c).card + (Coin c).card = 2 * n - 3 := by
  classical
  haveI : NeZero n := ⟨by have := c.hn; omega⟩
  have hV := Submission.FoolingSlackMore.rigid_top_dec_card_vflags n c.hn c.black c.hcard c.hrow
    c.hcol c.u c.one_le_u c.u_le
  obtain ⟨hVw, hVcard⟩ := hV
  have hH := Submission.FoolingSlackMore.rigid_top_dec_card_hflags n c.hn c.black c.hcard c.hrow
    c.hcol c.v c.one_le_v c.v_le
  obtain ⟨hHw, hHcard⟩ := hH
  have hCw := Submission.FoolingSlackMore.rigid_top_dec_card_center n c.hn c.black c.hcard
    c.hrow c.hcol c.D c.row2 c.col2 c.hJ c.hJrow c.hJcol c.hDmax c.u c.v c.one_le_u c.u_le
    c.one_le_v c.v_le hcutJ
  have hmain := Submission.FoolingSlackMore.rigid_top_dec_card_sum n c.hn c.black c.u c.v (Star c)
    (fun z => star_mem c z) hVw hHw hCw hVcard hHcard c.one_le_u c.u_le c.one_le_v c.v_le
  simpa [Coin, Vf, Hf] using hmain

end Submission.Obl.FoolingSlackMany__disjoint
