import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.FoolingSlackMeet__coverBelow.Basic
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# The low side of the lower conflict graph

Rows below the cross row `rstar` whose black cell is left of the cross column `cstar`.  The
covering construction: given an antichain `A` (the below part of the decreasing chain) we put

* the cross flag `(a+1, σ a)` of every low row `a` that is neither in `A` nor above an element
  of `A` (in the order `a < b` and `σ a < σ b`), and
* the own flag `(r, σ r - 1)` of every low row `r` that is above an element of `A`,

then delete the coincidence cells `(r, σ r - 1)` with `σ (r-1) + 1 = σ r`.  Every non-separated
cross/own pair is hit, and the number of cells left is at most `|lowRows| - |A| - dLow`.
-/

namespace Submission.Obl.FoolingSlackMeet__coverBelow

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-! ## The row sets and cells of the construction -/

/-- The up-set of `A` in the order `a < r` and `σ a < σ r` on the low rows. -/
def lowUp (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  (lowRows σ rstar cstar).filter (fun r => ∃ a ∈ A, a.val < r.val ∧ (σ a).val < (σ r).val)

/-- The low rows neither in `A` nor above `A`. -/
def lowLeft (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  lowRows σ rstar cstar \ (A ∪ lowUp σ rstar cstar A)

@[simp] lemma mem_lowUp {σ : Fin n → Fin n} {rstar cstar r : Fin n} {A : Finset (Fin n)} :
    r ∈ lowUp σ rstar cstar A ↔
      r ∈ lowRows σ rstar cstar ∧ ∃ a ∈ A, a.val < r.val ∧ (σ a).val < (σ r).val := by
  simp [lowUp]

@[simp] lemma mem_lowLeft {σ : Fin n → Fin n} {rstar cstar r : Fin n} {A : Finset (Fin n)} :
    r ∈ lowLeft σ rstar cstar A ↔
      r ∈ lowRows σ rstar cstar ∧ r ∉ A ∧ r ∉ lowUp σ rstar cstar A := by
  simp [lowLeft, and_assoc]

/-- The successor cell `(a+1, σ a)` (junk when `a` is the last row). -/
def succCell (σ : Fin n → Fin n) (a : Fin n) : Point n :=
  if h : a.val + 1 < n then (finSucc a h, σ a) else (a, σ a)

lemma succCell_of_lt {σ : Fin n → Fin n} {a : Fin n} (h : a.val + 1 < n) :
    succCell σ a = (finSucc a h, σ a) := by
  simp [succCell, h]

lemma succCell_lt_val {σ : Fin n → Fin n} {a : Fin n} (h : a.val + 1 < n) :
    (succCell σ a).1.val = a.val + 1 := by
  rw [succCell_of_lt (σ := σ) h, finSucc_val]

/-- The predecessor cell `(r, σ r - 1)` (junk when `σ r = 0`). -/
def predCell (σ : Fin n → Fin n) (r : Fin n) : Point n :=
  if h : 0 < (σ r).val then (r, finPred (σ r) h) else (r, σ r)

lemma predCell_of_pos {σ : Fin n → Fin n} {r : Fin n} (h : 0 < (σ r).val) :
    predCell σ r = (r, finPred (σ r) h) := by
  simp [predCell, h]

lemma predCell_fst (σ : Fin n → Fin n) (r : Fin n) : (predCell σ r).1 = r := by
  unfold predCell; split <;> rfl

/-- The cells of the left part: cross flags of the rows of `lowLeft`. -/
def lowLeftCells (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) :
    Finset (Point n) :=
  ((lowLeft σ rstar cstar A).filter (fun a => a.val + 1 < n)).image (succCell σ)

/-- The cells of the right part: own flags of the rows of `lowUp`. -/
def lowRightCells (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) :
    Finset (Point n) :=
  ((lowUp σ rstar cstar A).filter (fun r => 0 < (σ r).val)).image (predCell σ)

/-- The coincidence cells that are deleted. -/
def lowDCells (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Point n) :=
  (dLow σ rstar cstar).image (predCell σ)

/-- The cover of the low side. -/
def lowW (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) : Finset (Point n) :=
  (lowLeftCells σ rstar cstar A ∪ lowRightCells σ rstar cstar A) \ lowDCells σ rstar cstar

/-! ## Membership in the cell sets -/

lemma mem_lowLeftCells {σ : Fin n → Fin n} {rstar cstar : Fin n} {A : Finset (Fin n)}
    {z : Point n} :
    z ∈ lowLeftCells σ rstar cstar A ↔
      ∃ a ∈ lowLeft σ rstar cstar A, a.val + 1 < n ∧ z = succCell σ a := by
  rw [lowLeftCells, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, hza⟩
    exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hza.symm⟩
  · rintro ⟨a, ha, hlt, hza⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩, hza.symm⟩

lemma mem_lowRightCells {σ : Fin n → Fin n} {rstar cstar : Fin n} {A : Finset (Fin n)}
    {z : Point n} :
    z ∈ lowRightCells σ rstar cstar A ↔
      ∃ r ∈ lowUp σ rstar cstar A, 0 < (σ r).val ∧ z = predCell σ r := by
  rw [lowRightCells, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, hza⟩
    exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hza.symm⟩
  · rintro ⟨a, ha, hlt, hza⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩, hza.symm⟩

lemma mem_lowDCells {σ : Fin n → Fin n} {rstar cstar : Fin n} {z : Point n} :
    z ∈ lowDCells σ rstar cstar ↔ ∃ r ∈ dLow σ rstar cstar, z = predCell σ r := by
  rw [lowDCells, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, hza⟩
    exact ⟨a, ha, hza.symm⟩
  · rintro ⟨a, ha, hza⟩
    exact ⟨a, ha, hza.symm⟩

lemma mem_lowW {σ : Fin n → Fin n} {rstar cstar : Fin n} {A : Finset (Fin n)}
    {z : Point n} :
    z ∈ lowW σ rstar cstar A ↔
      (z ∈ lowLeftCells σ rstar cstar A ∨ z ∈ lowRightCells σ rstar cstar A) ∧
        z ∉ lowDCells σ rstar cstar := by
  simp [lowW]

/-! ## Cardinalities of the pieces -/

lemma lowLeftCells_card (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) :
    (lowLeftCells σ rstar cstar A).card =
      ((lowLeft σ rstar cstar A).filter (fun a => a.val + 1 < n)).card := by
  rw [lowLeftCells]
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  have h1 := succCell_lt_val (σ := σ) ha.2
  have h2 := succCell_lt_val (σ := σ) hb.2
  have h3 : (succCell σ a).1.val = (succCell σ b).1.val := by rw [hab]
  rw [h1, h2] at h3
  exact Fin.ext (by omega)

lemma lowRightCells_card (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) :
    (lowRightCells σ rstar cstar A).card =
      ((lowUp σ rstar cstar A).filter (fun r => 0 < (σ r).val)).card := by
  rw [lowRightCells]
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  have h1 := predCell_fst σ a
  have h2 := predCell_fst σ b
  have h3 : (predCell σ a).1 = (predCell σ b).1 := by rw [hab]
  rw [h1, h2] at h3
  exact h3

lemma lowDCells_card (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    (lowDCells σ rstar cstar).card = (dLow σ rstar cstar).card := by
  rw [lowDCells]
  refine Finset.card_image_of_injOn ?_
  intro a _ b _ hab
  have h1 := predCell_fst σ a
  have h2 := predCell_fst σ b
  have h3 : (predCell σ a).1 = (predCell σ b).1 := by rw [hab]
  rw [h1, h2] at h3
  exact h3

/-! ## Two structural facts about `A` and `lowUp` -/

/-- `A` and its upset are disjoint (for an antichain). -/
lemma low_disjoint_A_up {σ : Fin n → Fin n} {rstar cstar : Fin n} {A : Finset (Fin n)}
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ b).val < (σ a).val) :
    Disjoint A (lowUp σ rstar cstar A) := by
  rw [Finset.disjoint_left]
  intro r hrA hrU
  simp only [mem_lowUp] at hrU
  obtain ⟨a, haA, halt, hval⟩ := hrU.2
  have := hanti a haA r hrA halt
  omega

/-- If `r` is a low row, `a = r - 1` is a low row and `σ a + 1 = σ r`, and `r` is above
`A`, then `a` is in `A` or above `A`. -/
lemma pred_mem_union_of_up {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} {A : Finset (Fin n)} {r a : Fin n}
    (hrU : r ∈ lowUp σ rstar cstar A) (ha : a ∈ lowRows σ rstar cstar)
    (hsucc : a.val + 1 = r.val) (hval : (σ a).val + 1 = (σ r).val) :
    a ∈ A ∪ lowUp σ rstar cstar A := by
  obtain ⟨-, a0, ha0A, ha0lt, ha0val⟩ := (mem_lowUp.mp hrU)
  have ha0le : (σ a0).val ≤ (σ a).val := by omega
  rcases lt_or_eq_of_le ha0le with hlt | heq
  · -- `σ a0 < σ a`
    have ha0a : a0.val < a.val := by
      by_contra hcon
      have h1 : a.val ≤ a0.val := by omega
      have h2 : a0.val = a.val := by omega
      have h3 : a0 = a := Fin.ext h2
      rw [h3] at hlt
      exact absurd hlt (lt_irrefl _)
    exact Finset.mem_union_right _ (mem_lowUp.mpr ⟨ha, a0, ha0A, ha0a, hlt⟩)
  · -- `σ a0 = σ a`, hence `a0 = a`
    have : a0 = a := hσ (Fin.ext heq)
    exact Finset.mem_union_left _ (this ▸ ha0A)

/-- Left and right cells of the low construction are disjoint. -/
lemma lowLeftCells_disjoint_lowRightCells {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} {A : Finset (Fin n)}
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ b).val < (σ a).val) :
    Disjoint (lowLeftCells σ rstar cstar A) (lowRightCells σ rstar cstar A) := by
  rw [Finset.disjoint_left]
  intro z hzL hzR
  obtain ⟨a, haL, haval, hzL'⟩ := mem_lowLeftCells.mp hzL
  obtain ⟨r, hrU, hrpos, hzR'⟩ := mem_lowRightCells.mp hzR
  -- the two cells are equal: `(a+1, σ a) = (r, σ r - 1)`
  have heq : succCell σ a = predCell σ r := by rw [← hzL', ← hzR']
  have hsucc : a.val + 1 = r.val := by
    have h := congrArg (fun p : Point n => p.1.val) heq
    rw [succCell_lt_val (σ := σ) haval, predCell_fst] at h
    exact h
  have hval : (σ a).val + 1 = (σ r).val := by
    have h2 : (succCell σ a).2 = (predCell σ r).2 := by rw [heq]
    rw [succCell_of_lt (σ := σ) haval, predCell_of_pos (σ := σ) hrpos] at h2
    have h3 := congrArg (fun c : Fin n => c.val) h2
    simp only [finPred_val] at h3
    omega
  have haR : a ∈ lowRows σ rstar cstar := (mem_lowLeft.mp haL).1
  have haUnion := pred_mem_union_of_up hσ hrU haR hsucc hval
  have hnot := (mem_lowLeft.mp haL).2
  rcases Finset.mem_union.mp haUnion with h | h
  · exact hnot.1 h
  · exact hnot.2 h

/-- The deleted coincidence cells are among the left and right cells. -/
lemma lowDCells_subset {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} (hc : cstar = σ rstar) {A : Finset (Fin n)}
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ b).val < (σ a).val) :
    lowDCells σ rstar cstar ⊆ lowLeftCells σ rstar cstar A ∪ lowRightCells σ rstar cstar A := by
  intro z hz
  obtain ⟨r, hrDL, rfl⟩ := mem_lowDCells.mp hz
  obtain ⟨hrstar, hrc, s, hs, hval⟩ := mem_dLow.mp hrDL
  have hspos : 0 < r.val := by omega
  set a := finPred r hspos with ha_def
  have haval : a.val + 1 = r.val := finPred_succ_val r hspos
  have has : a = s := by
    apply Fin.ext
    simp only [ha_def, finPred_val]
    omega
  have hval' : (σ a).val + 1 = (σ r).val := by rw [has]; exact hval
  have hrpos : 0 < (σ r).val := by omega
  -- `a` is a low row
  have haR : a ∈ lowRows σ rstar cstar := by
    rw [mem_lowRows]
    refine ⟨?_, ?_⟩
    · -- `rstar < a`
      by_contra hcon
      have hle : a.val ≤ rstar.val := by omega
      have hrstar : a = rstar := Fin.ext (by omega)
      have hcs : (σ a).val = cstar.val := by rw [hrstar, ← hc]
      omega
    · omega
  have hpred : predCell σ r = (r, σ a) := by
    rw [predCell_of_pos (σ := σ) hrpos]
    exact Prod.ext rfl (by
      apply Fin.ext
      simp only [finPred_val]
      omega)
  by_cases hmem : a ∈ A ∪ lowUp σ rstar cstar A
  · -- right cell
    have hrU : r ∈ lowUp σ rstar cstar A := by
      rcases Finset.mem_union.mp hmem with hA | hU
      · exact mem_lowUp.mpr ⟨mem_lowRows.mpr ⟨hrstar, hrc⟩, a, hA, by omega, by omega⟩
      · obtain ⟨-, a0, ha0A, ha0lt, ha0val⟩ := mem_lowUp.mp hU
        exact mem_lowUp.mpr ⟨mem_lowRows.mpr ⟨hrstar, hrc⟩, a0, ha0A, by omega, by omega⟩
    have hmem' : predCell σ r ∈ lowRightCells σ rstar cstar A :=
      mem_lowRightCells.mpr ⟨r, hrU, hrpos, rfl⟩
    exact Finset.mem_union_right _ hmem'
  · -- left cell
    have hmem' : a ∉ A ∧ a ∉ lowUp σ rstar cstar A := by
      simpa only [Finset.mem_union, not_or] using hmem
    have haL : a ∈ lowLeft σ rstar cstar A := mem_lowLeft.mpr ⟨haR, hmem'⟩
    have hcell : succCell σ a ∈ lowLeftCells σ rstar cstar A :=
      mem_lowLeftCells.mpr ⟨a, haL, by omega, rfl⟩
    have hEq : predCell σ r = succCell σ a := by
      rw [hpred, succCell_of_lt (σ := σ) (by omega)]
      congr 1
      apply Fin.ext
      simp [finSucc_val, haval]
    rw [← hEq] at hcell
    exact Finset.mem_union_left _ hcell

/-! ## The cardinality bound -/

lemma lowW_card_le {σ : Fin n → Fin n}
    {rstar cstar : Fin n} {A : Finset (Fin n)}
    (hAsub : A ⊆ lowRows σ rstar cstar)
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ b).val < (σ a).val)
    (hσ : Function.Injective σ) (hc : cstar = σ rstar) :
    (lowW σ rstar cstar A).card + (dLow σ rstar cstar).card ≤
      (lowRows σ rstar cstar).card - A.card := by
  classical
  have hdisj : Disjoint (lowLeftCells σ rstar cstar A) (lowRightCells σ rstar cstar A) :=
    lowLeftCells_disjoint_lowRightCells hσ hanti
  have hsub : lowDCells σ rstar cstar ⊆
      lowLeftCells σ rstar cstar A ∪ lowRightCells σ rstar cstar A :=
    lowDCells_subset hσ hc hanti
  have hW : (lowW σ rstar cstar A).card =
      (lowLeftCells σ rstar cstar A).card + (lowRightCells σ rstar cstar A).card -
        (dLow σ rstar cstar).card := by
    rw [lowW, Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj,
      lowDCells_card]
  have hL : (lowLeftCells σ rstar cstar A).card ≤
      (lowLeft σ rstar cstar A).card := by
    rw [lowLeftCells_card]
    exact Finset.card_filter_le _ _
  have hR : (lowRightCells σ rstar cstar A).card ≤
      (lowUp σ rstar cstar A).card := by
    rw [lowRightCells_card]
    exact Finset.card_filter_le _ _
  have hdLe : (dLow σ rstar cstar).card ≤
      (lowLeftCells σ rstar cstar A).card + (lowRightCells σ rstar cstar A).card := by
    rw [← lowDCells_card]
    calc (lowDCells σ rstar cstar).card
        ≤ (lowLeftCells σ rstar cstar A ∪ lowRightCells σ rstar cstar A).card :=
          Finset.card_le_card hsub
      _ = _ := Finset.card_union_of_disjoint hdisj
  -- `|lowLeft| = |lowRows| - |A| - |lowUp|`
  have hAup : A ∪ lowUp σ rstar cstar A ⊆ lowRows σ rstar cstar := by
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · exact hAsub h
    · exact (mem_lowUp.mp h).1
  have hAcard : (A ∪ lowUp σ rstar cstar A).card =
      A.card + (lowUp σ rstar cstar A).card :=
    Finset.card_union_of_disjoint (low_disjoint_A_up hanti)
  have hLcard : (lowLeft σ rstar cstar A).card =
      (lowRows σ rstar cstar).card - A.card - (lowUp σ rstar cstar A).card := by
    rw [lowLeft, Finset.card_sdiff_of_subset hAup, hAcard, Nat.sub_sub]
  have hle : (lowUp σ rstar cstar A).card ≤ (lowRows σ rstar cstar).card - A.card := by
    have h := Finset.card_le_card hAup
    rw [hAcard] at h
    omega
  have hupper : (lowLeft σ rstar cstar A).card + (lowUp σ rstar cstar A).card =
      (lowRows σ rstar cstar).card - A.card := by
    rw [hLcard]
    exact Nat.sub_add_cancel hle
  calc (lowW σ rstar cstar A).card + (dLow σ rstar cstar).card
      = ((lowLeftCells σ rstar cstar A).card + (lowRightCells σ rstar cstar A).card -
          (dLow σ rstar cstar).card) + (dLow σ rstar cstar).card := by rw [hW]
    _ = (lowLeftCells σ rstar cstar A).card + (lowRightCells σ rstar cstar A).card :=
        Nat.sub_add_cancel hdLe
    _ ≤ (lowLeft σ rstar cstar A).card + (lowUp σ rstar cstar A).card := by omega
    _ = (lowRows σ rstar cstar).card - A.card := hupper



/-! ## The covering property -/

lemma low_cover {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} (hc : cstar = σ rstar)
    {B : Finset (Point n)} (hB : ∀ r : Fin n, (r, σ r) ∈ B)
    {A : Finset (Fin n)}
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ b).val < (σ a).val)
    {z z' : Point n}
    (hz1 : rstar.val < z.1.val)
    (hzcross : ∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s)
    (hz'1 : rstar.val < z'.1.val)
    (hz'own : z'.2.val + 1 = (σ z'.1).val)
    (hz'low : (σ z'.1).val < cstar.val)
    (hne : z ≠ z')
    (hle : z.1.val ≤ z'.1.val)
    (hsep : ¬ (∃ b : Point n, b ∈ B ∧
        min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
        min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val)) :
    z ∈ lowW σ rstar cstar A ∨ z' ∈ lowW σ rstar cstar A := by
  classical
  obtain ⟨a, ha_succ, ha_col⟩ := hzcross
  have hz_eq : z = (z.1, σ a) := Prod.ext rfl ha_col
  have ha_lt : a < z.1 := by rw [Fin.lt_def]; omega
  have hypos : 0 < (σ z'.1).val := by omega
  have hz'_eq : z' = (z'.1, finPred (σ z'.1) hypos) := by
    refine Prod.ext rfl ?_
    apply Fin.ext
    simp only [finPred_val]
    omega
  -- the cross column is left of the own column
  have hxy : (σ a).val < (σ z'.1).val := by
    by_contra hcon
    push_neg at hcon
    have hb : (z'.1, σ z'.1) ∈ B := hB z'.1
    refine hsep ⟨(z'.1, σ z'.1), hb, ?_, ?_, ?_, ?_⟩
    · rw [hz_eq, hz'_eq]; simp only [finPred_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finPred_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finPred_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finPred_val]; omega
  -- no low row between `a` and the own row carries a value in the interval
  have hno : ∀ t : Fin n, a < t → t < z'.1 →
      ¬ ((σ a).val ≤ (σ t).val ∧ (σ t).val ≤ (σ z'.1).val - 1) := by
    intro t hat htz' hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have hb : (t, σ t) ∈ B := hB t
    refine hsep ⟨(t, σ t), hb, ?_, ?_, ?_, ?_⟩
    · rw [hz_eq, hz'_eq]; simp only [finPred_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finPred_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finPred_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finPred_val]; omega
  have haR : a ∈ lowRows σ rstar cstar := by
    rw [mem_lowRows]
    refine ⟨?_, ?_⟩
    · by_contra hcon
      have hle' : a.val ≤ rstar.val := by omega
      have he : a = rstar := Fin.ext (by omega)
      have hcs : (σ a).val = cstar.val := by rw [he, ← hc]
      omega
    · omega
  by_cases hmem : a ∈ A ∪ lowUp σ rstar cstar A
  · -- the cross flag is the own flag of a row above `A`: use the own flag
    have hr'U : z'.1 ∈ lowUp σ rstar cstar A := by
      refine mem_lowUp.mpr ⟨mem_lowRows.mpr ⟨hz'1, hz'low⟩, ?_⟩
      rcases Finset.mem_union.mp hmem with hA | hU
      · exact ⟨a, hA, by omega, hxy⟩
      · obtain ⟨-, a0, ha0A, ha0lt, ha0val⟩ := mem_lowUp.mp hU
        exact ⟨a0, ha0A, by omega, by omega⟩
    have hz'R : z' ∈ lowRightCells σ rstar cstar A :=
      mem_lowRightCells.mpr ⟨z'.1, hr'U, hypos, by
        rw [predCell_of_pos (σ := σ) hypos]; exact hz'_eq⟩
    have hnotd : z' ∉ lowDCells σ rstar cstar := by
      intro hmemD
      obtain ⟨r, hrDL, hzeq⟩ := mem_lowDCells.mp hmemD
      have hr : r = z'.1 := by
        have h := congrArg (fun p : Point n => p.1) hzeq.symm
        simpa [predCell_fst] using h
      subst hr
      obtain ⟨-, -, s, hs, hval⟩ := mem_dLow.mp hrDL
      rcases lt_or_eq_of_le hle with hlt | heq2
      · -- `z.1 < z'.1`: the predecessor row of `z'.1` is strictly between
        have has : a.val < s.val := by omega
        have hslt : s < z'.1 := by rw [Fin.lt_def]; omega
        exact hno s has hslt ⟨by omega, by omega⟩
      · -- `z.1 = z'.1`: then `s = a` and `z = z'`
        have has : s = a := Fin.ext (by omega)
        rw [has] at hval
        have hzeqz : z = z' := by
          rw [hz_eq, hz'_eq]
          exact Prod.ext (Fin.ext heq2) (eq_finPred_of_succ_eq hypos hval)
        exact hne hzeqz
    exact Or.inr (mem_lowW.mpr ⟨Or.inr hz'R, hnotd⟩)
  · -- the cross flag is not above `A`: use the cross flag itself
    have hmem' : a ∉ A ∧ a ∉ lowUp σ rstar cstar A := by
      simpa only [Finset.mem_union, not_or] using hmem
    have haL : a ∈ lowLeft σ rstar cstar A := mem_lowLeft.mpr ⟨haR, hmem'⟩
    have hcell : succCell σ a ∈ lowLeftCells σ rstar cstar A :=
      mem_lowLeftCells.mpr ⟨a, haL, by omega, rfl⟩
    have hnotd : z ∉ lowDCells σ rstar cstar := by
      intro hmemD
      obtain ⟨r, hrDL, hzeq⟩ := mem_lowDCells.mp hmemD
      have hr : r = z.1 := by
        have h := congrArg (fun p : Point n => p.1) hzeq.symm
        simpa [predCell_fst] using h
      subst hr
      obtain ⟨-, -, s, hs, hval⟩ := mem_dLow.mp hrDL
      have has : s = a := Fin.ext (by omega)
      rw [has] at hval
      rcases lt_or_eq_of_le hle with hlt | heq2
      · -- the row of `z` itself is strictly between `a` and `z'.1`
        have hzlt : z.1 < z'.1 := Fin.lt_def.mpr hlt
        have hle1 : (σ a).val ≤ (σ z.1).val := by omega
        have hle2 : (σ z.1).val ≤ (σ z'.1).val - 1 := by
          have hneσ : (σ z.1).val ≠ (σ z'.1).val := by
            intro h
            exact absurd (hσ (Fin.ext h)) (ne_of_lt hzlt)
          omega
        exact hno z.1 ha_lt hzlt ⟨hle1, hle2⟩
      · have hzeq2 : z.1 = z'.1 := Fin.ext heq2
        have hval' : (σ a).val + 1 = (σ z'.1).val := by rw [← hzeq2]; exact hval
        have hzeqz : z = z' := by
          rw [hz_eq, hz'_eq]
          exact Prod.ext hzeq2 (eq_finPred_of_succ_eq hypos hval')
        exact hne hzeqz
    have hzL : z ∈ lowLeftCells σ rstar cstar A := by
      have hsz : succCell σ a = z := by
        rw [succCell_of_lt (σ := σ) (by omega : a.val + 1 < n)]
        exact Prod.ext (by apply Fin.ext; simp [finSucc_val, ha_succ]) ha_col.symm
      rw [← hsz]
      exact hcell
    exact Or.inl (mem_lowW.mpr ⟨Or.inl hzL, hnotd⟩)

/-- **The low side**: there is a cover of the low part of the lower conflict graph with
`|W| + dLow ≤ |lowRows| - |A|`, all of whose cells are lower cross or lower own flags. -/
theorem low_side {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} (hc : cstar = σ rstar)
    {B : Finset (Point n)} (hB : ∀ r : Fin n, (r, σ r) ∈ B)
    {A : Finset (Fin n)} (hAsub : A ⊆ lowRows σ rstar cstar)
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ b).val < (σ a).val) :
    ∃ W : Finset (Point n),
      (∀ z ∈ W, (rstar.val < z.1.val ∧ ∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) ∨
        (rstar.val < z.1.val ∧ z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cstar.val)) ∧
      (∀ z z' : Point n,
        rstar.val < z.1.val → (∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) →
        rstar.val < z'.1.val → z'.2.val + 1 = (σ z'.1).val → (σ z'.1).val < cstar.val →
        z ≠ z' → z.1.val ≤ z'.1.val →
        ¬ (∃ b : Point n, b ∈ B ∧
            min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
            min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) →
        z ∈ W ∨ z' ∈ W) ∧
      W.card + (dLow σ rstar cstar).card ≤ (lowRows σ rstar cstar).card - A.card := by
  refine ⟨lowW σ rstar cstar A, ?_, ?_, lowW_card_le hAsub hanti hσ hc⟩
  · intro z hz
    have hz' := mem_lowW.mp hz
    rcases hz'.1 with hL | hR
    · obtain ⟨a, haL, haval, hza⟩ := mem_lowLeftCells.mp hL
      have haR : a ∈ lowRows σ rstar cstar := (mem_lowLeft.mp haL).1
      have ha1 : rstar.val < a.val := (mem_lowRows.mp haR).1
      left
      rw [hza, succCell_of_lt (σ := σ) haval]
      refine ⟨?_, a, ?_, rfl⟩
      · show rstar.val < a.val + 1
        omega
      · show a.val + 1 = a.val + 1
        rfl
    · obtain ⟨r, hrU, hrpos, hzr⟩ := mem_lowRightCells.mp hR
      have hrR : r ∈ lowRows σ rstar cstar := (mem_lowUp.mp hrU).1
      obtain ⟨hr1, hr2⟩ := mem_lowRows.mp hrR
      right
      rw [hzr, predCell_of_pos (σ := σ) hrpos]
      refine ⟨hr1, ?_, hr2⟩
      exact finPred_succ_val (σ r) hrpos
  · intro z z' hz1 hzcross hz'1 hz'own hz'low hne hle hsep
    exact low_cover hσ hc hB hanti hz1 hzcross hz'1 hz'own hz'low hne hle hsep

end Submission.Obl.FoolingSlackMeet__coverBelow
