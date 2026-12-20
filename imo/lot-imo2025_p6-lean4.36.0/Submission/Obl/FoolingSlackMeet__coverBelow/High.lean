import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Obl.FoolingSlackMeet__coverBelow.Basic
import Submission.Obl.FoolingSlackMeet__coverBelow.Low
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 800000

/-!
# The high side of the lower conflict graph

Rows below the cross row `rstar` whose black cell is right of the cross column `cstar`.  This
is the mirror image of `Low.lean`: the order on values is reversed, the own flag of a row is
`(r, σ r + 1)`, and the coincidence condition is `σ (r-1) = σ r + 1`.
-/

namespace Submission.Obl.FoolingSlackMeet__coverBelow

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-! ## The row sets and cells of the construction -/

/-- The up-set of `A` in the order `a < r` and `σ r < σ a` on the high rows. -/
def highUp (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  (highRows σ rstar cstar).filter (fun r => ∃ a ∈ A, a.val < r.val ∧ (σ r).val < (σ a).val)

/-- The high rows neither in `A` nor above `A`. -/
def highLeft (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  highRows σ rstar cstar \ (A ∪ highUp σ rstar cstar A)

@[simp] lemma mem_highUp {σ : Fin n → Fin n} {rstar cstar r : Fin n} {A : Finset (Fin n)} :
    r ∈ highUp σ rstar cstar A ↔
      r ∈ highRows σ rstar cstar ∧ ∃ a ∈ A, a.val < r.val ∧ (σ r).val < (σ a).val := by
  simp [highUp]

@[simp] lemma mem_highLeft {σ : Fin n → Fin n} {rstar cstar r : Fin n} {A : Finset (Fin n)} :
    r ∈ highLeft σ rstar cstar A ↔
      r ∈ highRows σ rstar cstar ∧ r ∉ A ∧ r ∉ highUp σ rstar cstar A := by
  simp [highLeft, and_assoc]

/-- The column-successor cell `(r, σ r + 1)` (junk when `σ r` is the last column). -/
def succColCell (σ : Fin n → Fin n) (r : Fin n) : Point n :=
  if h : (σ r).val + 1 < n then (r, finSucc (σ r) h) else (r, σ r)

lemma succColCell_of_lt {σ : Fin n → Fin n} {r : Fin n} (h : (σ r).val + 1 < n) :
    succColCell σ r = (r, finSucc (σ r) h) := by
  simp [succColCell, h]

lemma succColCell_snd_val {σ : Fin n → Fin n} {r : Fin n} (h : (σ r).val + 1 < n) :
    (succColCell σ r).2.val = (σ r).val + 1 := by
  rw [succColCell_of_lt (σ := σ) h, finSucc_val]

lemma succColCell_fst (σ : Fin n → Fin n) (r : Fin n) : (succColCell σ r).1 = r := by
  unfold succColCell; split <;> rfl

/-- The cells of the left part: cross flags of the rows of `highLeft`. -/
def highLeftCells (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) :
    Finset (Point n) :=
  ((highLeft σ rstar cstar A).filter (fun a => a.val + 1 < n)).image (succCell σ)

/-- The cells of the right part: own flags of the rows of `highUp`. -/
def highRightCells (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) :
    Finset (Point n) :=
  ((highUp σ rstar cstar A).filter (fun r => (σ r).val + 1 < n)).image (succColCell σ)

/-- The coincidence cells that are deleted. -/
def highDCells (σ : Fin n → Fin n) (rstar cstar : Fin n) : Finset (Point n) :=
  (dHigh σ rstar cstar).image (succColCell σ)

/-- The cover of the high side. -/
def highW (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) : Finset (Point n) :=
  (highLeftCells σ rstar cstar A ∪ highRightCells σ rstar cstar A) \ highDCells σ rstar cstar

/-! ## Membership in the cell sets -/

lemma mem_highLeftCells {σ : Fin n → Fin n} {rstar cstar : Fin n} {A : Finset (Fin n)}
    {z : Point n} :
    z ∈ highLeftCells σ rstar cstar A ↔
      ∃ a ∈ highLeft σ rstar cstar A, a.val + 1 < n ∧ z = succCell σ a := by
  rw [highLeftCells, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, hza⟩
    exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hza.symm⟩
  · rintro ⟨a, ha, hlt, hza⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩, hza.symm⟩

lemma mem_highRightCells {σ : Fin n → Fin n} {rstar cstar : Fin n} {A : Finset (Fin n)}
    {z : Point n} :
    z ∈ highRightCells σ rstar cstar A ↔
      ∃ r ∈ highUp σ rstar cstar A, (σ r).val + 1 < n ∧ z = succColCell σ r := by
  rw [highRightCells, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, hza⟩
    exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hza.symm⟩
  · rintro ⟨a, ha, hlt, hza⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hlt⟩, hza.symm⟩

lemma mem_highDCells {σ : Fin n → Fin n} {rstar cstar : Fin n} {z : Point n} :
    z ∈ highDCells σ rstar cstar ↔ ∃ r ∈ dHigh σ rstar cstar, z = succColCell σ r := by
  rw [highDCells, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, hza⟩
    exact ⟨a, ha, hza.symm⟩
  · rintro ⟨a, ha, hza⟩
    exact ⟨a, ha, hza.symm⟩

lemma mem_highW {σ : Fin n → Fin n} {rstar cstar : Fin n} {A : Finset (Fin n)}
    {z : Point n} :
    z ∈ highW σ rstar cstar A ↔
      (z ∈ highLeftCells σ rstar cstar A ∨ z ∈ highRightCells σ rstar cstar A) ∧
        z ∉ highDCells σ rstar cstar := by
  simp [highW]

/-! ## Cardinalities of the pieces -/

lemma highLeftCells_card (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) :
    (highLeftCells σ rstar cstar A).card =
      ((highLeft σ rstar cstar A).filter (fun a => a.val + 1 < n)).card := by
  rw [highLeftCells]
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  have h1 := succCell_lt_val (σ := σ) ha.2
  have h2 := succCell_lt_val (σ := σ) hb.2
  have h3 : (succCell σ a).1.val = (succCell σ b).1.val := by rw [hab]
  rw [h1, h2] at h3
  exact Fin.ext (by omega)

lemma highRightCells_card (σ : Fin n → Fin n) (rstar cstar : Fin n) (A : Finset (Fin n)) :
    (highRightCells σ rstar cstar A).card =
      ((highUp σ rstar cstar A).filter (fun r => (σ r).val + 1 < n)).card := by
  rw [highRightCells]
  refine Finset.card_image_of_injOn ?_
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  have h3 : (succColCell σ a).1 = (succColCell σ b).1 := by rw [hab]
  rw [succColCell_fst, succColCell_fst] at h3
  exact h3

lemma highDCells_card (σ : Fin n → Fin n) (rstar cstar : Fin n) :
    (highDCells σ rstar cstar).card = (dHigh σ rstar cstar).card := by
  rw [highDCells]
  refine Finset.card_image_of_injOn ?_
  intro a _ b _ hab
  have h3 : (succColCell σ a).1 = (succColCell σ b).1 := by rw [hab]
  rw [succColCell_fst, succColCell_fst] at h3
  exact h3

/-! ## Two structural facts about `A` and `highUp` -/

lemma high_disjoint_A_up {σ : Fin n → Fin n} {rstar cstar : Fin n} {A : Finset (Fin n)}
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ a).val < (σ b).val) :
    Disjoint A (highUp σ rstar cstar A) := by
  rw [Finset.disjoint_left]
  intro r hrA hrU
  simp only [mem_highUp] at hrU
  obtain ⟨a, haA, halt, hval⟩ := hrU.2
  have := hanti a haA r hrA halt
  omega

/-- Mirror of `pred_mem_union_of_up`. -/
lemma pred_mem_union_of_up_high {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} {A : Finset (Fin n)} {r a : Fin n}
    (hrU : r ∈ highUp σ rstar cstar A) (ha : a ∈ highRows σ rstar cstar)
    (hsucc : a.val + 1 = r.val) (hval : (σ r).val + 1 = (σ a).val) :
    a ∈ A ∪ highUp σ rstar cstar A := by
  obtain ⟨-, a0, ha0A, ha0lt, ha0val⟩ := (mem_highUp.mp hrU)
  have ha0le : (σ a).val ≤ (σ a0).val := by omega
  rcases lt_or_eq_of_le ha0le with hlt | heq
  · -- `σ a < σ a0`
    have ha0a : a0.val < a.val := by
      by_contra hcon
      have h1 : a.val ≤ a0.val := by omega
      have h2 : a0.val = a.val := by omega
      have h3 : a0 = a := Fin.ext h2
      rw [h3] at hlt
      exact absurd hlt (lt_irrefl _)
    exact Finset.mem_union_right _ (mem_highUp.mpr ⟨ha, a0, ha0A, ha0a, hlt⟩)
  · -- `σ a0 = σ a`
    have : a0 = a := (hσ (Fin.ext heq)).symm
    exact Finset.mem_union_left _ (this ▸ ha0A)

/-- Left and right cells of the high construction are disjoint. -/
lemma highLeftCells_disjoint_highRightCells {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} {A : Finset (Fin n)}
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ a).val < (σ b).val) :
    Disjoint (highLeftCells σ rstar cstar A) (highRightCells σ rstar cstar A) := by
  rw [Finset.disjoint_left]
  intro z hzL hzR
  obtain ⟨a, haL, haval, hzL'⟩ := mem_highLeftCells.mp hzL
  obtain ⟨r, hrU, hrpos, hzR'⟩ := mem_highRightCells.mp hzR
  have heq : succCell σ a = succColCell σ r := by rw [← hzL', ← hzR']
  have hsucc : a.val + 1 = r.val := by
    have h := congrArg (fun p : Point n => p.1.val) heq
    rw [succCell_lt_val (σ := σ) haval, succColCell_fst] at h
    exact h
  have hval : (σ r).val + 1 = (σ a).val := by
    have h2 : (succCell σ a).2 = (succColCell σ r).2 := by rw [heq]
    rw [succCell_of_lt (σ := σ) haval, succColCell_of_lt (σ := σ) hrpos] at h2
    have h3 := congrArg (fun c : Fin n => c.val) h2
    simp only [finSucc_val] at h3
    omega
  have haR : a ∈ highRows σ rstar cstar := (mem_highLeft.mp haL).1
  have haUnion := pred_mem_union_of_up_high hσ hrU haR hsucc hval
  have hnot := (mem_highLeft.mp haL).2
  rcases Finset.mem_union.mp haUnion with h | h
  · exact hnot.1 h
  · exact hnot.2 h

/-- The deleted coincidence cells are among the left and right cells. -/
lemma highDCells_subset {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} (hc : cstar = σ rstar) {A : Finset (Fin n)}
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ a).val < (σ b).val) :
    highDCells σ rstar cstar ⊆ highLeftCells σ rstar cstar A ∪ highRightCells σ rstar cstar A := by
  intro z hz
  obtain ⟨r, hrDH, rfl⟩ := mem_highDCells.mp hz
  obtain ⟨hrstar, hrc, s, hs, hval⟩ := mem_dHigh.mp hrDH
  have hspos : 0 < r.val := by omega
  set a := finPred r hspos with ha_def
  have haval : a.val + 1 = r.val := finPred_succ_val r hspos
  have has : a = s := by
    apply Fin.ext
    simp only [ha_def, finPred_val]
    omega
  have hval' : (σ r).val + 1 = (σ a).val := by rw [has]; exact hval
  have hrpos : (σ r).val + 1 < n := by omega
  -- `a` is a high row
  have haR : a ∈ highRows σ rstar cstar := by
    rw [mem_highRows]
    refine ⟨?_, ?_⟩
    · by_contra hcon
      have hle : a.val ≤ rstar.val := by omega
      have hrstar : a = rstar := Fin.ext (by omega)
      have hcs : (σ a).val = cstar.val := by rw [hrstar, ← hc]
      omega
    · omega
  by_cases hmem : a ∈ A ∪ highUp σ rstar cstar A
  · -- right cell
    have hrU : r ∈ highUp σ rstar cstar A := by
      rcases Finset.mem_union.mp hmem with hA | hU
      · exact mem_highUp.mpr ⟨mem_highRows.mpr ⟨hrstar, hrc⟩, a, hA, by omega, by omega⟩
      · obtain ⟨-, a0, ha0A, ha0lt, ha0val⟩ := mem_highUp.mp hU
        exact mem_highUp.mpr ⟨mem_highRows.mpr ⟨hrstar, hrc⟩, a0, ha0A, by omega, by omega⟩
    have hmem' : succColCell σ r ∈ highRightCells σ rstar cstar A :=
      mem_highRightCells.mpr ⟨r, hrU, hrpos, rfl⟩
    exact Finset.mem_union_right _ hmem'
  · -- left cell
    have hmem' : a ∉ A ∧ a ∉ highUp σ rstar cstar A := by
      simpa only [Finset.mem_union, not_or] using hmem
    have haL : a ∈ highLeft σ rstar cstar A := mem_highLeft.mpr ⟨haR, hmem'⟩
    have hcell : succCell σ a ∈ highLeftCells σ rstar cstar A :=
      mem_highLeftCells.mpr ⟨a, haL, by omega, rfl⟩
    have hEq : succColCell σ r = succCell σ a := by
      have hpred : succColCell σ r = (r, σ a) := by
        rw [succColCell_of_lt (σ := σ) hrpos]
        exact Prod.ext rfl (by
          apply Fin.ext
          simp only [finSucc_val]
          omega)
      rw [hpred, succCell_of_lt (σ := σ) (by omega : a.val + 1 < n)]
      congr 1
      apply Fin.ext
      simp [finSucc_val, haval]
    rw [← hEq] at hcell
    exact Finset.mem_union_left _ hcell

/-! ## The covering property -/

lemma high_cover {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} (hc : cstar = σ rstar)
    {B : Finset (Point n)} (hB : ∀ r : Fin n, (r, σ r) ∈ B)
    {A : Finset (Fin n)}
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ a).val < (σ b).val)
    {z z' : Point n}
    (hz1 : rstar.val < z.1.val)
    (hzcross : ∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s)
    (hz'1 : rstar.val < z'.1.val)
    (hz'own : (σ z'.1).val + 1 = z'.2.val)
    (hz'high : cstar.val < (σ z'.1).val)
    (hne : z ≠ z')
    (hle : z.1.val ≤ z'.1.val)
    (hsep : ¬ (∃ b : Point n, b ∈ B ∧
        min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
        min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val)) :
    z ∈ highW σ rstar cstar A ∨ z' ∈ highW σ rstar cstar A := by
  classical
  obtain ⟨a, ha_succ, ha_col⟩ := hzcross
  have hz_eq : z = (z.1, σ a) := Prod.ext rfl ha_col
  have ha_lt : a < z.1 := by rw [Fin.lt_def]; omega
  have hypos : (σ z'.1).val + 1 < n := by omega
  have hz'_eq : z' = (z'.1, finSucc (σ z'.1) hypos) := by
    refine Prod.ext rfl ?_
    apply Fin.ext
    simp only [finSucc_val]
    omega
  -- the own column is left of the cross column
  have hxy : (σ z'.1).val < (σ a).val := by
    by_contra hcon
    push Not at hcon
    have hb : (z'.1, σ z'.1) ∈ B := hB z'.1
    refine hsep ⟨(z'.1, σ z'.1), hb, ?_, ?_, ?_, ?_⟩
    · rw [hz_eq, hz'_eq]; simp only [finSucc_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finSucc_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finSucc_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finSucc_val]; omega
  -- no high row between `a` and the own row carries a value in the interval
  have hno : ∀ t : Fin n, a < t → t < z'.1 →
      ¬ ((σ z'.1).val + 1 ≤ (σ t).val ∧ (σ t).val ≤ (σ a).val) := by
    intro t hat htz' hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have hb : (t, σ t) ∈ B := hB t
    refine hsep ⟨(t, σ t), hb, ?_, ?_, ?_, ?_⟩
    · rw [hz_eq, hz'_eq]; simp only [finSucc_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finSucc_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finSucc_val]; omega
    · rw [hz_eq, hz'_eq]; simp only [finSucc_val]; omega
  have haR : a ∈ highRows σ rstar cstar := by
    rw [mem_highRows]
    refine ⟨?_, ?_⟩
    · by_contra hcon
      have hle' : a.val ≤ rstar.val := by omega
      have he : a = rstar := Fin.ext (by omega)
      have hcs : (σ a).val = cstar.val := by rw [he, ← hc]
      omega
    · omega
  by_cases hmem : a ∈ A ∪ highUp σ rstar cstar A
  · -- the cross flag is the own flag of a row above `A`: use the own flag
    have hr'U : z'.1 ∈ highUp σ rstar cstar A := by
      refine mem_highUp.mpr ⟨mem_highRows.mpr ⟨hz'1, hz'high⟩, ?_⟩
      rcases Finset.mem_union.mp hmem with hA | hU
      · exact ⟨a, hA, by omega, hxy⟩
      · obtain ⟨-, a0, ha0A, ha0lt, ha0val⟩ := mem_highUp.mp hU
        exact ⟨a0, ha0A, by omega, by omega⟩
    have hz'R : z' ∈ highRightCells σ rstar cstar A :=
      mem_highRightCells.mpr ⟨z'.1, hr'U, hypos, by
        rw [succColCell_of_lt (σ := σ) hypos]; exact hz'_eq⟩
    have hnotd : z' ∉ highDCells σ rstar cstar := by
      intro hmemD
      obtain ⟨r, hrDH, hzeq⟩ := mem_highDCells.mp hmemD
      have hr : r = z'.1 := by
        have h := congrArg (fun p : Point n => p.1) hzeq.symm
        rw [succColCell_fst] at h
        exact h
      subst hr
      obtain ⟨-, -, s, hs, hval⟩ := mem_dHigh.mp hrDH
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
          exact Prod.ext (Fin.ext heq2) (Fin.ext hval.symm)
        exact hne hzeqz
    exact Or.inr (mem_highW.mpr ⟨Or.inr hz'R, hnotd⟩)
  · -- the cross flag is not above `A`: use the cross flag itself
    have hmem' : a ∉ A ∧ a ∉ highUp σ rstar cstar A := by
      simpa only [Finset.mem_union, not_or] using hmem
    have haL : a ∈ highLeft σ rstar cstar A := mem_highLeft.mpr ⟨haR, hmem'⟩
    have hcell : succCell σ a ∈ highLeftCells σ rstar cstar A :=
      mem_highLeftCells.mpr ⟨a, haL, by omega, rfl⟩
    have hnotd : z ∉ highDCells σ rstar cstar := by
      intro hmemD
      obtain ⟨r, hrDH, hzeq⟩ := mem_highDCells.mp hmemD
      have hr : r = z.1 := by
        have h := congrArg (fun p : Point n => p.1) hzeq.symm
        rw [succColCell_fst] at h
        exact h
      subst hr
      obtain ⟨-, -, s, hs, hval⟩ := mem_dHigh.mp hrDH
      have has : s = a := Fin.ext (by omega)
      rw [has] at hval
      rcases lt_or_eq_of_le hle with hlt | heq2
      · -- the row of `z` itself is strictly between `a` and `z'.1`
        have hzlt : z.1 < z'.1 := Fin.lt_def.mpr hlt
        have hle1 : (σ z'.1).val + 1 ≤ (σ z.1).val := by
          have hneσ : (σ z.1).val ≠ (σ z'.1).val := by
            intro h
            exact absurd (hσ (Fin.ext h)) (ne_of_lt hzlt)
          omega
        have hle2 : (σ z.1).val ≤ (σ a).val := by omega
        exact hno z.1 ha_lt hzlt ⟨hle1, hle2⟩
      · have hzeq2 : z.1 = z'.1 := Fin.ext heq2
        have hval' : (σ z'.1).val + 1 = (σ a).val := by rw [← hzeq2]; exact hval
        have hzeqz : z = z' := by
          rw [hz_eq, hz'_eq]
          exact Prod.ext hzeq2 (Fin.ext hval'.symm)
        exact hne hzeqz
    have hzL : z ∈ highLeftCells σ rstar cstar A := by
      have hsz : succCell σ a = z := by
        rw [succCell_of_lt (σ := σ) (by omega : a.val + 1 < n)]
        exact Prod.ext (by apply Fin.ext; simp [finSucc_val, ha_succ]) ha_col.symm
      rw [← hsz]
      exact hcell
    exact Or.inl (mem_highW.mpr ⟨Or.inl hzL, hnotd⟩)

lemma highW_card_le {σ : Fin n → Fin n}
    {rstar cstar : Fin n} {A : Finset (Fin n)}
    (hAsub : A ⊆ highRows σ rstar cstar)
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ a).val < (σ b).val)
    (hσ : Function.Injective σ) (hc : cstar = σ rstar) :
    (highW σ rstar cstar A).card + (dHigh σ rstar cstar).card ≤
      (highRows σ rstar cstar).card - A.card := by
  classical
  have hdisj : Disjoint (highLeftCells σ rstar cstar A) (highRightCells σ rstar cstar A) :=
    highLeftCells_disjoint_highRightCells hσ hanti
  have hsub : highDCells σ rstar cstar ⊆
      highLeftCells σ rstar cstar A ∪ highRightCells σ rstar cstar A :=
    highDCells_subset hσ hc hanti
  have hW : (highW σ rstar cstar A).card =
      (highLeftCells σ rstar cstar A).card + (highRightCells σ rstar cstar A).card -
        (dHigh σ rstar cstar).card := by
    rw [highW, Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj,
      highDCells_card]
  have hL : (highLeftCells σ rstar cstar A).card ≤ (highLeft σ rstar cstar A).card := by
    rw [highLeftCells_card]
    exact Finset.card_filter_le _ _
  have hR : (highRightCells σ rstar cstar A).card ≤ (highUp σ rstar cstar A).card := by
    rw [highRightCells_card]
    exact Finset.card_filter_le _ _
  have hdLe : (dHigh σ rstar cstar).card ≤
      (highLeftCells σ rstar cstar A).card + (highRightCells σ rstar cstar A).card := by
    rw [← highDCells_card]
    calc (highDCells σ rstar cstar).card
        ≤ (highLeftCells σ rstar cstar A ∪ highRightCells σ rstar cstar A).card :=
          Finset.card_le_card hsub
      _ = _ := Finset.card_union_of_disjoint hdisj
  have hAup : A ∪ highUp σ rstar cstar A ⊆ highRows σ rstar cstar := by
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · exact hAsub h
    · exact (mem_highUp.mp h).1
  have hAcard : (A ∪ highUp σ rstar cstar A).card =
      A.card + (highUp σ rstar cstar A).card :=
    Finset.card_union_of_disjoint (high_disjoint_A_up hanti)
  have hLcard : (highLeft σ rstar cstar A).card =
      (highRows σ rstar cstar).card - A.card - (highUp σ rstar cstar A).card := by
    rw [highLeft, Finset.card_sdiff_of_subset hAup, hAcard, Nat.sub_sub]
  have hle : (highUp σ rstar cstar A).card ≤ (highRows σ rstar cstar).card - A.card := by
    have h := Finset.card_le_card hAup
    rw [hAcard] at h
    omega
  have hupper : (highLeft σ rstar cstar A).card + (highUp σ rstar cstar A).card =
      (highRows σ rstar cstar).card - A.card := by
    rw [hLcard]
    exact Nat.sub_add_cancel hle
  calc (highW σ rstar cstar A).card + (dHigh σ rstar cstar).card
      = ((highLeftCells σ rstar cstar A).card + (highRightCells σ rstar cstar A).card -
          (dHigh σ rstar cstar).card) + (dHigh σ rstar cstar).card := by rw [hW]
    _ = (highLeftCells σ rstar cstar A).card + (highRightCells σ rstar cstar A).card :=
        Nat.sub_add_cancel hdLe
    _ ≤ (highLeft σ rstar cstar A).card + (highUp σ rstar cstar A).card := by omega
    _ = (highRows σ rstar cstar).card - A.card := hupper

/-- **The high side**: there is a cover of the high part of the lower conflict graph with
`|W| + dHigh ≤ |highRows| - |A|`, all of whose cells are lower cross or lower own flags. -/
theorem high_side {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    {rstar cstar : Fin n} (hc : cstar = σ rstar)
    {B : Finset (Point n)} (hB : ∀ r : Fin n, (r, σ r) ∈ B)
    {A : Finset (Fin n)} (hAsub : A ⊆ highRows σ rstar cstar)
    (hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ a).val < (σ b).val) :
    ∃ W : Finset (Point n),
      (∀ z ∈ W, (rstar.val < z.1.val ∧ ∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) ∨
        (rstar.val < z.1.val ∧ (σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val)) ∧
      (∀ z z' : Point n,
        rstar.val < z.1.val → (∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ s) →
        rstar.val < z'.1.val → (σ z'.1).val + 1 = z'.2.val → cstar.val < (σ z'.1).val →
        z ≠ z' → z.1.val ≤ z'.1.val →
        ¬ (∃ b : Point n, b ∈ B ∧
            min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
            min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) →
        z ∈ W ∨ z' ∈ W) ∧
      W.card + (dHigh σ rstar cstar).card ≤ (highRows σ rstar cstar).card - A.card := by
  refine ⟨highW σ rstar cstar A, ?_, ?_, highW_card_le hAsub hanti hσ hc⟩
  · intro z hz
    have hz' := mem_highW.mp hz
    rcases hz'.1 with hL | hR
    · obtain ⟨a, haL, haval, hza⟩ := mem_highLeftCells.mp hL
      have haR : a ∈ highRows σ rstar cstar := (mem_highLeft.mp haL).1
      have ha1 : rstar.val < a.val := (mem_highRows.mp haR).1
      left
      rw [hza, succCell_of_lt (σ := σ) haval]
      refine ⟨?_, a, ?_, rfl⟩
      · show rstar.val < a.val + 1
        omega
      · show a.val + 1 = a.val + 1
        rfl
    · obtain ⟨r, hrU, hrpos, hzr⟩ := mem_highRightCells.mp hR
      have hrR : r ∈ highRows σ rstar cstar := (mem_highUp.mp hrU).1
      obtain ⟨hr1, hr2⟩ := mem_highRows.mp hrR
      right
      rw [hzr, succColCell_of_lt (σ := σ) hrpos]
      refine ⟨hr1, ?_, hr2⟩
      exact finSucc_val (σ r) hrpos
  · intro z z' hz1 hzcross hz'1 hz'own hz'high hne hle hsep
    exact high_cover hσ hc hB hanti hz1 hzcross hz'1 hz'own hz'high hne hle hsep

end Submission.Obl.FoolingSlackMeet__coverBelow
