import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__partition
import Submission.Obl.FoolingSlackLD5__level_seg
import Submission.Obl.FoolingSlackLD5__quadrant
import Submission.Obl.FoolingSlackLD5__flags.Structure
set_option linter.unusedVariables false

/-!
# The eight flag families and their disjointness

`fam1 … fam8` are the eight families of inward flags of the frozen statement, as finsets of
cells (the ones whose source lies on the increasing chain `I` first, then those whose source
lies on the decreasing chain `J`).  `mem_fam1 … mem_fam8` identify membership with the
corresponding disjunct of the frozen flag predicate; `mem_family` collects them into the
statement that the union of the eight families is exactly the flag set.

The quadrant lemmas `fam*_quad` put each family in its quadrant, which is what separates the
flag set into the four quadrants; and the four disjointness lemmas `fam1_disj_fam2`,
`fam3_disj_fam4`, `fam5_disj_fam6`, `fam7_disj_fam8` say that the two families of one quadrant
never share a cell.
-/

namespace Submission.Obl.FoolingSlackLD5__flags

open Imo2025P6
open Submission.Obl.FoolingSlackLD5__boxes

variable {n : ℕ}

/-! ## The eight families -/

/-- `I`-cells with `i < k`, flag above the source. -/
def fam1 {L : ℕ} (row col : Fin L → Fin n) (k : ℕ) : Finset (Point n) :=
  ((Finset.univ.filter (fun i : Fin L => i.val < k ∧ 0 < (row i).val)).attach).image
    (fun i => (⟨(row i.1).val - 1, by have := (row i.1).isLt; omega⟩, col i.1))

/-- `I`-cells with `i < k`, flag left of the source. -/
def fam2 {L : ℕ} (row col : Fin L → Fin n) (k : ℕ) : Finset (Point n) :=
  ((Finset.univ.filter (fun i : Fin L => i.val < k ∧ 0 < (col i).val)).attach).image
    (fun i => (row i.1, ⟨(col i.1).val - 1, by have := (col i.1).isLt; omega⟩))

/-- `I`-cells with `k ≤ i`, flag below the source. -/
def fam3 {L : ℕ} (row col : Fin L → Fin n) (k : ℕ) : Finset (Point n) :=
  ((Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (row i).val + 1 < n)).attach).image
    (fun i => (⟨(row i.1).val + 1, (Finset.mem_filter.mp i.2).2.2⟩, col i.1))

/-- `I`-cells with `k ≤ i`, flag right of the source. -/
def fam4 {L : ℕ} (row col : Fin L → Fin n) (k : ℕ) : Finset (Point n) :=
  ((Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (col i).val + 1 < n)).attach).image
    (fun i => (row i.1, ⟨(col i.1).val + 1, (Finset.mem_filter.mp i.2).2.2⟩))

/-- `J`-cells with `j < m`, flag above the source. -/
def fam5 {D : ℕ} (row2 col2 : Fin D → Fin n) (m : ℕ) : Finset (Point n) :=
  ((Finset.univ.filter (fun j : Fin D => j.val < m ∧ 0 < (row2 j).val)).attach).image
    (fun j => (⟨(row2 j.1).val - 1, by have := (row2 j.1).isLt; omega⟩, col2 j.1))

/-- `J`-cells with `j < m`, flag right of the source. -/
def fam6 {D : ℕ} (row2 col2 : Fin D → Fin n) (m : ℕ) : Finset (Point n) :=
  ((Finset.univ.filter (fun j : Fin D => j.val < m ∧ (col2 j).val + 1 < n)).attach).image
    (fun j => (row2 j.1, ⟨(col2 j.1).val + 1, (Finset.mem_filter.mp j.2).2.2⟩))

/-- `J`-cells with `m ≤ j`, flag below the source. -/
def fam7 {D : ℕ} (row2 col2 : Fin D → Fin n) (m : ℕ) : Finset (Point n) :=
  ((Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (row2 j).val + 1 < n)).attach).image
    (fun j => (⟨(row2 j.1).val + 1, (Finset.mem_filter.mp j.2).2.2⟩, col2 j.1))

/-- `J`-cells with `m ≤ j`, flag left of the source. -/
def fam8 {D : ℕ} (row2 col2 : Fin D → Fin n) (m : ℕ) : Finset (Point n) :=
  ((Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ 0 < (col2 j).val)).attach).image
    (fun j => (row2 j.1, ⟨(col2 j.1).val - 1, by have := (col2 j.1).isLt; omega⟩))

/-! ## Membership in the families -/

lemma mem_fam1 {L : ℕ} {row col : Fin L → Fin n} {k : ℕ} {z : Point n} :
    z ∈ fam1 row col k ↔
      ∃ i : Fin L, i.val < k ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i := by
  constructor
  · intro hz
    rw [fam1, Finset.mem_image] at hz
    obtain ⟨i, -, hi⟩ := hz
    obtain ⟨hik, hpos⟩ := (Finset.mem_filter.mp i.2).2
    refine ⟨i.1, hik, ?_, ?_⟩
    · have h := congrArg (fun p : Point n => p.1.val) hi
      simp only [Fin.val_mk] at h
      omega
    · have h := congrArg (fun p : Point n => p.2) hi
      exact h.symm
  · rintro ⟨i, hik, h1, h2⟩
    rw [fam1, Finset.mem_image]
    have hpos : 0 < (row i).val := by omega
    refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hpos⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    have hfst : (⟨(row i).val - 1, by have := (row i).isLt; omega⟩ : Fin n) = z.1 := by
      apply Fin.ext
      show (row i).val - 1 = z.1.val
      omega
    exact Prod.ext hfst h2.symm

lemma mem_fam2 {L : ℕ} {row col : Fin L → Fin n} {k : ℕ} {z : Point n} :
    z ∈ fam2 row col k ↔
      ∃ i : Fin L, i.val < k ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val := by
  constructor
  · intro hz
    rw [fam2, Finset.mem_image] at hz
    obtain ⟨i, -, hi⟩ := hz
    obtain ⟨hik, hpos⟩ := (Finset.mem_filter.mp i.2).2
    refine ⟨i.1, hik, ?_, ?_⟩
    · have h := congrArg (fun p : Point n => p.1) hi
      exact h.symm
    · have h := congrArg (fun p : Point n => p.2.val) hi
      simp only [Fin.val_mk] at h
      omega
  · rintro ⟨i, hik, h1, h2⟩
    rw [fam2, Finset.mem_image]
    have hpos : 0 < (col i).val := by omega
    refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hpos⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    have hsnd : (⟨(col i).val - 1, by have := (col i).isLt; omega⟩ : Fin n) = z.2 := by
      apply Fin.ext
      show (col i).val - 1 = z.2.val
      omega
    exact Prod.ext h1.symm hsnd

lemma mem_fam3 {L : ℕ} {row col : Fin L → Fin n} {k : ℕ} {z : Point n} :
    z ∈ fam3 row col k ↔
      ∃ i : Fin L, k ≤ i.val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i := by
  constructor
  · intro hz
    rw [fam3, Finset.mem_image] at hz
    obtain ⟨i, -, hi⟩ := hz
    obtain ⟨hki, hlt⟩ := (Finset.mem_filter.mp i.2).2
    refine ⟨i.1, hki, ?_, ?_⟩
    · have h := congrArg (fun p : Point n => p.1.val) hi
      simp only [Fin.val_mk] at h
      omega
    · have h := congrArg (fun p : Point n => p.2) hi
      exact h.symm
  · rintro ⟨i, hki, h1, h2⟩
    rw [fam3, Finset.mem_image]
    have hlt : (row i).val + 1 < n := by
      have := z.1.isLt; omega
    refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hlt⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    have hfst : (⟨(row i).val + 1, hlt⟩ : Fin n) = z.1 := by
      apply Fin.ext
      show (row i).val + 1 = z.1.val
      omega
    exact Prod.ext hfst h2.symm

lemma mem_fam4 {L : ℕ} {row col : Fin L → Fin n} {k : ℕ} {z : Point n} :
    z ∈ fam4 row col k ↔
      ∃ i : Fin L, k ≤ i.val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val := by
  constructor
  · intro hz
    rw [fam4, Finset.mem_image] at hz
    obtain ⟨i, -, hi⟩ := hz
    obtain ⟨hki, hlt⟩ := (Finset.mem_filter.mp i.2).2
    refine ⟨i.1, hki, ?_, ?_⟩
    · have h := congrArg (fun p : Point n => p.1) hi
      exact h.symm
    · have h := congrArg (fun p : Point n => p.2.val) hi
      simp only [Fin.val_mk] at h
      omega
  · rintro ⟨i, hki, h1, h2⟩
    rw [fam4, Finset.mem_image]
    have hlt : (col i).val + 1 < n := by
      have := z.2.isLt; omega
    refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hlt⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    have hsnd : (⟨(col i).val + 1, hlt⟩ : Fin n) = z.2 := by
      apply Fin.ext
      show (col i).val + 1 = z.2.val
      omega
    exact Prod.ext h1.symm hsnd

lemma mem_fam5 {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ} {z : Point n} :
    z ∈ fam5 row2 col2 m ↔
      ∃ j : Fin D, j.val < m ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j := by
  constructor
  · intro hz
    rw [fam5, Finset.mem_image] at hz
    obtain ⟨j, -, hj⟩ := hz
    obtain ⟨hjm, hpos⟩ := (Finset.mem_filter.mp j.2).2
    refine ⟨j.1, hjm, ?_, ?_⟩
    · have h := congrArg (fun p : Point n => p.1.val) hj
      simp only [Fin.val_mk] at h
      omega
    · have h := congrArg (fun p : Point n => p.2) hj
      exact h.symm
  · rintro ⟨j, hjm, h1, h2⟩
    rw [fam5, Finset.mem_image]
    have hpos : 0 < (row2 j).val := by omega
    refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm, hpos⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    have hfst : (⟨(row2 j).val - 1, by have := (row2 j).isLt; omega⟩ : Fin n) = z.1 := by
      apply Fin.ext
      show (row2 j).val - 1 = z.1.val
      omega
    exact Prod.ext hfst h2.symm

lemma mem_fam6 {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ} {z : Point n} :
    z ∈ fam6 row2 col2 m ↔
      ∃ j : Fin D, j.val < m ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val := by
  constructor
  · intro hz
    rw [fam6, Finset.mem_image] at hz
    obtain ⟨j, -, hj⟩ := hz
    obtain ⟨hjm, hlt⟩ := (Finset.mem_filter.mp j.2).2
    refine ⟨j.1, hjm, ?_, ?_⟩
    · have h := congrArg (fun p : Point n => p.1) hj
      exact h.symm
    · have h := congrArg (fun p : Point n => p.2.val) hj
      simp only [Fin.val_mk] at h
      omega
  · rintro ⟨j, hjm, h1, h2⟩
    rw [fam6, Finset.mem_image]
    have hlt : (col2 j).val + 1 < n := by
      have := z.2.isLt; omega
    refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm, hlt⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    have hsnd : (⟨(col2 j).val + 1, hlt⟩ : Fin n) = z.2 := by
      apply Fin.ext
      show (col2 j).val + 1 = z.2.val
      omega
    exact Prod.ext h1.symm hsnd

lemma mem_fam7 {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ} {z : Point n} :
    z ∈ fam7 row2 col2 m ↔
      ∃ j : Fin D, m ≤ j.val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j := by
  constructor
  · intro hz
    rw [fam7, Finset.mem_image] at hz
    obtain ⟨j, -, hj⟩ := hz
    obtain ⟨hmj, hlt⟩ := (Finset.mem_filter.mp j.2).2
    refine ⟨j.1, hmj, ?_, ?_⟩
    · have h := congrArg (fun p : Point n => p.1.val) hj
      simp only [Fin.val_mk] at h
      omega
    · have h := congrArg (fun p : Point n => p.2) hj
      exact h.symm
  · rintro ⟨j, hmj, h1, h2⟩
    rw [fam7, Finset.mem_image]
    have hlt : (row2 j).val + 1 < n := by
      have := z.1.isLt; omega
    refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj, hlt⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    have hfst : (⟨(row2 j).val + 1, hlt⟩ : Fin n) = z.1 := by
      apply Fin.ext
      show (row2 j).val + 1 = z.1.val
      omega
    exact Prod.ext hfst h2.symm

lemma mem_fam8 {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ} {z : Point n} :
    z ∈ fam8 row2 col2 m ↔
      ∃ j : Fin D, m ≤ j.val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val := by
  constructor
  · intro hz
    rw [fam8, Finset.mem_image] at hz
    obtain ⟨j, -, hj⟩ := hz
    obtain ⟨hmj, hpos⟩ := (Finset.mem_filter.mp j.2).2
    refine ⟨j.1, hmj, ?_, ?_⟩
    · have h := congrArg (fun p : Point n => p.1) hj
      exact h.symm
    · have h := congrArg (fun p : Point n => p.2.val) hj
      simp only [Fin.val_mk] at h
      omega
  · rintro ⟨j, hmj, h1, h2⟩
    rw [fam8, Finset.mem_image]
    have hpos : 0 < (col2 j).val := by omega
    refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj, hpos⟩⟩,
      Finset.mem_attach _ _, ?_⟩
    have hsnd : (⟨(col2 j).val - 1, by have := (col2 j).isLt; omega⟩ : Fin n) = z.2 := by
      apply Fin.ext
      show (col2 j).val - 1 = z.2.val
      omega
    exact Prod.ext h1.symm hsnd

/-- The frozen flag predicate. -/
def FlagPred {L D : ℕ} (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n)
    (k m : ℕ) (z : Point n) : Prop :=
  (∃ i : Fin L, i.val < k ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) ∨
  (∃ i : Fin L, i.val < k ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) ∨
  (∃ i : Fin L, k ≤ i.val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) ∨
  (∃ i : Fin L, k ≤ i.val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) ∨
  (∃ j : Fin D, j.val < m ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) ∨
  (∃ j : Fin D, j.val < m ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) ∨
  (∃ j : Fin D, m ≤ j.val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) ∨
  (∃ j : Fin D, m ≤ j.val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val)

/-- The union of the eight families. -/
def family (c : Ctx n) (q : Quad c) : Finset (Point n) :=
  fam1 c.row c.col q.k ∪ (fam2 c.row c.col q.k ∪ (fam3 c.row c.col q.k ∪
  (fam4 c.row c.col q.k ∪ (fam5 c.row2 c.col2 q.m ∪ (fam6 c.row2 c.col2 q.m ∪
  (fam7 c.row2 c.col2 q.m ∪ fam8 c.row2 c.col2 q.m))))))

lemma mem_family (c : Ctx n) (q : Quad c) (z : Point n) :
    z ∈ family c q ↔ FlagPred c.row c.col c.row2 c.col2 q.k q.m z := by
  simp only [family, FlagPred, Finset.mem_union, mem_fam1, mem_fam2, mem_fam3, mem_fam4,
    mem_fam5, mem_fam6, mem_fam7, mem_fam8]

lemma FlagPred.of_d1 {L D : ℕ} {row : Fin L → Fin n} {col : Fin L → Fin n}
    {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {k m : ℕ} {z : Point n}
    (h : ∃ i : Fin L, i.val < k ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) :
    FlagPred row col row2 col2 k m z := Or.inl h

lemma FlagPred.of_d2 {L D : ℕ} {row : Fin L → Fin n} {col : Fin L → Fin n}
    {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {k m : ℕ} {z : Point n}
    (h : ∃ i : Fin L, i.val < k ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) :
    FlagPred row col row2 col2 k m z := Or.inr (Or.inl h)

lemma FlagPred.of_d3 {L D : ℕ} {row : Fin L → Fin n} {col : Fin L → Fin n}
    {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {k m : ℕ} {z : Point n}
    (h : ∃ i : Fin L, k ≤ i.val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) :
    FlagPred row col row2 col2 k m z := Or.inr (Or.inr (Or.inl h))

lemma FlagPred.of_d4 {L D : ℕ} {row : Fin L → Fin n} {col : Fin L → Fin n}
    {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {k m : ℕ} {z : Point n}
    (h : ∃ i : Fin L, k ≤ i.val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) :
    FlagPred row col row2 col2 k m z := Or.inr (Or.inr (Or.inr (Or.inl h)))

lemma FlagPred.of_d5 {L D : ℕ} {row : Fin L → Fin n} {col : Fin L → Fin n}
    {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {k m : ℕ} {z : Point n}
    (h : ∃ j : Fin D, j.val < m ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) :
    FlagPred row col row2 col2 k m z := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

lemma FlagPred.of_d6 {L D : ℕ} {row : Fin L → Fin n} {col : Fin L → Fin n}
    {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {k m : ℕ} {z : Point n}
    (h : ∃ j : Fin D, j.val < m ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) :
    FlagPred row col row2 col2 k m z :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

lemma FlagPred.of_d7 {L D : ℕ} {row : Fin L → Fin n} {col : Fin L → Fin n}
    {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {k m : ℕ} {z : Point n}
    (h : ∃ j : Fin D, m ≤ j.val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) :
    FlagPred row col row2 col2 k m z :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

lemma FlagPred.of_d8 {L D : ℕ} {row : Fin L → Fin n} {col : Fin L → Fin n}
    {row2 : Fin D → Fin n} {col2 : Fin D → Fin n} {k m : ℕ} {z : Point n}
    (h : ∃ j : Fin D, m ≤ j.val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val) :
    FlagPred row col row2 col2 k m z :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-! ## The flag set in each quadrant -/


/-! ## The quadrant of each family -/

lemma fam1_quad (c : Ctx n) (q : Quad c) {z : Point n}
    (hz : z ∈ fam1 c.row c.col q.k) : z.1.val < q.u ∧ z.2.val < q.v := by
  obtain ⟨i, hik, h1, h2⟩ := mem_fam1.mp hz
  have hrow := (row_lt_u_iff c q i).mp hik
  have hcol := (col_lt_v_iff c q i).mp hik
  constructor
  · omega
  · rw [h2]; exact hcol

lemma fam2_quad (c : Ctx n) (q : Quad c) {z : Point n}
    (hz : z ∈ fam2 c.row c.col q.k) : z.1.val < q.u ∧ z.2.val < q.v := by
  obtain ⟨i, hik, h1, h2⟩ := mem_fam2.mp hz
  have hrow := (row_lt_u_iff c q i).mp hik
  have hcol := (col_lt_v_iff c q i).mp hik
  constructor
  · rw [h1]; exact hrow
  · omega

lemma fam3_quad (c : Ctx n) (q : Quad c) {z : Point n}
    (hz : z ∈ fam3 c.row c.col q.k) : q.u ≤ z.1.val ∧ q.v ≤ z.2.val := by
  obtain ⟨i, hik, h1, h2⟩ := mem_fam3.mp hz
  have hrow : q.u ≤ (c.row i).val := by
    have h : ¬ i.val < q.k := by omega
    have h' : ¬ (c.row i).val < q.u := fun hlt => h ((row_lt_u_iff c q i).mpr hlt)
    omega
  have hcol : q.v ≤ (c.col i).val := by
    have h : ¬ i.val < q.k := by omega
    have h' : ¬ (c.col i).val < q.v := fun hlt => h ((col_lt_v_iff c q i).mpr hlt)
    omega
  constructor
  · omega
  · rw [h2]; exact hcol

lemma fam4_quad (c : Ctx n) (q : Quad c) {z : Point n}
    (hz : z ∈ fam4 c.row c.col q.k) : q.u ≤ z.1.val ∧ q.v ≤ z.2.val := by
  obtain ⟨i, hik, h1, h2⟩ := mem_fam4.mp hz
  have hrow : q.u ≤ (c.row i).val := by
    have h : ¬ i.val < q.k := by omega
    have h' : ¬ (c.row i).val < q.u := fun hlt => h ((row_lt_u_iff c q i).mpr hlt)
    omega
  have hcol : q.v ≤ (c.col i).val := by
    have h : ¬ i.val < q.k := by omega
    have h' : ¬ (c.col i).val < q.v := fun hlt => h ((col_lt_v_iff c q i).mpr hlt)
    omega
  constructor
  · rw [h1]; exact hrow
  · omega

lemma fam5_quad (c : Ctx n) (q : Quad c) {z : Point n}
    (hz : z ∈ fam5 c.row2 c.col2 q.m) : z.1.val < q.u ∧ q.v ≤ z.2.val := by
  obtain ⟨j, hjm, h1, h2⟩ := mem_fam5.mp hz
  have hrow := (row2_lt_u_iff c q j).mp hjm
  have hcol := (col2_ge_v_iff c q j).mp hjm
  constructor
  · omega
  · rw [h2]; exact hcol

lemma fam6_quad (c : Ctx n) (q : Quad c) {z : Point n}
    (hz : z ∈ fam6 c.row2 c.col2 q.m) : z.1.val < q.u ∧ q.v ≤ z.2.val := by
  obtain ⟨j, hjm, h1, h2⟩ := mem_fam6.mp hz
  have hrow := (row2_lt_u_iff c q j).mp hjm
  have hcol := (col2_ge_v_iff c q j).mp hjm
  constructor
  · rw [h1]; exact hrow
  · omega

lemma fam7_quad (c : Ctx n) (q : Quad c) {z : Point n}
    (hz : z ∈ fam7 c.row2 c.col2 q.m) : q.u ≤ z.1.val ∧ z.2.val < q.v := by
  obtain ⟨j, hmj, h1, h2⟩ := mem_fam7.mp hz
  have hrow : q.u ≤ (c.row2 j).val := by
    have h : ¬ j.val < q.m := by omega
    have h' : ¬ (c.row2 j).val < q.u := fun hlt => h ((row2_lt_u_iff c q j).mpr hlt)
    omega
  have hcol : (c.col2 j).val < q.v := by
    have h : ¬ j.val < q.m := by omega
    have h' : ¬ q.v ≤ (c.col2 j).val := fun hle => h ((col2_ge_v_iff c q j).mpr hle)
    omega
  constructor
  · omega
  · rw [h2]; exact hcol

lemma fam8_quad (c : Ctx n) (q : Quad c) {z : Point n}
    (hz : z ∈ fam8 c.row2 c.col2 q.m) : q.u ≤ z.1.val ∧ z.2.val < q.v := by
  obtain ⟨j, hmj, h1, h2⟩ := mem_fam8.mp hz
  have hrow : q.u ≤ (c.row2 j).val := by
    have h : ¬ j.val < q.m := by omega
    have h' : ¬ (c.row2 j).val < q.u := fun hlt => h ((row2_lt_u_iff c q j).mpr hlt)
    omega
  have hcol : (c.col2 j).val < q.v := by
    have h : ¬ j.val < q.m := by omega
    have h' : ¬ q.v ≤ (c.col2 j).val := fun hle => h ((col2_ge_v_iff c q j).mpr hle)
    omega
  constructor
  · rw [h1]; exact hrow
  · omega

/-! ## The two families of one quadrant are disjoint -/

lemma fam1_disj_fam2 (c : Ctx n) (q : Quad c) :
    Disjoint (fam1 c.row c.col q.k) (fam2 c.row c.col q.k) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨i, hik, hz1, hz2⟩ := mem_fam1.mp h1
  obtain ⟨i', hik', hz1', hz2'⟩ := mem_fam2.mp h2
  have hrowlt : (c.row i').val < (c.row i).val := by
    have h : (c.row i').val = z.1.val := (congrArg Fin.val hz1').symm
    omega
  have hri : i' < i := by
    by_contra hnot
    push_neg at hnot
    have hle := le_val_of_le c.hIrow hnot
    omega
  have hcollt : (c.col i).val < (c.col i').val := by
    have h : (c.col i).val = z.2.val := (congrArg Fin.val hz2).symm
    omega
  have hci : i < i' := by
    by_contra hnot
    push_neg at hnot
    have hle := le_val_of_le c.hIcol hnot
    omega
  omega

lemma fam3_disj_fam4 (c : Ctx n) (q : Quad c) :
    Disjoint (fam3 c.row c.col q.k) (fam4 c.row c.col q.k) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨i, hik, hz1, hz2⟩ := mem_fam3.mp h1
  obtain ⟨i', hik', hz1', hz2'⟩ := mem_fam4.mp h2
  have hrowlt : (c.row i).val < (c.row i').val := by
    have h : z.1.val = (c.row i').val := congrArg Fin.val hz1'
    omega
  have hii : i < i' := by
    by_contra hnot
    push_neg at hnot
    have hle := le_val_of_le c.hIrow hnot
    omega
  have hcollt : (c.col i').val < (c.col i).val := by
    have h : (c.col i).val = z.2.val := (congrArg Fin.val hz2).symm
    omega
  have hi'i : i' < i := by
    by_contra hnot
    push_neg at hnot
    have hle := le_val_of_le c.hIcol hnot
    omega
  omega

lemma fam5_disj_fam6 (c : Ctx n) (q : Quad c) :
    Disjoint (fam5 c.row2 c.col2 q.m) (fam6 c.row2 c.col2 q.m) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨j, hjm, hz1, hz2⟩ := mem_fam5.mp h1
  obtain ⟨j', hjm', hz1', hz2'⟩ := mem_fam6.mp h2
  have hrowlt : (c.row2 j').val < (c.row2 j).val := by
    have h : (c.row2 j').val = z.1.val := (congrArg Fin.val hz1').symm
    omega
  have hjj : j' < j := by
    by_contra hnot
    push_neg at hnot
    have hle := le_val_of_le c.hJrow hnot
    omega
  have hcollt : (c.col2 j').val < (c.col2 j).val := by
    have h : (c.col2 j).val = z.2.val := (congrArg Fin.val hz2).symm
    omega
  have hjj' : j < j' := by
    by_contra hnot
    push_neg at hnot
    have hle := le_val_of_le_anti c.hJcol hnot
    omega
  omega

lemma fam7_disj_fam8 (c : Ctx n) (q : Quad c) :
    Disjoint (fam7 c.row2 c.col2 q.m) (fam8 c.row2 c.col2 q.m) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  obtain ⟨j, hmj, hz1, hz2⟩ := mem_fam7.mp h1
  obtain ⟨j', hmj', hz1', hz2'⟩ := mem_fam8.mp h2
  have hrowlt : (c.row2 j).val < (c.row2 j').val := by
    have h : z.1.val = (c.row2 j').val := congrArg Fin.val hz1'
    omega
  have hjj : j < j' := by
    by_contra hnot
    push_neg at hnot
    have hle := le_val_of_le c.hJrow hnot
    omega
  have hcollt : (c.col2 j).val < (c.col2 j').val := by
    have h : (c.col2 j).val = z.2.val := (congrArg Fin.val hz2).symm
    omega
  have hj'j : j' < j := by
    by_contra hnot
    push_neg at hnot
    have hle := le_val_of_le_anti c.hJcol hnot
    omega
  omega

lemma filter_NW (c : Ctx n) (q : Quad c) (S : Finset (Point n))
    (hS : ∀ z : Point n, z ∈ S ↔ FlagPred c.row c.col c.row2 c.col2 q.k q.m z) :
    S.filter (fun z : Point n => z.1.val < q.u ∧ z.2.val < q.v) =
      fam1 c.row c.col q.k ∪ fam2 c.row c.col q.k := by
  ext z
  simp only [Finset.mem_filter, hS z, Finset.mem_union, mem_fam1, mem_fam2, FlagPred]
  constructor
  · rintro ⟨hF, h1, h2⟩
    rcases hF with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; have := (fam3_quad c q (mem_fam3.mpr h)).1; omega
    · exfalso; have := (fam4_quad c q (mem_fam4.mpr h)).1; omega
    · exfalso; have := (fam5_quad c q (mem_fam5.mpr h)).2; omega
    · exfalso; have := (fam6_quad c q (mem_fam6.mpr h)).2; omega
    · exfalso; have := (fam7_quad c q (mem_fam7.mpr h)).1; omega
    · exfalso; have := (fam8_quad c q (mem_fam8.mpr h)).1; omega
  · rintro (h | h)
    · have hz := mem_fam1.mpr h
      obtain ⟨h1, h2⟩ := fam1_quad c q hz
      exact ⟨FlagPred.of_d1 h, h1, h2⟩
    · have hz := mem_fam2.mpr h
      obtain ⟨h1, h2⟩ := fam2_quad c q hz
      exact ⟨FlagPred.of_d2 h, h1, h2⟩

lemma filter_NE (c : Ctx n) (q : Quad c) (S : Finset (Point n))
    (hS : ∀ z : Point n, z ∈ S ↔ FlagPred c.row c.col c.row2 c.col2 q.k q.m z) :
    S.filter (fun z : Point n => z.1.val < q.u ∧ ¬ z.2.val < q.v) =
      fam5 c.row2 c.col2 q.m ∪ fam6 c.row2 c.col2 q.m := by
  ext z
  simp only [Finset.mem_filter, hS z, Finset.mem_union, mem_fam5, mem_fam6, FlagPred]
  constructor
  · rintro ⟨hF, h1, h2⟩
    rcases hF with h | h | h | h | h | h | h | h
    · exfalso; have := (fam1_quad c q (mem_fam1.mpr h)).2; omega
    · exfalso; have := (fam2_quad c q (mem_fam2.mpr h)).2; omega
    · exfalso; have := (fam3_quad c q (mem_fam3.mpr h)).1; omega
    · exfalso; have := (fam4_quad c q (mem_fam4.mpr h)).1; omega
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; have := (fam7_quad c q (mem_fam7.mpr h)).1; omega
    · exfalso; have := (fam8_quad c q (mem_fam8.mpr h)).1; omega
  · rintro (h | h)
    · have hz := mem_fam5.mpr h
      obtain ⟨h1, h2⟩ := fam5_quad c q hz
      refine ⟨FlagPred.of_d5 h, h1, ?_⟩
      omega
    · have hz := mem_fam6.mpr h
      obtain ⟨h1, h2⟩ := fam6_quad c q hz
      refine ⟨FlagPred.of_d6 h, h1, ?_⟩
      omega

lemma filter_SE (c : Ctx n) (q : Quad c) (S : Finset (Point n))
    (hS : ∀ z : Point n, z ∈ S ↔ FlagPred c.row c.col c.row2 c.col2 q.k q.m z) :
    S.filter (fun z : Point n => ¬ z.1.val < q.u ∧ ¬ z.2.val < q.v) =
      fam3 c.row c.col q.k ∪ fam4 c.row c.col q.k := by
  ext z
  simp only [Finset.mem_filter, hS z, Finset.mem_union, mem_fam3, mem_fam4, FlagPred]
  constructor
  · rintro ⟨hF, h1, h2⟩
    rcases hF with h | h | h | h | h | h | h | h
    · exfalso; have := (fam1_quad c q (mem_fam1.mpr h)).1; omega
    · exfalso; have := (fam2_quad c q (mem_fam2.mpr h)).1; omega
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; have := (fam5_quad c q (mem_fam5.mpr h)).1; omega
    · exfalso; have := (fam6_quad c q (mem_fam6.mpr h)).1; omega
    · exfalso; have := (fam7_quad c q (mem_fam7.mpr h)).2; omega
    · exfalso; have := (fam8_quad c q (mem_fam8.mpr h)).2; omega
  · rintro (h | h)
    · have hz := mem_fam3.mpr h
      obtain ⟨h1, h2⟩ := fam3_quad c q hz
      exact ⟨FlagPred.of_d3 h, by omega, by omega⟩
    · have hz := mem_fam4.mpr h
      obtain ⟨h1, h2⟩ := fam4_quad c q hz
      exact ⟨FlagPred.of_d4 h, by omega, by omega⟩

lemma filter_SW (c : Ctx n) (q : Quad c) (S : Finset (Point n))
    (hS : ∀ z : Point n, z ∈ S ↔ FlagPred c.row c.col c.row2 c.col2 q.k q.m z) :
    S.filter (fun z : Point n => ¬ z.1.val < q.u ∧ z.2.val < q.v) =
      fam7 c.row2 c.col2 q.m ∪ fam8 c.row2 c.col2 q.m := by
  ext z
  simp only [Finset.mem_filter, hS z, Finset.mem_union, mem_fam7, mem_fam8, FlagPred]
  constructor
  · rintro ⟨hF, h1, h2⟩
    rcases hF with h | h | h | h | h | h | h | h
    · exfalso; have := (fam1_quad c q (mem_fam1.mpr h)).1; omega
    · exfalso; have := (fam2_quad c q (mem_fam2.mpr h)).1; omega
    · exfalso; have := (fam3_quad c q (mem_fam3.mpr h)).2; omega
    · exfalso; have := (fam4_quad c q (mem_fam4.mpr h)).2; omega
    · exfalso; have := (fam5_quad c q (mem_fam5.mpr h)).2; omega
    · exfalso; have := (fam6_quad c q (mem_fam6.mpr h)).2; omega
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · have hz := mem_fam7.mpr h
      obtain ⟨h1, h2⟩ := fam7_quad c q hz
      exact ⟨FlagPred.of_d7 h, by omega, h2⟩
    · have hz := mem_fam8.mpr h
      obtain ⟨h1, h2⟩ := fam8_quad c q hz
      exact ⟨FlagPred.of_d8 h, by omega, h2⟩


/-! ## The candidate flags that fall off the board -/

/-- `I`-cells with `i < k` in row `0` (their up flag falls off the board). -/
def dTopI (c : Ctx n) (q : Quad c) : Finset (Fin c.L) :=
  Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ (c.row i).val = 0)

/-- `I`-cells with `i < k` in column `0` (their left flag falls off the board). -/
def dLeftI (c : Ctx n) (q : Quad c) : Finset (Fin c.L) :=
  Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ (c.col i).val = 0)

/-- `I`-cells with `k ≤ i` in the last row (their down flag falls off the board). -/
def dBotI (c : Ctx n) (q : Quad c) : Finset (Fin c.L) :=
  Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.row i).val = n - 1)

/-- `I`-cells with `k ≤ i` in the last column (their right flag falls off the board). -/
def dRightI (c : Ctx n) (q : Quad c) : Finset (Fin c.L) :=
  Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.col i).val = n - 1)

/-- `J`-cells with `j < m` in row `0` (their up flag falls off the board). -/
def dTopJ (c : Ctx n) (q : Quad c) : Finset (Fin c.D) :=
  Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ (c.row2 j).val = 0)

/-- `J`-cells with `j < m` in the last column (their right flag falls off the board). -/
def dRightJ (c : Ctx n) (q : Quad c) : Finset (Fin c.D) :=
  Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ (c.col2 j).val = n - 1)

/-- `J`-cells with `m ≤ j` in the last row (their down flag falls off the board). -/
def dBotJ (c : Ctx n) (q : Quad c) : Finset (Fin c.D) :=
  Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ (c.row2 j).val = n - 1)

/-- `J`-cells with `m ≤ j` in column `0` (their left flag falls off the board). -/
def dLeftJ (c : Ctx n) (q : Quad c) : Finset (Fin c.D) :=
  Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ (c.col2 j).val = 0)

/-! ## Splitting a filter into "positive" and "zero" parts -/

lemma filter_card_pos_split {M : ℕ} {s : Finset (Fin M)} (f : Fin M → ℕ) :
    (s.filter (fun i => 0 < f i)).card + (s.filter (fun i => f i = 0)).card = s.card := by
  have h := Finset.card_filter_add_card_filter_not (s := s) (p := fun i => 0 < f i)
  have e : s.filter (fun i => f i = 0) = s.filter (fun i => ¬ 0 < f i) := by
    apply Finset.filter_congr
    intro i _
    omega
  rw [e]
  exact h

lemma filter_card_last_split {M : ℕ} {s : Finset (Fin M)} (f : Fin M → ℕ)
    (hf : ∀ i, f i < n) :
    (s.filter (fun i => f i + 1 < n)).card + (s.filter (fun i => f i = n - 1)).card = s.card := by
  have h := Finset.card_filter_add_card_filter_not (s := s) (p := fun i => f i + 1 < n)
  have e : s.filter (fun i => f i = n - 1) = s.filter (fun i => ¬ f i + 1 < n) := by
    apply Finset.filter_congr
    intro i _
    have := hf i
    omega
  rw [e]
  exact h

/-! ## The cardinality of each family -/

lemma card_fam1 (c : Ctx n) (q : Quad c) :
    (fam1 c.row c.col q.k).card = q.k - (dTopI c q).card := by
  have hinj : Set.InjOn
      (fun i : ↥(Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ 0 < (c.row i).val)) =>
        ((⟨(c.row i.1).val - 1, by have := (c.row i.1).isLt; omega⟩ : Fin n), c.col i.1))
      ↑(Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ 0 < (c.row i).val)).attach := by
    intro a _ b _ hab
    have hcol : c.col a.1 = c.col b.1 := congrArg Prod.snd hab
    exact Subtype.ext (col_injective c hcol)
  have hcard : (fam1 c.row c.col q.k).card =
      (Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ 0 < (c.row i).val)).card := by
    rw [fam1]
    simpa using Finset.card_image_of_injOn hinj
  have hsplit := filter_card_pos_split
    (s := Finset.univ.filter (fun i : Fin c.L => i.val < q.k)) (f := fun i => (c.row i).val)
  have e1 : (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).filter
      (fun i => 0 < (c.row i).val) =
      Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ 0 < (c.row i).val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).filter
      (fun i => (c.row i).val = 0) = dTopI c q := by
    ext i; simp only [dTopI, Finset.mem_filter, Finset.mem_univ, true_and]
  have e3 : (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).card = q.k :=
    card_filter_val_lt c.L q.k (k_le_L c q)
  rw [e1, e2, e3] at hsplit
  omega

lemma card_fam2 (c : Ctx n) (q : Quad c) :
    (fam2 c.row c.col q.k).card = q.k - (dLeftI c q).card := by
  have hinj : Set.InjOn
      (fun i : ↥(Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ 0 < (c.col i).val)) =>
        (c.row i.1, (⟨(c.col i.1).val - 1, by have := (c.col i.1).isLt; omega⟩ : Fin n)))
      ↑(Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ 0 < (c.col i).val)).attach := by
    intro a _ b _ hab
    have hrow : c.row a.1 = c.row b.1 := congrArg Prod.fst hab
    exact Subtype.ext (row_injective c hrow)
  have hcard : (fam2 c.row c.col q.k).card =
      (Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ 0 < (c.col i).val)).card := by
    rw [fam2]
    simpa using Finset.card_image_of_injOn hinj
  have hsplit := filter_card_pos_split
    (s := Finset.univ.filter (fun i : Fin c.L => i.val < q.k)) (f := fun i => (c.col i).val)
  have e1 : (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).filter
      (fun i => 0 < (c.col i).val) =
      Finset.univ.filter (fun i : Fin c.L => i.val < q.k ∧ 0 < (c.col i).val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).filter
      (fun i => (c.col i).val = 0) = dLeftI c q := by
    ext i; simp only [dLeftI, Finset.mem_filter, Finset.mem_univ, true_and]
  have e3 : (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).card = q.k :=
    card_filter_val_lt c.L q.k (k_le_L c q)
  rw [e1, e2, e3] at hsplit
  omega

lemma card_fam3 (c : Ctx n) (q : Quad c) :
    (fam3 c.row c.col q.k).card = (c.L - q.k) - (dBotI c q).card := by
  have hinj : Set.InjOn
      (fun i : ↥(Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.row i).val + 1 < n)) =>
        ((⟨(c.row i.1).val + 1, (Finset.mem_filter.mp i.2).2.2⟩ : Fin n), c.col i.1))
      ↑(Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.row i).val + 1 < n)).attach := by
    intro a _ b _ hab
    have hcol : c.col a.1 = c.col b.1 := congrArg Prod.snd hab
    exact Subtype.ext (col_injective c hcol)
  have hcard : (fam3 c.row c.col q.k).card =
      (Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.row i).val + 1 < n)).card := by
    rw [fam3]
    simpa using Finset.card_image_of_injOn hinj
  have hsplit := filter_card_last_split
    (s := Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val)) (f := fun i => (c.row i).val)
    (fun i => (c.row i).isLt)
  have e1 : (Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val)).filter
      (fun i => (c.row i).val + 1 < n) =
      Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.row i).val + 1 < n) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : (Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val)).filter
      (fun i => (c.row i).val = n - 1) = dBotI c q := by
    ext i; simp only [dBotI, Finset.mem_filter, Finset.mem_univ, true_and]
  have e3 : (Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val)).card = c.L - q.k :=
    card_filter_val_le c.L q.k (k_le_L c q)
  rw [e1, e2, e3] at hsplit
  omega

lemma card_fam4 (c : Ctx n) (q : Quad c) :
    (fam4 c.row c.col q.k).card = (c.L - q.k) - (dRightI c q).card := by
  have hinj : Set.InjOn
      (fun i : ↥(Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.col i).val + 1 < n)) =>
        (c.row i.1, (⟨(c.col i.1).val + 1, (Finset.mem_filter.mp i.2).2.2⟩ : Fin n)))
      ↑(Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.col i).val + 1 < n)).attach := by
    intro a _ b _ hab
    have hrow : c.row a.1 = c.row b.1 := congrArg Prod.fst hab
    exact Subtype.ext (row_injective c hrow)
  have hcard : (fam4 c.row c.col q.k).card =
      (Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.col i).val + 1 < n)).card := by
    rw [fam4]
    simpa using Finset.card_image_of_injOn hinj
  have hsplit := filter_card_last_split
    (s := Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val)) (f := fun i => (c.col i).val)
    (fun i => (c.col i).isLt)
  have e1 : (Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val)).filter
      (fun i => (c.col i).val + 1 < n) =
      Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val ∧ (c.col i).val + 1 < n) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : (Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val)).filter
      (fun i => (c.col i).val = n - 1) = dRightI c q := by
    ext i; simp only [dRightI, Finset.mem_filter, Finset.mem_univ, true_and]
  have e3 : (Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val)).card = c.L - q.k :=
    card_filter_val_le c.L q.k (k_le_L c q)
  rw [e1, e2, e3] at hsplit
  omega

lemma card_fam5 (c : Ctx n) (q : Quad c) :
    (fam5 c.row2 c.col2 q.m).card = q.m - (dTopJ c q).card := by
  have hinj : Set.InjOn
      (fun j : ↥(Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ 0 < (c.row2 j).val)) =>
        ((⟨(c.row2 j.1).val - 1, by have := (c.row2 j.1).isLt; omega⟩ : Fin n), c.col2 j.1))
      ↑(Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ 0 < (c.row2 j).val)).attach := by
    intro a _ b _ hab
    have hcol : c.col2 a.1 = c.col2 b.1 := congrArg Prod.snd hab
    exact Subtype.ext (col2_injective c hcol)
  have hcard : (fam5 c.row2 c.col2 q.m).card =
      (Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ 0 < (c.row2 j).val)).card := by
    rw [fam5]
    simpa using Finset.card_image_of_injOn hinj
  have hsplit := filter_card_pos_split
    (s := Finset.univ.filter (fun j : Fin c.D => j.val < q.m)) (f := fun j => (c.row2 j).val)
  have e1 : (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).filter
      (fun j => 0 < (c.row2 j).val) =
      Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ 0 < (c.row2 j).val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).filter
      (fun j => (c.row2 j).val = 0) = dTopJ c q := by
    ext j; simp only [dTopJ, Finset.mem_filter, Finset.mem_univ, true_and]
  have e3 : (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).card = q.m :=
    card_filter_val_lt c.D q.m (m_le_D c q)
  rw [e1, e2, e3] at hsplit
  omega

lemma card_fam6 (c : Ctx n) (q : Quad c) :
    (fam6 c.row2 c.col2 q.m).card = q.m - (dRightJ c q).card := by
  have hinj : Set.InjOn
      (fun j : ↥(Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ (c.col2 j).val + 1 < n)) =>
        (c.row2 j.1, (⟨(c.col2 j.1).val + 1, (Finset.mem_filter.mp j.2).2.2⟩ : Fin n)))
      ↑(Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ (c.col2 j).val + 1 < n)).attach := by
    intro a _ b _ hab
    have hrow : c.row2 a.1 = c.row2 b.1 := congrArg Prod.fst hab
    exact Subtype.ext (row2_injective c hrow)
  have hcard : (fam6 c.row2 c.col2 q.m).card =
      (Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ (c.col2 j).val + 1 < n)).card := by
    rw [fam6]
    simpa using Finset.card_image_of_injOn hinj
  have hsplit := filter_card_last_split
    (s := Finset.univ.filter (fun j : Fin c.D => j.val < q.m)) (f := fun j => (c.col2 j).val)
    (fun j => (c.col2 j).isLt)
  have e1 : (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).filter
      (fun j => (c.col2 j).val + 1 < n) =
      Finset.univ.filter (fun j : Fin c.D => j.val < q.m ∧ (c.col2 j).val + 1 < n) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).filter
      (fun j => (c.col2 j).val = n - 1) = dRightJ c q := by
    ext j; simp only [dRightJ, Finset.mem_filter, Finset.mem_univ, true_and]
  have e3 : (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).card = q.m :=
    card_filter_val_lt c.D q.m (m_le_D c q)
  rw [e1, e2, e3] at hsplit
  omega

lemma card_fam7 (c : Ctx n) (q : Quad c) :
    (fam7 c.row2 c.col2 q.m).card = (c.D - q.m) - (dBotJ c q).card := by
  have hinj : Set.InjOn
      (fun j : ↥(Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ (c.row2 j).val + 1 < n)) =>
        ((⟨(c.row2 j.1).val + 1, (Finset.mem_filter.mp j.2).2.2⟩ : Fin n), c.col2 j.1))
      ↑(Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ (c.row2 j).val + 1 < n)).attach := by
    intro a _ b _ hab
    have hcol : c.col2 a.1 = c.col2 b.1 := congrArg Prod.snd hab
    exact Subtype.ext (col2_injective c hcol)
  have hcard : (fam7 c.row2 c.col2 q.m).card =
      (Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ (c.row2 j).val + 1 < n)).card := by
    rw [fam7]
    simpa using Finset.card_image_of_injOn hinj
  have hsplit := filter_card_last_split
    (s := Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val)) (f := fun j => (c.row2 j).val)
    (fun j => (c.row2 j).isLt)
  have e1 : (Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val)).filter
      (fun j => (c.row2 j).val + 1 < n) =
      Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ (c.row2 j).val + 1 < n) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : (Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val)).filter
      (fun j => (c.row2 j).val = n - 1) = dBotJ c q := by
    ext j; simp only [dBotJ, Finset.mem_filter, Finset.mem_univ, true_and]
  have e3 : (Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val)).card = c.D - q.m :=
    card_filter_val_le c.D q.m (m_le_D c q)
  rw [e1, e2, e3] at hsplit
  omega

lemma card_fam8 (c : Ctx n) (q : Quad c) :
    (fam8 c.row2 c.col2 q.m).card = (c.D - q.m) - (dLeftJ c q).card := by
  have hinj : Set.InjOn
      (fun j : ↥(Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ 0 < (c.col2 j).val)) =>
        (c.row2 j.1, (⟨(c.col2 j.1).val - 1, by have := (c.col2 j.1).isLt; omega⟩ : Fin n)))
      ↑(Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ 0 < (c.col2 j).val)).attach := by
    intro a _ b _ hab
    have hrow : c.row2 a.1 = c.row2 b.1 := congrArg Prod.fst hab
    exact Subtype.ext (row2_injective c hrow)
  have hcard : (fam8 c.row2 c.col2 q.m).card =
      (Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ 0 < (c.col2 j).val)).card := by
    rw [fam8]
    simpa using Finset.card_image_of_injOn hinj
  have hsplit := filter_card_pos_split
    (s := Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val)) (f := fun j => (c.col2 j).val)
  have e1 : (Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val)).filter
      (fun j => 0 < (c.col2 j).val) =
      Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val ∧ 0 < (c.col2 j).val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have e2 : (Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val)).filter
      (fun j => (c.col2 j).val = 0) = dLeftJ c q := by
    ext j; simp only [dLeftJ, Finset.mem_filter, Finset.mem_univ, true_and]
  have e3 : (Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val)).card = c.D - q.m :=
    card_filter_val_le c.D q.m (m_le_D c q)
  rw [e1, e2, e3] at hsplit
  omega


/-! ## The four sides contribute exactly one lost flag each -/

lemma dropTop (c : Ctx n) (q : Quad c) (hu1 : 1 ≤ q.u) :
    (dTopI c q).card + (dTopJ c q).card = 1 := by
  have hn9 : 9 ≤ n := c.hn
  have hIle : (dTopI c q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [dTopI, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hrow : (c.row a).val = (c.row b).val := by omega
    have hcells : (c.row a, c.col a) = (c.row b, c.col b) :=
      c.hrowuniq (c.row a, c.col a) (c.hI a) (c.row b, c.col b) (c.hI b) hrow
    exact col_injective c (congrArg Prod.snd hcells)
  have hJle : (dTopJ c q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [dTopJ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hrow : (c.row2 a).val = (c.row2 b).val := by omega
    have hcells : (c.row2 a, c.col2 a) = (c.row2 b, c.col2 b) :=
      c.hrowuniq (c.row2 a, c.col2 a) (c.hJ a) (c.row2 b, c.col2 b) (c.hJ b) hrow
    exact col2_injective c (congrArg Prod.snd hcells)
  have hpos : 0 < (dTopI c q).card + (dTopJ c q).card := by
    have hinjB : ∀ p ∈ c.black, ∀ q' ∈ c.black, p.1 = q'.1 → p = q' :=
      fun p hp q' hq h => c.hrowuniq p hp q' hq (by rw [h])
    obtain ⟨c0, hc0⟩ := Submission.Lib.FoolingStructure.exists_black_row c.hcard hinjB
      ⟨0, by omega⟩
    rcases c.hcover (⟨0, by omega⟩, c0) hc0 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hr : (c.row i).val = 0 := by
        have h := congrArg (fun p : Point n => p.1.val) hi
        simpa using h
      have hlt : i.val < q.k := by
        apply (row_lt_u_iff c q i).mpr
        omega
      have hmem : i ∈ dTopI c q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hr⟩
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · have hr : (c.row2 j).val = 0 := by
        have h := congrArg (fun p : Point n => p.1.val) hj
        simpa using h
      have hlt : j.val < q.m := by
        apply (row2_lt_u_iff c q j).mpr
        omega
      have hmem : j ∈ dTopJ c q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hr⟩
      have := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
  have hnot2 : ¬ ((dTopI c q).card = 1 ∧ (dTopJ c q).card = 1) := by
    rintro ⟨h1, h2⟩
    have hIne : (dTopI c q).Nonempty := Finset.card_pos.mp (by omega)
    have hJne : (dTopJ c q).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hIne
    obtain ⟨j, hj⟩ := hJne
    simp only [dTopI, dTopJ, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hrow : (c.row i).val = (c.row2 j).val := by omega
    have hcells : (c.row i, c.col i) = (c.row2 j, c.col2 j) :=
      c.hrowuniq (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j) (c.hJ j) hrow
    exact c.hdisj i j hcells
  omega

lemma dropLeft (c : Ctx n) (q : Quad c) (hv1 : 1 ≤ q.v) :
    (dLeftI c q).card + (dLeftJ c q).card = 1 := by
  have hn9 : 9 ≤ n := c.hn
  have hIle : (dLeftI c q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [dLeftI, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hcol : (c.col a).val = (c.col b).val := by omega
    have hcells : (c.row a, c.col a) = (c.row b, c.col b) :=
      c.hcoluniq (c.row a, c.col a) (c.hI a) (c.row b, c.col b) (c.hI b) hcol
    exact row_injective c (congrArg Prod.fst hcells)
  have hJle : (dLeftJ c q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [dLeftJ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hcol : (c.col2 a).val = (c.col2 b).val := by omega
    have hcells : (c.row2 a, c.col2 a) = (c.row2 b, c.col2 b) :=
      c.hcoluniq (c.row2 a, c.col2 a) (c.hJ a) (c.row2 b, c.col2 b) (c.hJ b) hcol
    exact row2_injective c (congrArg Prod.fst hcells)
  have hpos : 0 < (dLeftI c q).card + (dLeftJ c q).card := by
    have hinjB : ∀ p ∈ c.black, ∀ q' ∈ c.black, p.2 = q'.2 → p = q' :=
      fun p hp q' hq h => c.hcoluniq p hp q' hq (by rw [h])
    obtain ⟨r0, hr0⟩ := Submission.Lib.FoolingStructure.exists_black_col c.hcard hinjB
      ⟨0, by omega⟩
    rcases c.hcover (r0, ⟨0, by omega⟩) hr0 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hc : (c.col i).val = 0 := by
        have h := congrArg (fun p : Point n => p.2.val) hi
        simpa using h
      have hlt : i.val < q.k := by
        apply (col_lt_v_iff c q i).mpr
        omega
      have hmem : i ∈ dLeftI c q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hc⟩
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · have hc : (c.col2 j).val = 0 := by
        have h := congrArg (fun p : Point n => p.2.val) hj
        simpa using h
      have hge : q.m ≤ j.val := by
        by_contra hnot
        rw [not_le] at hnot
        have hle : q.v ≤ (c.col2 j).val := (col2_ge_v_iff c q j).mp hnot
        omega
      have hmem : j ∈ dLeftJ c q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hc⟩
      have := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
  have hnot2 : ¬ ((dLeftI c q).card = 1 ∧ (dLeftJ c q).card = 1) := by
    rintro ⟨h1, h2⟩
    have hIne : (dLeftI c q).Nonempty := Finset.card_pos.mp (by omega)
    have hJne : (dLeftJ c q).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hIne
    obtain ⟨j, hj⟩ := hJne
    simp only [dLeftI, dLeftJ, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hcol : (c.col i).val = (c.col2 j).val := by omega
    have hcells : (c.row i, c.col i) = (c.row2 j, c.col2 j) :=
      c.hcoluniq (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j) (c.hJ j) hcol
    exact c.hdisj i j hcells
  omega

lemma dropBottom (c : Ctx n) (q : Quad c) :
    (dBotI c q).card + (dBotJ c q).card = 1 := by
  have hn9 : 9 ≤ n := c.hn
  have hun : q.u < n := u_lt_n c q
  have hIle : (dBotI c q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [dBotI, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hrow : (c.row a).val = (c.row b).val := by omega
    have hcells : (c.row a, c.col a) = (c.row b, c.col b) :=
      c.hrowuniq (c.row a, c.col a) (c.hI a) (c.row b, c.col b) (c.hI b) hrow
    exact col_injective c (congrArg Prod.snd hcells)
  have hJle : (dBotJ c q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [dBotJ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hrow : (c.row2 a).val = (c.row2 b).val := by omega
    have hcells : (c.row2 a, c.col2 a) = (c.row2 b, c.col2 b) :=
      c.hrowuniq (c.row2 a, c.col2 a) (c.hJ a) (c.row2 b, c.col2 b) (c.hJ b) hrow
    exact col2_injective c (congrArg Prod.snd hcells)
  have hpos : 0 < (dBotI c q).card + (dBotJ c q).card := by
    have hinjB : ∀ p ∈ c.black, ∀ q' ∈ c.black, p.1 = q'.1 → p = q' :=
      fun p hp q' hq h => c.hrowuniq p hp q' hq (by rw [h])
    have hn1 : 1 ≤ n := by have := c.hn; omega
    obtain ⟨c0, hc0⟩ := Submission.Lib.FoolingStructure.exists_black_row c.hcard hinjB
      ⟨n - 1, by omega⟩
    rcases c.hcover (⟨n - 1, by omega⟩, c0) hc0 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hr : (c.row i).val = n - 1 := by
        have h := congrArg (fun p : Point n => p.1.val) hi
        simpa using h
      have hge : q.k ≤ i.val := by
        by_contra hnot
        rw [not_le] at hnot
        have hlt : (c.row i).val < q.u := (row_lt_u_iff c q i).mp hnot
        omega
      have hmem : i ∈ dBotI c q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hr⟩
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · have hr : (c.row2 j).val = n - 1 := by
        have h := congrArg (fun p : Point n => p.1.val) hj
        simpa using h
      have hge : q.m ≤ j.val := by
        by_contra hnot
        rw [not_le] at hnot
        have hlt : (c.row2 j).val < q.u := (row2_lt_u_iff c q j).mp hnot
        omega
      have hmem : j ∈ dBotJ c q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hr⟩
      have := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
  have hnot2 : ¬ ((dBotI c q).card = 1 ∧ (dBotJ c q).card = 1) := by
    rintro ⟨h1, h2⟩
    have hIne : (dBotI c q).Nonempty := Finset.card_pos.mp (by omega)
    have hJne : (dBotJ c q).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hIne
    obtain ⟨j, hj⟩ := hJne
    simp only [dBotI, dBotJ, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hrow : (c.row i).val = (c.row2 j).val := by omega
    have hcells : (c.row i, c.col i) = (c.row2 j, c.col2 j) :=
      c.hrowuniq (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j) (c.hJ j) hrow
    exact c.hdisj i j hcells
  omega

lemma dropRight (c : Ctx n) (q : Quad c) :
    (dRightI c q).card + (dRightJ c q).card = 1 := by
  have hn9 : 9 ≤ n := c.hn
  have hvn : q.v < n := v_lt_n c q
  have hIle : (dRightI c q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [dRightI, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hcol : (c.col a).val = (c.col b).val := by omega
    have hcells : (c.row a, c.col a) = (c.row b, c.col b) :=
      c.hcoluniq (c.row a, c.col a) (c.hI a) (c.row b, c.col b) (c.hI b) hcol
    exact row_injective c (congrArg Prod.fst hcells)
  have hJle : (dRightJ c q).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [dRightJ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hcol : (c.col2 a).val = (c.col2 b).val := by omega
    have hcells : (c.row2 a, c.col2 a) = (c.row2 b, c.col2 b) :=
      c.hcoluniq (c.row2 a, c.col2 a) (c.hJ a) (c.row2 b, c.col2 b) (c.hJ b) hcol
    exact row2_injective c (congrArg Prod.fst hcells)
  have hpos : 0 < (dRightI c q).card + (dRightJ c q).card := by
    have hinjB : ∀ p ∈ c.black, ∀ q' ∈ c.black, p.2 = q'.2 → p = q' :=
      fun p hp q' hq h => c.hcoluniq p hp q' hq (by rw [h])
    have hn1 : 1 ≤ n := by have := c.hn; omega
    obtain ⟨r0, hr0⟩ := Submission.Lib.FoolingStructure.exists_black_col c.hcard hinjB
      ⟨n - 1, by omega⟩
    rcases c.hcover (r0, ⟨n - 1, by omega⟩) hr0 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hc : (c.col i).val = n - 1 := by
        have h := congrArg (fun p : Point n => p.2.val) hi
        simpa using h
      have hge : q.k ≤ i.val := by
        by_contra hnot
        rw [not_le] at hnot
        have hlt : (c.col i).val < q.v := (col_lt_v_iff c q i).mp hnot
        omega
      have hmem : i ∈ dRightI c q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hc⟩
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · have hc : (c.col2 j).val = n - 1 := by
        have h := congrArg (fun p : Point n => p.2.val) hj
        simpa using h
      have hlt : j.val < q.m := by
        apply (col2_ge_v_iff c q j).mpr
        omega
      have hmem : j ∈ dRightJ c q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hc⟩
      have := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
  have hnot2 : ¬ ((dRightI c q).card = 1 ∧ (dRightJ c q).card = 1) := by
    rintro ⟨h1, h2⟩
    have hIne : (dRightI c q).Nonempty := Finset.card_pos.mp (by omega)
    have hJne : (dRightJ c q).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hIne
    obtain ⟨j, hj⟩ := hJne
    simp only [dRightI, dRightJ, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hcol : (c.col i).val = (c.col2 j).val := by omega
    have hcells : (c.row i, c.col i) = (c.row2 j, c.col2 j) :=
      c.hcoluniq (c.row i, c.col i) (c.hI i) (c.row2 j, c.col2 j) (c.hJ j) hcol
    exact c.hdisj i j hcells
  omega

/-! ## The flag set has `2n - 4` cells and they are white -/

lemma flags_aux (c : Ctx n) (q : Quad c) (hu1 : 1 ≤ q.u) (hv1 : 1 ≤ q.v)
    (S : Finset (Point n))
    (hS : ∀ z : Point n, z ∈ S ↔ FlagPred c.row c.col c.row2 c.col2 q.k q.m z) :
    S.card = 2 * n - 4 ∧ (∀ z ∈ S, z ∉ c.black) := by
  have hkL : q.k ≤ c.L := k_le_L c q
  have hmD : q.m ≤ c.D := m_le_D c q
  have hun : q.u < n := u_lt_n c q
  have hvn : q.v < n := v_lt_n c q
  constructor
  · -- the partition of `S` into the four quadrants
    have e1 : S.card = (S.filter (fun z : Point n => z.1.val < q.u)).card +
        (S.filter (fun z : Point n => ¬ z.1.val < q.u)).card :=
      (Finset.card_filter_add_card_filter_not (s := S)
        (p := fun z : Point n => z.1.val < q.u)).symm
    have e2 : (S.filter (fun z : Point n => z.1.val < q.u)).card =
        (S.filter (fun z : Point n => z.1.val < q.u ∧ z.2.val < q.v)).card +
        (S.filter (fun z : Point n => z.1.val < q.u ∧ ¬ z.2.val < q.v)).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := S.filter (fun z : Point n => z.1.val < q.u))
        (p := fun z : Point n => z.2.val < q.v)
      rw [Finset.filter_filter, Finset.filter_filter] at h
      exact h.symm
    have e3 : (S.filter (fun z : Point n => ¬ z.1.val < q.u)).card =
        (S.filter (fun z : Point n => ¬ z.1.val < q.u ∧ z.2.val < q.v)).card +
        (S.filter (fun z : Point n => ¬ z.1.val < q.u ∧ ¬ z.2.val < q.v)).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := S.filter (fun z : Point n => ¬ z.1.val < q.u))
        (p := fun z : Point n => z.2.val < q.v)
      rw [Finset.filter_filter, Finset.filter_filter] at h
      exact h.symm
    have hsum : S.card =
        (fam1 c.row c.col q.k).card + (fam2 c.row c.col q.k).card +
        (fam5 c.row2 c.col2 q.m).card + (fam6 c.row2 c.col2 q.m).card +
        (fam7 c.row2 c.col2 q.m).card + (fam8 c.row2 c.col2 q.m).card +
        (fam3 c.row c.col q.k).card + (fam4 c.row c.col q.k).card := by
      rw [e1, e2, e3, filter_NW c q S hS, filter_NE c q S hS, filter_SW c q S hS,
        filter_SE c q S hS]
      rw [Finset.card_union_of_disjoint (fam1_disj_fam2 c q),
        Finset.card_union_of_disjoint (fam5_disj_fam6 c q),
        Finset.card_union_of_disjoint (fam7_disj_fam8 c q),
        Finset.card_union_of_disjoint (fam3_disj_fam4 c q)]
      omega
    rw [card_fam1 c q, card_fam2 c q, card_fam3 c q, card_fam4 c q,
      card_fam5 c q, card_fam6 c q, card_fam7 c q, card_fam8 c q] at hsum
    have dT := dropTop c q hu1
    have dL := dropLeft c q hv1
    have dB := dropBottom c q
    have dR := dropRight c q
    have hLD : c.L + c.D = n := c.hsum
    have hu : q.u = q.k + q.m := q.hu
    have hv : q.v = q.k + (c.D - q.m) := q.hv
    have hTI : (dTopI c q).card ≤ q.k := by
      have hsub : dTopI c q ⊆ Finset.univ.filter (fun i : Fin c.L => i.val < q.k) := by
        intro i hi
        simp only [dTopI, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1
      calc (dTopI c q).card ≤ _ := Finset.card_le_card hsub
        _ = q.k := card_filter_val_lt c.L q.k hkL
    have hLI : (dLeftI c q).card ≤ q.k := by
      have hsub : dLeftI c q ⊆ Finset.univ.filter (fun i : Fin c.L => i.val < q.k) := by
        intro i hi
        simp only [dLeftI, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1
      calc (dLeftI c q).card ≤ _ := Finset.card_le_card hsub
        _ = q.k := card_filter_val_lt c.L q.k hkL
    have hBI : (dBotI c q).card ≤ c.L - q.k := by
      have hsub : dBotI c q ⊆ Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val) := by
        intro i hi
        simp only [dBotI, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1
      calc (dBotI c q).card ≤ _ := Finset.card_le_card hsub
        _ = c.L - q.k := card_filter_val_le c.L q.k hkL
    have hRI : (dRightI c q).card ≤ c.L - q.k := by
      have hsub : dRightI c q ⊆ Finset.univ.filter (fun i : Fin c.L => q.k ≤ i.val) := by
        intro i hi
        simp only [dRightI, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.1
      calc (dRightI c q).card ≤ _ := Finset.card_le_card hsub
        _ = c.L - q.k := card_filter_val_le c.L q.k hkL
    have hTJ : (dTopJ c q).card ≤ q.m := by
      have hsub : dTopJ c q ⊆ Finset.univ.filter (fun j : Fin c.D => j.val < q.m) := by
        intro j hj
        simp only [dTopJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      calc (dTopJ c q).card ≤ _ := Finset.card_le_card hsub
        _ = q.m := card_filter_val_lt c.D q.m hmD
    have hRJ : (dRightJ c q).card ≤ q.m := by
      have hsub : dRightJ c q ⊆ Finset.univ.filter (fun j : Fin c.D => j.val < q.m) := by
        intro j hj
        simp only [dRightJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      calc (dRightJ c q).card ≤ _ := Finset.card_le_card hsub
        _ = q.m := card_filter_val_lt c.D q.m hmD
    have hBJ : (dBotJ c q).card ≤ c.D - q.m := by
      have hsub : dBotJ c q ⊆ Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val) := by
        intro j hj
        simp only [dBotJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      calc (dBotJ c q).card ≤ _ := Finset.card_le_card hsub
        _ = c.D - q.m := card_filter_val_le c.D q.m hmD
    have hLJ : (dLeftJ c q).card ≤ c.D - q.m := by
      have hsub : dLeftJ c q ⊆ Finset.univ.filter (fun j : Fin c.D => q.m ≤ j.val) := by
        intro j hj
        simp only [dLeftJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.1
      calc (dLeftJ c q).card ≤ _ := Finset.card_le_card hsub
        _ = c.D - q.m := card_filter_val_le c.D q.m hmD
    omega
  · -- whiteness: a flag shares a row or a column with its own black cell
    intro z hz hzB
    have hzP : FlagPred c.row c.col c.row2 c.col2 q.k q.m z := (hS z).mp hz
    simp only [FlagPred] at hzP
    rcases hzP with ⟨i, -, h1, h2⟩ | ⟨i, -, h1, h2⟩ | ⟨i, -, h1, h2⟩ | ⟨i, -, h1, h2⟩ |
      ⟨j, -, h1, h2⟩ | ⟨j, -, h1, h2⟩ | ⟨j, -, h1, h2⟩ | ⟨j, -, h1, h2⟩
    · have hcells : z = (c.row i, c.col i) :=
        c.hcoluniq z hzB (c.row i, c.col i) (c.hI i) (by rw [h2])
      have hrow := congrArg (fun p : Point n => p.1.val) hcells
      simp only at hrow
      omega
    · have hcells : z = (c.row i, c.col i) :=
        c.hrowuniq z hzB (c.row i, c.col i) (c.hI i) (by rw [h1])
      have hcol := congrArg (fun p : Point n => p.2.val) hcells
      simp only at hcol
      omega
    · have hcells : z = (c.row i, c.col i) :=
        c.hcoluniq z hzB (c.row i, c.col i) (c.hI i) (by rw [h2])
      have hrow := congrArg (fun p : Point n => p.1.val) hcells
      simp only at hrow
      omega
    · have hcells : z = (c.row i, c.col i) :=
        c.hrowuniq z hzB (c.row i, c.col i) (c.hI i) (by rw [h1])
      have hcol := congrArg (fun p : Point n => p.2.val) hcells
      simp only at hcol
      omega
    · have hcells : z = (c.row2 j, c.col2 j) :=
        c.hcoluniq z hzB (c.row2 j, c.col2 j) (c.hJ j) (by rw [h2])
      have hrow := congrArg (fun p : Point n => p.1.val) hcells
      simp only at hrow
      omega
    · have hcells : z = (c.row2 j, c.col2 j) :=
        c.hrowuniq z hzB (c.row2 j, c.col2 j) (c.hJ j) (by rw [h1])
      have hcol := congrArg (fun p : Point n => p.2.val) hcells
      simp only at hcol
      omega
    · have hcells : z = (c.row2 j, c.col2 j) :=
        c.hcoluniq z hzB (c.row2 j, c.col2 j) (c.hJ j) (by rw [h2])
      have hrow := congrArg (fun p : Point n => p.1.val) hcells
      simp only at hrow
      omega
    · have hcells : z = (c.row2 j, c.col2 j) :=
        c.hrowuniq z hzB (c.row2 j, c.col2 j) (c.hJ j) (by rw [h1])
      have hcol := congrArg (fun p : Point n => p.2.val) hcells
      simp only at hcol
      omega


/-! ## Assembly: from the frozen hypotheses to the two conclusions -/

lemma flags_main (n : ℕ) (hn : 9 ≤ n)
    (B : Finset (Point n)) (hcard : B.card = n)
    (hrowu : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcolu : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n)
    (hI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hLmax : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ B) →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L)
    (hDmax : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ B) →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D)
    (hLD : L + D = n)
    (hcover : ∀ x : Point n, x ∈ B →
      (∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x))
    (h5 : 5 ≤ L ∧ 5 ≤ D)
    (k m u v : ℕ)
    (hu : u = k + m) (hv : v = k + (D - m))
    (hu1 : 1 ≤ u) (hun : u ≤ n) (hv1 : 1 ≤ v) (hvn : v ≤ n)
    (hk : ∀ i : Fin L, i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)
    (hm : ∀ j : Fin D, j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)
    (hkI : ∀ i : Fin L, i.val < k ↔ (row i).val < u ∧ (col i).val < v)
    (hmJ : ∀ j : Fin D, j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val)
    (S : Finset (Point n))
    (hS : ∀ z : Point n, z ∈ S ↔ FlagPred row col row2 col2 k m z) :
    S.card = 2 * n - 4 ∧ (∀ z ∈ S, z ∉ B) := by
  have hpart := Submission.FoolingSlackLD5.partition n hn B hcard hrowu hcolu L D row col
    row2 col2 hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5
  have hpart' := hpart
  obtain ⟨hdisj, hcntA, hcntC, hcntB, hcntD⟩ := hpart'
  have hlev := Submission.FoolingSlackLD5.level_seg n hn B hcard hrowu hcolu L D row col
    row2 col2 hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5 hpart
  obtain ⟨k0, m0, hne_d, hne_e, _hk0, _hm0⟩ := hlev
  have hcross := Submission.FoolingSlackLD5.quadrant n hn B hcard hrowu hcolu L D row col
    row2 col2 hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5 hpart k m
    ⟨hne_d, hne_e, hk, hm⟩
  obtain ⟨hA_up, hB_up, hC_up, hD_up⟩ := hcross
  let c : Ctx n :=
    { hn := hn, black := B, hcard := hcard, hrowuniq := hrowu, hcoluniq := hcolu
      L := L, D := D, row := row, col := col, row2 := row2, col2 := col2
      hI := hI, hIrow := hIrow, hIcol := hIcol, hJ := hJ, hJrow := hJrow, hJcol := hJcol
      hLmax := hLmax, hDmax := hDmax, hsum := hLD, hcover := hcover, h5 := h5
      hdisj := hdisj, hA := hcntA, hB := hcntB, hC := hcntC, hD := hcntD }
  let q : Quad c :=
    { k := k, m := m, u := u, v := v, hu := hu, hv := hv, hne_d := hne_d, hne_e := hne_e
      hk := hk, hm := hm, hA_up := hA_up, hB_up := hB_up, hC_up := hC_up, hD_up := hD_up }
  exact flags_aux c q hu1 hv1 S hS

end Submission.Obl.FoolingSlackLD5__flags
