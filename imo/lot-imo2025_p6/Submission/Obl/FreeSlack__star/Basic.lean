import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingSlots
import Submission.Lib.FoolingStructure
set_option linter.unusedVariables false

/-!
# Helper definitions and lemmas for `Submission.FreeSlack.star` (o119)

The slot set of the free case is described by the frozen disjunction in the statement of
`Submission.FreeSlack.star`: the cross flags, the own flags (on the side away from the cross
column) and the two neighbours of the cross cell in the cross row.  This file provides the
predicates, the black-column map `σ`, and the elementary structure of the two maximum chains
(their union is the board minus the free cell `x`, the sides of the cross row, and the
monotonicity of `σ` along each chain).
-/

namespace Submission.Obl.FreeSlack__star

open Imo2025P6

variable {n : ℕ}

/-! ## Separation, slightly rephrased -/

/-- The frozen separation predicate: a black cell lies in the closed bounding box. -/
def Sep (B : Finset (Point n)) (z z' : Point n) : Prop :=
  ∃ b ∈ B, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
    min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val

lemma sep_comm {B : Finset (Point n)} {z z' : Point n} (h : Sep B z z') : Sep B z' z := by
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := h
  exact ⟨b, hb, by rw [min_comm]; exact h1, by rw [max_comm]; exact h2,
    by rw [min_comm]; exact h3, by rw [max_comm]; exact h4⟩

/-! ## The slot predicates -/

/-- The cross-flag clause of the frozen disjunction. -/
def CrossSlot (B : Finset (Point n)) (k : Fin n) (z : Point n) : Prop :=
  z.1 ≠ k ∧ ∃ q : Fin n,
    ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨
      (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B

/-- The own-flag clause of the frozen disjunction. -/
def OwnSlot (B : Finset (Point n)) (k cst : Fin n) (z : Point n) : Prop :=
  z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧
    ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨
      (c.val + 1 = z.2.val ∧ cst.val < c.val))

/-- The cross-row clause of the frozen disjunction. -/
def RowkSlot (k cst : Fin n) (z : Point n) : Prop :=
  z.1 = k ∧ (z.2.val + 1 = cst.val ∨ cst.val + 1 = z.2.val)

/-- The slot predicate of the free case. -/
def Slot (B : Finset (Point n)) (k cst : Fin n) (z : Point n) : Prop :=
  CrossSlot B k z ∨ OwnSlot B k cst z ∨ RowkSlot k cst z

/-- The first exceptional cell of the classification: the own flag of the row of the free
cell `x`. -/
def OwnAtX (B : Finset (Point n)) (k cst : Fin n) (x : Point n) (z : Point n) : Prop :=
  z.1 = x.1 ∧ z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧
    ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨
      (c.val + 1 = z.2.val ∧ cst.val < c.val))

/-- The second exceptional cell of the classification: the cross flag whose source row is the
row of the free cell `x`. -/
def CrossFromX (B : Finset (Point n)) (k : Fin n) (x : Point n) (z : Point n) : Prop :=
  z.1 ≠ k ∧ ∃ b : Fin n, z.1 = b ∧
    ((b.val < k.val ∧ x.1.val = b.val + 1) ∨
      (k.val < b.val ∧ x.1.val + 1 = b.val)) ∧ (x.1, z.2) ∈ B

/-! ## The black-column map `σ` -/

/-- There is a black cell in every row, and choosing it gives an injective map. -/
lemma exists_sigma {B : Finset (Point n)} (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) :
    ∃ σ : Fin n → Fin n, (∀ r : Fin n, (r, σ r) ∈ B) ∧ Function.Injective σ := by
  classical
  have hrow' : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q := by
    intro p hp q hq h
    exact hrow p hp q hq (by simpa using congrArg Fin.val h)
  have hcol' : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q := by
    intro p hp q hq h
    exact hcol p hp q hq (by simpa using congrArg Fin.val h)
  have hex : ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ B :=
    fun r => Submission.Lib.FoolingStructure.exists_black_row hcard hrow' r
  choose σ hσ using hex
  refine ⟨σ, hσ, ?_⟩
  intro r r' h
  have h1 : (r, σ r) = (r', σ r') :=
    hcol' (r, σ r) (hσ r) (r', σ r') (hσ r') h
  exact congrArg (fun p : Point n => p.1) h1

/-- In the graph of `σ` the column of a black cell of row `r` is `σ r`. -/
lemma sigma_eq_of_mem {B : Finset (Point n)} {σ : Fin n → Fin n}
    (hσ : ∀ r : Fin n, (r, σ r) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {r c : Fin n} (h : (r, c) ∈ B) : c = σ r := by
  have h1 : (r, c) = (r, σ r) :=
    hrow (r, c) h (r, σ r) (hσ r) rfl
  exact congrArg (fun p : Point n => p.2) h1

/-! ## Chain facts -/

section Chains

variable {B : Finset (Point n)} {σ : Fin n → Fin n} {x : Point n} {k cst : Fin n}
variable {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}

/-- Membership in the cell set of the increasing chain. -/
lemma mem_chainSet {z : Point n} :
    z ∈ Submission.Lib.FoolingSlots.chainSet row col ↔ ∃ i : Fin L, (row i, col i) = z := by
  simp [Submission.Lib.FoolingSlots.chainSet]

/-- Membership in the cell set of the decreasing chain. -/
lemma mem_chainSet2 {z : Point n} :
    z ∈ Submission.Lib.FoolingSlots.chainSet row2 col2 ↔ ∃ i : Fin D, (row2 i, col2 i) = z := by
  simp [Submission.Lib.FoolingSlots.chainSet]

/-- **The cross cell is the unique common cell of the two chains**: they cover the board
except the free cell `x`, so their intersection is `{(k, cst)}`. -/
lemma inter_eq_singleton
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcard : B.card = n) (hLD : L + D = n)
    (hmemI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmemJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hxB : x ∈ B) (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    (hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2) :
    Submission.Lib.FoolingSlots.chainSet row col ∩
        Submission.Lib.FoolingSlots.chainSet row2 col2 = {(k, cst)} := by
  classical
  set I := Submission.Lib.FoolingSlots.chainSet row col with hIdef
  set J := Submission.Lib.FoolingSlots.chainSet row2 col2 with hJdef
  have hInterLe : (I ∩ J).card ≤ 1 :=
    Submission.Lib.FoolingSlots.chainSet_inter_card_le_one hrowI hcolI hrowJ hcolJ
  have huniq : ∀ z ∈ I ∩ J, z = (k, cst) := by
    intro z hz
    rcases Finset.card_le_one.mp hInterLe z hz (k, cst) (Finset.mem_inter.mpr ⟨hkI, hkJ⟩) with h
    exact h
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨hkI, hkJ⟩, huniq⟩

/-- **The two chains cover the board except `x`.** -/
lemma union_eq_erase
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcard : B.card = n) (hLD : L + D = n)
    (hmemI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmemJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hxB : x ∈ B) (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    (hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2) :
    Submission.Lib.FoolingSlots.chainSet row col ∪
        Submission.Lib.FoolingSlots.chainSet row2 col2 = B.erase x := by
  classical
  set I := Submission.Lib.FoolingSlots.chainSet row col with hIdef
  set J := Submission.Lib.FoolingSlots.chainSet row2 col2 with hJdef
  have hInter : I ∩ J = {(k, cst)} :=
    inter_eq_singleton hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ hkI hkJ
  have hcardI : I.card = L := Submission.Lib.FoolingSlots.chainSet_card hrowI col
  have hcardJ : J.card = D := Submission.Lib.FoolingSlots.chainSet_card hrowJ col2
  have hsub : I ∪ J ⊆ B.erase x := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, hi⟩ := mem_chainSet.mp hz
      rw [← hi]
      exact Finset.mem_erase.mpr ⟨hxI i, hmemI i⟩
    · obtain ⟨i, hi⟩ := mem_chainSet2.mp hz
      rw [← hi]
      exact Finset.mem_erase.mpr ⟨hxJ i, hmemJ i⟩
  have hcardU : (I ∪ J).card = n - 1 := by
    have h := Finset.card_union_add_card_inter I J
    rw [hcardI, hcardJ, hInter] at h
    simp only [Finset.card_singleton] at h
    omega
  have hcardE : (B.erase x).card = n - 1 := by
    rw [Finset.card_erase_of_mem hxB, hcard]
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [hcardE, hcardU]

/-- A black cell of a row other than the row of `x` lies in one of the two chains. -/
lemma mem_union_of_ne_x
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcard : B.card = n) (hLD : L + D = n)
    (hmemI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmemJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hxB : x ∈ B) (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    (hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hσmem : ∀ r : Fin n, (r, σ r) ∈ B) {r : Fin n} (hrx : r ≠ x.1) :
    (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row col ∨
      (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2 := by
  have hunion := union_eq_erase hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ hkI hkJ
  have hmem : (r, σ r) ∈ B.erase x := by
    refine Finset.mem_erase.mpr ⟨?_, hσmem r⟩
    intro h
    exact hrx (congrArg (fun p : Point n => p.1) h)
  rw [← hunion] at hmem
  exact Finset.mem_union.mp hmem

/-- Above the cross row, an increasing-chain cell has its column left of the cross column. -/
lemma col_lt_of_mem_I_of_lt
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    {r : Fin n} (hr : (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hrk : r.val < k.val) : (σ r).val < cst.val := by
  obtain ⟨i, hi⟩ := mem_chainSet.mp hr
  obtain ⟨ik, hik⟩ := mem_chainSet.mp hkI
  have hrowi : row i = r := congrArg (fun p : Point n => p.1) hi
  have hcoli : col i = σ r := congrArg (fun p : Point n => p.2) hi
  have hrowk : row ik = k := congrArg (fun p : Point n => p.1) hik
  have hcolk : col ik = cst := congrArg (fun p : Point n => p.2) hik
  have hlt : i < ik := by
    rcases lt_trichotomy i ik with h | h | h
    · exact h
    · exfalso; rw [h] at hrowi; rw [hrowk] at hrowi; omega
    · exfalso; have := hrowI ik i h; rw [hrowk, hrowi] at this; omega
  have := hcolI i ik hlt
  rw [hcoli, hcolk] at this
  exact this

/-- Above the cross row, a decreasing-chain cell has its column right of the cross column. -/
lemma col_gt_of_mem_J_of_lt
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    {r : Fin n} (hr : (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hrk : r.val < k.val) : cst.val < (σ r).val := by
  obtain ⟨i, hi⟩ := mem_chainSet2.mp hr
  obtain ⟨ik, hik⟩ := mem_chainSet2.mp hkJ
  have hrowi : row2 i = r := congrArg (fun p : Point n => p.1) hi
  have hcoli : col2 i = σ r := congrArg (fun p : Point n => p.2) hi
  have hrowk : row2 ik = k := congrArg (fun p : Point n => p.1) hik
  have hcolk : col2 ik = cst := congrArg (fun p : Point n => p.2) hik
  have hlt : i < ik := by
    rcases lt_trichotomy i ik with h | h | h
    · exact h
    · exfalso; rw [h] at hrowi; rw [hrowk] at hrowi; omega
    · exfalso; have := hrowJ ik i h; rw [hrowk, hrowi] at this; omega
  have := hcolJ i ik hlt
  rw [hcoli, hcolk] at this
  exact this

/-- Below the cross row, an increasing-chain cell has its column right of the cross column. -/
lemma col_gt_of_mem_I_of_gt
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    {r : Fin n} (hr : (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hrk : k.val < r.val) : cst.val < (σ r).val := by
  obtain ⟨i, hi⟩ := mem_chainSet.mp hr
  obtain ⟨ik, hik⟩ := mem_chainSet.mp hkI
  have hrowi : row i = r := congrArg (fun p : Point n => p.1) hi
  have hcoli : col i = σ r := congrArg (fun p : Point n => p.2) hi
  have hrowk : row ik = k := congrArg (fun p : Point n => p.1) hik
  have hcolk : col ik = cst := congrArg (fun p : Point n => p.2) hik
  have hlt : ik < i := by
    rcases lt_trichotomy ik i with h | h | h
    · exact h
    · exfalso; rw [h] at hrowk; rw [hrowi] at hrowk; omega
    · exfalso; have := hrowI i ik h; rw [hrowk, hrowi] at this; omega
  have := hcolI ik i hlt
  rw [hcoli, hcolk] at this
  exact this

/-- Below the cross row, a decreasing-chain cell has its column left of the cross column. -/
lemma col_lt_of_mem_J_of_gt
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    {r : Fin n} (hr : (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hrk : k.val < r.val) : (σ r).val < cst.val := by
  obtain ⟨i, hi⟩ := mem_chainSet2.mp hr
  obtain ⟨ik, hik⟩ := mem_chainSet2.mp hkJ
  have hrowi : row2 i = r := congrArg (fun p : Point n => p.1) hi
  have hcoli : col2 i = σ r := congrArg (fun p : Point n => p.2) hi
  have hrowk : row2 ik = k := congrArg (fun p : Point n => p.1) hik
  have hcolk : col2 ik = cst := congrArg (fun p : Point n => p.2) hik
  have hlt : ik < i := by
    rcases lt_trichotomy ik i with h | h | h
    · exact h
    · exfalso; rw [h] at hrowk; rw [hrowi] at hrowk; omega
    · exfalso; have := hrowJ i ik h; rw [hrowk, hrowi] at this; omega
  have := hcolJ ik i hlt
  rw [hcoli, hcolk] at this
  exact this

/-- **Sides (C3), increasing chain**: above the cross row, a chain row is in the increasing
chain exactly when its column is left of the cross column. -/
lemma mem_I_of_lt_of_col_lt
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcard : B.card = n) (hLD : L + D = n)
    (hmemI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmemJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hxB : x ∈ B) (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    (hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    {r : Fin n} (hrx : r ≠ x.1) (hrk : r.val < k.val) (hcol : (σ r).val < cst.val) :
    (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row col := by
  rcases mem_union_of_ne_x hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ hkI hkJ
    hσmem hrx with h | h
  · exact h
  · have := col_gt_of_mem_J_of_lt hrowJ hcolJ hkJ h hrk
    omega

/-- **Sides (C3), decreasing chain**: above the cross row, a chain row is in the decreasing
chain exactly when its column is right of the cross column. -/
lemma mem_J_of_lt_of_col_gt
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcard : B.card = n) (hLD : L + D = n)
    (hmemI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmemJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hxB : x ∈ B) (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    (hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    {r : Fin n} (hrx : r ≠ x.1) (hrk : r.val < k.val) (hcol : cst.val < (σ r).val) :
    (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2 := by
  rcases mem_union_of_ne_x hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ hkI hkJ
    hσmem hrx with h | h
  · have := col_lt_of_mem_I_of_lt hrowI hcolI hkI h hrk
    omega
  · exact h

/-- **Sides (C3), increasing chain, below the cross row**. -/
lemma mem_I_of_gt_of_col_gt
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcard : B.card = n) (hLD : L + D = n)
    (hmemI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmemJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hxB : x ∈ B) (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    (hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    {r : Fin n} (hrx : r ≠ x.1) (hrk : k.val < r.val) (hcol : cst.val < (σ r).val) :
    (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row col := by
  rcases mem_union_of_ne_x hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ hkI hkJ
    hσmem hrx with h | h
  · exact h
  · have := col_lt_of_mem_J_of_gt hrowJ hcolJ hkJ h hrk
    omega

/-- **Sides (C3), decreasing chain, below the cross row**. -/
lemma mem_J_of_gt_of_col_lt
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcard : B.card = n) (hLD : L + D = n)
    (hmemI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmemJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hxB : x ∈ B) (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    (hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    {r : Fin n} (hrx : r ≠ x.1) (hrk : k.val < r.val) (hcol : (σ r).val < cst.val) :
    (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2 := by
  rcases mem_union_of_ne_x hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ hkI hkJ
    hσmem hrx with h | h
  · have := col_gt_of_mem_I_of_gt hrowI hcolI hkI h hrk
    omega
  · exact h

/-- **Monotonicity (C4) of `σ` along the increasing chain.** -/
lemma sigma_lt_of_I
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    {r r' : Fin n}
    (hr : (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hr' : (r', σ r') ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hlt : r.val < r'.val) : (σ r).val < (σ r').val := by
  obtain ⟨i, hi⟩ := mem_chainSet.mp hr
  obtain ⟨i', hi'⟩ := mem_chainSet.mp hr'
  have hrowi : row i = r := congrArg (fun p : Point n => p.1) hi
  have hcoli : col i = σ r := congrArg (fun p : Point n => p.2) hi
  have hrowi' : row i' = r' := congrArg (fun p : Point n => p.1) hi'
  have hcoli' : col i' = σ r' := congrArg (fun p : Point n => p.2) hi'
  have hii' : i < i' := by
    rcases lt_trichotomy i i' with h | h | h
    · exact h
    · exfalso; rw [← h] at hrowi'; rw [hrowi] at hrowi'; omega
    · exfalso; have := hrowI i' i h; rw [hrowi, hrowi'] at this; omega
  have := hcolI i i' hii'
  rw [hcoli, hcoli'] at this
  exact this

/-- **Monotonicity (C4) of `σ` along the decreasing chain.** -/
lemma sigma_gt_of_J
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {r r' : Fin n}
    (hr : (r, σ r) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hr' : (r', σ r') ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hlt : r.val < r'.val) : (σ r').val < (σ r).val := by
  obtain ⟨i, hi⟩ := mem_chainSet2.mp hr
  obtain ⟨i', hi'⟩ := mem_chainSet2.mp hr'
  have hrowi : row2 i = r := congrArg (fun p : Point n => p.1) hi
  have hcoli : col2 i = σ r := congrArg (fun p : Point n => p.2) hi
  have hrowi' : row2 i' = r' := congrArg (fun p : Point n => p.1) hi'
  have hcoli' : col2 i' = σ r' := congrArg (fun p : Point n => p.2) hi'
  have hii' : i < i' := by
    rcases lt_trichotomy i i' with h | h | h
    · exact h
    · exfalso; rw [← h] at hrowi'; rw [hrowi] at hrowi'; omega
    · exfalso; have := hrowJ i' i h; rw [hrowi, hrowi'] at this; omega
  have := hcolJ i i' hii'
  rw [hcoli, hcoli'] at this
  exact this

end Chains

/-! ## From `BetweenBox` to `Sep` -/

lemma sep_of_betweenBox {B : Finset (Point n)} {b z z' : Point n} (hb : b ∈ B)
    (hbox : Submission.Lib.Fooling.BetweenBox z z' b) : Sep B z z' :=
  ⟨b, hb, hbox⟩

/-! ## Extracting the data of the slot clauses and of the two exceptional cells -/

section Data

variable {B : Finset (Point n)} {σ : Fin n → Fin n} {x : Point n} {k cst : Fin n}

/-- The own-flag clause gives the arithmetic of the own column, through `σ`. -/
lemma ownSlot_data (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {z : Point n} (h : OwnSlot B k cst z) :
    z.1 ≠ k ∧ ((z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cst.val) ∨
      ((σ z.1).val + 1 = z.2.val ∧ cst.val < (σ z.1).val)) := by
  obtain ⟨hzk, c, hcB, harith⟩ := h
  have hc : c = σ z.1 := sigma_eq_of_mem hσmem hrow hcB
  rw [hc] at harith
  exact ⟨hzk, harith⟩

/-- The own-flag-at-`x` clause gives the arithmetic of the own column, through `σ`. -/
lemma ownAtX_data (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {z : Point n} (h : OwnAtX B k cst x z) :
    z.1 = x.1 ∧ ((z.2.val + 1 = (σ x.1).val ∧ (σ x.1).val < cst.val) ∨
      ((σ x.1).val + 1 = z.2.val ∧ cst.val < (σ x.1).val)) := by
  obtain ⟨hzx, hzk, c, hcB, harith⟩ := h
  have hc : c = σ z.1 := sigma_eq_of_mem hσmem hrow hcB
  rw [hzx] at hc
  rw [hc] at harith
  exact ⟨hzx, harith⟩

/-- The cross-flag clause gives the column through `σ`. -/
lemma crossSlot_data (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {z : Point n} (h : CrossSlot B k z) :
    z.1 ≠ k ∧ ∃ q : Fin n,
      ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨
        (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ z.2 = σ q := by
  obtain ⟨hzk, q, hrel, hqB⟩ := h
  exact ⟨hzk, q, hrel, sigma_eq_of_mem hσmem hrow hqB⟩

/-- The cross-flag-with-source-`x` clause gives the column through `σ`. -/
lemma crossFromX_data (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {z : Point n} (h : CrossFromX B k x z) :
    z.1 ≠ k ∧ ∃ b : Fin n, z.1 = b ∧
      ((b.val < k.val ∧ x.1.val = b.val + 1) ∨
        (k.val < b.val ∧ x.1.val + 1 = b.val)) ∧ z.2 = σ x.1 := by
  obtain ⟨hzk, b, hzb, hbrel, hxB⟩ := h
  exact ⟨hzk, b, hzb, hbrel, sigma_eq_of_mem hσmem hrow hxB⟩

/-- A cross flag whose source row is the row of `x` is the second exceptional cell. -/
lemma crossFromX_of_crossSlot {z : Point n} (h : CrossSlot B k z) {q : Fin n}
    (hrel : (z.1.val < k.val ∧ q.val = z.1.val + 1) ∨
      (k.val < z.1.val ∧ q.val + 1 = z.1.val))
    (hqB : (q, z.2) ∈ B) (hqx : q = x.1) : CrossFromX B k x z := by
  obtain ⟨hzk, -⟩ := h
  refine ⟨hzk, z.1, rfl, ?_, ?_⟩
  · rw [hqx] at hrel
    exact hrel
  · rw [← hqx]
    exact hqB

/-- An own flag in the row of `x` is the first exceptional cell. -/
lemma ownAtX_of_ownSlot {z : Point n} (h : OwnSlot B k cst z) (hzx : z.1 = x.1) :
    OwnAtX B k cst x z :=
  ⟨hzx, h⟩

/-- The cross row of a cross flag is determined by its row. -/
lemma cross_rel_unique {b q q' : Fin n}
    (h : (b.val < k.val ∧ q.val = b.val + 1) ∨
      (k.val < b.val ∧ q.val + 1 = b.val))
    (h' : (b.val < k.val ∧ q'.val = b.val + 1) ∨
      (k.val < b.val ∧ q'.val + 1 = b.val)) : q = q' := by
  rcases h with ⟨hbk, hq⟩ | ⟨hkb, hq⟩ <;> rcases h' with ⟨hbk', hq'⟩ | ⟨hkb', hq'⟩ <;>
    omega

/-- **The first exceptional cell is unique.** -/
lemma OwnAtX_unique (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {z z' : Point n} (hz : OwnAtX B k cst x z) (hz' : OwnAtX B k cst x z') :
    z = z' := by
  obtain ⟨hz1, hzarith⟩ := ownAtX_data hσmem hrow hz
  obtain ⟨hz'1, hz'arith⟩ := ownAtX_data hσmem hrow hz'
  have hz1' : z.1 = z'.1 := by rw [hz1, hz'1]
  have hz2 : z.2 = z'.2 := by
    have hval : z.2.val = z'.2.val := by
      rcases hzarith with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz'arith with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
        omega
    exact Fin.ext hval
  exact Prod.ext hz1' hz2

/-- **The second exceptional cell is unique** (the row of `x` is not the cross row). -/
lemma CrossFromX_unique (hσmem : ∀ r : Fin n, (r, σ r) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hxk : x.1 ≠ k) {z z' : Point n} (hz : CrossFromX B k x z)
    (hz' : CrossFromX B k x z') : z = z' := by
  obtain ⟨-, b, hzb, hbrel, hxB⟩ := hz
  obtain ⟨-, b', hz'b, hb'rel, hx'B⟩ := hz'
  have hcol : z.2 = z'.2 := by
    have h : (x.1, z.2) = (x.1, z'.2) := hrow (x.1, z.2) hxB (x.1, z'.2) hx'B rfl
    have h2 : (x.1, z.2).2 = (x.1, z'.2).2 := (Prod.ext_iff.mp h).2
    simpa using h2
  have hb : b = b' := by
    have hval : b.val = b'.val := by
      rcases hbrel with ⟨hbk, hx⟩ | ⟨hkb, hx⟩ <;>
        rcases hb'rel with ⟨hbk', hx'⟩ | ⟨hkb', hx'⟩ <;> omega
    exact Fin.ext hval
  have hz1 : z.1 = z'.1 := by
    rw [hzb, hz'b, hb]
  exact Prod.ext hz1 hcol

end Data

end Submission.Obl.FreeSlack__star
