import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingSlots

/-!
# `FreeSlack.slot`: the meet structure of the two chains

This file sets up the permutation map `σ` of the black set `B`, proves that the two
chains `I` and `J` meet in exactly one cell `p = (k, cst)`, and records the elementary
consequences about which chain a black cell above / below `k` belongs to, and the
monotonicity of `σ` along each chain.
-/

set_option linter.unusedVariables false

namespace Submission.Obl.FreeSlack__slot

open Imo2025P6
open Submission.Lib.FoolingSlots

variable {n : ℕ} [NeZero n]

/-- The data of the slot theorem: a permutation matrix `B`, an increasing chain `I`, a
decreasing chain `J` with `L + D = n`, and a black cell `x` avoided by both chains. -/
structure Setup (n : ℕ) [NeZero n] where
  B : Finset (Point n)
  hcard : B.card = n
  hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q
  hinjcol : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q
  L : ℕ
  D : ℕ
  row : Fin L → Fin n
  col : Fin L → Fin n
  row2 : Fin D → Fin n
  col2 : Fin D → Fin n
  hmemI : ∀ i : Fin L, (row i, col i) ∈ B
  hrow : ∀ i j : Fin L, i < j → row i < row j
  hcol : ∀ i j : Fin L, i < j → col i < col j
  hmemJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B
  hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j
  hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i
  hLD : L + D = n
  x : Point n
  hxB : x ∈ B
  hxI : ∀ i : Fin L, (row i, col i) ≠ x
  hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x

namespace Setup

variable (S : Setup n)

/-- The increasing chain, as a set of cells. -/
def I : Finset (Point n) := chainSet S.row S.col

/-- The decreasing chain, as a set of cells. -/
def J : Finset (Point n) := chainSet S.row2 S.col2

lemma I_card : S.I.card = S.L := chainSet_card S.hrow S.col

lemma J_card : S.J.card = S.D := chainSet_card S.hrow2 S.col2

lemma I_subset : S.I ⊆ S.B := by
  intro z hz
  exact chainSet_union_subset S.hmemI S.hmemJ (Finset.mem_union_left _ hz)

lemma J_subset : S.J ⊆ S.B := by
  intro z hz
  exact chainSet_union_subset S.hmemI S.hmemJ (Finset.mem_union_right _ hz)

lemma not_mem_I_x : S.x ∉ S.I := by
  intro hx
  simp only [I, chainSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, hi⟩ := hx
  exact S.hxI i hi

lemma not_mem_J_x : S.x ∉ S.J := by
  intro hx
  simp only [J, chainSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, hi⟩ := hx
  exact S.hxJ i hi

/-- At most one black cell is outside the two chains. -/
lemma sdiff_card_le_one : (S.B \ (S.I ∪ S.J)).card ≤ 1 := by
  have h := edge_outside_card_le_one S.hrow S.hcol S.hrow2 S.hcol2 S.hmemI S.hmemJ
    S.hcard S.hLD
  simpa only [I, J] using h

lemma x_mem_sdiff : S.x ∈ S.B \ (S.I ∪ S.J) := by
  refine Finset.mem_sdiff.mpr ⟨S.hxB, ?_⟩
  rw [Finset.mem_union]
  push_neg
  exact ⟨S.not_mem_I_x, S.not_mem_J_x⟩

lemma sdiff_eq : S.B \ (S.I ∪ S.J) = {S.x} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨S.x_mem_sdiff, ?_⟩
  intro z hz
  exact Finset.card_le_one.mp S.sdiff_card_le_one z hz S.x S.x_mem_sdiff

lemma union_card : (S.I ∪ S.J).card = n - 1 := by
  have hsub : S.I ∪ S.J ⊆ S.B := chainSet_union_subset S.hmemI S.hmemJ
  have hsd := Finset.card_sdiff_of_subset hsub
  rw [S.sdiff_eq, S.hcard] at hsd
  simp only [Finset.card_singleton] at hsd
  omega

lemma inter_card_ge : 1 ≤ (S.I ∩ S.J).card := by
  have hsub : S.I ∪ S.J ⊆ S.B.erase S.x := by
    intro z hz
    have hzB : z ∈ S.B := chainSet_union_subset S.hmemI S.hmemJ hz
    have hzx : z ≠ S.x := by
      intro h
      rw [h] at hz
      exact (Finset.mem_union.mp hz).elim S.not_mem_I_x S.not_mem_J_x
    exact Finset.mem_erase.mpr ⟨hzx, hzB⟩
  have hcard_erase : (S.B.erase S.x).card = n - 1 := by
    rw [Finset.card_erase_of_mem S.hxB, S.hcard]
  have hunion := Finset.card_union_add_card_inter S.I S.J
  rw [S.I_card, S.J_card] at hunion
  have hle : (S.I ∪ S.J).card ≤ n - 1 := by
    rw [← hcard_erase]
    exact Finset.card_le_card hsub
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hLD : S.L + S.D = n := S.hLD
  omega

lemma inter_card : (S.I ∩ S.J).card = 1 := by
  have h1 : (S.I ∩ S.J).card ≤ 1 := chainSet_inter_card_le_one S.hrow S.hcol S.hrow2 S.hcol2
  have h2 := S.inter_card_ge
  omega

/-- The two chains meet in exactly one cell. -/
lemma exists_meet : ∃ p : Point n, S.I ∩ S.J = {p} :=
  Finset.card_eq_one.mp S.inter_card

/-- A black cell different from `x` lies on one of the two chains. -/
lemma mem_union_of_mem_of_ne {z : Point n} (hz : z ∈ S.B) (hzx : z ≠ S.x) :
    z ∈ S.I ∪ S.J := by
  by_contra h
  have hsd : z ∈ S.B \ (S.I ∪ S.J) := Finset.mem_sdiff.mpr ⟨hz, h⟩
  rw [S.sdiff_eq] at hsd
  exact hzx (Finset.mem_singleton.mp hsd)

/-- The row of `x`. -/
def rx : Fin n := S.x.1

/-- The column of `x`. -/
def cx : Fin n := S.x.2

lemma x_eq : S.x = (S.rx, S.cx) := rfl

end Setup

/-! ## The permutation map `σ` -/

variable {S : Setup n}

/-- The column of the black cell of row `r`. -/
noncomputable def sigmaOf (B : Finset (Point n)) (hcard : B.card = n)
    (hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q) (r : Fin n) : Fin n :=
  Classical.choose (exists_black_row hcard hinjrow r)

lemma sigmaOf_mem (B : Finset (Point n)) (hcard : B.card = n)
    (hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q) (r : Fin n) :
    (r, sigmaOf B hcard hinjrow r) ∈ B :=
  Classical.choose_spec (exists_black_row hcard hinjrow r)

/-- `σ` of the setup. -/
noncomputable def Setup.sigma (S : Setup n) : Fin n → Fin n :=
  sigmaOf S.B S.hcard S.hinjrow

lemma Setup.sigma_mem : ∀ r : Fin n, (r, S.sigma r) ∈ S.B :=
  sigmaOf_mem S.B S.hcard S.hinjrow

/-- A cell is black iff its column is the `σ` of its row. -/
lemma Setup.mem_B_iff {z : Point n} : z ∈ S.B ↔ z.2 = S.sigma z.1 := by
  constructor
  · intro hz
    have h := S.hinjrow z hz (z.1, S.sigma z.1) (S.sigma_mem z.1) rfl
    exact congrArg Prod.snd h
  · intro hz
    have h : z = (z.1, S.sigma z.1) := Prod.ext rfl hz
    rw [h]
    exact S.sigma_mem z.1

lemma Setup.sigma_injective : Function.Injective S.sigma := by
  intro a b hab
  have h := S.hinjcol (a, S.sigma a) (S.sigma_mem a) (b, S.sigma b) (S.sigma_mem b)
    (by simpa using hab)
  exact congrArg Prod.fst h

lemma Setup.sigma_surjective : Function.Surjective S.sigma :=
  Finite.injective_iff_surjective.mp S.sigma_injective

/-! ## Which chain a cell belongs to -/

/-- For a row above `k`, an `I`-cell has its column below `cst`. -/
lemma Setup.mem_I_imp_of_lt {k cst : Fin n} (hkI : (k, cst) ∈ S.I)
    {r : Fin n} (hr : r.val < k.val) (hrx : r ≠ S.rx) :
    (r, S.sigma r) ∈ S.I → (S.sigma r).val < cst.val := by
  intro hI
  simp only [Setup.I, chainSet, Finset.mem_image, Finset.mem_univ, true_and] at hI hkI
  obtain ⟨i, hi⟩ := hI
  obtain ⟨i0, hi0⟩ := hkI
  have hrowi : S.row i = r := (congrArg Prod.fst hi)
  have hcoli : S.col i = S.sigma r := (congrArg Prod.snd hi)
  have hrowi0 : S.row i0 = k := (congrArg Prod.fst hi0)
  have hcoli0 : S.col i0 = cst := (congrArg Prod.snd hi0)
  have h1 : S.row i < S.row i0 := by rw [hrowi, hrowi0]; exact hr
  have h2 : i < i0 := lt_of_lt_of_monotone S.hrow h1
  have h3 : S.col i < S.col i0 := S.hcol i i0 h2
  rw [hcoli, hcoli0] at h3
  exact h3

/-- For a row above `k`, a `J`-cell has its column above `cst`. -/
lemma Setup.mem_J_imp_of_lt {k cst : Fin n} (hkJ : (k, cst) ∈ S.J)
    {r : Fin n} (hr : r.val < k.val) :
    (r, S.sigma r) ∈ S.J → cst.val < (S.sigma r).val := by
  intro hJ
  simp only [Setup.J, chainSet, Finset.mem_image, Finset.mem_univ, true_and] at hJ hkJ
  obtain ⟨i, hi⟩ := hJ
  obtain ⟨i0, hi0⟩ := hkJ
  have hrowi : S.row2 i = r := (congrArg Prod.fst hi)
  have hcoli : S.col2 i = S.sigma r := (congrArg Prod.snd hi)
  have hrowi0 : S.row2 i0 = k := (congrArg Prod.fst hi0)
  have hcoli0 : S.col2 i0 = cst := (congrArg Prod.snd hi0)
  have h1 : S.row2 i < S.row2 i0 := by rw [hrowi, hrowi0]; exact hr
  have h2 : i < i0 := lt_of_lt_of_monotone S.hrow2 h1
  have h3 : S.col2 i0 < S.col2 i := S.hcol2 i i0 h2
  rw [hcoli, hcoli0] at h3
  exact h3

/-- For a row below `k`, an `I`-cell has its column above `cst`. -/
lemma Setup.mem_I_imp_of_gt {k cst : Fin n} (hkI : (k, cst) ∈ S.I)
    {r : Fin n} (hr : k.val < r.val) :
    (r, S.sigma r) ∈ S.I → cst.val < (S.sigma r).val := by
  intro hI
  simp only [Setup.I, chainSet, Finset.mem_image, Finset.mem_univ, true_and] at hI hkI
  obtain ⟨i, hi⟩ := hI
  obtain ⟨i0, hi0⟩ := hkI
  have hrowi : S.row i = r := (congrArg Prod.fst hi)
  have hcoli : S.col i = S.sigma r := (congrArg Prod.snd hi)
  have hrowi0 : S.row i0 = k := (congrArg Prod.fst hi0)
  have hcoli0 : S.col i0 = cst := (congrArg Prod.snd hi0)
  have h1 : S.row i0 < S.row i := by rw [hrowi, hrowi0]; exact hr
  have h2 : i0 < i := lt_of_lt_of_monotone S.hrow h1
  have h3 : S.col i0 < S.col i := S.hcol i0 i h2
  rw [hcoli, hcoli0] at h3
  exact h3

/-- For a row below `k`, a `J`-cell has its column below `cst`. -/
lemma Setup.mem_J_imp_of_gt {k cst : Fin n} (hkJ : (k, cst) ∈ S.J)
    {r : Fin n} (hr : k.val < r.val) :
    (r, S.sigma r) ∈ S.J → (S.sigma r).val < cst.val := by
  intro hJ
  simp only [Setup.J, chainSet, Finset.mem_image, Finset.mem_univ, true_and] at hJ hkJ
  obtain ⟨i, hi⟩ := hJ
  obtain ⟨i0, hi0⟩ := hkJ
  have hrowi : S.row2 i = r := (congrArg Prod.fst hi)
  have hcoli : S.col2 i = S.sigma r := (congrArg Prod.snd hi)
  have hrowi0 : S.row2 i0 = k := (congrArg Prod.fst hi0)
  have hcoli0 : S.col2 i0 = cst := (congrArg Prod.snd hi0)
  have h1 : S.row2 i0 < S.row2 i := by rw [hrowi, hrowi0]; exact hr
  have h2 : i0 < i := lt_of_lt_of_monotone S.hrow2 h1
  have h3 : S.col2 i < S.col2 i0 := S.hcol2 i0 i h2
  rw [hcoli, hcoli0] at h3
  exact h3

/-- For a row above `k`, a black cell different from `x` is on `I` iff its column is
below `cst`. -/
lemma Setup.mem_I_iff_of_lt {k cst : Fin n} (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    {r : Fin n} (hr : r.val < k.val) (hrx : r ≠ S.rx) :
    (r, S.sigma r) ∈ S.I ↔ (S.sigma r).val < cst.val := by
  constructor
  · exact S.mem_I_imp_of_lt hkI hr hrx
  · intro hlt
    have hzB : (r, S.sigma r) ∈ S.B := S.sigma_mem r
    have hzx : (r, S.sigma r) ≠ S.x := by
      intro h
      exact hrx (congrArg Prod.fst h)
    rcases Finset.mem_union.mp (S.mem_union_of_mem_of_ne hzB hzx) with hI | hJ
    · exact hI
    · have := S.mem_J_imp_of_lt hkJ hr hJ
      omega

/-- For a row above `k`, a black cell different from `x` is on `J` iff its column is
above `cst`. -/
lemma Setup.mem_J_iff_of_lt {k cst : Fin n} (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    {r : Fin n} (hr : r.val < k.val) (hrx : r ≠ S.rx) :
    (r, S.sigma r) ∈ S.J ↔ cst.val < (S.sigma r).val := by
  constructor
  · exact S.mem_J_imp_of_lt hkJ hr
  · intro hlt
    have hzB : (r, S.sigma r) ∈ S.B := S.sigma_mem r
    have hzx : (r, S.sigma r) ≠ S.x := by
      intro h
      exact hrx (congrArg Prod.fst h)
    rcases Finset.mem_union.mp (S.mem_union_of_mem_of_ne hzB hzx) with hI | hJ
    · have := S.mem_I_imp_of_lt hkI hr hrx hI
      omega
    · exact hJ

/-- For a row below `k`, a black cell different from `x` is on `I` iff its column is
above `cst`. -/
lemma Setup.mem_I_iff_of_gt {k cst : Fin n} (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    {r : Fin n} (hr : k.val < r.val) (hrx : r ≠ S.rx) :
    (r, S.sigma r) ∈ S.I ↔ cst.val < (S.sigma r).val := by
  constructor
  · exact S.mem_I_imp_of_gt hkI hr
  · intro hlt
    have hzB : (r, S.sigma r) ∈ S.B := S.sigma_mem r
    have hzx : (r, S.sigma r) ≠ S.x := by
      intro h
      exact hrx (congrArg Prod.fst h)
    rcases Finset.mem_union.mp (S.mem_union_of_mem_of_ne hzB hzx) with hI | hJ
    · exact hI
    · have := S.mem_J_imp_of_gt hkJ hr hJ
      omega

/-- For a row below `k`, a black cell different from `x` is on `J` iff its column is
below `cst`. -/
lemma Setup.mem_J_iff_of_gt {k cst : Fin n} (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    {r : Fin n} (hr : k.val < r.val) (hrx : r ≠ S.rx) :
    (r, S.sigma r) ∈ S.J ↔ (S.sigma r).val < cst.val := by
  constructor
  · exact S.mem_J_imp_of_gt hkJ hr
  · intro hlt
    have hzB : (r, S.sigma r) ∈ S.B := S.sigma_mem r
    have hzx : (r, S.sigma r) ≠ S.x := by
      intro h
      exact hrx (congrArg Prod.fst h)
    rcases Finset.mem_union.mp (S.mem_union_of_mem_of_ne hzB hzx) with hI | hJ
    · have := S.mem_I_imp_of_gt hkI hr hI
      omega
    · exact hJ

/-! ## Monotonicity of `σ` along the chains -/

lemma Setup.chain_mono_I {r r' : Fin n}
    (hr : (r, S.sigma r) ∈ S.I) (hr' : (r', S.sigma r') ∈ S.I)
    (h : r.val < r'.val) : (S.sigma r).val < (S.sigma r').val := by
  simp only [Setup.I, chainSet, Finset.mem_image, Finset.mem_univ, true_and] at hr hr'
  obtain ⟨i, hi⟩ := hr
  obtain ⟨i', hi'⟩ := hr'
  have hrowi : S.row i = r := (congrArg Prod.fst hi)
  have hcoli : S.col i = S.sigma r := (congrArg Prod.snd hi)
  have hrowi' : S.row i' = r' := (congrArg Prod.fst hi')
  have hcoli' : S.col i' = S.sigma r' := (congrArg Prod.snd hi')
  have h1 : S.row i < S.row i' := by rw [hrowi, hrowi']; exact h
  have h2 : i < i' := lt_of_lt_of_monotone S.hrow h1
  have h3 : S.col i < S.col i' := S.hcol i i' h2
  rw [hcoli, hcoli'] at h3
  exact h3

lemma Setup.chain_mono_J {r r' : Fin n}
    (hr : (r, S.sigma r) ∈ S.J) (hr' : (r', S.sigma r') ∈ S.J)
    (h : r.val < r'.val) : (S.sigma r').val < (S.sigma r).val := by
  simp only [Setup.J, chainSet, Finset.mem_image, Finset.mem_univ, true_and] at hr hr'
  obtain ⟨i, hi⟩ := hr
  obtain ⟨i', hi'⟩ := hr'
  have hrowi : S.row2 i = r := (congrArg Prod.fst hi)
  have hcoli : S.col2 i = S.sigma r := (congrArg Prod.snd hi)
  have hrowi' : S.row2 i' = r' := (congrArg Prod.fst hi')
  have hcoli' : S.col2 i' = S.sigma r' := (congrArg Prod.snd hi')
  have h1 : S.row2 i < S.row2 i' := by rw [hrowi, hrowi']; exact h
  have h2 : i < i' := lt_of_lt_of_monotone S.hrow2 h1
  have h3 : S.col2 i' < S.col2 i := S.hcol2 i i' h2
  rw [hcoli, hcoli'] at h3
  exact h3

end Submission.Obl.FreeSlack__slot
