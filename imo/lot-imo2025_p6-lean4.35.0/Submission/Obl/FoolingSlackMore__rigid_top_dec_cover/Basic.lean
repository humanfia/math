import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Submission.Obl.FoolingSlackMore__rigid_top_dec_cover.Basic`

Vocabulary for the cover lemma `Submission.FoolingSlackMore.rigid_top_dec_cover` (o198): the
two given chains, the `V`/`H` star flags of a black cell at a cut `(u, v)`, the four quadrant
regions and the four positional relations between a `V`-source and an `H`-source, the
"forced" predicate, and the explicit candidate cover `CSet` and coin set `CoinSet`.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_cover

open Imo2025P6

/-! ## The chains -/

/-- `p` lies on the given increasing chain. -/
def OnI {n : ℕ} {L : ℕ} (row col : Fin L → Fin n) (p : Point n) : Prop :=
  ∃ i : Fin L, (row i, col i) = p

/-- `p` lies on the given decreasing chain. -/
def OnJ {n : ℕ} {D : ℕ} (row2 col2 : Fin D → Fin n) (p : Point n) : Prop :=
  ∃ j : Fin D, (row2 j, col2 j) = p

/-- `p` lies on one of the two given chains. -/
def OnChain {n : ℕ} {L D : ℕ} (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n)
    (p : Point n) : Prop :=
  OnI row col p ∨ OnJ row2 col2 p

/-! ## Star flags at a cut `(u, v)` -/

/-- `w` is the vertical flag of the black cell `p` at the cut `(u, v)`: the cell above `p` if `p`
lies above the cut, the cell below `p` if `p` lies on or below it.  (This is the second disjunct
of the star formula of the frozen statement, with `x = p` and the star cell `z = w`.) -/
def IsVFlag {n : ℕ} (u : ℕ) (w p : Point n) : Prop :=
  p.2 = w.2 ∧
    ((p.1.val < u ∧ w.1.val + 1 = p.1.val) ∨ (u ≤ p.1.val ∧ p.1.val + 1 = w.1.val))

/-- `w` is the vertical flag above the black cell `p`. -/
def IsAbove {n : ℕ} (u : ℕ) (w p : Point n) : Prop :=
  p.2 = w.2 ∧ p.1.val < u ∧ w.1.val + 1 = p.1.val

/-- `w` is the vertical flag below the black cell `p`. -/
def IsBelow {n : ℕ} (u : ℕ) (w p : Point n) : Prop :=
  p.2 = w.2 ∧ u ≤ p.1.val ∧ p.1.val + 1 = w.1.val

/-- `w` is the horizontal flag of the black cell `p` at the cut `(u, v)`: the cell left of `p` if
`p` lies left of the cut, the cell right of `p` if `p` lies on or right of it.  (This is the
third disjunct of the star formula of the frozen statement.) -/
def IsHFlag {n : ℕ} (v : ℕ) (w p : Point n) : Prop :=
  p.1 = w.1 ∧
    ((p.2.val < v ∧ w.2.val + 1 = p.2.val) ∨ (v ≤ p.2.val ∧ p.2.val + 1 = w.2.val))

/-- `w` is the horizontal flag left of the black cell `p`. -/
def IsLeftF {n : ℕ} (v : ℕ) (w p : Point n) : Prop :=
  p.1 = w.1 ∧ p.2.val < v ∧ w.2.val + 1 = p.2.val

/-- `w` is the horizontal flag right of the black cell `p`. -/
def IsRightF {n : ℕ} (v : ℕ) (w p : Point n) : Prop :=
  p.1 = w.1 ∧ v ≤ p.2.val ∧ p.2.val + 1 = w.2.val

lemma isVFlag_iff {n : ℕ} {u : ℕ} {w p : Point n} :
    IsVFlag u w p ↔ IsAbove u w p ∨ IsBelow u w p := by
  unfold IsVFlag IsAbove IsBelow
  tauto

lemma isHFlag_iff {n : ℕ} {v : ℕ} {w p : Point n} :
    IsHFlag v w p ↔ IsLeftF v w p ∨ IsRightF v w p := by
  unfold IsHFlag IsLeftF IsRightF
  tauto

/-! ## The four quadrant regions and positional relations -/

def InNW {n : ℕ} (u v : ℕ) (p : Point n) : Prop := p.1.val < u ∧ p.2.val < v
def InNE {n : ℕ} (u v : ℕ) (p : Point n) : Prop := p.1.val < u ∧ v ≤ p.2.val
def InSW {n : ℕ} (u v : ℕ) (p : Point n) : Prop := u ≤ p.1.val ∧ p.2.val < v
def InSE {n : ℕ} (u v : ℕ) (p : Point n) : Prop := u ≤ p.1.val ∧ v ≤ p.2.val

/-- `x` is south-east of `y` in the north-west quadrant. -/
def RelNW {n : ℕ} (x y : Point n) : Prop := y.1.val < x.1.val ∧ x.2.val < y.2.val
/-- `x` is south-west of `y` in the north-east quadrant. -/
def RelNE {n : ℕ} (x y : Point n) : Prop := y.1.val < x.1.val ∧ y.2.val < x.2.val
/-- `x` is north-west of `y` in the south-west quadrant. -/
def RelSW {n : ℕ} (x y : Point n) : Prop := x.1.val < y.1.val ∧ x.2.val < y.2.val
/-- `x` is north-east of `y` in the south-east quadrant. -/
def RelSE {n : ℕ} (x y : Point n) : Prop := x.1.val < y.1.val ∧ y.2.val < x.2.val

/-- `Rel u v x y` is the hypothesis of one of the four covering clauses of the frozen statement
for the pair `(x, y)` (`x` the `V`-source, `y` the `H`-source). -/
def Rel {n : ℕ} (u v : ℕ) (x y : Point n) : Prop :=
  (InNW u v x ∧ InNW u v y ∧ RelNW x y) ∨
  (InNE u v x ∧ InNE u v y ∧ RelNE x y) ∨
  (InSW u v x ∧ InSW u v y ∧ RelSW x y) ∨
  (InSE u v x ∧ InSE u v y ∧ RelSE x y)

/-! ## The candidate cover -/

/-- The black cells on one of the two chains. -/
noncomputable def ChainSet {n : ℕ} {L D : ℕ} (row col : Fin L → Fin n)
    (row2 col2 : Fin D → Fin n) (B : Finset (Point n)) : Finset (Point n) := by
  classical
  exact B.filter (fun z => OnChain row col row2 col2 z)

/-- The black cells off both chains. -/
noncomputable def OffChain {n : ℕ} {L D : ℕ} (row col : Fin L → Fin n)
    (row2 col2 : Fin D → Fin n) (B : Finset (Point n)) : Finset (Point n) := by
  classical
  exact B.filter (fun z => ¬ OnChain row col row2 col2 z)

lemma mem_ChainSet_iff {n : ℕ} {L D : ℕ} {row col : Fin L → Fin n}
    {row2 col2 : Fin D → Fin n} {B : Finset (Point n)} {z : Point n} :
    z ∈ ChainSet row col row2 col2 B ↔ z ∈ B ∧ OnChain row col row2 col2 z := by
  simp only [ChainSet, Finset.mem_filter]

/-- The off-chain cell `z` is *forced* if a chain cell lies in `Rel z ·` with it. -/
def Forced {n : ℕ} {L D : ℕ} (u v : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n)
    (B : Finset (Point n)) (z : Point n) : Prop :=
  ∃ c ∈ B, OnChain row col row2 col2 c ∧ Rel u v z c

/-- The explicit candidate cover: for every off-chain cell, its `V`-flag if it is forced and its
`H`-flag otherwise (only when that flag lies on the board). -/
noncomputable def CSet {n : ℕ} {L D : ℕ} (u v : ℕ) (row col : Fin L → Fin n)
    (row2 col2 : Fin D → Fin n) (B : Finset (Point n)) : Finset (Point n) := by
  classical
  exact Finset.univ.filter (fun w => ∃ z ∈ OffChain row col row2 col2 B,
    (Forced u v row col row2 col2 B z ∧ IsVFlag u w z) ∨
    (¬ Forced u v row col row2 col2 B z ∧ IsHFlag v w z))

/-- A cell that is both a vertical and a horizontal star flag of black cells (a "coin"). -/
def IsCoin {n : ℕ} (B : Finset (Point n)) (u v : ℕ) (w : Point n) : Prop :=
  (∃ x ∈ B, IsVFlag u w x) ∧ (∃ x ∈ B, IsHFlag v w x)

/-- The coin cells of the star. -/
noncomputable def CoinSet {n : ℕ} (B : Finset (Point n)) (u v : ℕ) : Finset (Point n) := by
  classical
  exact Finset.univ.filter (fun w => IsCoin B u v w)

/-- The cover `W` of the frozen statement: the candidate cover minus the coin cells. -/
noncomputable def WSet {n : ℕ} {L D : ℕ} (u v : ℕ) (row col : Fin L → Fin n)
    (row2 col2 : Fin D → Fin n) (B : Finset (Point n)) : Finset (Point n) :=
  CSet u v row col row2 col2 B \ CoinSet B u v

/-! ## Elementary facts about flags -/

/-- A vertical flag determines its source cell. -/
lemma IsVFlag.unique_src {n : ℕ} {u : ℕ} {w p p' : Point n}
    (h : IsVFlag u w p) (h' : IsVFlag u w p') : p = p' := by
  rw [isVFlag_iff] at h h'
  rcases h with ⟨h2, h1, h3⟩ | ⟨h2, h1, h3⟩ <;>
    rcases h' with ⟨h2', h1', h3'⟩ | ⟨h2', h1', h3'⟩
  · exact Prod.ext (Fin.ext (by omega)) (h2.trans h2'.symm)
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) (h2.trans h2'.symm)

/-- A vertical flag determines the star cell. -/
lemma IsVFlag.unique_cell {n : ℕ} {u : ℕ} {w w' p : Point n}
    (h : IsVFlag u w p) (h' : IsVFlag u w' p) : w = w' := by
  rw [isVFlag_iff] at h h'
  rcases h with ⟨h2, h1, h3⟩ | ⟨h2, h1, h3⟩ <;>
    rcases h' with ⟨h2', h1', h3'⟩ | ⟨h2', h1', h3'⟩
  · exact Prod.ext (Fin.ext (by omega)) (h2.symm.trans h2')
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) (h2.symm.trans h2')

/-- A horizontal flag determines its source cell. -/
lemma IsHFlag.unique_src {n : ℕ} {v : ℕ} {w p p' : Point n}
    (h : IsHFlag v w p) (h' : IsHFlag v w p') : p = p' := by
  rw [isHFlag_iff] at h h'
  rcases h with ⟨h2, h1, h3⟩ | ⟨h2, h1, h3⟩ <;>
    rcases h' with ⟨h2', h1', h3'⟩ | ⟨h2', h1', h3'⟩
  · exact Prod.ext (h2.trans h2'.symm) (Fin.ext (by omega))
  · omega
  · omega
  · exact Prod.ext (h2.trans h2'.symm) (Fin.ext (by omega))

/-- A horizontal flag determines the star cell. -/
lemma IsHFlag.unique_cell {n : ℕ} {v : ℕ} {w w' p : Point n}
    (h : IsHFlag v w p) (h' : IsHFlag v w' p) : w = w' := by
  rw [isHFlag_iff] at h h'
  rcases h with ⟨h2, h1, h3⟩ | ⟨h2, h1, h3⟩ <;>
    rcases h' with ⟨h2', h1', h3'⟩ | ⟨h2', h1', h3'⟩
  · exact Prod.ext (h2.symm.trans h2') (Fin.ext (by omega))
  · omega
  · omega
  · exact Prod.ext (h2.symm.trans h2') (Fin.ext (by omega))

/-! ## Regions and relations: transitivity and antichains -/

/-- The four regions are pairwise disjoint. -/
lemma InNW.notInNE {n : ℕ} {u v : ℕ} {p : Point n} (h : InNW u v p) : ¬ InNE u v p := by
  unfold InNW InNE at *; omega

lemma InNW.notInSW {n : ℕ} {u v : ℕ} {p : Point n} (h : InNW u v p) : ¬ InSW u v p := by
  unfold InNW InSW at *; omega

lemma InNW.notInSE {n : ℕ} {u v : ℕ} {p : Point n} (h : InNW u v p) : ¬ InSE u v p := by
  unfold InNW InSE at *; omega

lemma InNE.notInSW {n : ℕ} {u v : ℕ} {p : Point n} (h : InNE u v p) : ¬ InSW u v p := by
  unfold InNE InSW at *; omega

lemma InNE.notInSE {n : ℕ} {u v : ℕ} {p : Point n} (h : InNE u v p) : ¬ InSE u v p := by
  unfold InNE InSE at *; omega

lemma InSW.notInSE {n : ℕ} {u v : ℕ} {p : Point n} (h : InSW u v p) : ¬ InSE u v p := by
  unfold InSW InSE at *; omega

/-- `Rel` is transitive. -/
theorem Rel.trans {n : ℕ} {u v : ℕ} {x y z : Point n}
    (h1 : Rel u v x y) (h2 : Rel u v y z) : Rel u v x z := by
  rcases h1 with ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ | ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ |
    ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ | ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ <;>
  rcases h2 with ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ | ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ |
    ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ | ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩
  · exact Or.inl ⟨⟨a1, a2⟩, ⟨b3, b4⟩, by omega, by omega⟩
  · omega
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inl ⟨⟨a1, a2⟩, ⟨b3, b4⟩, by omega, by omega⟩)
  · omega
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inl ⟨⟨a1, a2⟩, ⟨b3, b4⟩, by omega, by omega⟩))
  · omega
  · omega
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inr ⟨⟨a1, a2⟩, ⟨b3, b4⟩, by omega, by omega⟩))

/-- The cut condition for the increasing chain. -/
lemma OnI.cut {n : ℕ} {u v : ℕ} {L : ℕ} {row col : Fin L → Fin n}
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    {p : Point n} (hp : OnI row col p) : p.1.val < u ↔ p.2.val < v := by
  obtain ⟨i, rfl⟩ := hp
  exact hcutI i

/-- The cut condition for the decreasing chain. -/
lemma OnJ.cut {n : ℕ} {u v : ℕ} {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    {p : Point n} (hp : OnJ row2 col2 p) : p.1.val < u ↔ v ≤ p.2.val := by
  obtain ⟨j, rfl⟩ := hp
  exact hcutJ j

/-- Strict monotonicity of the increasing chain's rows, as an iff. -/
lemma row_lt_iff {n : ℕ} {L : ℕ} {row : Fin L → Fin n}
    (h : ∀ i j : Fin L, i < j → row i < row j) (i j : Fin L) : row i < row j ↔ i < j := by
  constructor
  · intro hlt
    by_contra hle
    push_neg at hle
    rcases lt_or_eq_of_le hle with hji | heq
    · exact absurd (h j i hji) (not_lt.mpr (le_of_lt hlt))
    · subst heq; exact absurd hlt (lt_irrefl _)
  · exact h i j

/-- Strict monotonicity of the increasing chain's columns, as an iff. -/
lemma col_lt_iff {n : ℕ} {L : ℕ} {col : Fin L → Fin n}
    (h : ∀ i j : Fin L, i < j → col i < col j) (i j : Fin L) : col i < col j ↔ i < j := by
  constructor
  · intro hlt
    by_contra hle
    push_neg at hle
    rcases lt_or_eq_of_le hle with hji | heq
    · exact absurd (h j i hji) (not_lt.mpr (le_of_lt hlt))
    · subst heq; exact absurd hlt (lt_irrefl _)
  · exact h i j

/-- Strict monotonicity of the decreasing chain's rows, as an iff. -/
lemma row2_lt_iff {n : ℕ} {D : ℕ} {row2 : Fin D → Fin n}
    (h : ∀ i j : Fin D, i < j → row2 i < row2 j) (i j : Fin D) : row2 i < row2 j ↔ i < j := by
  constructor
  · intro hlt
    by_contra hle
    push_neg at hle
    rcases lt_or_eq_of_le hle with hji | heq
    · exact absurd (h j i hji) (not_lt.mpr (le_of_lt hlt))
    · subst heq; exact absurd hlt (lt_irrefl _)
  · exact h i j

/-- Strict antitonicity of the decreasing chain's columns, as an iff. -/
lemma col2_lt_iff {n : ℕ} {D : ℕ} {col2 : Fin D → Fin n}
    (h : ∀ i j : Fin D, i < j → col2 j < col2 i) (i j : Fin D) : col2 i < col2 j ↔ j < i := by
  constructor
  · intro hlt
    by_contra hle
    push_neg at hle
    rcases lt_or_eq_of_le hle with hji | heq
    · exact absurd (h i j hji) (not_lt.mpr (le_of_lt hlt))
    · subst heq; exact absurd hlt (lt_irrefl _)
  · exact h j i

/-- In each region, a cell of a chain must be a cell of the chain matching the region, and two
chain cells are never in relation `Rel`. -/
theorem Rel.antichain {n : ℕ} {u v : ℕ} {L D : ℕ} {row col : Fin L → Fin n}
    {row2 col2 : Fin D → Fin n}
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    (hIr : ∀ i j : Fin L, i < j → row i < row j)
    (hIc : ∀ i j : Fin L, i < j → col i < col j)
    (hJr : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJc : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {x y : Point n} (hrel : Rel u v x y)
    (hx : OnChain row col row2 col2 x) (hy : OnChain row col row2 col2 y) : False := by
  rcases hrel with ⟨⟨ax1, ax2⟩, ⟨ay1, ay2⟩, hxy1, hxy2⟩ |
    ⟨⟨ax1, ax2⟩, ⟨ay1, ay2⟩, hxy1, hxy2⟩ |
    ⟨⟨ax1, ax2⟩, ⟨ay1, ay2⟩, hxy1, hxy2⟩ |
    ⟨⟨ax1, ax2⟩, ⟨ay1, ay2⟩, hxy1, hxy2⟩
  · -- north-west: both are cells of the increasing chain
    have hxI : OnI row col x := by
      rcases hx with h | h
      · exact h
      · exact absurd ((OnJ.cut hcutJ h).1 ax1) (by omega)
    have hyI : OnI row col y := by
      rcases hy with h | h
      · exact h
      · exact absurd ((OnJ.cut hcutJ h).1 ay1) (by omega)
    obtain ⟨i, hi⟩ := hxI
    obtain ⟨k, hk⟩ := hyI
    have hx1 : (row i).val = x.1.val := congrArg (fun p : Point n => p.1.val) hi
    have hx2 : (col i).val = x.2.val := congrArg (fun p : Point n => p.2.val) hi
    have hy1 : (row k).val = y.1.val := congrArg (fun p : Point n => p.1.val) hk
    have hy2 : (col k).val = y.2.val := congrArg (fun p : Point n => p.2.val) hk
    have hki : k < i := by
      exact (row_lt_iff hIr k i).1 (by show (row k).val < (row i).val; omega)
    have hcol : (col k).val < (col i).val := hIc k i hki
    omega
  · -- north-east: both are cells of the decreasing chain
    have hxJ : OnJ row2 col2 x := by
      rcases hx with h | h
      · exact absurd ((OnI.cut hcutI h).1 ax1) (by omega)
      · exact h
    have hyJ : OnJ row2 col2 y := by
      rcases hy with h | h
      · exact absurd ((OnI.cut hcutI h).1 ay1) (by omega)
      · exact h
    obtain ⟨i, hi⟩ := hxJ
    obtain ⟨k, hk⟩ := hyJ
    have hx1 : (row2 i).val = x.1.val := congrArg (fun p : Point n => p.1.val) hi
    have hx2 : (col2 i).val = x.2.val := congrArg (fun p : Point n => p.2.val) hi
    have hy1 : (row2 k).val = y.1.val := congrArg (fun p : Point n => p.1.val) hk
    have hy2 : (col2 k).val = y.2.val := congrArg (fun p : Point n => p.2.val) hk
    have hki : k < i := by
      exact (row2_lt_iff hJr k i).1 (by show (row2 k).val < (row2 i).val; omega)
    have hcol : (col2 i).val < (col2 k).val := hJc k i hki
    omega
  · -- south-west: both are cells of the decreasing chain
    have hxJ : OnJ row2 col2 x := by
      rcases hx with h | h
      · exact absurd ((OnI.cut hcutI h).2 ax2) (by omega)
      · exact h
    have hyJ : OnJ row2 col2 y := by
      rcases hy with h | h
      · exact absurd ((OnI.cut hcutI h).2 ay2) (by omega)
      · exact h
    obtain ⟨i, hi⟩ := hxJ
    obtain ⟨k, hk⟩ := hyJ
    have hx1 : (row2 i).val = x.1.val := congrArg (fun p : Point n => p.1.val) hi
    have hx2 : (col2 i).val = x.2.val := congrArg (fun p : Point n => p.2.val) hi
    have hy1 : (row2 k).val = y.1.val := congrArg (fun p : Point n => p.1.val) hk
    have hy2 : (col2 k).val = y.2.val := congrArg (fun p : Point n => p.2.val) hk
    have hik : i < k := by
      exact (row2_lt_iff hJr i k).1 (by show (row2 i).val < (row2 k).val; omega)
    have hcol : (col2 k).val < (col2 i).val := hJc i k hik
    omega
  · -- south-east: both are cells of the increasing chain
    have hxI : OnI row col x := by
      rcases hx with h | h
      · exact h
      · exact absurd ((OnJ.cut hcutJ h).2 ax2) (by omega)
    have hyI : OnI row col y := by
      rcases hy with h | h
      · exact h
      · exact absurd ((OnJ.cut hcutJ h).2 ay2) (by omega)
    obtain ⟨i, hi⟩ := hxI
    obtain ⟨k, hk⟩ := hyI
    have hx1 : (row i).val = x.1.val := congrArg (fun p : Point n => p.1.val) hi
    have hx2 : (col i).val = x.2.val := congrArg (fun p : Point n => p.2.val) hi
    have hy1 : (row k).val = y.1.val := congrArg (fun p : Point n => p.1.val) hk
    have hy2 : (col k).val = y.2.val := congrArg (fun p : Point n => p.2.val) hk
    have hik : i < k := by
      exact (row_lt_iff hIr i k).1 (by show (row i).val < (row k).val; omega)
    have hcol : (col i).val < (col k).val := hIc i k hik
    omega

end Submission.Obl.FoolingSlackMore__rigid_top_dec_cover
