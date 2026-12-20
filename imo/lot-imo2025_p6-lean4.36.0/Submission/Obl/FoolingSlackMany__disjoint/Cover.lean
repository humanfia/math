import Submission.Obl.FoolingSlackMany__disjoint.Conflict
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000

/-!
# o092 `FoolingSlackMany.disjoint` — the cover and the final assembly

For an off-chain black cell `x`, `forced x` says that some chain cell lies strictly above `x`
in `x`'s quadrant order.  The cover is

* the vertical flag of every off-chain forced cell, and
* the horizontal flag of every off-chain non-forced cell (when that flag exists).

It has at most `n - L - D` cells, covers every conflicting pair of star cells, and contains all
coin cells (cells that are both a vertical and a horizontal flag, which moreover never conflict).
Deleting the cover minus the coin cells leaves at least `2 n - 2 - s` separated white star
cells; a target-size subset is the required set.
-/

namespace Submission.Obl.FoolingSlackMany__disjoint

open Imo2025P6
open Submission.Lib.Fooling (BetweenBox Separated betweenBox_comm)
open Submission.Obl.FoolingSlackMore__rigid_top_dec_cut (CutSetup)
open Submission.Obl.FoolingSlackMore__rigid_top_dec_conflict (VFlag HFlag not_both_V not_both_H)
open Submission.Obl.FoolingSlackMore__rigid_top_dec_card_vflags (flagCell flagCell_row
  flagCell_isVFlag eq_flagCell)
open Submission.Obl.FoolingSlackMore__rigid_top_dec_card_hflags (flag_eq_of_same_source)

variable {n : ℕ}

/-! ## The horizontal flag cell -/

/-- The horizontal flag of `x` away from the cut column `v`.  For `x` in the first or last
column (where no flag exists) the definition is junk. -/
noncomputable def hflagCell (v : ℕ) (x : Point n) : Point n :=
  if h : x.2.val < v then
    (x.1, ⟨x.2.val - 1, by have := x.2.isLt; omega⟩)
  else if h2 : x.2.val + 1 < n then (x.1, ⟨x.2.val + 1, h2⟩)
  else x

lemma hflagCell_fst (v : ℕ) (x : Point n) : (hflagCell v x).1 = x.1 := by
  unfold hflagCell
  split_ifs <;> rfl

lemma hflagCell_snd_le {v : ℕ} {x : Point n} (hx0 : x.2.val ≠ 0) (hxN : x.2.val ≠ n - 1) :
    (hflagCell v x).2 = if x.2.val < v then ⟨x.2.val - 1, by have := x.2.isLt; omega⟩
      else ⟨x.2.val + 1, by have := x.2.isLt; omega⟩ := by
  unfold hflagCell
  by_cases h : x.2.val < v
  · rw [dif_pos h, if_pos h]
  · rw [dif_neg h, if_neg h]
    have h2 : x.2.val + 1 < n := by
      have := x.2.isLt
      omega
    rw [dif_pos h2]

/-- For a black cell in a column that is neither the first nor the last, `hflagCell` is its
horizontal flag. -/
lemma hflagCell_isHFlag {B : Finset (Point n)} {v : ℕ} {x : Point n} (hxB : x ∈ B)
    (hx0 : x.2.val ≠ 0) (hxN : x.2.val ≠ n - 1) :
    HFlag B v (hflagCell v x) x := by
  classical
  have hpos : 1 ≤ x.2.val := Nat.pos_of_ne_zero hx0
  have hltn : x.2.val + 1 < n := by
    have := x.2.isLt
    omega
  refine ⟨hxB, (hflagCell_fst v x).symm, ?_⟩
  by_cases h : x.2.val < v
  · left
    refine ⟨h, ?_⟩
    unfold hflagCell
    rw [dif_pos h]
    simp only [Fin.val_mk]
    omega
  · right
    refine ⟨by omega, ?_⟩
    unfold hflagCell
    rw [dif_neg h, dif_pos hltn]

/-- The horizontal flag of a fixed black cell is unique. -/
lemma eq_hflagCell {v : ℕ} {x z : Point n} (hx0 : x.2.val ≠ 0) (hxN : x.2.val ≠ n - 1)
    (hz1 : x.1 = z.1)
    (hz : (x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)) :
    z = hflagCell v x := by
  classical
  have hltn : x.2.val + 1 < n := by
    have := x.2.isLt
    omega
  have hzip : z.1 = (hflagCell v x).1 := by rw [hflagCell_fst, hz1]
  have hzsp : z.2.val = (hflagCell v x).2.val := by
    by_cases h : x.2.val < v
    · have h1 : z.2.val = x.2.val - 1 := by
        rcases hz with ⟨-, hh⟩ | ⟨hh, -⟩ <;> omega
      have h2 : (hflagCell v x).2.val = x.2.val - 1 := by
        unfold hflagCell
        rw [dif_pos h]
      omega
    · have h1 : z.2.val = x.2.val + 1 := by
        rcases hz with ⟨hh, -⟩ | ⟨-, hh⟩ <;> omega
      have h2 : (hflagCell v x).2.val = x.2.val + 1 := by
        unfold hflagCell
        rw [dif_neg h, dif_pos hltn]
      omega
  exact Prod.ext hzip (Fin.ext hzsp)

/-- A vertical-flag source is not in a boundary row. -/
lemma vflag_nonboundary (c : CutSetup n) {z x : Point n}
    (h : VFlag c.black c.u z x) : x.1.val ≠ 0 ∧ x.1.val ≠ n - 1 := by
  obtain ⟨-, -, hcase⟩ := h
  have hu1 := c.one_le_u
  have hu2 := c.u_le
  have hxlt : x.1.val < n := x.1.isLt
  have hzlt : z.1.val < n := z.1.isLt
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- A horizontal-flag source is not in a boundary column. -/
lemma hflag_nonboundary (c : CutSetup n) {z x : Point n}
    (h : HFlag c.black c.v z x) : x.2.val ≠ 0 ∧ x.2.val ≠ n - 1 := by
  obtain ⟨-, -, hcase⟩ := h
  have hv1 := c.one_le_v
  have hv2 := c.v_le
  have hxlt : x.2.val < n := x.2.isLt
  have hzlt : z.2.val < n := z.2.isLt
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-! ## The forced relation and the cover -/

/-- `x` is forced when some chain cell is above `x` in `x`'s quadrant order. -/
def forced (c : CutSetup n) (x : Point n) : Prop := ∃ y ∈ chainSet c, Prec c.u c.v x y

/-- A forced cell is not in a boundary row (its vertical flag exists). -/
lemma forced_nonboundary (c : CutSetup n) {x : Point n} (h : forced c x) :
    x.1.val ≠ 0 ∧ x.1.val ≠ n - 1 := by
  obtain ⟨y, -, hp⟩ := h
  have hu1 := c.one_le_u
  have hu2 := c.u_le
  have hy0 : 0 ≤ y.1.val := Nat.zero_le _
  have hyN : y.1.val < n := y.1.isLt
  have hxN : x.1.val < n := x.1.isLt
  rcases hp with ⟨a1, b1, a2, b2, r1, c1⟩ | ⟨a1, b1, a2, b2, r1, c1⟩ |
    ⟨a1, b1, a2, b2, r1, c1⟩ | ⟨a1, b1, a2, b2, r1, c1⟩ <;> constructor <;> omega

/-- The off-chain cells whose vertical flag is used. -/
noncomputable def CVA (c : CutSetup n) : Finset (Point n) := by
  classical
  exact (offSet c).filter (fun x => forced c x)

/-- The off-chain cells whose horizontal flag is used. -/
noncomputable def CHB (c : CutSetup n) : Finset (Point n) := by
  classical
  exact (offSet c).filter (fun x => ¬ forced c x ∧ x.2.val ≠ 0 ∧ x.2.val ≠ n - 1)

/-- The vertical part of the cover. -/
noncomputable def CV (c : CutSetup n) : Finset (Point n) :=
  (CVA c).image (flagCell c.u)

/-- The horizontal part of the cover. -/
noncomputable def CH (c : CutSetup n) : Finset (Point n) :=
  (CHB c).image (hflagCell c.v)

/-- The cover: vertical flags of forced off-chain cells and horizontal flags of unforced
off-chain cells. -/
noncomputable def C (c : CutSetup n) : Finset (Point n) := CV c ∪ CH c

lemma CVA_subset_offSet (c : CutSetup n) : CVA c ⊆ offSet c := by
  classical
  intro x hx
  exact (Finset.mem_filter.mp hx).1

lemma CHB_subset_offSet (c : CutSetup n) : CHB c ⊆ offSet c := by
  classical
  intro x hx
  exact (Finset.mem_filter.mp hx).1

lemma CVA_forced (c : CutSetup n) {x : Point n} (hx : x ∈ CVA c) : forced c x := by
  classical
  exact (Finset.mem_filter.mp hx).2

lemma CHB_notforced (c : CutSetup n) {x : Point n} (hx : x ∈ CHB c) : ¬ forced c x := by
  classical
  exact (Finset.mem_filter.mp hx).2.1

lemma CHB_nonboundary (c : CutSetup n) {x : Point n} (hx : x ∈ CHB c) :
    x.2.val ≠ 0 ∧ x.2.val ≠ n - 1 := by
  classical
  exact ⟨(Finset.mem_filter.mp hx).2.2.1, (Finset.mem_filter.mp hx).2.2.2⟩

lemma CV_subset_star (c : CutSetup n) : CV c ⊆ Star c := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hxoff := CVA_subset_offSet c hx
  have hxB : x ∈ c.black := offSet_subset c hxoff
  obtain ⟨hx0, hxN⟩ := forced_nonboundary c (CVA_forced c hx)
  have hV := flagCell_isVFlag (A := c.black) (u := c.u) hxB hx0 hxN
  rw [star_mem]
  exact Or.inr (Or.inl hV)

lemma CH_subset_star (c : CutSetup n) : CH c ⊆ Star c := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hxoff := CHB_subset_offSet c hx
  have hxB : x ∈ c.black := offSet_subset c hxoff
  obtain ⟨hx0, hxN⟩ := CHB_nonboundary c hx
  have hH := hflagCell_isHFlag (B := c.black) (v := c.v) hxB hx0 hxN
  rw [star_mem]
  exact Or.inr (Or.inr ⟨x, hxB, (hflagCell_fst c.v x).symm, hH.2.2⟩)

lemma C_subset_star (c : CutSetup n) : C c ⊆ Star c := by
  intro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact CV_subset_star c h
  · exact CH_subset_star c h

/-- **The cover has at most `n - L - D` cells.** -/
lemma C_card_le (c : CutSetup n) : (C c).card ≤ (offSet c).card := by
  have h1 : (CV c).card ≤ (CVA c).card := Finset.card_image_le
  have h2 : (CH c).card ≤ (CHB c).card := Finset.card_image_le
  have hdisj : Disjoint (CVA c) (CHB c) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact CHB_notforced c hy (CVA_forced c hx)
  have hsub : CVA c ∪ CHB c ⊆ offSet c := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact CVA_subset_offSet c h
    · exact CHB_subset_offSet c h
  have hcard : (CVA c).card + (CHB c).card = (CVA c ∪ CHB c).card :=
    (Finset.card_union_of_disjoint hdisj).symm
  calc (C c).card ≤ (CV c).card + (CH c).card := Finset.card_union_le ..
    _ ≤ (CVA c).card + (CHB c).card := Nat.add_le_add h1 h2
    _ = (CVA c ∪ CHB c).card := hcard
    _ ≤ (offSet c).card := Finset.card_le_card hsub

/-- Every conflicting pair whose first cell is a vertical flag of a black cell and whose second
is a horizontal flag of a black cell has an endpoint in the cover. -/
lemma covered_of_VH (c : CutSetup n) {x y z z' : Point n}
    (hxB : x ∈ c.black) (hyB : y ∈ c.black)
    (hzV : VFlag c.black c.u z x) (hzH : HFlag c.black c.v z' y)
    (hprec : Prec c.u c.v x y) : z ∈ C c ∨ z' ∈ C c := by
  -- if `x` is forced we use its vertical flag
  by_cases hxf : forced c x
  · have hxnotchain : x ∉ chainSet c := by
      intro hxc
      obtain ⟨w, hw, hp⟩ := hxf
      exact no_chain_prec c hxc hw hp
    have hxoff : x ∈ offSet c := by
      simp only [offSet, Finset.mem_filter]
      exact ⟨hxB, (fun hi => hxnotchain (Finset.mem_union_left _ hi)),
        (fun hj => hxnotchain (Finset.mem_union_right _ hj))⟩
    have hxA : x ∈ CVA c := by
      simp only [CVA, Finset.mem_filter]
      exact ⟨hxoff, hxf⟩
    have hx0 := forced_nonboundary c hxf
    left
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, ?_⟩)
    exact (eq_flagCell hx0.1 hx0.2 hzV.2.1 hzV.2.2).symm
  · -- otherwise `y` must be off-chain and unforced, and its horizontal flag is used
    have hynotchain : y ∉ chainSet c := fun hyc => hxf ⟨y, hyc, hprec⟩
    have hyoff : y ∈ offSet c := by
      simp only [offSet, Finset.mem_filter]
      exact ⟨hyB, (fun hi => hynotchain (Finset.mem_union_left _ hi)),
        (fun hj => hynotchain (Finset.mem_union_right _ hj))⟩
    have hnf : ¬ forced c y := by
      rintro ⟨w, hw, hp⟩
      exact hxf ⟨w, hw, prec_trans hprec hp⟩
    have hy0 := hflag_nonboundary c hzH
    have hyB' : y ∈ CHB c := by
      simp only [CHB, Finset.mem_filter]
      exact ⟨hyoff, hnf, hy0.1, hy0.2⟩
    right
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyB', ?_⟩)
    exact (eq_hflagCell hy0.1 hy0.2 hzH.2.1 hzH.2.2).symm

/-- **Every conflicting pair of star cells has an endpoint in the cover.** -/
lemma conflict_covered (c : CutSetup n) {z z' : Point n}
    (hz : z ∈ Star c) (hz' : z' ∈ Star c) (hne : z ≠ z')
    (hsep : ¬ ∃ b ∈ c.black, BetweenBox z z' b) : z ∈ C c ∨ z' ∈ C c := by
  classical
  haveI : NeZero n := ⟨by have := c.hn; omega⟩
  have hnot := Submission.FoolingSlackMore.rigid_top_dec_conflict n c.hn c.black c.hcard
    c.hrow c.hcol c.u c.v c.one_le_u c.u_le c.one_le_v c.v_le (Star c) (fun z => star_mem c z)
    z hz z' hz' hne hsep
  rcases conflict_sources hnot with ⟨x, hxB, y, hyB, hzV, hzH, hp⟩ |
      ⟨x, hxB, y, hyB, hzV, hzH, hp⟩
  · exact covered_of_VH c hxB hyB hzV hzH hp
  · have hsep' : ¬ ∃ b ∈ c.black, BetweenBox z' z b :=
      fun ⟨b, hb, hbox⟩ => hsep ⟨b, hb, betweenBox_comm hbox⟩
    rcases covered_of_VH c hxB hyB hzV hzH hp with h | h
    · exact Or.inr h
    · exact Or.inl h

/-! ## Coin cells -/

/-- A coin cell `w` (both a vertical and a horizontal flag) and its two sources are in the
same quadrant, with the horizontal source above the vertical source. -/
lemma prec_of_coin (c : CutSetup n) {w x y : Point n}
    (hV : VFlag c.black c.u w x) (hH : HFlag c.black c.v w y) : Prec c.u c.v x y := by
  obtain ⟨-, hx2, hxcase⟩ := hV
  obtain ⟨-, hy1, hycase⟩ := hH
  have hx2v : x.2.val = w.2.val := congrArg Fin.val hx2
  have hy1v : y.1.val = w.1.val := congrArg Fin.val hy1
  have hwlt : w.1.val < n := w.1.isLt
  have hwlt2 : w.2.val < n := w.2.isLt
  have hxlt : x.1.val < n := x.1.isLt
  have hylt : y.2.val < n := y.2.isLt
  rcases hxcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hycase with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩))

/-- **Coin cells are isolated in the conflict graph**: no non-separated pair has a coin cell
as an endpoint. -/
lemma coin_not_conflict (c : CutSetup n) {w z' : Point n}
    (hw : w ∈ Coin c) (hz' : z' ∈ Star c) (hne : w ≠ z')
    (hsep : ¬ ∃ b ∈ c.black, BetweenBox w z' b) : False := by
  classical
  haveI : NeZero n := ⟨by have := c.hn; omega⟩
  rw [coin_mem] at hw
  obtain ⟨hwV, hwH⟩ := hw
  obtain ⟨x, hxV⟩ := hwV
  obtain ⟨y0, hy0H⟩ := hwH
  have hwStar : w ∈ Star c := star_mem c w |>.mpr (Or.inr (Or.inl ⟨x, hxV⟩))
  have hnot := Submission.FoolingSlackMore.rigid_top_dec_conflict n c.hn c.black c.hcard
    c.hrow c.hcol c.u c.v c.one_le_u c.u_le c.one_le_v c.v_le (Star c) (fun z => star_mem c z)
    w hwStar z' hz' hne hsep
  have hwHasV : ∃ x, VFlag c.black c.u w x := ⟨x, hxV⟩
  rcases conflict_sources hnot with ⟨a, haB, b, hbB, hwVa, hzHb, hp⟩ |
      ⟨a, haB, b, hbB, hz'Va, hwHb, hp⟩
  · -- `w` is the vertical flag of `a`, `z'` the horizontal flag of `b`; the horizontal
    -- source `y0` of `w` lies in the box of `w` and `z'`
    have ha2 := hwVa.2.1
    have hacase := hwVa.2.2
    have hb1 := hzHb.2.1
    have hbcase := hzHb.2.2
    have hy0B := hy0H.1
    have hy01 := hy0H.2.1
    have hy0case := hy0H.2.2
    have ha2v : a.2.val = w.2.val := congrArg Fin.val ha2
    have hb1v : b.1.val = z'.1.val := congrArg Fin.val hb1
    have hy01v : y0.1.val = w.1.val := congrArg Fin.val hy01
    have hwlt : w.1.val < n := w.1.isLt
    have hzlt : z'.1.val < n := z'.1.isLt
    have hw2lt : w.2.val < n := w.2.isLt
    have hz2lt : z'.2.val < n := z'.2.isLt
    have hb2lt : b.2.val < n := b.2.isLt
    have hy02lt : y0.2.val < n := y0.2.isLt
    -- common closing arguments: `y0` lies in the box unless it collides with `b`
    have close_left : w.2.val < b.2.val → b.2.val < c.v →
        y0.2.val = w.2.val + 1 → z'.2.val = b.2.val - 1 →
        (b.2 = y0.2 → False) →
        ∃ bb ∈ c.black, BetweenBox w z' bb := by
      intro hwb hbv hy0eq hz'eq hne'
      by_cases hcol : b.2.val = w.2.val + 1
      · exact absurd (Fin.ext (by omega)) hne'
      · exact ⟨y0, hy0B, by
          refine ⟨by rw [hy01v]; exact min_le_left _ _,
            by rw [hy01v]; exact le_max_left _ _, by omega, by omega⟩⟩
    have close_right : b.2.val < w.2.val → c.v ≤ b.2.val →
        y0.2.val = w.2.val - 1 → z'.2.val = b.2.val + 1 →
        (b.2 = y0.2 → False) →
        ∃ bb ∈ c.black, BetweenBox w z' bb := by
      intro hbw hbv hy0eq hz'eq hne'
      by_cases hcol : b.2.val = w.2.val - 1
      · exact absurd (Fin.ext (by omega)) hne'
      · exact ⟨y0, hy0B, by
          refine ⟨by rw [hy01v]; exact min_le_left _ _,
            by rw [hy01v]; exact le_max_left _ _, by omega, by omega⟩⟩
    have hcolne : b.2 = y0.2 → False := by
      intro hbeq
      have hbEq : b = y0 := c.hcol b hbB y0 hy0B (by rw [hbeq])
      rw [hbEq] at hzHb
      exact hne (flag_eq_of_same_source hy0H hzHb)
    rcases hp with ⟨p1, p2, p3, p4, p5, p6⟩ | ⟨p1, p2, p3, p4, p5, p6⟩ |
      ⟨p1, p2, p3, p4, p5, p6⟩ | ⟨p1, p2, p3, p4, p5, p6⟩
    · -- `NW`: `w.2 = a.2 < b.2 < v`
      exact absurd (close_left (by omega) (by omega)
        (by rcases hy0case with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega)
        (by rcases hbcase with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega) hcolne) hsep
    · -- `NE`: `v <= b.2 < a.2 = w.2`
      exact absurd (close_right (by omega) (by omega)
        (by rcases hy0case with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega)
        (by rcases hbcase with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega) hcolne) hsep
    · -- `SW`: `w.2 = a.2 < b.2 < v`
      exact absurd (close_left (by omega) (by omega)
        (by rcases hy0case with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega)
        (by rcases hbcase with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega) hcolne) hsep
    · -- `SE`: `v <= b.2 < a.2 = w.2`
      exact absurd (close_right (by omega) (by omega)
        (by rcases hy0case with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega)
        (by rcases hbcase with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> omega) hcolne) hsep
  · -- `z'` is a vertical flag and `w` is too: two vertical flags never conflict
    exact not_both_V hwHasV ⟨a, hz'Va⟩ hsep c.hrow hne

/-- **The cover contains every coin cell.** -/
lemma coin_subset_C (c : CutSetup n) : Coin c ⊆ C c := by
  intro w hw
  rw [coin_mem] at hw
  obtain ⟨hwV, hwH⟩ := hw
  obtain ⟨x, hxV⟩ := hwV
  obtain ⟨y0, hy0H⟩ := hwH
  have hxprec : Prec c.u c.v x y0 := prec_of_coin c hxV hy0H
  by_cases hxf : forced c x
  · have hxnotchain : x ∉ chainSet c := by
      intro hxc
      obtain ⟨z, hz, hp⟩ := hxf
      exact no_chain_prec c hxc hz hp
    have hxoff : x ∈ offSet c := by
      simp only [offSet, Finset.mem_filter]
      exact ⟨hxV.1, (fun hi => hxnotchain (Finset.mem_union_left _ hi)),
        (fun hj => hxnotchain (Finset.mem_union_right _ hj))⟩
    have hxA : x ∈ CVA c := by
      simp only [CVA, Finset.mem_filter]
      exact ⟨hxoff, hxf⟩
    have hx0 := forced_nonboundary c hxf
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hxA, ?_⟩)
    exact (eq_flagCell hx0.1 hx0.2 hxV.2.1 hxV.2.2).symm
  · have hy0notchain : y0 ∉ chainSet c := by
      intro hyc
      exact hxf ⟨y0, hyc, hxprec⟩
    have hnf : ¬ forced c y0 := by
      rintro ⟨z, hz, hp⟩
      exact hxf ⟨z, hz, prec_trans hxprec hp⟩
    have hy0off : y0 ∈ offSet c := by
      simp only [offSet, Finset.mem_filter]
      exact ⟨hy0H.1, (fun hi => hy0notchain (Finset.mem_union_left _ hi)),
        (fun hj => hy0notchain (Finset.mem_union_right _ hj))⟩
    have hy0b := hflag_nonboundary c hy0H
    have hy0B : y0 ∈ CHB c := by
      simp only [CHB, Finset.mem_filter]
      exact ⟨hy0off, hnf, hy0b.1, hy0b.2⟩
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y0, hy0B, ?_⟩)
    exact (eq_hflagCell hy0b.1 hy0b.2 hy0H.2.1 hy0H.2.2).symm

/-! ## Final assembly -/

/-- A maximum increasing chain has length at least one (the board is nonempty). -/
lemma one_le_L (c : CutSetup n) : 1 ≤ c.L := by
  have hn0 : 0 < n := by have := c.hn; omega
  have hpos : 0 < c.black.card := by rw [c.hcard]; exact hn0
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  have hchain : ∀ i : Fin 1, ((fun _ => p.1) i, (fun _ => p.2) i) ∈ c.black := fun _ => hp
  have hrow : ∀ i j : Fin 1, i < j → (fun _ => p.1) i < (fun _ => p.1) j := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) (ne_of_lt hij)
  have hcol : ∀ i j : Fin 1, i < j → (fun _ => p.2) i < (fun _ => p.2) j := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) (ne_of_lt hij)
  have := c.hLmax 1 (fun _ => p.1) (fun _ => p.2) hchain hrow hcol
  simpa using this

/-- A maximum decreasing chain has length at least one (the board is nonempty). -/
lemma one_le_D (c : CutSetup n) : 1 ≤ c.D := by
  have hn0 : 0 < n := by have := c.hn; omega
  have hpos : 0 < c.black.card := by rw [c.hcard]; exact hn0
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  have hchain : ∀ i : Fin 1, ((fun _ => p.1) i, (fun _ => p.2) i) ∈ c.black := fun _ => hp
  have hrow : ∀ i j : Fin 1, i < j → (fun _ => p.1) i < (fun _ => p.1) j := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) (ne_of_lt hij)
  have hcol : ∀ i j : Fin 1, i < j → (fun _ => p.2) j < (fun _ => p.2) i := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) (ne_of_lt hij)
  have := c.hDmax 1 (fun _ => p.1) (fun _ => p.2) hchain hrow hcol
  simpa using this

/-- **o092's conclusion**, for the packaged hypotheses of a `CutSetup` and `L + D <= n - 2`:
there is a separated white set of size `n - 1 + L + D - 2`. -/
theorem exists_separated_set (c : CutSetup n) (hLD : c.L + c.D ≤ n - 2) :
    ∃ S : Finset (Point n), (∀ z ∈ S, z ∉ c.black) ∧
      (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ c.black, BetweenBox z z' b) ∧
      S.card = n - 1 + c.L + c.D - 2 := by
  classical
  haveI : NeZero n := ⟨by have := c.hn; omega⟩
  have hcutJ : ∀ j : Fin c.D, (c.row2 j).val < c.u ↔ c.v ≤ (c.col2 j).val :=
    fun j => (c.row2_lt_u_iff_epos j).trans (c.v_le_col2_iff_epos j).symm
  obtain ⟨hStarWhite, hStarCard⟩ := star_white_and_card c hcutJ
  let K : Finset (Point n) := C c \ Coin c
  have hKC : K ⊆ C c := Finset.sdiff_subset
  have hKstar : K ⊆ Star c := fun z hz => C_subset_star c (hKC hz)
  have hCoinC : Coin c ⊆ C c := coin_subset_C c
  have hKcard : K.card = (C c).card - (Coin c).card := by
    rw [Finset.card_sdiff_of_subset hCoinC]
  have hSstar : (Star c \ K).card = (Star c).card - K.card :=
    Finset.card_sdiff_of_subset hKstar
  have hbig : n - 1 + c.L + c.D - 2 ≤ (Star c \ K).card := by
    have h1 : (Star c).card = 2 * n - 3 - (Coin c).card := by omega
    have h2 : (C c).card ≤ n - (c.L + c.D) := by
      rw [← offSet_card c]; exact C_card_le c
    have h3 : (Coin c).card ≤ (C c).card := Finset.card_le_card hCoinC
    have h4 : (C c).card ≤ 2 * n - 3 := by
      have hL1 := one_le_L c
      have hD1 := one_le_D c
      omega
    have h5 : (Coin c).card ≤ 2 * n - 3 := le_trans h3 h4
    rw [hSstar, hKcard, h1]
    have hkey : (2 * n - 3 - (Coin c).card) - ((C c).card - (Coin c).card)
        = 2 * n - 3 - (C c).card := by
      rw [Nat.sub_sub, Nat.add_sub_of_le h3]
    rw [hkey]
    have hfin : n - 1 + c.L + c.D - 2 + (C c).card ≤ 2 * n - 3 := by omega
    omega
  obtain ⟨S, hSK, hScard⟩ := Finset.exists_subset_card_eq hbig
  refine ⟨S, ?_, ?_, hScard⟩
  · intro z hz
    exact hStarWhite z (Finset.mem_sdiff.mp (hSK hz)).1
  · intro z hz z' hz' hne
    by_contra hsep
    have hzS : z ∈ Star c := (Finset.mem_sdiff.mp (hSK hz)).1
    have hz'S : z' ∈ Star c := (Finset.mem_sdiff.mp (hSK hz')).1
    rcases conflict_covered c hzS hz'S hne hsep with hC | hC
    · by_cases hzc : z ∈ Coin c
      · exact coin_not_conflict c hzc hz'S hne hsep
      · have hzK : z ∈ K := by
          simp only [K, Finset.mem_sdiff]
          exact ⟨hC, hzc⟩
        exact (Finset.mem_sdiff.mp (hSK hz)).2 hzK
    · by_cases hz'c : z' ∈ Coin c
      · exact coin_not_conflict c hz'c hzS (Ne.symm hne)
          (fun ⟨b, hb, hbox⟩ => hsep ⟨b, hb, betweenBox_comm hbox⟩)
      · have hz'K : z' ∈ K := by
          simp only [K, Finset.mem_sdiff]
          exact ⟨hC, hz'c⟩
        exact (Finset.mem_sdiff.mp (hSK hz')).2 hz'K

end Submission.Obl.FoolingSlackMany__disjoint
