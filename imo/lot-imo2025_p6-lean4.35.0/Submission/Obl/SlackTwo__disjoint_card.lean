import Mathlib
import ChallengeDeps
import Submission.Obl.SlackTwo__slot_count
import Submission.Obl.FoolingSlackMore__rigid_top_dec_card
set_option linter.unusedVariables false

/-!
# `Submission.SlackTwo.disjoint_card`

For any cut `(u,v)` satisfying the two crossing conditions, the slot set `S0` (the corner
cell `(u-1,v-1)` together with the vertical and horizontal neighbour of every black cell on
the side away from the cut) consists of white cells and has either `2n-4` or `2n-3` cells.

The proof counts the two flag sets: each has `n-2` elements (the black cells in the first and
last row, resp. column, have no flag), the centre is neither a flag nor black, and at most
one cell is simultaneously a vertical and a horizontal flag.
-/

open Imo2025P6

namespace Submission.Obl.SlackTwo__disjoint_card

open Submission.Obl.SlackTwo__slot_count

variable {n : ℕ}

/-! ## Small helper lemmas -/

/-- The centre cell `(u-1, v-1)` is never the vertical flag of a black cell. -/
lemma centre_not_isVFlag {u v : ℕ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) {c : Point n}
    (hc1 : c.1.val = u - 1) (hc2 : c.2.val = v - 1) :
    ∀ x : Point n, ¬ IsVFlag u x c := by
  intro x hx
  obtain ⟨hx2, hV⟩ := hx
  rcases hV with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega

/-- The centre cell `(u-1, v-1)` is never the horizontal flag of a black cell. -/
lemma centre_not_isHFlag {u v : ℕ} (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) {c : Point n}
    (hc1 : c.1.val = u - 1) (hc2 : c.2.val = v - 1) :
    ∀ y : Point n, ¬ IsHFlag v y c := by
  intro y hy
  obtain ⟨hy1, hH⟩ := hy
  rcases hH with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega

/-- No vertical flag is a black cell: the flag of `x` has the same column as `x` and a
different row. -/
lemma vf_disjoint_B (u : ℕ) (B : Finset (Point n))
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) :
    Disjoint (VF u B) B := by
  rw [Finset.disjoint_left]
  intro z hzVF hzB
  rw [mem_VF] at hzVF
  obtain ⟨x, hxB, h0, hl, hxz⟩ := hzVF
  have hcol_eq : x.2 = z.2 := by rw [← vcell_snd u x, hxz]
  have hxeq : x = z := hcol x hxB z hzB (congrArg Fin.val hcol_eq)
  have hrowne : (vcell u x).1.val ≠ x.1.val := by
    by_cases hlt : x.1.val < u
    · have h := vcell_fst_lt (u := u) (x := x) hlt h0
      omega
    · have hge : u ≤ x.1.val := le_of_not_gt hlt
      have h := vcell_fst_ge (u := u) (x := x) hge hl
      omega
  have hzrow : z.1.val = (vcell u x).1.val := by rw [← hxz]
  have hxrow : x.1.val = z.1.val := by rw [hxeq]
  omega

/-- No horizontal flag is a black cell. -/
lemma hf_disjoint_B (v : ℕ) (B : Finset (Point n))
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) :
    Disjoint (HF v B) B := by
  rw [Finset.disjoint_left]
  intro z hzHF hzB
  rw [mem_HF] at hzHF
  obtain ⟨x, hxB, h0, hl, hxz⟩ := hzHF
  have hrow_eq : x.1 = z.1 := by rw [← hcell_fst v x, hxz]
  have hxeq : x = z := hrow x hxB z hzB (congrArg Fin.val hrow_eq)
  have hcolne : (hcell v x).2.val ≠ x.2.val := by
    by_cases hlt : x.2.val < v
    · have h := hcell_snd_lt (v := v) (x := x) hlt h0
      omega
    · have hge : v ≤ x.2.val := le_of_not_gt hlt
      have h := hcell_snd_ge (v := v) (x := x) hge hl
      omega
  have hzcol : z.2.val = (hcell v x).2.val := by rw [← hxz]
  have hxcol : x.2.val = z.2.val := by rw [hxeq]
  omega

/-- The unique black cell lying on neither chain. -/
lemma exists_free_cell {B : Finset (Point n)} {L D : ℕ}
    {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hcard : B.card = n)
    (hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j))
    (hI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hn : 1 ≤ n)
    (hLD : L + D = n - 1) :
    ∃ x0 : Point n, x0 ∈ B ∧ (∀ i : Fin L, (row i, col i) ≠ x0) ∧
      (∀ j : Fin D, (row2 j, col2 j) ≠ x0) ∧
      (∀ y ∈ B, ¬ OnChains row col row2 col2 y → y = x0) := by
  classical
  let fI : Fin L → Point n := fun i => (row i, col i)
  let fJ : Fin D → Point n := fun j => (row2 j, col2 j)
  let IB : Finset (Point n) := Finset.univ.image fI
  let JB : Finset (Point n) := Finset.univ.image fJ
  have hmemI : ∀ z : Point n, z ∈ IB ↔ ∃ i : Fin L, fI i = z := by
    intro z
    rw [show IB = Finset.univ.image fI from rfl, Finset.mem_image]
    constructor
    · rintro ⟨i, -, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Finset.mem_univ i, hi⟩
  have hmemJ : ∀ z : Point n, z ∈ JB ↔ ∃ j : Fin D, fJ j = z := by
    intro z
    rw [show JB = Finset.univ.image fJ from rfl, Finset.mem_image]
    constructor
    · rintro ⟨j, -, hj⟩; exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j, Finset.mem_univ j, hj⟩
  have hinjI : Function.Injective fI := by
    intro i j hij
    have hr : row i = row j := congrArg Prod.fst hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (ne_of_lt (hIrow i j hlt)) hr
    · exact (ne_of_lt (hIrow j i hlt)) hr.symm
  have hinjJ : Function.Injective fJ := by
    intro i j hij
    have hr : row2 i = row2 j := congrArg Prod.fst hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (ne_of_lt (hJrow i j hlt)) hr
    · exact (ne_of_lt (hJrow j i hlt)) hr.symm
  have hIB : IB.card = L := by
    rw [show IB = Finset.univ.image fI from rfl, Finset.card_image_of_injective _ hinjI,
      Finset.card_univ, Fintype.card_fin]
  have hJB : JB.card = D := by
    rw [show JB = Finset.univ.image fJ from rfl, Finset.card_image_of_injective _ hinjJ,
      Finset.card_univ, Fintype.card_fin]
  have hdisjIJ : Disjoint IB JB := by
    rw [Finset.disjoint_left]
    intro z hzI hzJ
    rw [hmemI] at hzI
    rw [hmemJ] at hzJ
    obtain ⟨i, hi⟩ := hzI
    obtain ⟨j, hj⟩ := hzJ
    exact hdisj i j (hi.trans hj.symm)
  have hBIcard : (IB ∪ JB).card = n - 1 := by
    rw [Finset.card_union_of_disjoint hdisjIJ, hIB, hJB, hLD]
  have hsub : IB ∪ JB ⊆ B := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · rw [hmemI] at h
      obtain ⟨i, rfl⟩ := h
      exact hI i
    · rw [hmemJ] at h
      obtain ⟨j, rfl⟩ := h
      exact hJ j
  have hdiff : (B \ (IB ∪ JB)).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard, hBIcard]
    omega
  obtain ⟨x0, hx0eq⟩ := Finset.card_eq_one.mp hdiff
  have hx0mem : x0 ∈ B \ (IB ∪ JB) := by rw [hx0eq]; exact Finset.mem_singleton_self x0
  have hx0B : x0 ∈ B := (Finset.mem_sdiff.mp hx0mem).1
  have hx0notin : x0 ∉ IB ∪ JB := (Finset.mem_sdiff.mp hx0mem).2
  have hx0I : ∀ i : Fin L, (row i, col i) ≠ x0 := by
    intro i hi
    apply hx0notin
    rw [Finset.mem_union]
    left
    rw [hmemI]
    exact ⟨i, hi⟩
  have hx0J : ∀ j : Fin D, (row2 j, col2 j) ≠ x0 := by
    intro j hj
    apply hx0notin
    rw [Finset.mem_union]
    right
    rw [hmemJ]
    exact ⟨j, hj⟩
  refine ⟨x0, hx0B, hx0I, hx0J, ?_⟩
  intro y hyB hyc
  by_contra hyne
  have hymem : y ∈ B \ (IB ∪ JB) := by
    rw [Finset.mem_sdiff]
    refine ⟨hyB, ?_⟩
    intro hmem
    apply hyc
    rcases Finset.mem_union.mp hmem with h | h
    · left
      rw [hmemI] at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, hi⟩
    · right
      rw [hmemJ] at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j, hj⟩
  rw [hx0eq] at hymem
  exact hyne (Finset.mem_singleton.mp hymem)

/-- The vertical flag set has `n - 2` elements. -/
lemma VF_card_eq {B : Finset (Point n)} (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (u : ℕ) (hu1 : 1 ≤ u) (hu2 : u ≤ n - 1) : (VF u B).card = n - 2 := by
  have hset : VF u B = Finset.univ.filter
      (fun z => Submission.Obl.FoolingSlackMore__rigid_top_dec_card.VRel B u z) := by
    ext z
    rw [mem_VF_iff_isVFlag hu1 hu2]
    constructor
    · rintro ⟨x, hx, hV⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx,
        by simpa [Submission.Obl.FoolingSlackMore__rigid_top_dec_card.VRel, IsVFlag] using hV⟩
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨-, x, hx, hV⟩ := hz
      exact ⟨x, hx,
        by simpa [Submission.Obl.FoolingSlackMore__rigid_top_dec_card.VRel, IsVFlag] using hV⟩
  rw [hset]
  exact Submission.Obl.FoolingSlackMore__rigid_top_dec_card.card_vflags B hcard hrow hcol u hu1 hu2

/-- The horizontal flag set has `n - 2` elements. -/
lemma HF_card_eq {B : Finset (Point n)} (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (v : ℕ) (hv1 : 1 ≤ v) (hv2 : v ≤ n - 1) : (HF v B).card = n - 2 := by
  have hset : HF v B = Finset.univ.filter
      (fun z => Submission.Obl.FoolingSlackMore__rigid_top_dec_card.HRel B v z) := by
    ext z
    rw [mem_HF_iff_isHFlag hv1 hv2]
    constructor
    · rintro ⟨x, hx, hV⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx,
        by simpa [Submission.Obl.FoolingSlackMore__rigid_top_dec_card.HRel, IsHFlag] using hV⟩
    · intro hz
      rw [Finset.mem_filter] at hz
      obtain ⟨-, x, hx, hV⟩ := hz
      exact ⟨x, hx,
        by simpa [Submission.Obl.FoolingSlackMore__rigid_top_dec_card.HRel, IsHFlag] using hV⟩
  rw [hset]
  exact Submission.Obl.FoolingSlackMore__rigid_top_dec_card.card_hflags B hcard hrow hcol v hv1 hv2


/-- The intersection of the vertical-flag and the horizontal-flag set has at most one
element.  Any such element must be a flag of the unique black cell `x0` off both chains;
both flags of `x0` cannot be in the intersection, since that would produce two cells of one
chain in the wrong order. -/
lemma inter_card_le_one {B : Finset (Point n)} {L D : ℕ}
    {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    {u v : ℕ} {x0 : Point n}
    (hrowv : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcolv : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    (hu1 : 1 ≤ u) (hun : u ≤ n - 1) (hv1 : 1 ≤ v) (hvn : v ≤ n - 1)
    (hx0B : x0 ∈ B)
    (hfree : ∀ y ∈ B, ¬ OnChains row col row2 col2 y → y = x0) :
    (VF u B ∩ HF v B).card ≤ 1 := by
  classical
  have hVFB : Disjoint (VF u B) B := vf_disjoint_B u B hcolv
  have hHFB : Disjoint (HF v B) B := hf_disjoint_B v B hrowv
  have hVFnotB : ∀ z ∈ VF u B, z ∉ B := Finset.disjoint_left.mp hVFB
  have hHFnotB : ∀ z ∈ HF v B, z ∉ B := Finset.disjoint_left.mp hHFB
  -- every element of the intersection is a flag of the free cell
  have hA_sub : VF u B ∩ HF v B ⊆ {vcell u x0, hcell v x0} := by
    intro z hz
    rw [Finset.mem_inter, mem_VF_iff_isVFlag hu1 hun, mem_HF_iff_isHFlag hv1 hvn] at hz
    obtain ⟨⟨x, hxB, hxV⟩, ⟨y, hyB, hyH⟩⟩ := hz
    have hxy : x ≠ y := fun h => not_vh_same_source (h ▸ hxV) hyH
    have hxOr : x = x0 ∨ y = x0 := by
      by_contra h
      push_neg at h
      have hxOn : OnChains row col row2 col2 x := by
        by_contra hc
        exact h.1 (hfree x hxB hc)
      have hyOn : OnChains row col row2 col2 y := by
        by_contra hc
        exact h.2 (hfree y hyB hc)
      exact no_vh_collision hIrow hIcol hJrow hJcol hcutI hcutJ hxOn hyOn hxV hyH
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hxOr with hx | hy
    · left
      rw [hx] at hxV
      obtain ⟨hx2, hxV'⟩ := hxV
      by_cases hlt : x0.1.val < u
      · have hzlt : z.1.val + 1 = x0.1.val := by
          rcases hxV' with ⟨-, h⟩ | ⟨hge, -⟩
          · exact h
          · omega
        have h0 : x0.1.val ≠ 0 := by omega
        exact (vcell_eq_of_lt hlt h0 hzlt hx2).symm
      · have hge : u ≤ x0.1.val := le_of_not_gt hlt
        have hzge : x0.1.val + 1 = z.1.val := by
          rcases hxV' with ⟨hlt', -⟩ | ⟨-, h⟩
          · omega
          · exact h
        have hlast : x0.1.val ≠ n - 1 := by have := z.1.isLt; omega
        exact (vcell_eq_of_ge hge hlast hzge hx2).symm
    · right
      rw [hy] at hyH
      obtain ⟨hy1, hyH'⟩ := hyH
      by_cases hlt : x0.2.val < v
      · have hzlt : z.2.val + 1 = x0.2.val := by
          rcases hyH' with ⟨-, h⟩ | ⟨hge, -⟩
          · exact h
          · omega
        have h0 : x0.2.val ≠ 0 := by omega
        exact (hcell_eq_of_lt hlt h0 hzlt hy1).symm
      · have hge : v ≤ x0.2.val := le_of_not_gt hlt
        have hzge : x0.2.val + 1 = z.2.val := by
          rcases hyH' with ⟨hlt', -⟩ | ⟨-, h⟩
          · omega
          · exact h
        have hlast : x0.2.val ≠ n - 1 := by have := z.2.isLt; omega
        exact (hcell_eq_of_ge hge hlast hzge hy1).symm
  -- both flags of the free cell cannot lie in the intersection
  have hnotboth :
      ¬ (vcell u x0 ∈ VF u B ∩ HF v B ∧ hcell v x0 ∈ VF u B ∩ HF v B) := by
    rintro ⟨hv0A, hh0A⟩
    have hv0HFmem : vcell u x0 ∈ HF v B := (Finset.mem_inter.mp hv0A).2
    have hh0VFmem : hcell v x0 ∈ VF u B := (Finset.mem_inter.mp hh0A).1
    have hv0notB : vcell u x0 ∉ B := fun hb => hHFnotB _ hv0HFmem hb
    have hh0notB : hcell v x0 ∉ B := fun hb => hVFnotB _ hh0VFmem hb
    rw [mem_HF_iff_isHFlag hv1 hvn] at hv0HFmem
    rw [mem_VF_iff_isVFlag hu1 hun] at hh0VFmem
    obtain ⟨y, hyB, hyH⟩ := hv0HFmem
    obtain ⟨x, hxB, hxV⟩ := hh0VFmem
    by_cases hr : x0.1.val < u
    · by_cases hc : x0.2.val < v
      · -- x0 is northwest of the cut
        have hh0val : hcell v x0 = (x0.1, ⟨x0.2.val - 1, by have := x0.2.isLt; omega⟩) :=
          hcell_of_lt hc
        have hh0row : (hcell v x0).1.val = x0.1.val := by rw [hh0val]
        have hh0col : (hcell v x0).2.val = x0.2.val - 1 := by rw [hh0val]
        have hc0ne : x0.2.val ≠ 0 := by
          intro hc0
          apply hh0notB
          have hfin : (⟨x0.2.val - 1, by have := x0.2.isLt; omega⟩ : Fin n) = x0.2 := by
            apply Fin.ext
            show x0.2.val - 1 = x0.2.val
            omega
          rw [hh0val, hfin]
          exact hx0B
        have hv0val : vcell u x0 = (⟨x0.1.val - 1, by have := x0.1.isLt; omega⟩, x0.2) :=
          vcell_of_lt hr
        have hv0row : (vcell u x0).1.val = x0.1.val - 1 := by rw [hv0val]
        have hv0col : (vcell u x0).2.val = x0.2.val := by rw [hv0val]
        obtain ⟨hx2, hxV'⟩ := hxV
        have hxrow : x.1.val = x0.1.val + 1 := by
          rcases hxV' with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega
        have hxabove : x.1.val < u := by
          rcases hxV' with ⟨hlt, -⟩ | ⟨hge, hz⟩
          · exact hlt
          · omega
        have hxcol : x.2.val = x0.2.val - 1 := by
          have hx2' : x.2.val = (hcell v x0).2.val := congrArg Fin.val hx2
          omega
        obtain ⟨hy1, hyH'⟩ := hyH
        have hyrow : y.1.val = x0.1.val - 1 := by
          have hy1' : y.1.val = (vcell u x0).1.val := congrArg Fin.val hy1
          omega
        have hycol : y.2.val = x0.2.val + 1 := by
          rcases hyH' with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega
        have hyleft : y.2.val < v := by
          rcases hyH' with ⟨hlt, -⟩ | ⟨hge, hz⟩
          · exact hlt
          · omega
        have hyabove : y.1.val < u := by omega
        have hxne : x ≠ x0 := by
          intro heq
          have := congrArg (fun p : Point n => p.1.val) heq
          omega
        have hyne : y ≠ x0 := by
          intro heq
          have := congrArg (fun p : Point n => p.2.val) heq
          omega
        have hxOn : OnChains row col row2 col2 x := by
          by_contra hcOn
          exact hxne (hfree x hxB hcOn)
        have hyOn : OnChains row col row2 col2 y := by
          by_contra hcOn
          exact hyne (hfree y hyB hcOn)
        have hxI : ∃ i : Fin L, (row i, col i) = x := by
          rcases hxOn with h | h
          · exact h
          · exact absurd (chainJ_col_ge hcutJ h hxabove) (by omega)
        have hyI : ∃ i : Fin L, (row i, col i) = y := by
          rcases hyOn with h | h
          · exact h
          · exact absurd (chainJ_col_ge hcutJ h hyabove) (by omega)
        have hm := chainI_mono hIrow hIcol hyI hxI (by omega : y.1.val < x.1.val)
        omega
      · -- x0 is northeast of the cut
        have hvc0 : v ≤ x0.2.val := le_of_not_gt hc
        have hc0last : x0.2.val ≠ n - 1 := by
          intro hlast
          have hjunk : hcell v x0 = x0 := by
            unfold hcell
            rw [dif_neg (by omega : ¬ x0.2.val < v),
              dif_neg (by omega : ¬ x0.2.val + 1 < n)]
          exact hh0notB (by rw [hjunk]; exact hx0B)
        have hh0val : hcell v x0 = (x0.1, ⟨x0.2.val + 1, by have := x0.2.isLt; omega⟩) :=
          hcell_of_ge hvc0 hc0last
        have hh0row : (hcell v x0).1.val = x0.1.val := by rw [hh0val]
        have hh0col : (hcell v x0).2.val = x0.2.val + 1 := by rw [hh0val]
        have hv0val : vcell u x0 = (⟨x0.1.val - 1, by have := x0.1.isLt; omega⟩, x0.2) :=
          vcell_of_lt hr
        have hv0row : (vcell u x0).1.val = x0.1.val - 1 := by rw [hv0val]
        have hv0col : (vcell u x0).2.val = x0.2.val := by rw [hv0val]
        obtain ⟨hx2, hxV'⟩ := hxV
        have hxrow : x.1.val = x0.1.val + 1 := by
          rcases hxV' with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega
        have hxabove : x.1.val < u := by
          rcases hxV' with ⟨hlt, -⟩ | ⟨hge, hz⟩
          · exact hlt
          · omega
        have hxcol : x.2.val = x0.2.val + 1 := by
          have hx2' : x.2.val = (hcell v x0).2.val := congrArg Fin.val hx2
          omega
        have hxright : v ≤ x.2.val := by omega
        obtain ⟨hy1, hyH'⟩ := hyH
        have hyrow : y.1.val = x0.1.val - 1 := by
          have hy1' : y.1.val = (vcell u x0).1.val := congrArg Fin.val hy1
          omega
        have hycol : y.2.val = x0.2.val - 1 := by
          rcases hyH' with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega
        have hyright : v ≤ y.2.val := by
          rcases hyH' with ⟨hlt, hz⟩ | ⟨hge, hz⟩
          · omega
          · exact hge
        have hyabove : y.1.val < u := by omega
        have hxne : x ≠ x0 := by
          intro heq
          have := congrArg (fun p : Point n => p.1.val) heq
          omega
        have hyne : y ≠ x0 := by
          intro heq
          have := congrArg (fun p : Point n => p.2.val) heq
          omega
        have hxOn : OnChains row col row2 col2 x := by
          by_contra hcOn
          exact hxne (hfree x hxB hcOn)
        have hyOn : OnChains row col row2 col2 y := by
          by_contra hcOn
          exact hyne (hfree y hyB hcOn)
        have hxJ : ∃ j : Fin D, (row2 j, col2 j) = x := by
          rcases hxOn with h | h
          · exact absurd (chainI_col_lt hcutI h hxabove) (by omega)
          · exact h
        have hyJ : ∃ j : Fin D, (row2 j, col2 j) = y := by
          rcases hyOn with h | h
          · exact absurd (chainI_col_lt hcutI h hyabove) (by omega)
          · exact h
        have hm := chainJ_mono hJrow hJcol hyJ hxJ (by omega : y.1.val < x.1.val)
        omega
    · by_cases hc : x0.2.val < v
      · -- x0 is southwest of the cut
        have hvge : u ≤ x0.1.val := le_of_not_gt hr
        have hrlast : x0.1.val ≠ n - 1 := by
          intro hlast
          have hjunk : vcell u x0 = x0 := by
            unfold vcell
            rw [dif_neg (by omega : ¬ x0.1.val < u),
              dif_neg (by omega : ¬ x0.1.val + 1 < n)]
          exact hv0notB (by rw [hjunk]; exact hx0B)
        have hv0val : vcell u x0 = (⟨x0.1.val + 1, by have := x0.1.isLt; omega⟩, x0.2) :=
          vcell_of_ge hvge hrlast
        have hv0row : (vcell u x0).1.val = x0.1.val + 1 := by rw [hv0val]
        have hv0col : (vcell u x0).2.val = x0.2.val := by rw [hv0val]
        have hh0val : hcell v x0 = (x0.1, ⟨x0.2.val - 1, by have := x0.2.isLt; omega⟩) :=
          hcell_of_lt hc
        have hh0row : (hcell v x0).1.val = x0.1.val := by rw [hh0val]
        have hh0col : (hcell v x0).2.val = x0.2.val - 1 := by rw [hh0val]
        obtain ⟨hx2, hxV'⟩ := hxV
        have hxrow : x.1.val = x0.1.val - 1 := by
          rcases hxV' with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega
        have hxbelow : u ≤ x.1.val := by
          rcases hxV' with ⟨hlt, hz⟩ | ⟨hge, hz⟩
          · omega
          · exact hge
        have hxcol : x.2.val = x0.2.val - 1 := by
          have hx2' : x.2.val = (hcell v x0).2.val := congrArg Fin.val hx2
          omega
        obtain ⟨hy1, hyH'⟩ := hyH
        have hyrow : y.1.val = x0.1.val + 1 := by
          have hy1' : y.1.val = (vcell u x0).1.val := congrArg Fin.val hy1
          omega
        have hycol : y.2.val = x0.2.val + 1 := by
          rcases hyH' with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega
        have hyleft : y.2.val < v := by
          rcases hyH' with ⟨hlt, -⟩ | ⟨hge, hz⟩
          · exact hlt
          · omega
        have hybelow : u ≤ y.1.val := by omega
        have hxne : x ≠ x0 := by
          intro heq
          have := congrArg (fun p : Point n => p.1.val) heq
          omega
        have hyne : y ≠ x0 := by
          intro heq
          have := congrArg (fun p : Point n => p.2.val) heq
          omega
        have hxOn : OnChains row col row2 col2 x := by
          by_contra hcOn
          exact hxne (hfree x hxB hcOn)
        have hyOn : OnChains row col row2 col2 y := by
          by_contra hcOn
          exact hyne (hfree y hyB hcOn)
        have hxJ : ∃ j : Fin D, (row2 j, col2 j) = x := by
          rcases hxOn with h | h
          · exact absurd (chainI_col_ge hcutI h hxbelow) (by omega)
          · exact h
        have hyJ : ∃ j : Fin D, (row2 j, col2 j) = y := by
          rcases hyOn with h | h
          · exact absurd (chainI_col_ge hcutI h hybelow) (by omega)
          · exact h
        have hm := chainJ_mono hJrow hJcol hxJ hyJ (by omega : x.1.val < y.1.val)
        omega
      · -- x0 is southeast of the cut
        have hvge : u ≤ x0.1.val := le_of_not_gt hr
        have hvc0 : v ≤ x0.2.val := le_of_not_gt hc
        have hrlast : x0.1.val ≠ n - 1 := by
          intro hlast
          have hjunk : vcell u x0 = x0 := by
            unfold vcell
            rw [dif_neg (by omega : ¬ x0.1.val < u),
              dif_neg (by omega : ¬ x0.1.val + 1 < n)]
          exact hv0notB (by rw [hjunk]; exact hx0B)
        have hc0last : x0.2.val ≠ n - 1 := by
          intro hlast
          have hjunk : hcell v x0 = x0 := by
            unfold hcell
            rw [dif_neg (by omega : ¬ x0.2.val < v),
              dif_neg (by omega : ¬ x0.2.val + 1 < n)]
          exact hh0notB (by rw [hjunk]; exact hx0B)
        have hv0val : vcell u x0 = (⟨x0.1.val + 1, by have := x0.1.isLt; omega⟩, x0.2) :=
          vcell_of_ge hvge hrlast
        have hv0row : (vcell u x0).1.val = x0.1.val + 1 := by rw [hv0val]
        have hv0col : (vcell u x0).2.val = x0.2.val := by rw [hv0val]
        have hh0val : hcell v x0 = (x0.1, ⟨x0.2.val + 1, by have := x0.2.isLt; omega⟩) :=
          hcell_of_ge hvc0 hc0last
        have hh0row : (hcell v x0).1.val = x0.1.val := by rw [hh0val]
        have hh0col : (hcell v x0).2.val = x0.2.val + 1 := by rw [hh0val]
        obtain ⟨hx2, hxV'⟩ := hxV
        have hxrow : x.1.val = x0.1.val - 1 := by
          rcases hxV' with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega
        have hxbelow : u ≤ x.1.val := by
          rcases hxV' with ⟨hlt, hz⟩ | ⟨hge, hz⟩
          · omega
          · exact hge
        have hxcol : x.2.val = x0.2.val + 1 := by
          have hx2' : x.2.val = (hcell v x0).2.val := congrArg Fin.val hx2
          omega
        have hxright : v ≤ x.2.val := by omega
        obtain ⟨hy1, hyH'⟩ := hyH
        have hyrow : y.1.val = x0.1.val + 1 := by
          have hy1' : y.1.val = (vcell u x0).1.val := congrArg Fin.val hy1
          omega
        have hycol : y.2.val = x0.2.val - 1 := by
          rcases hyH' with ⟨hlt, hz⟩ | ⟨hge, hz⟩ <;> omega
        have hyright : v ≤ y.2.val := by
          rcases hyH' with ⟨hlt, hz⟩ | ⟨hge, hz⟩
          · omega
          · exact hge
        have hybelow : u ≤ y.1.val := by omega
        have hxne : x ≠ x0 := by
          intro heq
          have := congrArg (fun p : Point n => p.1.val) heq
          omega
        have hyne : y ≠ x0 := by
          intro heq
          have := congrArg (fun p : Point n => p.2.val) heq
          omega
        have hxOn : OnChains row col row2 col2 x := by
          by_contra hcOn
          exact hxne (hfree x hxB hcOn)
        have hyOn : OnChains row col row2 col2 y := by
          by_contra hcOn
          exact hyne (hfree y hyB hcOn)
        have hxI : ∃ i : Fin L, (row i, col i) = x := by
          rcases hxOn with h | h
          · exact h
          · exact absurd (chainJ_col_lt hcutJ h hxbelow) (by omega)
        have hyI : ∃ i : Fin L, (row i, col i) = y := by
          rcases hyOn with h | h
          · exact h
          · exact absurd (chainJ_col_lt hcutJ h hybelow) (by omega)
        have hm := chainI_mono hIrow hIcol hxI hyI (by omega : x.1.val < y.1.val)
        omega
  rw [Finset.card_le_one]
  intro z hz z' hz'
  have hzv : z = vcell u x0 ∨ z = hcell v x0 := by
    have h := hA_sub hz
    rwa [Finset.mem_insert, Finset.mem_singleton] at h
  have hzv' : z' = vcell u x0 ∨ z' = hcell v x0 := by
    have h := hA_sub hz'
    rwa [Finset.mem_insert, Finset.mem_singleton] at h
  rcases hzv with h1 | h1 <;> rcases hzv' with h2 | h2
  · rw [h1, h2]
  · exfalso
    exact hnotboth ⟨by rwa [h1] at hz, by rwa [h2] at hz'⟩
  · exfalso
    exact hnotboth ⟨by rwa [h2] at hz', by rwa [h1] at hz⟩
  · rw [h1, h2]


end Submission.Obl.SlackTwo__disjoint_card

open Imo2025P6
open Submission.Obl.SlackTwo__disjoint_card
open Submission.Obl.SlackTwo__slot_count

theorem Submission.SlackTwo.disjoint_card : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → (∀ z ∈ S0, z ∉ all_black) ∧ (S0.card = 2 * n - 4 ∨ S0.card = 2 * n - 3) := by
  intro n hnz hn B hcard hrowv hcolv L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hImax hJmax hLDle hLD hdisj
    u v hu1 hun hv1 hvn hcutI hcutJ S0 hS0
  classical
  have hn1 : 1 ≤ n := by omega
  have hu0 : u - 1 < n := by omega
  have hv0 : v - 1 < n := by omega
  let c : Point n := (⟨u - 1, hu0⟩, ⟨v - 1, hv0⟩)
  have hc1 : c.1.val = u - 1 := rfl
  have hc2 : c.2.val = v - 1 := rfl
  -- the slot set is the centre together with the two flag sets
  have hS0eq : S0 = insert c (VF u B ∪ HF v B) := by
    ext z
    rw [Finset.mem_insert, Finset.mem_union, hS0 z]
    constructor
    · rintro (hcen | ⟨x, hxB, hx2, hV⟩ | ⟨y, hyB, hy1, hH⟩)
      · left
        apply Prod.ext
        · apply Fin.ext
          show z.1.val = u - 1
          omega
        · apply Fin.ext
          show z.2.val = v - 1
          omega
      · right; left
        rw [mem_VF_iff_isVFlag hu1 hun]
        exact ⟨x, hxB, hx2, hV⟩
      · right; right
        rw [mem_HF_iff_isHFlag hv1 hvn]
        exact ⟨y, hyB, hy1, hH⟩
    · rintro (hzc | hzVF | hzHF)
      · left
        rw [hzc]
        exact ⟨by rw [hc1]; omega, by rw [hc2]; omega⟩
      · right; left
        rw [mem_VF_iff_isVFlag hu1 hun] at hzVF
        obtain ⟨x, hxB, hV⟩ := hzVF
        exact ⟨x, hxB, hV.1, hV.2⟩
      · right; right
        rw [mem_HF_iff_isHFlag hv1 hvn] at hzHF
        obtain ⟨y, hyB, hH⟩ := hzHF
        exact ⟨y, hyB, hH.1, hH.2⟩
  -- the centre is white and is not a flag cell
  have hcnotVF : c ∉ VF u B := by
    rw [mem_VF_iff_isVFlag hu1 hun]
    rintro ⟨x, -, hV⟩
    exact centre_not_isVFlag hu1 hv1 hc1 hc2 x hV
  have hcnotHF : c ∉ HF v B := by
    rw [mem_HF_iff_isHFlag hv1 hvn]
    rintro ⟨y, -, hH⟩
    exact centre_not_isHFlag hu1 hv1 hc1 hc2 y hH
  have hcnot : c ∉ VF u B ∪ HF v B := by
    intro h
    rcases Finset.mem_union.mp h with h' | h'
    · exact hcnotVF h'
    · exact hcnotHF h'
  -- cardinalities of the two flag sets
  have hVFcard : (VF u B).card = n - 2 := VF_card_eq hcard hrowv hcolv u hu1 hun
  have hHFcard : (HF v B).card = n - 2 := HF_card_eq hcard hrowv hcolv v hv1 hvn
  -- the free cell
  obtain ⟨x0, hx0B, hx0I, hx0J, hx0uniq⟩ :=
    exists_free_cell hcard hdisj hI hJ hIrow hJrow hn1 hLD
  have hfree : ∀ y ∈ B, ¬ OnChains row col row2 col2 y → y = x0 := hx0uniq
  -- the flag intersection has at most one element
  have hk : (VF u B ∩ HF v B).card ≤ 1 :=
    inter_card_le_one hrowv hcolv hIrow hIcol hJrow hJcol hcutI hcutJ
      hu1 hun hv1 hvn hx0B hfree
  -- whiteness
  have hVFdisj : Disjoint (VF u B) B := vf_disjoint_B u B hcolv
  have hHFdisj : Disjoint (HF v B) B := hf_disjoint_B v B hrowv
  have hwhite : ∀ z ∈ S0, z ∉ B := by
    intro z hzS0 hzB
    rw [hS0eq] at hzS0
    rw [Finset.mem_insert, Finset.mem_union] at hzS0
    rcases hzS0 with hzc | hzVF | hzHF
    · rw [hzc] at hzB
      exact Submission.Obl.FoolingSlackMore__rigid_top_dec_card.centre_white
        hrowv hcolv hJ hJrow hJcol hJmax hcutJ hu1 hv1 hc1 hc2 hzB
    · exact Finset.disjoint_left.mp hVFdisj hzVF hzB
    · exact Finset.disjoint_left.mp hHFdisj hzHF hzB
  refine ⟨hwhite, ?_⟩
  -- cardinality
  have hS0card : S0.card = (VF u B ∪ HF v B).card + 1 := by
    rw [hS0eq, Finset.card_insert_of_notMem hcnot]
  have hunion : (VF u B ∪ HF v B).card =
      (VF u B).card + (HF v B).card - (VF u B ∩ HF v B).card := Finset.card_union _ _
  have hk_le_VF : (VF u B ∩ HF v B).card ≤ n - 2 := by
    calc (VF u B ∩ HF v B).card ≤ (VF u B).card := Finset.card_le_card Finset.inter_subset_left
      _ = n - 2 := hVFcard
  have hkey : S0.card + (VF u B ∩ HF v B).card = 2 * n - 3 := by omega
  have hk01 : (VF u B ∩ HF v B).card = 0 ∨ (VF u B ∩ HF v B).card = 1 := by omega
  rcases hk01 with hk0 | hk1
  · right; omega
  · left; omega

