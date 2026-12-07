import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlack3LD5__star.Basic
import Submission.Obl.FoolingSlackLD5__flags
import Submission.Obl.FoolingSlackLD5__quadrant
import Submission.Obl.FoolingSlackLD5__level_seg
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

/-!
# The count of the star's flag part

The eight flag families `fam1 … fam8` of `Submission.Obl.FoolingSlackLD5__flags` (the four
away-from-the-cut flag families of the increasing chain and the four of the decreasing chain)
sit one pair in each quadrant of the cut, and inside one quadrant the two families are disjoint
because the chains are strictly monotone.  Each family loses only the flags that fall off the
board: at most one on each of the four sides.  Hence the flag part `F` of the star has

`F.card ≥ 2 * (L + D) - 4 = 2 * n - 8`.

This file proves that, with `k` the number of `I` cells above the cut and `m` the number of `J`
cells above the cut.
-/

namespace Submission.Obl.FoolingSlack3LD5__star

open Imo2025P6

namespace Flags

open Submission.Obl.FoolingSlackLD5__flags

variable {n : ℕ}

/-! ## The cardinality of each family -/

/-- The first family is the image of an index set under an injective map. -/
lemma card_fam1_eq {L : ℕ} {row col : Fin L → Fin n} {k : ℕ}
    (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    (fam1 row col k).card =
      (Finset.univ.filter (fun i : Fin L => i.val < k ∧ 0 < (row i).val)).card := by
  rw [fam1, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : col a.1 = col b.1 := congrArg (fun p : Point n => p.2) hab
    have hib : a.1 = b.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd h (ne_of_lt (hcol a.1 b.1 hlt))
      · exact absurd h.symm (ne_of_lt (hcol b.1 a.1 hlt))
    exact Subtype.ext hib

lemma card_fam2_eq {L : ℕ} {row col : Fin L → Fin n} {k : ℕ}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    (fam2 row col k).card =
      (Finset.univ.filter (fun i : Fin L => i.val < k ∧ 0 < (col i).val)).card := by
  rw [fam2, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : row a.1 = row b.1 := congrArg (fun p : Point n => p.1) hab
    have hib : a.1 = b.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd h (ne_of_lt (hrow a.1 b.1 hlt))
      · exact absurd h.symm (ne_of_lt (hrow b.1 a.1 hlt))
    exact Subtype.ext hib

lemma card_fam3_eq {L : ℕ} {row col : Fin L → Fin n} {k : ℕ}
    (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    (fam3 row col k).card =
      (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (row i).val + 1 < n)).card := by
  rw [fam3, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : col a.1 = col b.1 := congrArg (fun p : Point n => p.2) hab
    have hib : a.1 = b.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd h (ne_of_lt (hcol a.1 b.1 hlt))
      · exact absurd h.symm (ne_of_lt (hcol b.1 a.1 hlt))
    exact Subtype.ext hib

lemma card_fam4_eq {L : ℕ} {row col : Fin L → Fin n} {k : ℕ}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    (fam4 row col k).card =
      (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (col i).val + 1 < n)).card := by
  rw [fam4, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : row a.1 = row b.1 := congrArg (fun p : Point n => p.1) hab
    have hib : a.1 = b.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd h (ne_of_lt (hrow a.1 b.1 hlt))
      · exact absurd h.symm (ne_of_lt (hrow b.1 a.1 hlt))
    exact Subtype.ext hib

lemma card_fam5_eq {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ}
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i) :
    (fam5 row2 col2 m).card =
      (Finset.univ.filter (fun j : Fin D => j.val < m ∧ 0 < (row2 j).val)).card := by
  rw [fam5, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : col2 a.1 = col2 b.1 := congrArg (fun p : Point n => p.2) hab
    have hib : a.1 = b.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd h (ne_of_gt (hcol2 a.1 b.1 hlt))
      · exact absurd h.symm (ne_of_gt (hcol2 b.1 a.1 hlt))
    exact Subtype.ext hib

lemma card_fam6_eq {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ}
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j) :
    (fam6 row2 col2 m).card =
      (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (col2 j).val + 1 < n)).card := by
  rw [fam6, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : row2 a.1 = row2 b.1 := congrArg (fun p : Point n => p.1) hab
    have hib : a.1 = b.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd h (ne_of_lt (hrow2 a.1 b.1 hlt))
      · exact absurd h.symm (ne_of_lt (hrow2 b.1 a.1 hlt))
    exact Subtype.ext hib

lemma card_fam7_eq {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ}
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i) :
    (fam7 row2 col2 m).card =
      (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (row2 j).val + 1 < n)).card := by
  rw [fam7, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : col2 a.1 = col2 b.1 := congrArg (fun p : Point n => p.2) hab
    have hib : a.1 = b.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd h (ne_of_gt (hcol2 a.1 b.1 hlt))
      · exact absurd h.symm (ne_of_gt (hcol2 b.1 a.1 hlt))
    exact Subtype.ext hib

lemma card_fam8_eq {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ}
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j) :
    (fam8 row2 col2 m).card =
      (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ 0 < (col2 j).val)).card := by
  rw [fam8, Finset.card_image_of_injOn]
  · simp
  · intro a _ b _ hab
    have h : row2 a.1 = row2 b.1 := congrArg (fun p : Point n => p.1) hab
    have hib : a.1 = b.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact absurd h (ne_of_lt (hrow2 a.1 b.1 hlt))
      · exact absurd h.symm (ne_of_lt (hrow2 b.1 a.1 hlt))
    exact Subtype.ext hib


/-! ## Index filters: prefix, suffix and the flags that fall off the board -/

/-- In a strictly increasing family of indices, the filter `i < k` cut by a positivity
condition loses exactly the indices with value `0`. -/
lemma card_prefix_pos {M : ℕ} {f : Fin M → ℕ} {k : ℕ} (hk_le : k ≤ M) :
    (Finset.univ.filter (fun i : Fin M => i.val < k ∧ 0 < f i)).card =
      k - (Finset.univ.filter (fun i : Fin M => i.val < k ∧ f i = 0)).card := by
  have hsub : (Finset.univ.filter (fun i : Fin M => i.val < k ∧ f i = 0)) ⊆
      (Finset.univ.filter (fun i : Fin M => i.val < k)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have heq : (Finset.univ.filter (fun i : Fin M => i.val < k ∧ 0 < f i)) =
      (Finset.univ.filter (fun i : Fin M => i.val < k)) \
        (Finset.univ.filter (fun i : Fin M => i.val < k ∧ f i = 0)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    omega
  rw [heq, Finset.card_sdiff_of_subset hsub]
  congr 1
  exact Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_lt M k hk_le

/-- In a strictly increasing family of indices, the filter `k ≤ i` cut by an `+1 < n`
condition loses exactly the indices with value `n - 1`. -/
lemma card_suffix_pos {M : ℕ} {f : Fin M → Fin n} {k : ℕ} (hk_le : k ≤ M) :
    (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ (f i).val + 1 < n)).card =
      (M - k) - (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ (f i).val = n - 1)).card := by
  have hsub : (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ (f i).val = n - 1)) ⊆
      (Finset.univ.filter (fun i : Fin M => k ≤ i.val)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have heq : (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ (f i).val + 1 < n)) =
      (Finset.univ.filter (fun i : Fin M => k ≤ i.val)) \
        (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ (f i).val = n - 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have := (f i).isLt
    omega
  rw [heq, Finset.card_sdiff_of_subset hsub]
  congr 1
  exact Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_le M k hk_le

/-- An index whose value is `0` is in the prefix `i < k` of the cut. -/
lemma prefix_of_val_zero {M : ℕ} {f : Fin M → ℕ} {u k : ℕ} (hu1 : 1 ≤ u)
    (hk : ∀ i : Fin M, f i < u ↔ i.val < k) {i : Fin M} (h : f i = 0) : i.val < k := by
  rw [← hk]; omega

/-- An index whose value is `0` is in the prefix `j < m` of the cut (decreasing case). -/
lemma mem_prefix_zero {M : ℕ} {f : Fin M → Fin n} {u k : ℕ} (hu1 : 1 ≤ u)
    (hk : ∀ i : Fin M, (f i).val < u ↔ i.val < k) {i : Fin M} (h : (f i).val = 0) :
    i.val < k := by
  rw [← hk]; omega

/-! ## A strict monotone map is order reflecting on its index -/

lemma idx_lt_of_val_lt {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f i < f j) {i j : Fin M} (h : f i < f j) : i < j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact hlt
  · subst heq; exact absurd h (lt_irrefl _)
  · exact absurd h (not_lt.mpr (le_of_lt (hf j i hgt)))

/-! ## A strictly monotone / antitone map is order reflecting on its index -/

lemma idx_lt_of_val_lt_anti {M : ℕ} {g : Fin M → Fin n}
    (hg : ∀ i j : Fin M, i < j → g j < g i) {i j : Fin M} (h : g i < g j) : j < i := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (not_lt.mpr (le_of_lt (hg i j hlt)))
  · subst heq; exact absurd h (lt_irrefl _)
  · exact hgt

/-! ## The eight families in their quadrants -/

lemma fam1_region {L : ℕ} {row col : Fin L → Fin n} {k u v : ℕ}
    (hk : ∀ i : Fin L, (row i).val < u ↔ i.val < k)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    {z : Point n} (hz : z ∈ fam1 row col k) : z.1.val < u ∧ z.2.val < v := by
  rw [mem_fam1] at hz
  obtain ⟨i, hik, h1, h2⟩ := hz
  have hi1 : (row i).val < u := (hk i).mpr hik
  have hi2 : (col i).val < v := (hcutI i).mp hi1
  constructor
  · omega
  · rw [h2]; exact hi2

lemma fam2_region {L : ℕ} {row col : Fin L → Fin n} {k u v : ℕ}
    (hk : ∀ i : Fin L, (row i).val < u ↔ i.val < k)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    {z : Point n} (hz : z ∈ fam2 row col k) : z.1.val < u ∧ z.2.val < v := by
  rw [mem_fam2] at hz
  obtain ⟨i, hik, h1, h2⟩ := hz
  have hi1 : (row i).val < u := (hk i).mpr hik
  have hi2 : (col i).val < v := (hcutI i).mp hi1
  constructor
  · rw [h1]; exact hi1
  · omega

lemma fam3_region {L : ℕ} {row col : Fin L → Fin n} {k u v : ℕ}
    (hk : ∀ i : Fin L, (row i).val < u ↔ i.val < k)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    {z : Point n} (hz : z ∈ fam3 row col k) : u ≤ z.1.val ∧ v ≤ z.2.val := by
  rw [mem_fam3] at hz
  obtain ⟨i, hik, h1, h2⟩ := hz
  have hi1 : u ≤ (row i).val := by
    by_contra hcon
    exact absurd ((hk i).mp (not_le.mp hcon)) (by omega)
  have hi2 : v ≤ (col i).val := by
    by_contra hcon
    have hcol : (col i).val < v := not_le.mp hcon
    exact absurd ((hk i).mp ((hcutI i).mpr hcol)) (by omega)
  constructor <;> omega

lemma fam4_region {L : ℕ} {row col : Fin L → Fin n} {k u v : ℕ}
    (hk : ∀ i : Fin L, (row i).val < u ↔ i.val < k)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    {z : Point n} (hz : z ∈ fam4 row col k) : u ≤ z.1.val ∧ v ≤ z.2.val := by
  rw [mem_fam4] at hz
  obtain ⟨i, hik, h1, h2⟩ := hz
  have hi1 : u ≤ (row i).val := by
    by_contra hcon
    exact absurd ((hk i).mp (not_le.mp hcon)) (by omega)
  have hi2 : v ≤ (col i).val := by
    by_contra hcon
    have hcol : (col i).val < v := not_le.mp hcon
    exact absurd ((hk i).mp ((hcutI i).mpr hcol)) (by omega)
  constructor <;> omega

lemma fam5_region {D : ℕ} {row2 col2 : Fin D → Fin n} {m u v : ℕ}
    (hm : ∀ j : Fin D, (row2 j).val < u ↔ j.val < m)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    {z : Point n} (hz : z ∈ fam5 row2 col2 m) : z.1.val < u ∧ v ≤ z.2.val := by
  rw [mem_fam5] at hz
  obtain ⟨j, hjm, h1, h2⟩ := hz
  have hj1 : (row2 j).val < u := (hm j).mpr hjm
  have hj2 : v ≤ (col2 j).val := (hcutJ j).mp hj1
  constructor
  · omega
  · rw [h2]; exact hj2

lemma fam6_region {D : ℕ} {row2 col2 : Fin D → Fin n} {m u v : ℕ}
    (hm : ∀ j : Fin D, (row2 j).val < u ↔ j.val < m)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    {z : Point n} (hz : z ∈ fam6 row2 col2 m) : z.1.val < u ∧ v ≤ z.2.val := by
  rw [mem_fam6] at hz
  obtain ⟨j, hjm, h1, h2⟩ := hz
  have hj1 : (row2 j).val < u := (hm j).mpr hjm
  have hj2 : v ≤ (col2 j).val := (hcutJ j).mp hj1
  constructor
  · rw [h1]; exact hj1
  · omega

lemma fam7_region {D : ℕ} {row2 col2 : Fin D → Fin n} {m u v : ℕ}
    (hm : ∀ j : Fin D, (row2 j).val < u ↔ j.val < m)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    {z : Point n} (hz : z ∈ fam7 row2 col2 m) : u ≤ z.1.val ∧ z.2.val < v := by
  rw [mem_fam7] at hz
  obtain ⟨j, hjm, h1, h2⟩ := hz
  have hj1 : u ≤ (row2 j).val := by
    by_contra hcon
    exact absurd ((hm j).mp (not_le.mp hcon)) (by omega)
  have hj2 : (col2 j).val < v := by
    by_contra hcon
    have hcol : v ≤ (col2 j).val := not_lt.mp hcon
    exact absurd ((hm j).mp ((hcutJ j).mpr hcol)) (by omega)
  constructor <;> omega

lemma fam8_region {D : ℕ} {row2 col2 : Fin D → Fin n} {m u v : ℕ}
    (hm : ∀ j : Fin D, (row2 j).val < u ↔ j.val < m)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    {z : Point n} (hz : z ∈ fam8 row2 col2 m) : u ≤ z.1.val ∧ z.2.val < v := by
  rw [mem_fam8] at hz
  obtain ⟨j, hjm, h1, h2⟩ := hz
  have hj1 : u ≤ (row2 j).val := by
    by_contra hcon
    exact absurd ((hm j).mp (not_le.mp hcon)) (by omega)
  have hj2 : (col2 j).val < v := by
    by_contra hcon
    have hcol : v ≤ (col2 j).val := not_lt.mp hcon
    exact absurd ((hm j).mp ((hcutJ j).mpr hcol)) (by omega)
  constructor <;> omega

/-! ## Two families of one quadrant are disjoint -/

lemma fam1_disj_fam2 {L : ℕ} {row col : Fin L → Fin n} {k : ℕ}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    Disjoint (fam1 row col k) (fam2 row col k) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_fam1] at hz1
  rw [mem_fam2] at hz2
  obtain ⟨i, -, h1, h2⟩ := hz1
  obtain ⟨i', -, h1', h2'⟩ := hz2
  have hr : (row i').val < (row i).val := by
    have := congrArg Fin.val h1'
    omega
  have hc : (col i).val < (col i').val := by omega
  have hi1 : i' < i := idx_lt_of_val_lt hrow hr
  have hi2 : i < i' := idx_lt_of_val_lt hcol hc
  omega

lemma fam3_disj_fam4 {L : ℕ} {row col : Fin L → Fin n} {k : ℕ}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    Disjoint (fam3 row col k) (fam4 row col k) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_fam3] at hz1
  rw [mem_fam4] at hz2
  obtain ⟨i, -, h1, h2⟩ := hz1
  obtain ⟨i', -, h1', h2'⟩ := hz2
  have hr : (row i).val < (row i').val := by
    have := congrArg Fin.val h1'
    omega
  have hc : (col i').val < (col i).val := by omega
  have hi1 : i < i' := idx_lt_of_val_lt hrow hr
  have hi2 : i' < i := idx_lt_of_val_lt hcol hc
  omega

lemma fam5_disj_fam6 {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ}
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i) :
    Disjoint (fam5 row2 col2 m) (fam6 row2 col2 m) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_fam5] at hz1
  rw [mem_fam6] at hz2
  obtain ⟨j, -, h1, h2⟩ := hz1
  obtain ⟨j', -, h1', h2'⟩ := hz2
  have hr : (row2 j').val < (row2 j).val := by
    have := congrArg Fin.val h1'
    omega
  have hc : (col2 j').val < (col2 j).val := by omega
  have hj1 : j' < j := idx_lt_of_val_lt hrow2 hr
  have hj2 : j < j' := idx_lt_of_val_lt_anti hcol2 hc
  omega

lemma fam7_disj_fam8 {D : ℕ} {row2 col2 : Fin D → Fin n} {m : ℕ}
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i) :
    Disjoint (fam7 row2 col2 m) (fam8 row2 col2 m) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_fam7] at hz1
  rw [mem_fam8] at hz2
  obtain ⟨j, -, h1, h2⟩ := hz1
  obtain ⟨j', -, h1', h2'⟩ := hz2
  have hr : (row2 j).val < (row2 j').val := by
    have := congrArg Fin.val h1'
    omega
  have hc : (col2 j).val < (col2 j').val := by omega
  have hj1 : j < j' := idx_lt_of_val_lt hrow2 hr
  have hj2 : j' < j := idx_lt_of_val_lt_anti hcol2 hc
  omega

lemma injective_of_strict {M : ℕ} {f : Fin M → Fin n}
    (hf : ∀ i j : Fin M, i < j → f i < f j) : Function.Injective f := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (ne_of_lt (hf i j hlt))
  · exact heq
  · exact absurd hij.symm (ne_of_lt (hf j i hgt))

lemma injective_of_strict_anti {M : ℕ} {g : Fin M → Fin n}
    (hg : ∀ i j : Fin M, i < j → g j < g i) : Function.Injective g := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (ne_of_gt (hg i j hlt))
  · exact heq
  · exact absurd hij.symm (ne_of_gt (hg j i hgt))

/-! ## The four filter shapes -/

lemma card_prefix_plus1 {M : ℕ} {f : Fin M → Fin n} {k : ℕ} (hk_le : k ≤ M) :
    (Finset.univ.filter (fun i : Fin M => i.val < k ∧ (f i).val + 1 < n)).card =
      k - (Finset.univ.filter (fun i : Fin M => i.val < k ∧ (f i).val = n - 1)).card := by
  have hsub : (Finset.univ.filter (fun i : Fin M => i.val < k ∧ (f i).val = n - 1)) ⊆
      (Finset.univ.filter (fun i : Fin M => i.val < k)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have heq : (Finset.univ.filter (fun i : Fin M => i.val < k ∧ (f i).val + 1 < n)) =
      (Finset.univ.filter (fun i : Fin M => i.val < k)) \
        (Finset.univ.filter (fun i : Fin M => i.val < k ∧ (f i).val = n - 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have := (f i).isLt
    omega
  rw [heq, Finset.card_sdiff_of_subset hsub]
  congr 1
  exact Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_lt M k hk_le

lemma card_suffix_pos0 {M : ℕ} {f : Fin M → Fin n} {k : ℕ} (hk_le : k ≤ M) :
    (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ 0 < (f i).val)).card =
      (M - k) - (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ (f i).val = 0)).card := by
  have hsub : (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ (f i).val = 0)) ⊆
      (Finset.univ.filter (fun i : Fin M => k ≤ i.val)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1
  have heq : (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ 0 < (f i).val)) =
      (Finset.univ.filter (fun i : Fin M => k ≤ i.val)) \
        (Finset.univ.filter (fun i : Fin M => k ≤ i.val ∧ (f i).val = 0)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    omega
  rw [heq, Finset.card_sdiff_of_subset hsub]
  congr 1
  exact Submission.Obl.FoolingSlackOne__rigid_counts_dec.card_filter_val_le M k hk_le

/-! ## Disjointness from the quadrants -/

lemma disjoint_of_regions {A B : Finset (Point n)} {P Q : Point n → Prop}
    (hA : ∀ z ∈ A, P z) (hB : ∀ z ∈ B, Q z) (h : ∀ z, P z → Q z → False) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro z hzA hzB
  exact h z (hA z hzA) (hB z hzB)

/-- The flag part of the star, as a finset. -/
def flagSet {L D : ℕ} (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n)
    (k m : ℕ) : Finset (Point n) :=
  (fam1 row col k ∪ fam2 row col k) ∪
    ((fam3 row col k ∪ fam4 row col k) ∪
      ((fam5 row2 col2 m ∪ fam6 row2 col2 m) ∪ (fam7 row2 col2 m ∪ fam8 row2 col2 m)))

lemma flagSet_eq {L D : ℕ} (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n)
    (k m : ℕ) :
    flagSet row col row2 col2 k m =
      fam1 row col k ∪ fam2 row col k ∪ fam3 row col k ∪ fam4 row col k ∪
        fam5 row2 col2 m ∪ fam6 row2 col2 m ∪ fam7 row2 col2 m ∪ fam8 row2 col2 m := by
  ext z
  simp only [flagSet, Finset.mem_union]
  tauto

/-- Membership in the flag set, written as a right-nested disjunction (the shape of the
frozen predicate). -/
lemma mem_flagSet {L D : ℕ} (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n)
    (k m : ℕ) (z : Point n) :
    z ∈ flagSet row col row2 col2 k m ↔
      (z ∈ fam1 row col k ∨ (z ∈ fam2 row col k ∨ (z ∈ fam3 row col k ∨
        (z ∈ fam4 row col k ∨ (z ∈ fam5 row2 col2 m ∨ (z ∈ fam6 row2 col2 m ∨
          (z ∈ fam7 row2 col2 m ∨ z ∈ fam8 row2 col2 m))))))) := by
  rw [flagSet_eq]
  simp only [Finset.mem_union]
  tauto

/-- A disjunction implies the same disjunction with one more alternative at the end. -/
lemma or_weaken_last {a b c d e f g h i : Prop} (p : a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g ∨ h) :
    a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g ∨ h ∨ i := by
  tauto

/-! ## The count of the flag part -/

/-- **The flag part of the star has at least `2n - 8` cells.** -/
theorem flags_card_ge {B : Finset (Point n)}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    {k m u v : ℕ}
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcolB : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j))
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hk : ∀ i : Fin L, (row i).val < u ↔ i.val < k)
    (hm : ∀ j : Fin D, (row2 j).val < u ↔ j.val < m)
    (hk_le : k ≤ L) (hm_le : m ≤ D)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    (hLD : L + D = n - 2) (hn2 : 2 ≤ n) :
    2 * n - 8 ≤ (flagSet row col row2 col2 k m).card := by
  classical
  -- the region membership of the eight families
  have hR1 : ∀ z ∈ fam1 row col k, z.1.val < u ∧ z.2.val < v := fun z hz => fam1_region hk hcutI hz
  have hR2 : ∀ z ∈ fam2 row col k, z.1.val < u ∧ z.2.val < v := fun z hz => fam2_region hk hcutI hz
  have hR3 : ∀ z ∈ fam3 row col k, u ≤ z.1.val ∧ v ≤ z.2.val := fun z hz => fam3_region hk hcutI hz
  have hR4 : ∀ z ∈ fam4 row col k, u ≤ z.1.val ∧ v ≤ z.2.val := fun z hz => fam4_region hk hcutI hz
  have hR5 : ∀ z ∈ fam5 row2 col2 m, z.1.val < u ∧ v ≤ z.2.val := fun z hz => fam5_region hm hcutJ hz
  have hR6 : ∀ z ∈ fam6 row2 col2 m, z.1.val < u ∧ v ≤ z.2.val := fun z hz => fam6_region hm hcutJ hz
  have hR7 : ∀ z ∈ fam7 row2 col2 m, u ≤ z.1.val ∧ z.2.val < v := fun z hz => fam7_region hm hcutJ hz
  have hR8 : ∀ z ∈ fam8 row2 col2 m, u ≤ z.1.val ∧ z.2.val < v := fun z hz => fam8_region hm hcutJ hz
  have hNW : ∀ z ∈ fam1 row col k ∪ fam2 row col k, z.1.val < u ∧ z.2.val < v := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hR1 z h
    · exact hR2 z h
  have hSE : ∀ z ∈ fam3 row col k ∪ fam4 row col k, u ≤ z.1.val ∧ v ≤ z.2.val := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hR3 z h
    · exact hR4 z h
  have hNE : ∀ z ∈ fam5 row2 col2 m ∪ fam6 row2 col2 m, z.1.val < u ∧ v ≤ z.2.val := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hR5 z h
    · exact hR6 z h
  have hSW : ∀ z ∈ fam7 row2 col2 m ∪ fam8 row2 col2 m, u ≤ z.1.val ∧ z.2.val < v := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact hR7 z h
    · exact hR8 z h
  -- pairwise disjointness of the four quadrants
  have hdNWSE : Disjoint (fam1 row col k ∪ fam2 row col k)
      (fam3 row col k ∪ fam4 row col k) :=
    disjoint_of_regions hNW hSE (by intro z h1 h2; omega)
  have hdNWNE : Disjoint (fam1 row col k ∪ fam2 row col k)
      (fam5 row2 col2 m ∪ fam6 row2 col2 m) :=
    disjoint_of_regions hNW hNE (by intro z h1 h2; omega)
  have hdNWSW : Disjoint (fam1 row col k ∪ fam2 row col k)
      (fam7 row2 col2 m ∪ fam8 row2 col2 m) :=
    disjoint_of_regions hNW hSW (by intro z h1 h2; omega)
  have hdSENE : Disjoint (fam3 row col k ∪ fam4 row col k)
      (fam5 row2 col2 m ∪ fam6 row2 col2 m) :=
    disjoint_of_regions hSE hNE (by intro z h1 h2; omega)
  have hdSESW : Disjoint (fam3 row col k ∪ fam4 row col k)
      (fam7 row2 col2 m ∪ fam8 row2 col2 m) :=
    disjoint_of_regions hSE hSW (by intro z h1 h2; omega)
  have hdNESW : Disjoint (fam5 row2 col2 m ∪ fam6 row2 col2 m)
      (fam7 row2 col2 m ∪ fam8 row2 col2 m) :=
    disjoint_of_regions hNE hSW (by intro z h1 h2; omega)
  -- inside one quadrant
  have hd12 : Disjoint (fam1 row col k) (fam2 row col k) := fam1_disj_fam2 hIrow hIcol
  have hd34 : Disjoint (fam3 row col k) (fam4 row col k) := fam3_disj_fam4 hIrow hIcol
  have hd56 : Disjoint (fam5 row2 col2 m) (fam6 row2 col2 m) := fam5_disj_fam6 hJrow hJcol
  have hd78 : Disjoint (fam7 row2 col2 m) (fam8 row2 col2 m) := fam7_disj_fam8 hJrow hJcol
  -- the cardinality of the flag set
  have eA : (fam1 row col k ∪ fam2 row col k).card =
      (fam1 row col k).card + (fam2 row col k).card := Finset.card_union_of_disjoint hd12
  have eB : (fam3 row col k ∪ fam4 row col k).card =
      (fam3 row col k).card + (fam4 row col k).card := Finset.card_union_of_disjoint hd34
  have eC : (fam5 row2 col2 m ∪ fam6 row2 col2 m).card =
      (fam5 row2 col2 m).card + (fam6 row2 col2 m).card := Finset.card_union_of_disjoint hd56
  have eD : (fam7 row2 col2 m ∪ fam8 row2 col2 m).card =
      (fam7 row2 col2 m).card + (fam8 row2 col2 m).card := Finset.card_union_of_disjoint hd78
  have hdCD : Disjoint (fam5 row2 col2 m ∪ fam6 row2 col2 m)
      (fam7 row2 col2 m ∪ fam8 row2 col2 m) := hdNESW
  have eCD : ((fam5 row2 col2 m ∪ fam6 row2 col2 m) ∪
      (fam7 row2 col2 m ∪ fam8 row2 col2 m)).card =
      (fam5 row2 col2 m ∪ fam6 row2 col2 m).card +
        (fam7 row2 col2 m ∪ fam8 row2 col2 m).card := Finset.card_union_of_disjoint hdCD
  have hdB_rest : Disjoint (fam3 row col k ∪ fam4 row col k)
      ((fam5 row2 col2 m ∪ fam6 row2 col2 m) ∪ (fam7 row2 col2 m ∪ fam8 row2 col2 m)) :=
    Finset.disjoint_union_right.mpr ⟨hdSENE, hdSESW⟩
  have eB_rest : ((fam3 row col k ∪ fam4 row col k) ∪
      ((fam5 row2 col2 m ∪ fam6 row2 col2 m) ∪
        (fam7 row2 col2 m ∪ fam8 row2 col2 m))).card =
      (fam3 row col k ∪ fam4 row col k).card +
        ((fam5 row2 col2 m ∪ fam6 row2 col2 m) ∪
          (fam7 row2 col2 m ∪ fam8 row2 col2 m)).card :=
    Finset.card_union_of_disjoint hdB_rest
  have hdA_rest : Disjoint (fam1 row col k ∪ fam2 row col k)
      ((fam3 row col k ∪ fam4 row col k) ∪
        ((fam5 row2 col2 m ∪ fam6 row2 col2 m) ∪
          (fam7 row2 col2 m ∪ fam8 row2 col2 m))) :=
    Finset.disjoint_union_right.mpr
      ⟨hdNWSE, Finset.disjoint_union_right.mpr ⟨hdNWNE, hdNWSW⟩⟩
  have eAll : (flagSet row col row2 col2 k m).card =
      (fam1 row col k ∪ fam2 row col k).card +
        ((fam3 row col k ∪ fam4 row col k) ∪
          ((fam5 row2 col2 m ∪ fam6 row2 col2 m) ∪
            (fam7 row2 col2 m ∪ fam8 row2 col2 m))).card :=
    Finset.card_union_of_disjoint hdA_rest
  -- the cardinality of each family
  have c1 : (fam1 row col k).card =
      k - (Finset.univ.filter (fun i : Fin L => (row i).val = 0)).card := by
    rw [card_fam1_eq hIcol, card_prefix_pos (M := L) (f := fun i => (row i).val) hk_le]
    have hfil : (Finset.univ.filter (fun i : Fin L => i.val < k ∧ (row i).val = 0)) =
        (Finset.univ.filter (fun i : Fin L => (row i).val = 0)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨mem_prefix_zero hu1 hk h, h⟩⟩
    rw [hfil]
  have c2 : (fam2 row col k).card =
      k - (Finset.univ.filter (fun i : Fin L => (col i).val = 0)).card := by
    rw [card_fam2_eq hIrow, card_prefix_pos (M := L) (f := fun i => (col i).val) hk_le]
    have hfil : (Finset.univ.filter (fun i : Fin L => i.val < k ∧ (col i).val = 0)) =
        (Finset.univ.filter (fun i : Fin L => (col i).val = 0)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have h1 : (col i).val < v := by rw [h]; omega
      exact (hk i).mp ((hcutI i).mpr h1)
    rw [hfil]
  have c3 : (fam3 row col k).card =
      (L - k) - (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (row i).val = n - 1)).card := by
    rw [card_fam3_eq hIcol, card_suffix_pos (M := L) (f := row) hk_le]
  have c4 : (fam4 row col k).card =
      (L - k) - (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (col i).val = n - 1)).card := by
    rw [card_fam4_eq hIrow, card_suffix_pos (M := L) (f := col) hk_le]
  have c5 : (fam5 row2 col2 m).card =
      m - (Finset.univ.filter (fun j : Fin D => (row2 j).val = 0)).card := by
    rw [card_fam5_eq hJcol, card_prefix_pos (M := D) (f := fun j => (row2 j).val) hm_le]
    have hfil : (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (row2 j).val = 0)) =
        (Finset.univ.filter (fun j : Fin D => (row2 j).val = 0)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨mem_prefix_zero hu1 hm h, h⟩⟩
    rw [hfil]
  have c6 : (fam6 row2 col2 m).card =
      m - (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (col2 j).val = n - 1)).card := by
    rw [card_fam6_eq hJrow, card_prefix_plus1 (M := D) (f := col2) hm_le]
  have c7 : (fam7 row2 col2 m).card =
      (D - m) - (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (row2 j).val = n - 1)).card := by
    rw [card_fam7_eq hJcol, card_suffix_pos (M := D) (f := row2) hm_le]
  have c8 : (fam8 row2 col2 m).card =
      (D - m) - (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (col2 j).val = 0)).card := by
    rw [card_fam8_eq hJrow, card_suffix_pos0 (M := D) (f := col2) hm_le]
  -- the loss sets are small
  have lA1 : (Finset.univ.filter (fun i : Fin L => (row i).val = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact injective_of_strict hIrow (Fin.ext (hi.trans hi'.symm))
  have lE1 : (Finset.univ.filter (fun j : Fin D => (row2 j).val = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j hj j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    exact injective_of_strict hJrow (Fin.ext (hj.trans hj'.symm))
  have lB1 : (Finset.univ.filter (fun i : Fin L => (col i).val = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact injective_of_strict hIcol (Fin.ext (hi.trans hi'.symm))
  have lH1 : (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (col2 j).val = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j hj j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    exact injective_of_strict_anti hJcol (Fin.ext (hj.2.trans hj'.2.symm))
  have lC1 : (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (row i).val = n - 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact injective_of_strict hIrow (Fin.ext (hi.2.trans hi'.2.symm))
  have lG1 : (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (row2 j).val = n - 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j hj j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    exact injective_of_strict hJrow (Fin.ext (hj.2.trans hj'.2.symm))
  have lD1 : (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (col i).val = n - 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact injective_of_strict hIcol (Fin.ext (hi.2.trans hi'.2.symm))
  have lF1 : (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (col2 j).val = n - 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j hj j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    exact injective_of_strict_anti hJcol (Fin.ext (hj.2.trans hj'.2.symm))
  -- each of the four sides loses at most one flag
  have pAE : (Finset.univ.filter (fun i : Fin L => (row i).val = 0)).card +
      (Finset.univ.filter (fun j : Fin D => (row2 j).val = 0)).card ≤ 1 := by
    by_contra hcon
    have h1 : 0 < (Finset.univ.filter (fun i : Fin L => (row i).val = 0)).card := by omega
    have h2 : 0 < (Finset.univ.filter (fun j : Fin D => (row2 j).val = 0)).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hdisj i j (hrowB (row i, col i) (hI i) (row2 j, col2 j) (hJ j) (by rw [hi, hj]))
  have pBH : (Finset.univ.filter (fun i : Fin L => (col i).val = 0)).card +
      (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (col2 j).val = 0)).card ≤ 1 := by
    by_contra hcon
    have h1 : 0 < (Finset.univ.filter (fun i : Fin L => (col i).val = 0)).card := by omega
    have h2 : 0 < (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (col2 j).val = 0)).card := by
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hdisj i j (hcolB (row i, col i) (hI i) (row2 j, col2 j) (hJ j) (by rw [hi, hj.2]))
  have pCG : (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (row i).val = n - 1)).card +
      (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (row2 j).val = n - 1)).card ≤ 1 := by
    by_contra hcon
    have h1 : 0 < (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (row i).val = n - 1)).card := by
      omega
    have h2 : 0 < (Finset.univ.filter (fun j : Fin D => m ≤ j.val ∧ (row2 j).val = n - 1)).card := by
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hdisj i j (hrowB (row i, col i) (hI i) (row2 j, col2 j) (hJ j) (by rw [hi.2, hj.2]))
  have pDF : (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (col i).val = n - 1)).card +
      (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (col2 j).val = n - 1)).card ≤ 1 := by
    by_contra hcon
    have h1 : 0 < (Finset.univ.filter (fun i : Fin L => k ≤ i.val ∧ (col i).val = n - 1)).card := by
      omega
    have h2 : 0 < (Finset.univ.filter (fun j : Fin D => j.val < m ∧ (col2 j).val = n - 1)).card := by
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h1
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hdisj i j (hcolB (row i, col i) (hI i) (row2 j, col2 j) (hJ j) (by rw [hi.2, hj.2]))
  rw [eAll, eB_rest, eCD, eA, eB, eC, eD]
  omega

end Flags

end Submission.Obl.FoolingSlack3LD5__star
