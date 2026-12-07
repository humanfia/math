import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
import Submission.Lib.FoolingSlots
import Submission.Obl.SlackStar__sepEasy
import Submission.Obl.SlackTwo__vh_above
import Submission.Obl.SlackTwo__vh_below
import Submission.Obl.SlackStar__exclHi
import Submission.Obl.SlackStar__exclLo

open Imo2025P6

set_option linter.unusedVariables false

/-!
# `Submission.SlackTwo.disjoint_star`

The glue of split s0xx of o188.  The proof is the one of `outbox/PROOF.md`:

* every slot of `S0` is the centre, a slot of a chain cell, or a slot of the unique black cell
  `x0` off the two chains (counting: `|I ∪ J| = L + D = n - 1`);
* two distinct slots of chain cells are separated — children `SlackStar.sepEasy` (same axis) and
  `SlackStar.sepFar` (mixed axis);
* the centre is separated from every slot of a black cell by that slot's source;
* hence every conflict contains the vertical or the horizontal slot of `x0` (and each is unique);
* the two slots of `x0` cannot both carry conflicts — children `SlackStar.exclHi` (x0 above the
  cut) and `SlackStar.exclLo` (x0 at or below the cut);
* so either every conflict contains the vertical slot of `x0` or every conflict contains the
  horizontal one, and that cell is `w`.
-/

namespace Submission.Obl.SlackTwo__disjoint_star

open Imo2025P6

variable {n : ℕ}

/-- The frozen separation predicate: a black cell lies in the closed bounding box. -/
def Sep (B : Finset (Point n)) (z z' : Point n) : Prop :=
  ∃ b ∈ B, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
    min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val

lemma sep_symm {B : Finset (Point n)} {z z' : Point n} (h : Sep B z z') : Sep B z' z := by
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := h
  exact ⟨b, hb, by rw [min_comm]; exact h1, by rw [max_comm]; exact h2,
    by rw [min_comm]; exact h3, by rw [max_comm]; exact h4⟩

/-- `z` is the vertical slot of the black cell `x0`: its neighbour on the side away from the
cut row `u`. -/
def IsVSlotOf (u : ℕ) (x0 z : Point n) : Prop :=
  (z.1.val + 1 = x0.1.val ∧ x0.1.val < u ∧ z.2 = x0.2) ∨
  (x0.1.val + 1 = z.1.val ∧ u ≤ x0.1.val ∧ z.2 = x0.2)

/-- `z` is the horizontal slot of the black cell `x0`: its neighbour on the side away from the
cut column `v`. -/
def IsHSlotOf (v : ℕ) (x0 z : Point n) : Prop :=
  (z.2.val + 1 = x0.2.val ∧ x0.2.val < v ∧ z.1 = x0.1) ∨
  (x0.2.val + 1 = z.2.val ∧ v ≤ x0.2.val ∧ z.1 = x0.1)

/-- `z` is a vertical slot of a cell of the chain `(row, col)`. -/
def ProvV {L : ℕ} (u : ℕ) (row col : Fin L → Fin n) (z : Point n) : Prop :=
  ∃ i : Fin L, z.2 = col i ∧ (((row i).val < u ∧ z.1.val + 1 = (row i).val) ∨
    (u ≤ (row i).val ∧ (row i).val + 1 = z.1.val))

/-- `z` is a horizontal slot of a cell of the chain `(row, col)`. -/
def ProvH {L : ℕ} (v : ℕ) (row col : Fin L → Fin n) (z : Point n) : Prop :=
  ∃ i : Fin L, z.1 = row i ∧ (((col i).val < v ∧ z.2.val + 1 = (col i).val) ∨
    (v ≤ (col i).val ∧ (col i).val + 1 = z.2.val))

lemma isV_unique {u : ℕ} {x0 z z' : Point n} (h : IsVSlotOf u x0 z) (h' : IsVSlotOf u x0 z') :
    z = z' := by
  obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := h
  · obtain ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ := h'
    · exact Prod.ext (Fin.ext (by omega)) (by rw [h3, h3'])
    · omega
  · obtain ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ := h'
    · omega
    · exact Prod.ext (Fin.ext (by omega)) (by rw [h3, h3'])

lemma isH_unique {v : ℕ} {x0 z z' : Point n} (h : IsHSlotOf v x0 z) (h' : IsHSlotOf v x0 z') :
    z = z' := by
  obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := h
  · obtain ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ := h'
    · exact Prod.ext (by rw [h3, h3']) (Fin.ext (by omega))
    · omega
  · obtain ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ := h'
    · omega
    · exact Prod.ext (by rw [h3, h3']) (Fin.ext (by omega))

/-- **The centre is separated from every slot of a black cell**: the source of the slot lies in
the box. -/
lemma sep_centre {u v : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ n - 1) (hv1 : 1 ≤ v) (hv2 : v ≤ n - 1)
    {B : Finset (Point n)} {x z p : Point n} (hx : x ∈ B)
    (hp1 : p.1.val = u - 1) (hp2 : p.2.val = v - 1)
    (hz : IsVSlotOf u x z ∨ IsHSlotOf v x z) : Sep B z p := by
  rcases hz with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · refine ⟨x, hx, ?_, ?_, ?_, ?_⟩ <;> simp only [hp1, hp2, h3] <;> omega
  · refine ⟨x, hx, ?_, ?_, ?_, ?_⟩ <;> simp only [hp1, hp2, h3] <;> omega
  · refine ⟨x, hx, ?_, ?_, ?_, ?_⟩ <;> simp only [hp1, hp2, h3] <;> omega
  · refine ⟨x, hx, ?_, ?_, ?_, ?_⟩ <;> simp only [hp1, hp2, h3] <;> omega

/-- A vertical-slot clause of the frozen slot formula is `IsVSlotOf`. -/
lemma isV_of_vrel {u : ℕ} {x z : Point n} (h2 : x.2 = z.2)
    (h : (x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)) :
    IsVSlotOf u x z := by
  rcases h with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · exact Or.inl ⟨by omega, h1, h2.symm⟩
  · exact Or.inr ⟨by omega, h1, h2.symm⟩

/-- A horizontal-slot clause of the frozen slot formula is `IsHSlotOf`. -/
lemma isH_of_hrel {v : ℕ} {x z : Point n} (h2 : x.1 = z.1)
    (h : (x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)) :
    IsHSlotOf v x z := by
  rcases h with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · exact Or.inl ⟨by omega, h1, h2.symm⟩
  · exact Or.inr ⟨by omega, h1, h2.symm⟩

lemma provV_intro {L : ℕ} {u : ℕ} {row col : Fin L → Fin n} {x z : Point n} {i : Fin L}
    (hi : x = (row i, col i)) (h2 : x.2 = z.2)
    (h : (x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)) :
    ProvV u row col z := by
  refine ⟨i, ?_, ?_⟩
  · have h2' : (row i, col i).2 = z.2 := hi ▸ h2
    simpa using h2'.symm
  · have h' : ((row i, col i).1.val < u ∧ z.1.val + 1 = ((row i, col i).1).val) ∨
        (u ≤ ((row i, col i).1).val ∧ ((row i, col i).1).val + 1 = z.1.val) := hi ▸ h
    simpa using h'

lemma provH_intro {L : ℕ} {v : ℕ} {row col : Fin L → Fin n} {x z : Point n} {i : Fin L}
    (hi : x = (row i, col i)) (h2 : x.1 = z.1)
    (h : (x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)) :
    ProvH v row col z := by
  refine ⟨i, ?_, ?_⟩
  · have h2' : (row i, col i).1 = z.1 := hi ▸ h2
    simpa using h2'.symm
  · have h' : ((row i, col i).2.val < v ∧ z.2.val + 1 = ((row i, col i).2).val) ∨
        (v ≤ ((row i, col i).2).val ∧ ((row i, col i).2).val + 1 = z.2.val) := hi ▸ h
    simpa using h'

end Submission.Obl.SlackTwo__disjoint_star

open Submission.Obl.SlackTwo__disjoint_star in
theorem Submission.SlackTwo.disjoint_star : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → S0.card = 2 * n - 3 → ∃ w : Imo2025P6.Point n, ∀ z ∈ S0, ∀ z' ∈ S0, z ≠ z' → ¬ (∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → (z = w ∨ z' = w) := by
  intro n inst h2 B hcard hrowInj hcolInj L D row col row2 col2
    hmemI hrowI hcolI hmemJ hrowJ hcolJ hLmax hDmax hLDle hLD hdisj
    u v hu1 hu2 hv1 hv2 hC1 hC2 S0 hS0 hS0card
  classical
  -- ## 1. the two chain sets and the unique free black cell x0
  have hIcard : (Submission.Lib.FoolingSlots.chainSet row col).card = L :=
    Submission.Lib.FoolingSlots.chainSet_card hrowI col
  have hJcard : (Submission.Lib.FoolingSlots.chainSet row2 col2).card = D :=
    Submission.Lib.FoolingSlots.chainSet_card hrowJ col2
  have hdisjSets : Disjoint (Submission.Lib.FoolingSlots.chainSet row col)
      (Submission.Lib.FoolingSlots.chainSet row2 col2) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz'
    exact hdisj i j (hi.trans hj.symm)
  have hsub : Submission.Lib.FoolingSlots.chainSet row col ∪
      Submission.Lib.FoolingSlots.chainSet row2 col2 ⊆ B :=
    Submission.Lib.FoolingSlots.chainSet_union_subset hmemI hmemJ
  have hunionCard : (Submission.Lib.FoolingSlots.chainSet row col ∪
      Submission.Lib.FoolingSlots.chainSet row2 col2).card = n - 1 := by
    rw [Finset.card_union_of_disjoint hdisjSets, hIcard, hJcard]
    omega
  have hdiff : (B \ (Submission.Lib.FoolingSlots.chainSet row col ∪
      Submission.Lib.FoolingSlots.chainSet row2 col2)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, hunionCard]
    omega
  obtain ⟨x0, hx0eq⟩ := Finset.card_eq_one.mp hdiff
  have hx0mem : x0 ∈ B := by
    have h : x0 ∈ B \ (Submission.Lib.FoolingSlots.chainSet row col ∪
        Submission.Lib.FoolingSlots.chainSet row2 col2) := by
      rw [hx0eq]; exact Finset.mem_singleton_self x0
    exact (Finset.mem_sdiff.mp h).1
  have hx0notUnion : x0 ∉ (Submission.Lib.FoolingSlots.chainSet row col ∪
      Submission.Lib.FoolingSlots.chainSet row2 col2) := by
    have h : x0 ∈ B \ (Submission.Lib.FoolingSlots.chainSet row col ∪
        Submission.Lib.FoolingSlots.chainSet row2 col2) := by
      rw [hx0eq]; exact Finset.mem_singleton_self x0
    exact (Finset.mem_sdiff.mp h).2
  have hx0notI : ∀ i : Fin L, (row i, col i) ≠ x0 := by
    intro i hi
    refine hx0notUnion (Finset.mem_union.mpr (Or.inl ?_))
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hx0notJ : ∀ j : Fin D, (row2 j, col2 j) ≠ x0 := by
    intro j hj
    refine hx0notUnion (Finset.mem_union.mpr (Or.inr ?_))
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have huniq : ∀ x ∈ B, x = x0 ∨ (∃ i : Fin L, (row i, col i) = x) ∨
      (∃ j : Fin D, (row2 j, col2 j) = x) := by
    intro x hx
    by_cases hxI : ∃ i : Fin L, (row i, col i) = x
    · exact Or.inr (Or.inl hxI)
    by_cases hxJ : ∃ j : Fin D, (row2 j, col2 j) = x
    · exact Or.inr (Or.inr hxJ)
    refine Or.inl ?_
    have hnot : x ∉ (Submission.Lib.FoolingSlots.chainSet row col ∪
        Submission.Lib.FoolingSlots.chainSet row2 col2) := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h | h
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
        exact hxI ⟨i, hi⟩
      · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
        exact hxJ ⟨j, hj⟩
    have h : x ∈ B \ (Submission.Lib.FoolingSlots.chainSet row col ∪
        Submission.Lib.FoolingSlots.chainSet row2 col2) := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
    rw [hx0eq] at h
    exact Finset.mem_singleton.mp h
  -- ## 2. the centre
  have hum : u - 1 < n := by omega
  have hvm : v - 1 < n := by omega
  let P : Point n := (⟨u - 1, hum⟩, ⟨v - 1, hvm⟩)
  have hP1 : P.1.val = u - 1 := rfl
  have hP2 : P.2.val = v - 1 := rfl
  have hPeq : ∀ z : Point n, z.1.val + 1 = u → z.2.val + 1 = v → z = P := by
    intro z h1 h2
    have hz1 : z.1 = (⟨u - 1, hum⟩ : Fin n) := Fin.ext (by show z.1.val = u - 1; omega)
    have hz2 : z.2 = (⟨v - 1, hvm⟩ : Fin n) := Fin.ext (by show z.2.val = v - 1; omega)
    rw [Prod.ext_iff]
    exact ⟨hz1, hz2⟩
  -- ## 3. a slot that is not a slot of x0 is the centre or a slot of a chain cell
  have centre_or_chain : ∀ z : Point n, z ∈ S0 → ¬ IsVSlotOf u x0 z → ¬ IsHSlotOf v x0 z →
      z = P ∨ ((ProvV u row col z ∨ ProvV u row2 col2 z) ∨
        (ProvH v row col z ∨ ProvH v row2 col2 z)) := by
    intro z hz hV hH
    rw [hS0 z] at hz
    rcases hz with hcen | ⟨x, hxB, hx2, hrel⟩ | ⟨x, hxB, hx2, hrel⟩
    · exact Or.inl (hPeq z hcen.1 hcen.2)
    · rcases huniq x hxB with hxx0 | ⟨i, hi⟩ | ⟨j, hj⟩
      · exact absurd (isV_of_vrel (hxx0 ▸ hx2) (hxx0 ▸ hrel)) hV
      · exact Or.inr (Or.inl (Or.inl (provV_intro hi.symm hx2 hrel)))
      · exact Or.inr (Or.inl (Or.inr (provV_intro hj.symm hx2 hrel)))
    · rcases huniq x hxB with hxx0 | ⟨i, hi⟩ | ⟨j, hj⟩
      · exact absurd (isH_of_hrel (hxx0 ▸ hx2) (hxx0 ▸ hrel)) hH
      · exact Or.inr (Or.inr (Or.inl (provH_intro hi.symm hx2 hrel)))
      · exact Or.inr (Or.inr (Or.inr (provH_intro hj.symm hx2 hrel)))
  -- ## 4. two slots of chain cells are separated
  -- same axis: child sepEasy; mixed axis: o199 (above the cut) and o200 (below), reused
  have sepVH : ∀ z z' : Point n,
      (ProvV u row col z ∨ ProvV u row2 col2 z) →
      (ProvH v row col z' ∨ ProvH v row2 col2 z') →
      z ≠ z' → Sep B z z' := by
    intro z z' hz hz' hne
    obtain ⟨x, hxchain, hxz2, hxside⟩ : ∃ x : Point n,
        ((∃ i : Fin L, (row i, col i) = x) ∨ (∃ j : Fin D, (row2 j, col2 j) = x)) ∧
        x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨
          (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)) := by
      rcases hz with ⟨i, hz2, hzrel⟩ | ⟨j, hz2, hzrel⟩
      · exact ⟨(row i, col i), Or.inl ⟨i, rfl⟩, by simpa using hz2.symm, by simpa using hzrel⟩
      · exact ⟨(row2 j, col2 j), Or.inr ⟨j, rfl⟩, by simpa using hz2.symm, by simpa using hzrel⟩
    obtain ⟨y, hychain, hyz1, hyside⟩ : ∃ y : Point n,
        ((∃ i : Fin L, (row i, col i) = y) ∨ (∃ j : Fin D, (row2 j, col2 j) = y)) ∧
        y.1 = z'.1 ∧ ((y.2.val < v ∧ z'.2.val + 1 = y.2.val) ∨
          (v ≤ y.2.val ∧ y.2.val + 1 = z'.2.val)) := by
      rcases hz' with ⟨i, hz1, hzrel⟩ | ⟨j, hz1, hzrel⟩
      · exact ⟨(row i, col i), Or.inl ⟨i, rfl⟩, by simpa using hz1.symm, by simpa using hzrel⟩
      · exact ⟨(row2 j, col2 j), Or.inr ⟨j, rfl⟩, by simpa using hz1.symm, by simpa using hzrel⟩
    rcases hxside with ⟨hlt, harith⟩ | ⟨hge, harith⟩
    · exact Submission.SlackTwo.vh_above n h2 B hcard hrowInj hcolInj L D row col row2 col2
        hmemI hrowI hcolI hmemJ hrowJ hcolJ hLmax hDmax hLDle hLD hdisj
        u v hu1 hu2 hv1 hv2 hC1 hC2 x y z z'
        hxchain hychain hxz2 hlt harith hyz1 hyside hne
    · exact Submission.SlackTwo.vh_below n h2 B hcard hrowInj hcolInj L D row col row2 col2
        hmemI hrowI hcolI hmemJ hrowJ hcolJ hLmax hDmax hLDle hLD hdisj
        u v hu1 hu2 hv1 hv2 hC1 hC2 x y z z'
        hxchain hychain hxz2 hge harith hyz1 hyside hne
  have sep_chain : ∀ z z' : Point n,
      ((ProvV u row col z ∨ ProvV u row2 col2 z) ∨ (ProvH v row col z ∨ ProvH v row2 col2 z)) →
      ((ProvV u row col z' ∨ ProvV u row2 col2 z') ∨
        (ProvH v row col z' ∨ ProvH v row2 col2 z')) →
      z ≠ z' → Sep B z z' := by
    intro z z' hz hz' hne
    rcases hz with hzV | hzH <;> rcases hz' with hz'V | hz'H
    · exact Submission.SlackStar.sepEasy n h2 B hcard hrowInj hcolInj L D row col row2 col2
        hmemI hrowI hcolI hmemJ hrowJ hcolJ u v hu1 hu2 hv1 hv2 hC1 hC2 z z'
        (Or.inl ⟨hzV, hz'V⟩) hne
    · exact sepVH z z' hzV hz'H hne
    · exact sep_symm (sepVH z' z hz'V hzH (Ne.symm hne))
    · exact Submission.SlackStar.sepEasy n h2 B hcard hrowInj hcolInj L D row col row2 col2
        hmemI hrowI hcolI hmemJ hrowJ hcolJ u v hu1 hu2 hv1 hv2 hC1 hC2 z z'
        (Or.inr ⟨hzH, hz'H⟩) hne
  -- ## 5. the centre is separated from every slot of a chain cell
  have hcentre : ∀ z : Point n,
      ((ProvV u row col z ∨ ProvV u row2 col2 z) ∨ (ProvH v row col z ∨ ProvH v row2 col2 z)) →
      Sep B P z := by
    intro z hz
    rcases hz with (h | h) | (h | h)
    · obtain ⟨i, hrow, hrel⟩ := h
      exact sep_symm (sep_centre (p := P) (z := z) hu1 hu2 hv1 hv2 (hmemI i) hP1 hP2
        (Or.inl (isV_of_vrel hrow.symm hrel)))
    · obtain ⟨j, hrow, hrel⟩ := h
      exact sep_symm (sep_centre (p := P) (z := z) hu1 hu2 hv1 hv2 (hmemJ j) hP1 hP2
        (Or.inl (isV_of_vrel hrow.symm hrel)))
    · obtain ⟨i, hrow, hrel⟩ := h
      exact sep_symm (sep_centre (p := P) (z := z) hu1 hu2 hv1 hv2 (hmemI i) hP1 hP2
        (Or.inr (isH_of_hrel hrow.symm hrel)))
    · obtain ⟨j, hrow, hrel⟩ := h
      exact sep_symm (sep_centre (p := P) (z := z) hu1 hu2 hv1 hv2 (hmemJ j) hP1 hP2
        (Or.inr (isH_of_hrel hrow.symm hrel)))
  -- ## 6. every conflict contains the vertical or the horizontal slot of x0
  have classify : ∀ z ∈ S0, ∀ z' ∈ S0, z ≠ z' → ¬ Sep B z z' →
      IsVSlotOf u x0 z ∨ IsHSlotOf v x0 z ∨ IsVSlotOf u x0 z' ∨ IsHSlotOf v x0 z' := by
    intro z hz z' hz' hne hns
    by_cases h1 : IsVSlotOf u x0 z
    · exact Or.inl h1
    by_cases h2' : IsHSlotOf v x0 z
    · exact Or.inr (Or.inl h2')
    by_cases h3 : IsVSlotOf u x0 z'
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : IsHSlotOf v x0 z'
    · exact Or.inr (Or.inr (Or.inr h4))
    rcases centre_or_chain z hz h1 h2' with hzc | hzc
    · rcases centre_or_chain z' hz' h3 h4 with hzc' | hzc'
      · exact absurd (hzc.trans hzc'.symm) hne
      · exact absurd (hzc.symm ▸ hcentre z' hzc') hns
    · rcases centre_or_chain z' hz' h3 h4 with hzc' | hzc'
      · exact absurd (hzc'.symm ▸ sep_symm (hcentre z hzc)) hns
      · exact absurd (sep_chain z z' hzc hzc' hne) hns
  -- ## 7. the star
  by_cases hconf : ∃ z, z ∈ S0 ∧ ∃ z', z' ∈ S0 ∧ z ≠ z' ∧ ¬ Sep B z z'
  · obtain ⟨z1, hz1S0, z2, hz2S0, hne12, hns12⟩ := hconf
    by_cases hPV : ∃ w, w ∈ S0 ∧ IsVSlotOf u x0 w
    · obtain ⟨Wv, hWvS0, hWvV⟩ := hPV
      have hWv_uniq : ∀ z, IsVSlotOf u x0 z → z = Wv := fun z h => isV_unique h hWvV
      by_cases hall : ∀ z ∈ S0, ∀ z' ∈ S0, z ≠ z' → ¬ Sep B z z' → z = Wv ∨ z' = Wv
      · exact ⟨Wv, hall⟩
      · have hnotall : ∃ z, z ∈ S0 ∧ ∃ z', z' ∈ S0 ∧ z ≠ z' ∧ ¬ Sep B z z' ∧
            z ≠ Wv ∧ z' ≠ Wv := by
          by_contra hc
          apply hall
          intro z hz z' hz' hne hns
          by_contra hcon
          exact hc ⟨z, hz, z', hz', hne, hns, fun h => hcon (Or.inl h),
            fun h => hcon (Or.inr h)⟩
        obtain ⟨zc, hzcS0, zd, hzdS0, hnecd, hnscd, hzcW, hzdW⟩ := hnotall
        have hPH : ∃ w, w ∈ S0 ∧ IsHSlotOf v x0 w := by
          rcases classify zc hzcS0 zd hzdS0 hnecd hnscd with h | h | h | h
          · exact absurd (hWv_uniq zc h) hzcW
          · exact ⟨zc, hzcS0, h⟩
          · exact absurd (hWv_uniq zd h) hzdW
          · exact ⟨zd, hzdS0, h⟩
        obtain ⟨Wh, hWhS0, hWhH⟩ := hPH
        have hWh_uniq : ∀ z, IsHSlotOf v x0 z → z = Wh := fun z h => isH_unique h hWhH
        by_cases hall2 : ∀ z ∈ S0, ∀ z' ∈ S0, z ≠ z' → ¬ Sep B z z' → z = Wh ∨ z' = Wh
        · exact ⟨Wh, hall2⟩
        · have hnotall2 : ∃ z, z ∈ S0 ∧ ∃ z', z' ∈ S0 ∧ z ≠ z' ∧ ¬ Sep B z z' ∧
              z ≠ Wh ∧ z' ≠ Wh := by
            by_contra hc
            apply hall2
            intro z hz z' hz' hne hns
            by_contra hcon
            exact hc ⟨z, hz, z', hz', hne, hns, fun h => hcon (Or.inl h),
              fun h => hcon (Or.inr h)⟩
          obtain ⟨zc2, hzc2S0, zd2, hzd2S0, hne2, hns2, hzc2W, hzd2W⟩ := hnotall2
          have hcontWh : zc = Wh ∨ zd = Wh := by
            rcases classify zc hzcS0 zd hzdS0 hnecd hnscd with h | h | h | h
            · exact absurd (hWv_uniq zc h) hzcW
            · exact Or.inl (hWh_uniq zc h)
            · exact absurd (hWv_uniq zd h) hzdW
            · exact Or.inr (hWh_uniq zd h)
          have hcontWv : zc2 = Wv ∨ zd2 = Wv := by
            rcases classify zc2 hzc2S0 zd2 hzd2S0 hne2 hns2 with h | h | h | h
            · exact Or.inl (hWv_uniq zc2 h)
            · exact absurd (hWh_uniq zc2 h) hzc2W
            · exact Or.inr (hWv_uniq zd2 h)
            · exact absurd (hWh_uniq zd2 h) hzd2W
          have hA : ∃ a b : Point n, a ∈ S0 ∧ b ∈ S0 ∧ a ≠ b ∧ ¬ Sep B a b ∧
              IsVSlotOf u x0 a ∧ ¬ IsHSlotOf v x0 b ∧ ¬ IsVSlotOf u x0 b := by
            rcases hcontWv with h | h
            · refine ⟨zc2, zd2, hzc2S0, hzd2S0, hne2, hns2, ?_, ?_, ?_⟩
              · rwa [h]
              · intro hh; exact hzd2W (hWh_uniq zd2 hh)
              · intro hh; exact hne2 (h.trans (hWv_uniq zd2 hh).symm)
            · refine ⟨zd2, zc2, hzd2S0, hzc2S0, Ne.symm hne2,
                (fun hh => hns2 (sep_symm hh)), ?_, ?_, ?_⟩
              · rwa [h]
              · intro hh; exact hzc2W (hWh_uniq zc2 hh)
              · intro hh; exact hne2 ((hWv_uniq zc2 hh).trans h.symm)
          have hB : ∃ c d : Point n, c ∈ S0 ∧ d ∈ S0 ∧ c ≠ d ∧ ¬ Sep B c d ∧
              IsHSlotOf v x0 c ∧ ¬ IsVSlotOf u x0 d ∧ ¬ IsHSlotOf v x0 d := by
            rcases hcontWh with h | h
            · refine ⟨zc, zd, hzcS0, hzdS0, hnecd, hnscd, ?_, ?_, ?_⟩
              · rwa [h]
              · intro hh; exact hzdW (hWv_uniq zd hh)
              · intro hh; exact hnecd (h.trans (hWh_uniq zd hh).symm)
            · refine ⟨zd, zc, hzdS0, hzcS0, Ne.symm hnecd,
                (fun hh => hnscd (sep_symm hh)), ?_, ?_, ?_⟩
              · rwa [h]
              · intro hh; exact hzcW (hWv_uniq zc hh)
              · intro hh; exact hnecd ((hWh_uniq zc hh).trans h.symm)
          obtain ⟨a, b, haS0, hbS0, hab, hans, haV, hbH, hbV⟩ := hA
          obtain ⟨c, d, hcS0, hdS0, hcd, hcns, hcH, hdV, hdH⟩ := hB
          have hbchain : (ProvV u row col b ∨ ProvV u row2 col2 b) ∨
              (ProvH v row col b ∨ ProvH v row2 col2 b) := by
            rcases centre_or_chain b hbS0 hbV hbH with hbc | hbc
            · have hsep : Sep B a P := sep_centre (p := P) (z := a) hu1 hu2 hv1 hv2 hx0mem
                hP1 hP2 (Or.inl haV)
              rw [hbc] at hans
              exact absurd hsep hans
            · exact hbc
          have hdchain : (ProvV u row col d ∨ ProvV u row2 col2 d) ∨
              (ProvH v row col d ∨ ProvH v row2 col2 d) := by
            rcases centre_or_chain d hdS0 hdV hdH with hdc | hdc
            · have hsep : Sep B c P := sep_centre (p := P) (z := c) hu1 hu2 hv1 hv2 hx0mem
                hP1 hP2 (Or.inr hcH)
              rw [hdc] at hcns
              exact absurd hsep hcns
            · exact hdc
          exfalso
          rcases lt_or_ge x0.1.val u with hlt | hge
          · exact Submission.SlackStar.exclHi n h2 B hcard hrowInj hcolInj L D row col row2 col2
              hmemI hrowI hcolI hmemJ hrowJ hcolJ u v hu1 hu2 hv1 hv2 hC1 hC2
              x0 hx0mem hx0notI hx0notJ hlt a b c d haV hbchain hbH hans hab
              hcH hdchain hdV hcns hcd
          · exact Submission.SlackStar.exclLo n h2 B hcard hrowInj hcolInj L D row col row2 col2
              hmemI hrowI hcolI hmemJ hrowJ hcolJ u v hu1 hu2 hv1 hv2 hC1 hC2
              x0 hx0mem hx0notI hx0notJ hge a b c d haV hbchain hbH hans hab
              hcH hdchain hdV hcns hcd
    · have hPH : ∃ w, w ∈ S0 ∧ IsHSlotOf v x0 w := by
        rcases classify z1 hz1S0 z2 hz2S0 hne12 hns12 with h | h | h | h
        · exact absurd ⟨z1, hz1S0, h⟩ hPV
        · exact ⟨z1, hz1S0, h⟩
        · exact absurd ⟨z2, hz2S0, h⟩ hPV
        · exact ⟨z2, hz2S0, h⟩
      obtain ⟨Wh, hWhS0, hWhH⟩ := hPH
      have hWh_uniq : ∀ z, IsHSlotOf v x0 z → z = Wh := fun z h => isH_unique h hWhH
      refine ⟨Wh, ?_⟩
      intro z hz z' hz' hne hns
      rcases classify z hz z' hz' hne hns with h | h | h | h
      · exact absurd ⟨z, hz, h⟩ hPV
      · exact Or.inl (hWh_uniq z h)
      · exact absurd ⟨z', hz', h⟩ hPV
      · exact Or.inr (hWh_uniq z' h)
  · have hpos : 0 < S0.card := by rw [hS0card]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨z, fun z1 h1 z2 h2 hne hns => absurd ⟨z1, h1, z2, h2, hne, hns⟩ hconf⟩
