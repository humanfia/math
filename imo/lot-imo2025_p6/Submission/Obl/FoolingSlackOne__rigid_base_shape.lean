import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_base_shape.Finite

set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_base_shape`

At `n = 8`, if the two given chains have length `4` each and the essentiality
hypothesis holds, the board is one of the two rigid boards.

The proof does not use the maximality hypotheses.  With `L = D = 4`:

* every black cell lies on `I` or on `J` (the cover hypothesis), and the two chains
  are disjoint, so the board is the disjoint union of the two chains and every row
  and every column carries exactly one black cell;
* essentiality says that no cell of `I` can be replaced by a cell of `J` keeping
  `I` increasing, and dually; writing `m j` for the number of `I`-rows below the
  `j`-th `J`-row and `p j` for the number of `I`-columns below the `j`-th `J`-column,
  this gives the insertion conditions of the finite classification;
* the finite classification (in the imported submodule) leaves only the two
  configurations, whose union is the two displayed boards.
-/



namespace Submission.Obl.FoolingSlackOne__rigid_base_shape

open Finset

#check Fin.card_Iio
#check Fin.card_Iic
#check Finset.card_le_one
#check Finset.disjoint_iff_inter_eq_empty
#check Finset.card_image_of_injOn
#check Finset.card_eq_zero

lemma Fin4_mem_iff_val_lt_card {S : Finset (Fin 4)}
    (hS : ∀ i i' : Fin 4, i' ∈ S → i ≤ i' → i ∈ S) (i : Fin 4) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := fun x hx => hS x i hi (Finset.mem_Iic.mp hx)
    have h := Finset.card_le_card hsub
    simp only [Fin.card_Iic] at h
    omega
  · intro hlt
    by_contra hi
    have hsub : S ⊆ Finset.Iio i := by
      intro x hx
      rw [Finset.mem_Iio]
      by_contra hge
      push_neg at hge
      exact hi (hS i x hx hge)
    have h := Finset.card_le_card hsub
    simp only [Fin.card_Iio] at h
    omega

lemma strictMono_update {f : Fin 4 → Fin 8} (hf : StrictMono f) {k : Fin 4} {x : Fin 8}
    (hlo : ∀ i : Fin 4, i < k → f i < x) (hhi : ∀ i : Fin 4, k < i → x < f i) :
    StrictMono (Function.update f k x) := by
  intro a b hab
  rw [Function.update_apply, Function.update_apply]
  by_cases ha : a = k
  · rw [if_pos ha]
    have hbk : b ≠ k := by
      rintro rfl
      rw [ha] at hab
      exact absurd hab (lt_irrefl b)
    rw [if_neg hbk]
    exact hhi b (ha ▸ hab)
  · by_cases hb : b = k
    · rw [if_neg ha, if_pos hb]
      exact hlo a (hb ▸ hab)
    · rw [if_neg ha, if_neg hb]
      exact hf hab

lemma strictAnti_update {f : Fin 4 → Fin 8} (hf : StrictAnti f) {k : Fin 4} {x : Fin 8}
    (hlo : ∀ i : Fin 4, i < k → x < f i) (hhi : ∀ i : Fin 4, k < i → f i < x) :
    StrictAnti (Function.update f k x) := by
  intro a b hab
  rw [Function.update_apply, Function.update_apply]
  by_cases ha : a = k
  · rw [if_pos ha]
    have hbk : b ≠ k := by
      rintro rfl
      rw [ha] at hab
      exact absurd hab (lt_irrefl b)
    rw [if_neg hbk]
    exact hhi b (ha ▸ hab)
  · by_cases hb : b = k
    · rw [if_neg ha, if_pos hb]
      exact hlo a (hb ▸ hab)
    · rw [if_neg ha, if_neg hb]
      exact hf hab

lemma eight_chain {x0 x1 x2 x3 x4 x5 x6 x7 : ℕ}
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4)
    (h45 : x4 < x5) (h56 : x5 < x6) (h67 : x6 < x7) (h7 : x7 < 8) :
    x0 = 0 ∧ x1 = 1 ∧ x2 = 2 ∧ x3 = 3 ∧ x4 = 4 ∧ x5 = 5 ∧ x6 = 6 ∧ x7 = 7 := by
  omega


/-- First and second coordinates of an equality of points. -/
lemma point_fst_eq {p q : Imo2025P6.Point 8} (h : p = q) : p.1 = q.1 := by
  simpa using congrArg Prod.fst h

lemma point_snd_eq {p q : Imo2025P6.Point 8} (h : p = q) : p.2 = q.2 := by
  simpa using congrArg Prod.snd h

/-- Number of entries of a natural-valued quadruple that are `> k`. -/
def nLt (p : Fin 4 → Nat) (k : Nat) : Nat :=
  b2n (k < p 0) + b2n (k < p 1) + b2n (k < p 2) + b2n (k < p 3)

/-- Number of entries of a natural-valued quadruple that are `≤ k`. -/
def nLe (m : Fin 4 → Nat) (k : Nat) : Nat :=
  b2n (m 0 ≤ k) + b2n (m 1 ≤ k) + b2n (m 2 ≤ k) + b2n (m 3 ≤ k)

lemma nLe_eq_card (m : Fin 4 → Nat) (k : Nat) :
    nLe m k = (Finset.univ.filter (fun j : Fin 4 => m j ≤ k)).card := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [nLe, b2n_decide]

lemma nLt_eq_card (p : Fin 4 → Nat) (k : Nat) :
    nLt p k = (Finset.univ.filter (fun j : Fin 4 => k < p j)).card := by
  rw [Finset.card_filter, Fin.sum_univ_four]
  simp only [nLt, b2n_decide]

lemma cntLe_eq_nLe (m : Fin 4 → Fin 5) (q : Fin 4 → Nat) (h : ∀ i, (m i).val = q i) (k : Nat) :
    cntLe m k = nLe q k := by
  simp only [cntLe, nLe, h]

lemma cntLt_eq_nLt (p : Fin 4 → Fin 5) (q : Fin 4 → Nat) (h : ∀ i, (p i).val = q i) (k : Nat) :
    cntLt p k = nLt q k := by
  simp only [cntLt, nLt, h]

end Submission.Obl.FoolingSlackOne__rigid_base_shape

open Submission.Obl.FoolingSlackOne__rigid_base_shape

theorem Submission.FoolingSlackOne.rigid_base_shape : ∀ (all_black : Finset (Imo2025P6.Point 8)), all_black.card = 8 → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin 8) (row2 col2 : Fin D → Fin 8), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin 8), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin 8), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = 8 → (∀ x : Imo2025P6.Point 8, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point 8, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin 8) (col' : Fin L → Fin 8), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin 8) (col' : Fin D → Fin 8), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x))))→ L = 4 → D = 4 → (all_black = ({((0 : Fin 8), (2 : Fin 8)), ((1 : Fin 8), (3 : Fin 8)), ((2 : Fin 8), (7 : Fin 8)), ((3 : Fin 8), (6 : Fin 8)), ((4 : Fin 8), (1 : Fin 8)), ((5 : Fin 8), (0 : Fin 8)), ((6 : Fin 8), (4 : Fin 8)), ((7 : Fin 8), (5 : Fin 8))} : Finset (Imo2025P6.Point 8)) ∨ all_black = ({((0 : Fin 8), (5 : Fin 8)), ((1 : Fin 8), (4 : Fin 8)), ((2 : Fin 8), (0 : Fin 8)), ((3 : Fin 8), (1 : Fin 8)), ((4 : Fin 8), (6 : Fin 8)), ((5 : Fin 8), (7 : Fin 8)), ((6 : Fin 8), (3 : Fin 8)), ((7 : Fin 8), (2 : Fin 8))} : Finset (Imo2025P6.Point 8))) := by
  intro all_black hcard hrow hcol L D row col row2 col2 hmemI hrowmono hcolmono hmemJ hrow2mono hcol2anti
    hLmax hDmax hLD hcover hess hL4 hD4
  subst L
  subst D
  have hrow_sm : StrictMono row := hrowmono
  have hcol_sm : StrictMono col := hcolmono
  have hrow2_sm : StrictMono row2 := hrow2mono
  have hcol2_sa : StrictAnti col2 := hcol2anti
  -- injectivity of the four coordinate functions
  have hrow_inj : Function.Injective row := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt := hrow_sm h
      rw [hij] at hlt
      exact absurd hlt (lt_irrefl _)
    · have hlt := hrow_sm h
      rw [hij] at hlt
      exact absurd hlt (lt_irrefl _)
  have hcol_inj : Function.Injective col := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt := hcol_sm h
      rw [hij] at hlt
      exact absurd hlt (lt_irrefl _)
    · have hlt := hcol_sm h
      rw [hij] at hlt
      exact absurd hlt (lt_irrefl _)
  have hrow2_inj : Function.Injective row2 := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt := hrow2_sm h
      rw [hij] at hlt
      exact absurd hlt (lt_irrefl _)
    · have hlt := hrow2_sm h
      rw [hij] at hlt
      exact absurd hlt (lt_irrefl _)
  have hcol2_inj : Function.Injective col2 := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hlt := hcol2_sa h
      rw [hij] at hlt
      exact absurd hlt (lt_irrefl _)
    · have hlt := hcol2_sa h
      rw [hij] at hlt
      exact absurd hlt (lt_irrefl _)
  -- the two chains, as sets of cells
  set I : Finset (Imo2025P6.Point 8) := Finset.univ.image (fun i : Fin 4 => (row i, col i)) with hIdef
  set J : Finset (Imo2025P6.Point 8) := Finset.univ.image (fun i : Fin 4 => (row2 i, col2 i)) with hJdef
  have mem_I : ∀ i : Fin 4, (row i, col i) ∈ I := by
    intro i
    rw [hIdef]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have mem_J : ∀ i : Fin 4, (row2 i, col2 i) ∈ J := by
    intro i
    rw [hJdef]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hcell_inj : Function.Injective (fun i : Fin 4 => (row i, col i)) := by
    intro i j h
    exact hrow_inj (point_fst_eq h)
  have hcell2_inj : Function.Injective (fun i : Fin 4 => (row2 i, col2 i)) := by
    intro i j h
    exact hrow2_inj (point_fst_eq h)
  have hIcard : I.card = 4 := by
    rw [hIdef, Finset.card_image_of_injective _ hcell_inj]
    simp
  have hJcard : J.card = 4 := by
    rw [hJdef, Finset.card_image_of_injective _ hcell2_inj]
    simp
  -- an increasing and a decreasing chain have at most one cell in common
  have hInter_one : ∀ p ∈ I, p ∈ J → ∀ q ∈ I, q ∈ J → p = q := by
    intro p hpI hpJ q hqI hqJ
    rw [hIdef] at hpI hqI
    rw [hJdef] at hpJ hqJ
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hpI
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.mp hqI
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hpJ
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hqJ
    have e1 : (row i, col i) = (row2 j, col2 j) := hi.trans hj.symm
    have e2 : (row i', col i') = (row2 j', col2 j') := hi'.trans hj'.symm
    have hr1 : row i = row2 j := point_fst_eq e1
    have hc1 : col i = col2 j := point_snd_eq e1
    have hr2 : row i' = row2 j' := point_fst_eq e2
    have hc2 : col i' = col2 j' := point_snd_eq e2
    by_cases hii : i = i'
    · rw [← hi, ← hi', hii]
    · exfalso
      rcases lt_or_gt_of_ne hii with hlt | hlt
      · have hrowlt : row i < row i' := hrow_sm hlt
        rw [hr1, hr2] at hrowlt
        have hjj : j < j' := by
          by_contra hcon
          push_neg at hcon
          exact absurd (hrow2_sm.monotone hcon) (not_le.mpr hrowlt)
        have hcollt : col i < col i' := hcol_sm hlt
        have hcolgt : col2 j' < col2 j := hcol2_sa hjj
        rw [← hc2, ← hc1] at hcolgt
        exact absurd hcollt (not_lt.mpr (le_of_lt hcolgt))
      · have hrowlt : row i' < row i := hrow_sm hlt
        rw [hr1, hr2] at hrowlt
        have hjj : j' < j := by
          by_contra hcon
          push_neg at hcon
          exact absurd (hrow2_sm.monotone hcon) (not_le.mpr hrowlt)
        have hcollt : col i' < col i := hcol_sm hlt
        have hcolgt : col2 j < col2 j' := hcol2_sa hjj
        rw [← hc2, ← hc1] at hcolgt
        exact absurd hcollt (not_lt.mpr (le_of_lt hcolgt))
  have hInter_card : (I ∩ J).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    exact hInter_one p (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2
      q (Finset.mem_inter.mp hq).1 (Finset.mem_inter.mp hq).2
  have hI_sub : I ⊆ all_black := by
    intro p hp
    rw [hIdef] at hp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
    rw [← hi]
    exact hmemI i
  have hJ_sub : J ⊆ all_black := by
    intro p hp
    rw [hJdef] at hp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hp
    rw [← hi]
    exact hmemJ i
  have hcover_sub : all_black ⊆ I ∪ J := by
    intro x hx
    rcases hcover x hx with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Finset.mem_union.mpr (Or.inl (by rw [hIdef]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))
    · exact Finset.mem_union.mpr (Or.inr (by rw [hJdef]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩))
  have hunion : I ∪ J = all_black := le_antisymm (Finset.union_subset hI_sub hJ_sub) hcover_sub
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    have h := Finset.card_union_add_card_inter I J
    have hU : (I ∪ J).card = 8 := by rw [hunion, hcard]
    have hIJ : I.card + J.card = 8 := by rw [hIcard, hJcard]
    have hk : (I ∩ J).card = 0 := by omega
    exact Finset.card_eq_zero.mp hk
  -- every row / column carries exactly one black cell, on `I` or on `J`
  have hrow_cover : ∀ r : Fin 8, (∃ i : Fin 4, row i = r) ∨ (∃ j : Fin 4, row2 j = r) := by
    intro r
    have hinj : Set.InjOn (fun p : Imo2025P6.Point 8 => p.1) ↑all_black := by
      intro p hp q hq hpq
      exact hrow p hp q hq (congrArg Fin.val hpq)
    have hcard_img : (all_black.image (fun p : Imo2025P6.Point 8 => p.1)).card = 8 := by
      rw [Finset.card_image_of_injOn hinj, hcard]
    have huniv : all_black.image (fun p : Imo2025P6.Point 8 => p.1) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard_img]
      simp
    have hr : r ∈ all_black.image (fun p : Imo2025P6.Point 8 => p.1) := by
      rw [huniv]; exact Finset.mem_univ r
    obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp hr
    have hpIJ : p ∈ I ∪ J := by rw [hunion]; exact hp
    rcases Finset.mem_union.mp hpIJ with hpI | hpJ
    · rw [hIdef] at hpI
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hpI
      exact Or.inl ⟨i, (point_fst_eq hi).trans hp1⟩
    · rw [hJdef] at hpJ
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hpJ
      exact Or.inr ⟨j, (point_fst_eq hj).trans hp1⟩
  have hcol_cover : ∀ c : Fin 8, (∃ i : Fin 4, col i = c) ∨ (∃ j : Fin 4, col2 j = c) := by
    intro c
    have hinj : Set.InjOn (fun p : Imo2025P6.Point 8 => p.2) ↑all_black := by
      intro p hp q hq hpq
      exact hcol p hp q hq (congrArg Fin.val hpq)
    have hcard_img : (all_black.image (fun p : Imo2025P6.Point 8 => p.2)).card = 8 := by
      rw [Finset.card_image_of_injOn hinj, hcard]
    have huniv : all_black.image (fun p : Imo2025P6.Point 8 => p.2) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard_img]
      simp
    have hc : c ∈ all_black.image (fun p : Imo2025P6.Point 8 => p.2) := by
      rw [huniv]; exact Finset.mem_univ c
    obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp hc
    have hpIJ : p ∈ I ∪ J := by rw [hunion]; exact hp
    rcases Finset.mem_union.mp hpIJ with hpI | hpJ
    · rw [hIdef] at hpI
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hpI
      exact Or.inl ⟨i, (point_snd_eq hi).trans hp1⟩
    · rw [hJdef] at hpJ
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hpJ
      exact Or.inr ⟨j, (point_snd_eq hj).trans hp1⟩
  have hrow_disj : ∀ i j : Fin 4, row i ≠ row2 j := by
    intro i j h
    have hv : (row i).val = (row2 j).val := congrArg Fin.val h
    have heq : (row i, col i) = (row2 j, col2 j) := hrow _ (hmemI i) _ (hmemJ j) hv
    exact (Finset.disjoint_left.mp hdisj) (mem_I i) (by rw [heq]; exact mem_J j)
  have hcol_disj : ∀ k j : Fin 4, col k ≠ col2 j := by
    intro k j h
    have hv : (col k).val = (col2 j).val := congrArg Fin.val h
    have heq : (row k, col k) = (row2 j, col2 j) := hcol _ (hmemI k) _ (hmemJ j) hv
    exact (Finset.disjoint_left.mp hdisj) (mem_I k) (by rw [heq]; exact mem_J j)
  -- the two rank functions
  set mf : Fin 4 → ℕ := fun j => (Finset.univ.filter (fun i : Fin 4 => row i < row2 j)).card with hmf
  set pf : Fin 4 → ℕ := fun j => (Finset.univ.filter (fun i : Fin 4 => col i < col2 j)).card with hpf
  have hm_down : ∀ (j : Fin 4) (a a' : Fin 4),
      a' ∈ Finset.univ.filter (fun i : Fin 4 => row i < row2 j) → a ≤ a' →
      a ∈ Finset.univ.filter (fun i : Fin 4 => row i < row2 j) := by
    intro j a a' ha' haa'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
    exact lt_of_le_of_lt (hrow_sm.monotone haa') ha'
  have hp_down : ∀ (j : Fin 4) (a a' : Fin 4),
      a' ∈ Finset.univ.filter (fun i : Fin 4 => col i < col2 j) → a ≤ a' →
      a ∈ Finset.univ.filter (fun i : Fin 4 => col i < col2 j) := by
    intro j a a' ha' haa'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
    exact lt_of_le_of_lt (hcol_sm.monotone haa') ha'
  have hm_iff : ∀ i j : Fin 4, (row i < row2 j ↔ i.val < mf j) := by
    intro i j
    have h := Fin4_mem_iff_val_lt_card (S := Finset.univ.filter (fun i : Fin 4 => row i < row2 j)) (hm_down j) i
    have hmem : i ∈ Finset.univ.filter (fun i : Fin 4 => row i < row2 j) ↔ row i < row2 j := by simp
    rw [hmf]
    exact hmem.symm.trans h
  have hp_iff : ∀ i j : Fin 4, (col i < col2 j ↔ i.val < pf j) := by
    intro i j
    have h := Fin4_mem_iff_val_lt_card (S := Finset.univ.filter (fun i : Fin 4 => col i < col2 j)) (hp_down j) i
    have hmem : i ∈ Finset.univ.filter (fun i : Fin 4 => col i < col2 j) ↔ col i < col2 j := by simp
    rw [hpf]
    exact hmem.symm.trans h
  have hm_ge_iff : ∀ i j : Fin 4, (row2 j < row i ↔ mf j ≤ i.val) := by
    intro i j
    have hne : row i ≠ row2 j := hrow_disj i j
    have step1 : (row2 j < row i) ↔ ¬(row i < row2 j) := by
      constructor
      · intro h; exact not_lt.mpr (le_of_lt h)
      · intro h; exact lt_of_le_of_ne (le_of_not_gt h) (fun hh => hne hh.symm)
    have step2 : ¬(row i < row2 j) ↔ ¬(i.val < mf j) := by rw [hm_iff i j]
    have step3 : ¬(i.val < mf j) ↔ mf j ≤ i.val := by omega
    exact step1.trans (step2.trans step3)
  have hp_ge_iff : ∀ i j : Fin 4, (col2 j < col i ↔ pf j ≤ i.val) := by
    intro i j
    have hne : col i ≠ col2 j := hcol_disj i j
    have step1 : (col2 j < col i) ↔ ¬(col i < col2 j) := by
      constructor
      · intro h; exact not_lt.mpr (le_of_lt h)
      · intro h; exact lt_of_le_of_ne (le_of_not_gt h) (fun hh => hne hh.symm)
    have step2 : ¬(col i < col2 j) ↔ ¬(i.val < pf j) := by rw [hp_iff i j]
    have step3 : ¬(i.val < pf j) ↔ pf j ≤ i.val := by omega
    exact step1.trans (step2.trans step3)
  have hm_mono : ∀ i j : Fin 4, i ≤ j → mf i ≤ mf j := by
    intro i j hij
    rw [hmf]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_of_lt_of_le hx (hrow2_sm.monotone hij)
  have hp_mono : ∀ i j : Fin 4, i ≤ j → pf j ≤ pf i := by
    intro i j hij
    rw [hpf]
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_of_lt_of_le hx (hcol2_sa.antitone hij)
  have hm_le : ∀ j : Fin 4, mf j ≤ 4 := by
    intro j
    rw [hmf]
    calc (Finset.univ.filter (fun i : Fin 4 => row i < row2 j)).card
        ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
      _ = 4 := by simp
  have hp_le : ∀ j : Fin 4, pf j ≤ 4 := by
    intro j
    rw [hpf]
    calc (Finset.univ.filter (fun i : Fin 4 => col i < col2 j)).card
        ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
      _ = 4 := by simp
  -- the `Fin 5`-valued rank functions
  set mF : Fin 4 → Fin 5 := fun j => ⟨mf j, by have := hm_le j; omega⟩ with hmF
  set pF : Fin 4 → Fin 5 := fun j => ⟨pf j, by have := hp_le j; omega⟩ with hpF
  have hmF_val : ∀ j : Fin 4, (mF j).val = mf j := fun j => rfl
  have hpF_val : ∀ j : Fin 4, (pF j).val = pf j := fun j => rfl
  -- replacing the `k`-th cell of `I` by a cell of `J` gives a contradiction
  have essential_contra_I : ∀ (j : Fin 4) (k : Fin 4),
      (∀ i : Fin 4, i < k → row i < row2 j) →
      (∀ i : Fin 4, k < i → row2 j < row i) →
      (∀ i : Fin 4, i < k → col i < col2 j) →
      (∀ i : Fin 4, k < i → col2 j < col i) → False := by
    intro j k h1 h2 h3 h4
    have hsmono : StrictMono (Function.update row k (row2 j)) := strictMono_update hrow_sm h1 h2
    have hcmono : StrictMono (Function.update col k (col2 j)) := strictMono_update hcol_sm h3 h4
    have hmem : ∀ i : Fin 4,
        (Function.update row k (row2 j) i, Function.update col k (col2 j) i) ∈ all_black := by
      intro i
      by_cases hik : i = k
      · rw [hik]
        simp only [Function.update_self]
        exact hmemJ j
      · simp only [Function.update_apply, if_neg hik]
        exact hmemI i
    have hne : ∀ i : Fin 4,
        (Function.update row k (row2 j) i, Function.update col k (col2 j) i) ≠ (row k, col k) := by
      intro i h
      by_cases hik : i = k
      · rw [hik] at h
        simp only [Function.update_self, Prod.mk.injEq] at h
        exact hrow_disj k j h.1.symm
      · simp only [Function.update_apply, if_neg hik, Prod.mk.injEq] at h
        exact hik (hrow_inj h.1)
    have hA : ∃ (row' : Fin 4 → Fin 8) (col' : Fin 4 → Fin 8),
        (∀ i, (row' i, col' i) ∈ all_black) ∧ (∀ i j, i < j → row' i < row' j) ∧
        (∀ i j, i < j → col' i < col' j) ∧ (∀ i, (row' i, col' i) ≠ (row k, col k)) :=
      ⟨_, _, hmem, fun i j hij => hsmono hij, fun i j hij => hcmono hij, hne⟩
    have hB : ∃ (row' : Fin 4 → Fin 8) (col' : Fin 4 → Fin 8),
        (∀ i, (row' i, col' i) ∈ all_black) ∧ (∀ i j, i < j → row' i < row' j) ∧
        (∀ i j, i < j → col' j < col' i) ∧ (∀ i, (row' i, col' i) ≠ (row k, col k)) :=
      ⟨row2, col2, hmemJ, fun i j hij => hrow2_sm hij, fun i j hij => hcol2_sa hij,
        fun i h => hrow_disj k i (point_fst_eq h).symm⟩
    exact hess (row k, col k) (hmemI k) ⟨hA, hB⟩
  -- replacing the `j`-th cell of `J` by a cell of `I` gives a contradiction
  have essential_contra_J : ∀ (k : Fin 4) (j : Fin 4),
      (∀ i : Fin 4, i < j → row2 i < row k) →
      (∀ i : Fin 4, j < i → row k < row2 i) →
      (∀ i : Fin 4, i < j → col k < col2 i) →
      (∀ i : Fin 4, j < i → col2 i < col k) → False := by
    intro k j h1 h2 h3 h4
    have hsmono : StrictMono (Function.update row2 j (row k)) := strictMono_update hrow2_sm h1 h2
    have hcanti : StrictAnti (Function.update col2 j (col k)) := strictAnti_update hcol2_sa h3 h4
    have hmem : ∀ i : Fin 4,
        (Function.update row2 j (row k) i, Function.update col2 j (col k) i) ∈ all_black := by
      intro i
      by_cases hij : i = j
      · rw [hij]
        simp only [Function.update_self]
        exact hmemI k
      · simp only [Function.update_apply, if_neg hij]
        exact hmemJ i
    have hne : ∀ i : Fin 4,
        (Function.update row2 j (row k) i, Function.update col2 j (col k) i) ≠ (row2 j, col2 j) := by
      intro i h
      by_cases hij : i = j
      · rw [hij] at h
        simp only [Function.update_self, Prod.mk.injEq] at h
        exact hrow_disj k j h.1
      · simp only [Function.update_apply, if_neg hij, Prod.mk.injEq] at h
        exact hij (hrow2_inj h.1)
    have hA : ∃ (row' : Fin 4 → Fin 8) (col' : Fin 4 → Fin 8),
        (∀ i, (row' i, col' i) ∈ all_black) ∧ (∀ i j, i < j → row' i < row' j) ∧
        (∀ i j, i < j → col' i < col' j) ∧ (∀ i, (row' i, col' i) ≠ (row2 j, col2 j)) :=
      ⟨row, col, hmemI, fun i j hij => hrow_sm hij, fun i j hij => hcol_sm hij,
        fun i h => hrow_disj i j (point_fst_eq h)⟩
    have hB : ∃ (row' : Fin 4 → Fin 8) (col' : Fin 4 → Fin 8),
        (∀ i, (row' i, col' i) ∈ all_black) ∧ (∀ i j, i < j → row' i < row' j) ∧
        (∀ i j, i < j → col' j < col' i) ∧ (∀ i, (row' i, col' i) ≠ (row2 j, col2 j)) :=
      ⟨_, _, hmem, fun i j hij => hsmono hij, fun i j hij => hcanti hij, hne⟩
    exact hess (row2 j, col2 j) (hmemJ j) ⟨hA, hB⟩
  -- the insertion conditions
  have hA_cond : ∀ j : Fin 4, pf j ≠ mf j - 1 ∧ pf j ≠ mf j ∧ pf j ≠ mf j + 1 := by
    intro j
    have hm4 : mf j ≤ 4 := hm_le j
    have hp4 : pf j ≤ 4 := hp_le j
    refine ⟨?_, ?_, ?_⟩
    · intro hpj
      set k : Fin 4 := ⟨mf j - 1, by omega⟩ with hk
      have hkval : k.val = mf j - 1 := rfl
      refine essential_contra_I j k ?_ ?_ ?_ ?_
      · intro i hi
        exact (hm_iff i j).mpr (by have : i.val < k.val := hi; omega)
      · intro i hi
        exact (hm_ge_iff i j).mpr (by have : k.val < i.val := hi; omega)
      · intro i hi
        exact (hp_iff i j).mpr (by have : i.val < k.val := hi; omega)
      · intro i hi
        exact (hp_ge_iff i j).mpr (by have : k.val < i.val := hi; omega)
    · intro hpj
      set k : Fin 4 := ⟨min (mf j) 3, by have h := Nat.min_le_right (mf j) 3; omega⟩ with hk
      have hkval : k.val = min (mf j) 3 := rfl
      refine essential_contra_I j k ?_ ?_ ?_ ?_
      · intro i hi
        exact (hm_iff i j).mpr (by have : i.val < k.val := hi; omega)
      · intro i hi
        exact (hm_ge_iff i j).mpr (by have : k.val < i.val := hi; omega)
      · intro i hi
        exact (hp_iff i j).mpr (by have : i.val < k.val := hi; omega)
      · intro i hi
        exact (hp_ge_iff i j).mpr (by have : k.val < i.val := hi; omega)
    · intro hpj
      have hm3 : mf j ≤ 3 := by omega
      set k : Fin 4 := ⟨mf j, by omega⟩ with hk
      have hkval : k.val = mf j := rfl
      refine essential_contra_I j k ?_ ?_ ?_ ?_
      · intro i hi
        exact (hm_iff i j).mpr (by have : i.val < k.val := hi; omega)
      · intro i hi
        exact (hm_ge_iff i j).mpr (by have : k.val < i.val := hi; omega)
      · intro i hi
        exact (hp_iff i j).mpr (by have : i.val < k.val := hi; omega)
      · intro i hi
        exact (hp_ge_iff i j).mpr (by have : k.val < i.val := hi; omega)
  have hB_cond : ∀ k : Fin 4,
      nLt pf k.val ≠ nLe mf k.val - 1 ∧
      nLt pf k.val ≠ nLe mf k.val ∧
      nLt pf k.val ≠ nLe mf k.val + 1 := by
    intro k
    have hn4 : nLe mf k.val ≤ 4 := by
      rw [nLe_eq_card]
      calc (Finset.univ.filter (fun j : Fin 4 => (mf j ≤ k.val))).card
          ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
        _ = 4 := by simp
    have hq4 : nLt pf k.val ≤ 4 := by
      rw [nLt_eq_card]
      calc (Finset.univ.filter (fun j : Fin 4 => (k.val < pf j))).card
          ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
        _ = 4 := by simp
    have hS_down : ∀ a a' : Fin 4,
        a' ∈ Finset.univ.filter (fun i : Fin 4 => mf i ≤ k.val) → a ≤ a' →
        a ∈ Finset.univ.filter (fun i : Fin 4 => mf i ≤ k.val) := by
      intro a a' ha' haa'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
      exact le_trans (hm_mono a a' haa') ha'
    have hT_down : ∀ a a' : Fin 4,
        a' ∈ Finset.univ.filter (fun i : Fin 4 => k.val < pf i) → a ≤ a' →
        a ∈ Finset.univ.filter (fun i : Fin 4 => k.val < pf i) := by
      intro a a' ha' haa'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha' ⊢
      exact lt_of_lt_of_le ha' (hp_mono a a' haa')
    have hS_mem : ∀ i : Fin 4, mf i ≤ k.val ↔ i.val < nLe mf k.val := by
      intro i
      have h := Fin4_mem_iff_val_lt_card
        (S := Finset.univ.filter (fun i : Fin 4 => mf i ≤ k.val)) hS_down i
      have h1 : i ∈ Finset.univ.filter (fun i : Fin 4 => mf i ≤ k.val) ↔ mf i ≤ k.val := by simp
      rw [nLe_eq_card]
      exact h1.symm.trans h
    have hT_mem : ∀ i : Fin 4, k.val < pf i ↔ i.val < nLt pf k.val := by
      intro i
      have h := Fin4_mem_iff_val_lt_card
        (S := Finset.univ.filter (fun i : Fin 4 => k.val < pf i)) hT_down i
      have h1 : i ∈ Finset.univ.filter (fun i : Fin 4 => k.val < pf i) ↔ k.val < pf i := by simp
      rw [nLt_eq_card]
      exact h1.symm.trans h
    refine ⟨?_, ?_, ?_⟩
    · intro hq
      set j : Fin 4 := ⟨nLe mf k.val - 1, by omega⟩ with hj
      have hjval : j.val = nLe mf k.val - 1 := rfl
      refine essential_contra_J k j ?_ ?_ ?_ ?_
      · intro i hi
        exact (hm_ge_iff k i).mpr ((hS_mem i).mpr (by have : i.val < j.val := hi; omega))
      · intro i hi
        exact (hm_iff k i).mpr (by
          have hnot : ¬ (mf i ≤ k.val) := by
            intro hle
            have hlt : i.val < nLe mf k.val := (hS_mem i).mp hle
            have : j.val < i.val := hi
            omega
          omega)
      · intro i hi
        exact (hp_iff k i).mpr ((hT_mem i).mpr (by have : i.val < j.val := hi; omega))
      · intro i hi
        exact (hp_ge_iff k i).mpr (by
          have hnot : ¬ (k.val < pf i) := by
            intro hlt
            have hc : i.val < nLt pf k.val := (hT_mem i).mp hlt
            have : j.val < i.val := hi
            omega
          omega)
    · intro hq
      set j : Fin 4 := ⟨min (nLe mf k.val) 3, by have h := Nat.min_le_right (nLe mf k.val) 3; omega⟩ with hj
      have hjval : j.val = min (nLe mf k.val) 3 := rfl
      refine essential_contra_J k j ?_ ?_ ?_ ?_
      · intro i hi
        exact (hm_ge_iff k i).mpr ((hS_mem i).mpr (by have : i.val < j.val := hi; omega))
      · intro i hi
        exact (hm_iff k i).mpr (by
          have hnot : ¬ (mf i ≤ k.val) := by
            intro hle
            have hlt : i.val < nLe mf k.val := (hS_mem i).mp hle
            have : j.val < i.val := hi
            omega
          omega)
      · intro i hi
        exact (hp_iff k i).mpr ((hT_mem i).mpr (by have : i.val < j.val := hi; omega))
      · intro i hi
        exact (hp_ge_iff k i).mpr (by
          have hnot : ¬ (k.val < pf i) := by
            intro hlt
            have hc : i.val < nLt pf k.val := (hT_mem i).mp hlt
            have : j.val < i.val := hi
            omega
          omega)
    · intro hq
      have hn3 : nLe mf k.val ≤ 3 := by omega
      set j : Fin 4 := ⟨nLe mf k.val, by omega⟩ with hj
      have hjval : j.val = nLe mf k.val := rfl
      refine essential_contra_J k j ?_ ?_ ?_ ?_
      · intro i hi
        exact (hm_ge_iff k i).mpr ((hS_mem i).mpr (by have : i.val < j.val := hi; omega))
      · intro i hi
        exact (hm_iff k i).mpr (by
          have hnot : ¬ (mf i ≤ k.val) := by
            intro hle
            have hlt : i.val < nLe mf k.val := (hS_mem i).mp hle
            have : j.val < i.val := hi
            omega
          omega)
      · intro i hi
        exact (hp_iff k i).mpr ((hT_mem i).mpr (by have : i.val < j.val := hi; omega))
      · intro i hi
        exact (hp_ge_iff k i).mpr (by
          have hnot : ¬ (k.val < pf i) := by
            intro hlt
            have hc : i.val < nLt pf k.val := (hT_mem i).mp hlt
            have : j.val < i.val := hi
            omega
          omega)
  -- assemble the finite conditions for the `Fin 5`-valued ranks
  have hcondA : condA mF pF = true := by
    rw [condA_spec]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hmF_val, hpF_val] using hA_cond 0
    · simpa only [hmF_val, hpF_val] using hA_cond 1
    · simpa only [hmF_val, hpF_val] using hA_cond 2
    · simpa only [hmF_val, hpF_val] using hA_cond 3
  have hcondB : condB mF pF = true := by
    rw [condB_spec]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cntLt_eq_nLt pF pf hpF_val, cntLe_eq_nLe mF mf hmF_val]
      exact hB_cond 0
    · rw [cntLt_eq_nLt pF pf hpF_val, cntLe_eq_nLe mF mf hmF_val]
      exact hB_cond 1
    · rw [cntLt_eq_nLt pF pf hpF_val, cntLe_eq_nLe mF mf hmF_val]
      exact hB_cond 2
    · rw [cntLt_eq_nLt pF pf hpF_val, cntLe_eq_nLe mF mf hmF_val]
      exact hB_cond 3
  have hclass := classify_finite mF pF
    (by change mf 0 ≤ mf 1; exact hm_mono 0 1 (by decide))
    (by change mf 1 ≤ mf 2; exact hm_mono 1 2 (by decide))
    (by change mf 2 ≤ mf 3; exact hm_mono 2 3 (by decide))
    (by change pf 1 ≤ pf 0; exact hp_mono 0 1 (by decide))
    (by change pf 2 ≤ pf 1; exact hp_mono 1 2 (by decide))
    (by change pf 3 ≤ pf 2; exact hp_mono 2 3 (by decide))
    hcondA hcondB
  rcases hclass with ⟨hm_eq, hp_eq⟩ | ⟨hm_eq, hp_eq⟩
  · -- case `m = (2,2,2,2)`, `p = (4,4,0,0)`
    left
    have hmj : ∀ j : Fin 4, mf j = 2 := by
      intro j
      have h := congrFun hm_eq j
      have h2 : (mF j).val = ((![2,2,2,2] : Fin 4 → Fin 5) j).val := congrArg Fin.val h
      fin_cases j <;> simpa [hmF_val] using h2
    have hpj4 : ∀ j : Fin 4, pf j = 4 → ∀ i : Fin 4, col i < col2 j := by
      intro j hj i
      exact (hp_iff i j).mpr (by rw [hj]; exact i.isLt)
    have hpj0 : ∀ j : Fin 4, pf j = 0 → ∀ i : Fin 4, col2 j < col i := by
      intro j hj i
      exact (hp_ge_iff i j).mpr (by rw [hj]; exact Nat.zero_le _)
    have hpf0 : pf 0 = 4 := by
      have h := congrFun hp_eq 0
      have h2 : (pF 0).val = ((![4,4,0,0] : Fin 4 → Fin 5) 0).val := congrArg Fin.val h
      simpa [hpF_val] using h2
    have hpf1 : pf 1 = 4 := by
      have h := congrFun hp_eq 1
      have h2 : (pF 1).val = ((![4,4,0,0] : Fin 4 → Fin 5) 1).val := congrArg Fin.val h
      simpa [hpF_val] using h2
    have hpf2 : pf 2 = 0 := by
      have h := congrFun hp_eq 2
      have h2 : (pF 2).val = ((![4,4,0,0] : Fin 4 → Fin 5) 2).val := congrArg Fin.val h
      simpa [hpF_val] using h2
    have hpf3 : pf 3 = 0 := by
      have h := congrFun hp_eq 3
      have h2 : (pF 3).val = ((![4,4,0,0] : Fin 4 → Fin 5) 3).val := congrArg Fin.val h
      simpa [hpF_val] using h2
    have hrow0 : (row 0).val < (row 1).val := hrow_sm (by decide)
    have hrow1 : (row 1).val < (row2 0).val := (hm_iff 1 0).mpr (by rw [hmj 0]; omega)
    have hrow2 : (row2 0).val < (row2 1).val := hrow2_sm (by decide)
    have hrow3 : (row2 1).val < (row2 2).val := hrow2_sm (by decide)
    have hrow4 : (row2 2).val < (row2 3).val := hrow2_sm (by decide)
    have hrow5 : (row2 3).val < (row 2).val := (hm_ge_iff 2 3).mpr (by rw [hmj 3]; omega)
    have hrow6 : (row 2).val < (row 3).val := hrow_sm (by decide)
    obtain ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7⟩ :=
      eight_chain hrow0 hrow1 hrow2 hrow3 hrow4 hrow5 hrow6 (row 3).isLt
    have hrow_eq : row = ![0,1,6,7] := by
      funext i
      fin_cases i
      · exact Fin.ext hx0
      · exact Fin.ext hx1
      · exact Fin.ext hx6
      · exact Fin.ext hx7
    have hrow2_eq : row2 = ![2,3,4,5] := by
      funext i
      fin_cases i
      · exact Fin.ext hx2
      · exact Fin.ext hx3
      · exact Fin.ext hx4
      · exact Fin.ext hx5
    have hd_lt_c0 : (col2 3).val < (col2 2).val := hcol2_sa (by decide)
    have hd_c0 : (col2 2).val < (col 0).val := hpj0 2 hpf2 0
    have hc01 : (col 0).val < (col 1).val := hcol_sm (by decide)
    have hc12 : (col 1).val < (col 2).val := hcol_sm (by decide)
    have hc23 : (col 2).val < (col 3).val := hcol_sm (by decide)
    have hc3_d1 : (col 3).val < (col2 1).val := hpj4 1 hpf1 3
    have hd10 : (col2 1).val < (col2 0).val := hcol2_sa (by decide)
    obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7⟩ :=
      eight_chain hd_lt_c0 hd_c0 hc01 hc12 hc23 hc3_d1 hd10 (col2 0).isLt
    have hcol_eq : col = ![2,3,4,5] := by
      funext i
      fin_cases i
      · exact Fin.ext hy2
      · exact Fin.ext hy3
      · exact Fin.ext hy4
      · exact Fin.ext hy5
    have hcol2_eq : col2 = ![7,6,1,0] := by
      funext i
      fin_cases i
      · exact Fin.ext hy7
      · exact Fin.ext hy6
      · exact Fin.ext hy1
      · exact Fin.ext hy0
    have hIeq : I = ({(0,2),(1,3),(6,4),(7,5)} : Finset (Imo2025P6.Point 8)) := by
      rw [hIdef, hrow_eq, hcol_eq]
      decide
    have hJeq : J = ({(2,7),(3,6),(4,1),(5,0)} : Finset (Imo2025P6.Point 8)) := by
      rw [hJdef, hrow2_eq, hcol2_eq]
      decide
    rw [← hunion, hIeq, hJeq]
    decide
  · -- case `m = (0,0,4,4)`, `p = (2,2,2,2)`
    right
    have hmj0 : mf 0 = 0 := by
      have h := congrFun hm_eq 0
      have h2 : (mF 0).val = ((![0,0,4,4] : Fin 4 → Fin 5) 0).val := congrArg Fin.val h
      simpa [hmF_val] using h2
    have hmj1 : mf 1 = 0 := by
      have h := congrFun hm_eq 1
      have h2 : (mF 1).val = ((![0,0,4,4] : Fin 4 → Fin 5) 1).val := congrArg Fin.val h
      simpa [hmF_val] using h2
    have hmj2 : mf 2 = 4 := by
      have h := congrFun hm_eq 2
      have h2 : (mF 2).val = ((![0,0,4,4] : Fin 4 → Fin 5) 2).val := congrArg Fin.val h
      simpa [hmF_val] using h2
    have hmj3 : mf 3 = 4 := by
      have h := congrFun hm_eq 3
      have h2 : (mF 3).val = ((![0,0,4,4] : Fin 4 → Fin 5) 3).val := congrArg Fin.val h
      simpa [hmF_val] using h2
    have hpj : ∀ j : Fin 4, pf j = 2 := by
      intro j
      have h := congrFun hp_eq j
      have h2 : (pF j).val = ((![2,2,2,2] : Fin 4 → Fin 5) j).val := congrArg Fin.val h
      fin_cases j <;> simpa [hpF_val] using h2
    have hd1r0 : (row2 1).val < (row 0).val := (hm_ge_iff 0 1).mpr (by rw [hmj1]; omega)
    have hd01 : (row2 0).val < (row2 1).val := hrow2_sm (by decide)
    have hr01 : (row 0).val < (row 1).val := hrow_sm (by decide)
    have hr12 : (row 1).val < (row 2).val := hrow_sm (by decide)
    have hr23 : (row 2).val < (row 3).val := hrow_sm (by decide)
    have hr3d2 : (row 3).val < (row2 2).val := (hm_iff 3 2).mpr (by rw [hmj2]; omega)
    have hd23 : (row2 2).val < (row2 3).val := hrow2_sm (by decide)
    obtain ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩ :=
      eight_chain hd01 hd1r0 hr01 hr12 hr23 hr3d2 hd23 (row2 3).isLt
    have hrow2_eq : row2 = ![0,1,6,7] := by
      funext i
      fin_cases i
      · exact Fin.ext hz0
      · exact Fin.ext hz1
      · exact Fin.ext hz6
      · exact Fin.ext hz7
    have hrow_eq : row = ![2,3,4,5] := by
      funext i
      fin_cases i
      · exact Fin.ext hz2
      · exact Fin.ext hz3
      · exact Fin.ext hz4
      · exact Fin.ext hz5
    have hc_lt_d : ∀ j : Fin 4, col 1 < col2 j := fun j => (hp_iff 1 j).mpr (by rw [hpj j]; omega)
    have hd_lt_c : ∀ j : Fin 4, col2 j < col 2 := fun j => (hp_ge_iff 2 j).mpr (by rw [hpj j]; omega)
    have hc01 : (col 0).val < (col 1).val := hcol_sm (by decide)
    have hc1_d3 : (col 1).val < (col2 3).val := hc_lt_d 3
    have hd32 : (col2 3).val < (col2 2).val := hcol2_sa (by decide)
    have hd21 : (col2 2).val < (col2 1).val := hcol2_sa (by decide)
    have hd10 : (col2 1).val < (col2 0).val := hcol2_sa (by decide)
    have hd0_c2 : (col2 0).val < (col 2).val := hd_lt_c 0
    have hc23 : (col 2).val < (col 3).val := hcol_sm (by decide)
    obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ :=
      eight_chain hc01 hc1_d3 hd32 hd21 hd10 hd0_c2 hc23 (col 3).isLt
    have hcol_eq : col = ![0,1,6,7] := by
      funext i
      fin_cases i
      · exact Fin.ext hw0
      · exact Fin.ext hw1
      · exact Fin.ext hw6
      · exact Fin.ext hw7
    have hcol2_eq : col2 = ![5,4,3,2] := by
      funext i
      fin_cases i
      · exact Fin.ext hw5
      · exact Fin.ext hw4
      · exact Fin.ext hw3
      · exact Fin.ext hw2
    have hIeq : I = ({(2,0),(3,1),(4,6),(5,7)} : Finset (Imo2025P6.Point 8)) := by
      rw [hIdef, hrow_eq, hcol_eq]
      decide
    have hJeq : J = ({(0,5),(1,4),(6,3),(7,2)} : Finset (Imo2025P6.Point 8)) := by
      rw [hJdef, hrow2_eq, hcol2_eq]
      decide
    rw [← hunion, hIeq, hJeq]
    decide
