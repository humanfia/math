import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_L4_cut
import Submission.Obl.FoolingSlack3RigidL4__cut.Setup
set_option linter.unusedVariables false

/-!
# The cut for `Submission.FoolingSlack3Rigid.L4`

Compress the board by the two free cells (module `Setup`), build a `CutData` for the compressed
slack-1 board out of the accepted `FoolingSlackOne__rigid_L4_cut` machinery, and transfer the
resulting cut back to the original board.
-/

namespace Submission.Obl.FoolingSlack3RigidL4__cut

open Imo2025P6
open Submission.Obl.FoolingSlackOne__rigid_L4_cut

namespace Ctx

variable {n : ℕ} (c : Ctx n)

/-- `B2` has a black cell in every row. -/
private lemma exists_row_of_perm {m : ℕ} {B : Finset (Point m)}
    (hcard : B.card = m) (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (k : Fin m) : ∃ cc : Fin m, (k, cc) ∈ B :=
  Submission.Lib.FoolingSlots.exists_black_row hcard
    (fun p hp q hq h => hrow p hp q hq (by rw [h])) k

/-- `B2` has a black cell in every column. -/
private lemma exists_col_of_perm {m : ℕ} {B : Finset (Point m)}
    (hcard : B.card = m) (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (k : Fin m) : ∃ rr : Fin m, (rr, k) ∈ B :=
  Submission.Lib.FoolingSlots.exists_black_col hcard
    (fun p hp q hq h => hcol p hp q hq (by rw [h])) k

end Ctx

end Submission.Obl.FoolingSlack3RigidL4__cut

namespace Submission.Obl.FoolingSlack3RigidL4__cut

open Imo2025P6
open Submission.Obl.FoolingSlackOne__rigid_L4_cut

namespace Ctx

variable {n : ℕ} (c : Ctx n)

/-- **The cut.** There is a cut `(U,V)` with `1 ≤ U,V ≤ n-1` such that every cell of the increasing
chain is NW or SE of it, every cell of the decreasing chain is NE or SW of it, and the centre cell
`(U-1,V-1)` is white. -/
theorem exists_cut :
    ∃ U V : ℕ, 1 ≤ U ∧ U ≤ n - 1 ∧ 1 ≤ V ∧ V ≤ n - 1 ∧
      (∀ i : Fin c.L, (c.row i).val < U ↔ (c.col i).val < V) ∧
      (∀ j : Fin c.D, (c.row2 j).val < U ↔ V ≤ (c.col2 j).val) ∧
      (∀ r cc : Fin n, r.val + 1 = U → cc.val + 1 = V → (r, cc) ∉ c.black) := by
  classical
  have hn6 : 6 ≤ n := c.six_le
  obtain ⟨u, v, huv, hT⟩ := c.exists_free
  obtain ⟨hu_mem, hv_mem, hu_notS, hv_notS, hcover⟩ := c.free_mem u v hT
  obtain ⟨B1, rho1, gam1, B2, rho2, gam2, hB1card, hB1row, hB1col, hrho1, hgam1, hequiv1,
    hB2card, hB2row, hB2col, hrho2, hgam2, hequiv2, hrowrefl, hcolrefl, hmequiv, hsurj⟩ :=
    c.compress_data u v huv hT
  set rho : Fin n → Fin (M n) := fun a => rho2 (rho1 a) with hrho_def
  set gam : Fin n → Fin (M n) := fun a => gam2 (gam1 a) with hgam_def
  -- the chain cells are not the free cells
  have hI_ne_u : ∀ i : Fin c.L, ((c.row i, c.col i) : Point n) ≠ u := by
    intro i h
    have : u ∈ c.Sset := by
      rw [← h]
      exact Finset.mem_union_left _ (c.mem_Iset.mpr ⟨i, rfl⟩)
    exact hu_notS this
  have hI_ne_v : ∀ i : Fin c.L, ((c.row i, c.col i) : Point n) ≠ v := by
    intro i h
    have : v ∈ c.Sset := by
      rw [← h]
      exact Finset.mem_union_left _ (c.mem_Iset.mpr ⟨i, rfl⟩)
    exact hv_notS this
  have hJ_ne_u : ∀ j : Fin c.D, ((c.row2 j, c.col2 j) : Point n) ≠ u := by
    intro j h
    have : u ∈ c.Sset := by
      rw [← h]
      exact Finset.mem_union_right _ (c.mem_Jset.mpr ⟨j, rfl⟩)
    exact hu_notS this
  have hJ_ne_v : ∀ j : Fin c.D, ((c.row2 j, c.col2 j) : Point n) ≠ v := by
    intro j h
    have : v ∈ c.Sset := by
      rw [← h]
      exact Finset.mem_union_right _ (c.mem_Jset.mpr ⟨j, rfl⟩)
    exact hv_notS this
  have hrowI_ne_u : ∀ i, c.row i ≠ u.1 := by
    intro i h
    exact hI_ne_u i (c.hrow (c.row i, c.col i) (c.hI i) u hu_mem (by rw [h]))
  have hrowI_ne_v : ∀ i, c.row i ≠ v.1 := by
    intro i h
    exact hI_ne_v i (c.hrow (c.row i, c.col i) (c.hI i) v hv_mem (by rw [h]))
  have hrowJ_ne_u : ∀ j, c.row2 j ≠ u.1 := by
    intro j h
    exact hJ_ne_u j (c.hrow (c.row2 j, c.col2 j) (c.hJ j) u hu_mem (by rw [h]))
  have hrowJ_ne_v : ∀ j, c.row2 j ≠ v.1 := by
    intro j h
    exact hJ_ne_v j (c.hrow (c.row2 j, c.col2 j) (c.hJ j) v hv_mem (by rw [h]))
  have hcolI_ne_u : ∀ i, c.col i ≠ u.2 := by
    intro i h
    exact hI_ne_u i (c.hcol (c.row i, c.col i) (c.hI i) u hu_mem (by rw [h]))
  have hcolI_ne_v : ∀ i, c.col i ≠ v.2 := by
    intro i h
    exact hI_ne_v i (c.hcol (c.row i, c.col i) (c.hI i) v hv_mem (by rw [h]))
  have hcolJ_ne_u : ∀ j, c.col2 j ≠ u.2 := by
    intro j h
    exact hJ_ne_u j (c.hcol (c.row2 j, c.col2 j) (c.hJ j) u hu_mem (by rw [h]))
  have hcolJ_ne_v : ∀ j, c.col2 j ≠ v.2 := by
    intro j h
    exact hJ_ne_v j (c.hcol (c.row2 j, c.col2 j) (c.hJ j) v hv_mem (by rw [h]))
  -- the images of the chains in `B2`
  set rowI : Fin c.L → Fin (M n) := fun i => rho (c.row i) with hrowI_def
  set colI : Fin c.L → Fin (M n) := fun i => gam (c.col i) with hcolI_def
  set rowJ : Fin c.D → Fin (M n) := fun j => rho (c.row2 j) with hrowJ_def
  set colJ : Fin c.D → Fin (M n) := fun j => gam (c.col2 j) with hcolJ_def
  have hmemI : ∀ i, (rowI i, colI i) ∈ B2 := by
    intro i
    exact (hmequiv (c.row i) (c.col i) (hrowI_ne_u i) (hrowI_ne_v i)
      (hcolI_ne_u i) (hcolI_ne_v i)).mp (c.hI i)
  have hmemJ : ∀ j, (rowJ j, colJ j) ∈ B2 := by
    intro j
    exact (hmequiv (c.row2 j) (c.col2 j) (hrowJ_ne_u j) (hrowJ_ne_v j)
      (hcolJ_ne_u j) (hcolJ_ne_v j)).mp (c.hJ j)
  have hincI : ∀ i j : Fin c.L, i < j → rowI i < rowI j := by
    intro i j hij
    exact (hrowrefl (c.row i) (c.row j) (hrowI_ne_u i) (hrowI_ne_u j)
      (hrowI_ne_v i) (hrowI_ne_v j)).mpr (c.hIrow i j hij)
  have hcolIinc : ∀ i j : Fin c.L, i < j → colI i < colI j := by
    intro i j hij
    exact (hcolrefl (c.col i) (c.col j) (hcolI_ne_u i) (hcolI_ne_u j)
      (hcolI_ne_v i) (hcolI_ne_v j)).mpr (c.hIcol i j hij)
  have hincJ : ∀ i j : Fin c.D, i < j → rowJ i < rowJ j := by
    intro i j hij
    exact (hrowrefl (c.row2 i) (c.row2 j) (hrowJ_ne_u i) (hrowJ_ne_u j)
      (hrowJ_ne_v i) (hrowJ_ne_v j)).mpr (c.hJrow i j hij)
  have hdecJ : ∀ i j : Fin c.D, i < j → colJ j < colJ i := by
    intro i j hij
    exact (hcolrefl (c.col2 j) (c.col2 i) (hcolJ_ne_u j) (hcolJ_ne_u i)
      (hcolJ_ne_v j) (hcolJ_ne_v i)).mpr (c.hJcol i j hij)
  -- lifting chains of `B2` to the original board
  have hlift : ∀ (k : ℕ) (rr cc : Fin k → Fin (M n)),
      (∀ i, (rr i, cc i) ∈ B2) →
      (∀ i j, i < j → rr i < rr j) →
      (∀ i j, i < j → cc i < cc j) →
      ∃ (p : Fin k → Point n), (∀ i, p i ∈ c.black) ∧ (∀ i, p i ≠ u) ∧ (∀ i, p i ≠ v) ∧
        (∀ i, (rho (p i).1, gam (p i).2) = (rr i, cc i)) ∧
        (∀ i j, i < j → (p i).1 < (p j).1) ∧ (∀ i j, i < j → (p i).2 < (p j).2) := by
    intro k rr cc hm hr hcc
    choose p hp using fun i => hsurj (rr i, cc i) (hm i)
    have hrowne : ∀ i, (p i).1 ≠ u.1 ∧ (p i).1 ≠ v.1 := by
      intro i
      refine ⟨fun h => (hp i).2.1 (c.hrow (p i) (hp i).1 u hu_mem (congrArg Fin.val h)),
              fun h => (hp i).2.2.1 (c.hrow (p i) (hp i).1 v hv_mem (congrArg Fin.val h))⟩
    have hcolne : ∀ i, (p i).2 ≠ u.2 ∧ (p i).2 ≠ v.2 := by
      intro i
      refine ⟨fun h => (hp i).2.1 (c.hcol (p i) (hp i).1 u hu_mem (congrArg Fin.val h)),
              fun h => (hp i).2.2.1 (c.hcol (p i) (hp i).1 v hv_mem (congrArg Fin.val h))⟩
    refine ⟨p, fun i => (hp i).1, fun i => (hp i).2.1, fun i => (hp i).2.2.1,
      fun i => (hp i).2.2.2, ?_, ?_⟩
    · intro i j hij
      have h1 : rho (p i).1 < rho (p j).1 := by
        have e1 : rho (p i).1 = rr i := congrArg Prod.fst (hp i).2.2.2
        have e2 : rho (p j).1 = rr j := congrArg Prod.fst (hp j).2.2.2
        rw [e1, e2]; exact hr i j hij
      exact (hrowrefl (p i).1 (p j).1 (hrowne i).1 (hrowne j).1
        (hrowne i).2 (hrowne j).2).mp h1
    · intro i j hij
      have h1 : gam (p i).2 < gam (p j).2 := by
        have e1 : gam (p i).2 = cc i := congrArg Prod.snd (hp i).2.2.2
        have e2 : gam (p j).2 = cc j := congrArg Prod.snd (hp j).2.2.2
        rw [e1, e2]; exact hcc i j hij
      exact (hcolrefl (p i).2 (p j).2 (hcolne i).1 (hcolne j).1
        (hcolne i).2 (hcolne j).2).mp h1
  have hlifdec : ∀ (k : ℕ) (rr cc : Fin k → Fin (M n)),
      (∀ i, (rr i, cc i) ∈ B2) →
      (∀ i j, i < j → rr i < rr j) →
      (∀ i j, i < j → cc j < cc i) →
      ∃ (p : Fin k → Point n), (∀ i, p i ∈ c.black) ∧ (∀ i, p i ≠ u) ∧ (∀ i, p i ≠ v) ∧
        (∀ i, (rho (p i).1, gam (p i).2) = (rr i, cc i)) ∧
        (∀ i j, i < j → (p i).1 < (p j).1) ∧ (∀ i j, i < j → (p j).2 < (p i).2) := by
    intro k rr cc hm hr hcc
    choose p hp using fun i => hsurj (rr i, cc i) (hm i)
    have hrowne : ∀ i, (p i).1 ≠ u.1 ∧ (p i).1 ≠ v.1 := by
      intro i
      refine ⟨fun h => (hp i).2.1 (c.hrow (p i) (hp i).1 u hu_mem (congrArg Fin.val h)),
              fun h => (hp i).2.2.1 (c.hrow (p i) (hp i).1 v hv_mem (congrArg Fin.val h))⟩
    have hcolne : ∀ i, (p i).2 ≠ u.2 ∧ (p i).2 ≠ v.2 := by
      intro i
      refine ⟨fun h => (hp i).2.1 (c.hcol (p i) (hp i).1 u hu_mem (congrArg Fin.val h)),
              fun h => (hp i).2.2.1 (c.hcol (p i) (hp i).1 v hv_mem (congrArg Fin.val h))⟩
    refine ⟨p, fun i => (hp i).1, fun i => (hp i).2.1, fun i => (hp i).2.2.1,
      fun i => (hp i).2.2.2, ?_, ?_⟩
    · intro i j hij
      have h1 : rho (p i).1 < rho (p j).1 := by
        have e1 : rho (p i).1 = rr i := congrArg Prod.fst (hp i).2.2.2
        have e2 : rho (p j).1 = rr j := congrArg Prod.fst (hp j).2.2.2
        rw [e1, e2]; exact hr i j hij
      exact (hrowrefl (p i).1 (p j).1 (hrowne i).1 (hrowne j).1
        (hrowne i).2 (hrowne j).2).mp h1
    · intro i j hij
      have h1 : gam (p j).2 < gam (p i).2 := by
        have e1 : gam (p i).2 = cc i := congrArg Prod.snd (hp i).2.2.2
        have e2 : gam (p j).2 = cc j := congrArg Prod.snd (hp j).2.2.2
        rw [e1, e2]; exact hcc i j hij
      exact (hcolrefl (p j).2 (p i).2 (hcolne j).1 (hcolne i).1
        (hcolne j).2 (hcolne i).2).mp h1
  have hLmax2 : ∀ (L' : ℕ) (rr : Fin L' → Fin (M n)) (cc : Fin L' → Fin (M n)),
      (∀ i, (rr i, cc i) ∈ B2) → (∀ i j, i < j → rr i < rr j) →
      (∀ i j, i < j → cc i < cc j) → L' ≤ c.L := by
    intro L' rr cc hm hr hcc
    obtain ⟨p, hpm, hpu, hpv, hppi, hpr, hpc⟩ := hlift L' rr cc hm hr hcc
    exact c.hLmax L' (fun i => (p i).1) (fun i => (p i).2)
      (fun i => by simpa using hpm i) hpr hpc
  have hDmax2 : ∀ (D' : ℕ) (rr : Fin D' → Fin (M n)) (cc : Fin D' → Fin (M n)),
      (∀ i, (rr i, cc i) ∈ B2) → (∀ i j, i < j → rr i < rr j) →
      (∀ i j, i < j → cc j < cc i) → D' ≤ c.D := by
    intro D' rr cc hm hr hcc
    obtain ⟨p, hpm, hpu, hpv, hppi, hpr, hpc⟩ := hlifdec D' rr cc hm hr hcc
    exact c.hDmax D' (fun i => (p i).1) (fun i => (p i).2)
      (fun i => by simpa using hpm i) hpr hpc
  -- cover
  have hcover2 : ∀ x ∈ B2, (∃ i : Fin c.L, (rowI i, colI i) = x) ∨
      (∃ j : Fin c.D, (rowJ j, colJ j) = x) := by
    intro x hx
    obtain ⟨p, hpB, hpu, hpv, hpx⟩ := hsurj x hx
    rcases hcover p hpB with hpS | hpu' | hpv'
    · rcases Finset.mem_union.mp hpS with hI | hJ
      · left
        rw [c.mem_Iset] at hI
        obtain ⟨i, hi⟩ := hI
        exact ⟨i, by rw [← hpx, ← hi]⟩
      · right
        rw [c.mem_Jset] at hJ
        obtain ⟨j, hj⟩ := hJ
        exact ⟨j, by rw [← hpx, ← hj]⟩
    · exact absurd hpu' hpu
    · exact absurd hpv' hpv
  -- essentiality
  have hess2 : ∀ x ∈ B2, ¬ (
      (∃ (r1 : Fin c.L → Fin (M n)) (c1 : Fin c.L → Fin (M n)),
        (∀ i, (r1 i, c1 i) ∈ B2) ∧ (∀ i j, i < j → r1 i < r1 j) ∧
        (∀ i j, i < j → c1 i < c1 j) ∧ (∀ i, (r1 i, c1 i) ≠ x)) ∧
      (∃ (r2 : Fin c.D → Fin (M n)) (c2 : Fin c.D → Fin (M n)),
        (∀ j, (r2 j, c2 j) ∈ B2) ∧ (∀ i j, i < j → r2 i < r2 j) ∧
        (∀ i j, i < j → c2 j < c2 i) ∧ (∀ j, (r2 j, c2 j) ≠ x))) := by
    intro x hx
    rintro ⟨⟨r1, c1, hm1, hr1, hc1, hne1⟩, ⟨r2, c2, hm2, hr2, hc2, hne2⟩⟩
    obtain ⟨p, hp_mem, hp_u, hp_v, hp_pi⟩ := hsurj x hx
    have hpS : p ∈ c.Sset := by
      rcases hcover p hp_mem with h | h | h
      · exact h
      · exact absurd h hp_u
      · exact absurd h hp_v
    rcases Finset.mem_union.mp hpS with hpI | hpJ
    · obtain ⟨pp, hpm, hpu, hpv, hppi, hpr, hpc⟩ := hlift c.L r1 c1 hm1 hr1 hc1
      have hrig_pp : ∀ (i : Fin c.L) (j : Fin c.D),
          pp i ≠ ((c.row2 j, c.col2 j) : Point n) := by
        intro i j
        have h := c.hrig (fun i => (pp i).1) (fun i => (pp i).2) c.row2 c.col2
          (fun i => by simpa using hpm i) hpr hpc (fun j => c.hJ j) c.hJrow c.hJcol
        simpa using h i j
      have hppI : ∀ i, pp i ∈ c.Iset := by
        intro i
        have hSi : pp i ∈ c.Sset := by
          rcases hcover (pp i) (hpm i) with h | h | h
          · exact h
          · exact absurd h (hpu i)
          · exact absurd h (hpv i)
        rcases Finset.mem_union.mp hSi with h | h
        · exact h
        · rw [c.mem_Jset] at h
          obtain ⟨j, hj⟩ := h
          exact absurd hj.symm (hrig_pp i j)
      have hinj : Function.Injective pp := fun i j h => StrictMono.injective hpr (congrArg Prod.fst h)
      have himg_card : (Finset.univ.image pp).card = c.L := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have himg_eq : Finset.univ.image pp = c.Iset := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact hppI i
        · rw [himg_card, c.card_Iset]
      have hp_img : p ∈ Finset.univ.image pp := by
        rw [himg_eq]
        exact hpI
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp_img
      exact hne1 i (by rw [← hppi i, hi]; exact hp_pi)
    · obtain ⟨qq, hqm, hqu, hqv, hqqi, hqr, hqc⟩ := hlifdec c.D r2 c2 hm2 hr2 hc2
      have hrig_qq : ∀ (j : Fin c.D) (i : Fin c.L),
          qq j ≠ ((c.row i, c.col i) : Point n) := by
        intro j i
        have h := c.hrig c.row c.col (fun j => (qq j).1) (fun j => (qq j).2)
          (fun i => c.hI i) c.hIrow c.hIcol (fun j => by simpa using hqm j) hqr hqc
        exact fun heq => h i j heq.symm
      have hqqJ : ∀ j, qq j ∈ c.Jset := by
        intro j
        have hSj : qq j ∈ c.Sset := by
          rcases hcover (qq j) (hqm j) with h | h | h
          · exact h
          · exact absurd h (hqu j)
          · exact absurd h (hqv j)
        rcases Finset.mem_union.mp hSj with h | h
        · rw [c.mem_Iset] at h
          obtain ⟨i, hi⟩ := h
          exact absurd hi.symm (hrig_qq j i)
        · exact h
      have hinj : Function.Injective qq := fun i j h => StrictMono.injective hqr (congrArg Prod.fst h)
      have himg_card : (Finset.univ.image qq).card = c.D := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have himg_eq : Finset.univ.image qq = c.Jset := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact hqqJ j
        · rw [himg_card, c.card_Jset]
      have hp_img : p ∈ Finset.univ.image qq := by
        rw [himg_eq]
        exact hpJ
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp_img
      exact hne2 j (by rw [← hqqi j, hj]; exact hp_pi)
  -- build the cut data
  have hsum2 : c.L + c.D = M n := by
    have h := c.hsum
    simp only [M]
    omega
  have hnM : 0 < M n := by
    have := c.six_le
    simp only [M]; omega
  let cd : CutData (M n) :=
    { hn := hnM
      black := B2
      L := c.L
      D := c.D
      row := rowI
      col := colI
      row2 := rowJ
      col2 := colJ
      hcard := hB2card
      hrow := fun p hp q hq h => hB2row p hp q hq (by rw [h])
      hcol := fun p hp q hq h => hB2col p hp q hq (by rw [h])
      hI := hmemI
      hIrow := hincI
      hIcol := hcolIinc
      hJ := hmemJ
      hJrow := hincJ
      hJcol := hdecJ
      hLmax := hLmax2
      hDmax := hDmax2
      hsum := hsum2
      hcover := hcover2
      hess := hess2 }
  -- inverse maps on rows and columns
  have hexrow : ∀ k : Fin (M n), ∃ rr : Fin n, rr ≠ u.1 ∧ rr ≠ v.1 ∧ rho rr = k := by
    intro k
    obtain ⟨cc, hcc⟩ := exists_row_of_perm hB2card hB2row k
    obtain ⟨p, hpB, hpu, hpv, hpx⟩ := hsurj (k, cc) hcc
    refine ⟨p.1, ?_, ?_, congrArg Prod.fst hpx⟩
    · intro h
      exact hpu (c.hrow p hpB u hu_mem (congrArg Fin.val h))
    · intro h
      exact hpv (c.hrow p hpB v hv_mem (congrArg Fin.val h))
  have hexcol : ∀ k : Fin (M n), ∃ cc : Fin n, cc ≠ u.2 ∧ cc ≠ v.2 ∧ gam cc = k := by
    intro k
    obtain ⟨rr, hrr⟩ := exists_col_of_perm hB2card hB2col k
    obtain ⟨p, hpB, hpu, hpv, hpx⟩ := hsurj (rr, k) hrr
    refine ⟨p.2, ?_, ?_, congrArg Prod.snd hpx⟩
    · intro h
      exact hpu (c.hcol p hpB u hu_mem (congrArg Fin.val h))
    · intro h
      exact hpv (c.hcol p hpB v hv_mem (congrArg Fin.val h))
  let R : Fin (M n) → Fin n := fun k => Classical.choose (hexrow k)
  let G : Fin (M n) → Fin n := fun k => Classical.choose (hexcol k)
  have hR : ∀ k, rho (R k) = k := fun k => (Classical.choose_spec (hexrow k)).2.2
  have hG : ∀ k, gam (G k) = k := fun k => (Classical.choose_spec (hexcol k)).2.2
  have hRne : ∀ k, R k ≠ u.1 ∧ R k ≠ v.1 := fun k =>
    ⟨(Classical.choose_spec (hexrow k)).1, (Classical.choose_spec (hexrow k)).2.1⟩
  have hGne : ∀ k, G k ≠ u.2 ∧ G k ≠ v.2 := fun k =>
    ⟨(Classical.choose_spec (hexcol k)).1, (Classical.choose_spec (hexcol k)).2.1⟩
  -- monotonicity of the inverse maps and the threshold lemmas
  have rho_le : ∀ a b : Fin n, a ≠ u.1 → a ≠ v.1 → b ≠ u.1 → b ≠ v.1 →
      (a ≤ b ↔ rho a ≤ rho b) := by
    intro a b hau hav hbu hbv
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact le_of_lt ((hrowrefl a b hau hbu hav hbv).mpr hlt)
      · subst heq; exact le_refl _
    · intro h
      by_contra hcon
      push_neg at hcon
      have hlt : rho b < rho a := (hrowrefl b a hbu hau hbv hav).mpr hcon
      exact absurd h (not_le.mpr hlt)
  have gam_le : ∀ a b : Fin n, a ≠ u.2 → a ≠ v.2 → b ≠ u.2 → b ≠ v.2 →
      (a ≤ b ↔ gam a ≤ gam b) := by
    intro a b hau hav hbu hbv
    constructor
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact le_of_lt ((hcolrefl a b hau hbu hav hbv).mpr hlt)
      · subst heq; exact le_refl _
    · intro h
      by_contra hcon
      push_neg at hcon
      have hlt : gam b < gam a := (hcolrefl b a hbu hau hbv hav).mpr hcon
      exact absurd h (not_le.mpr hlt)
  have hRmono : StrictMono R := by
    intro k k' hkk
    have h1 : rho (R k) < rho (R k') := by rw [hR, hR]; exact hkk
    exact (hrowrefl (R k) (R k') (hRne k).1 (hRne k').1 (hRne k).2 (hRne k').2).mp h1
  have hGmono : StrictMono G := by
    intro k k' hkk
    have h1 : gam (G k) < gam (G k') := by rw [hG, hG]; exact hkk
    exact (hcolrefl (G k) (G k') (hGne k).1 (hGne k').1 (hGne k).2 (hGne k').2).mp h1
  -- the cut in the original board
  have hu1 : 1 ≤ cd.u := cd.one_le_u
  have hu2 : cd.u ≤ M n - 1 := cd.u_le
  have hv1 : 1 ≤ cd.v := cd.one_le_v
  have hv2 : cd.v ≤ M n - 1 := cd.v_le
  have hu0 : cd.u - 1 < M n := by omega
  have hv0 : cd.v - 1 < M n := by omega
  set k0 : Fin (M n) := ⟨cd.u - 1, hu0⟩ with hk0
  set l0 : Fin (M n) := ⟨cd.v - 1, hv0⟩ with hl0
  have hk0v : (k0 : Fin (M n)).val = cd.u - 1 := rfl
  have hl0v : (l0 : Fin (M n)).val = cd.v - 1 := rfl
  have hrow_lt_U : ∀ a : Fin n, a ≠ u.1 → a ≠ v.1 → (a.val < (R k0).val + 1 ↔ rho a < cd.u) := by
    intro a hau hav
    constructor
    · intro h
      have h1 : a ≤ R k0 := by
        rw [Fin.le_def]; omega
      have h2 : rho a ≤ rho (R k0) := (rho_le a (R k0) hau hav (hRne k0).1 (hRne k0).2).mp h1
      rw [hR k0] at h2
      rw [Fin.le_def] at h2
      have := k0.isLt
      have hk0v' : (k0 : Fin (M n)).val = cd.u - 1 := rfl
      show (rho a).val < cd.u
      omega
    · intro h
      have h1 : rho a ≤ k0 := by
        rw [Fin.le_def]
        show (rho a).val ≤ (k0 : Fin (M n)).val
        have := k0.isLt
        have hk0v' : (k0 : Fin (M n)).val = cd.u - 1 := rfl
        omega
      have h2 : a ≤ R k0 := (rho_le a (R k0) hau hav (hRne k0).1 (hRne k0).2).mpr (by rw [hR]; exact h1)
      rw [Fin.le_def] at h2
      omega
  have hcol_lt_V : ∀ b : Fin n, b ≠ u.2 → b ≠ v.2 → (b.val < (G l0).val + 1 ↔ gam b < cd.v) := by
    intro b hbu hbv
    constructor
    · intro h
      have h1 : b ≤ G l0 := by rw [Fin.le_def]; omega
      have h2 : gam b ≤ gam (G l0) := (gam_le b (G l0) hbu hbv (hGne l0).1 (hGne l0).2).mp h1
      rw [hG l0] at h2
      rw [Fin.le_def] at h2
      have := l0.isLt
      have hl0v' : (l0 : Fin (M n)).val = cd.v - 1 := rfl
      show (gam b).val < cd.v
      omega
    · intro h
      have h1 : gam b ≤ l0 := by
        rw [Fin.le_def]
        show (gam b).val ≤ (l0 : Fin (M n)).val
        have := l0.isLt
        have hl0v' : (l0 : Fin (M n)).val = cd.v - 1 := rfl
        omega
      have h2 : b ≤ G l0 := (gam_le b (G l0) hbu hbv (hGne l0).1 (hGne l0).2).mpr (by rw [hG]; exact h1)
      rw [Fin.le_def] at h2
      omega
  have hUle : (R k0).val + 1 ≤ n - 1 := by
    have hlast : M n - 1 < M n := by simp only [M]; omega
    have hlt : k0 < (⟨M n - 1, hlast⟩ : Fin (M n)) := by
      rw [Fin.lt_def]
      have hk0v : (k0 : Fin (M n)).val = cd.u - 1 := rfl
      have hu2 : cd.u ≤ M n - 1 := cd.u_le
      rw [hk0v]
      show cd.u - 1 < M n - 1
      simp only [M] at hu2 ⊢
      omega
    have h2 : R k0 < R ⟨M n - 1, hlast⟩ := hRmono hlt
    rw [Fin.lt_def] at h2
    have h3 : (R ⟨M n - 1, hlast⟩).val < n := (R _).isLt
    omega
  have hVle : (G l0).val + 1 ≤ n - 1 := by
    have hlast : M n - 1 < M n := by simp only [M]; omega
    have hlt : l0 < (⟨M n - 1, hlast⟩ : Fin (M n)) := by
      rw [Fin.lt_def]
      have hl0v : (l0 : Fin (M n)).val = cd.v - 1 := rfl
      have hv2 : cd.v ≤ M n - 1 := cd.v_le
      rw [hl0v]
      show cd.v - 1 < M n - 1
      simp only [M] at hv2 ⊢
      omega
    have h2 : G l0 < G ⟨M n - 1, hlast⟩ := hGmono hlt
    rw [Fin.lt_def] at h2
    have h3 : (G ⟨M n - 1, hlast⟩).val < n := (G _).isLt
    omega
  refine ⟨(R k0).val + 1, (G l0).val + 1, by omega, hUle, by omega, hVle, ?_, ?_, ?_⟩
  · intro i
    have e1 := hrow_lt_U (c.row i) (hrowI_ne_u i) (hrowI_ne_v i)
    have e2 : (cd.row i).val < cd.u ↔ i.val < cd.k := cd.row_lt_u_I i
    have e3 : (cd.col i).val < cd.v ↔ i.val < cd.k := cd.col_lt_v_I i
    have e4 := hcol_lt_V (c.col i) (hcolI_ne_u i) (hcolI_ne_v i)
    exact e1.trans (e2.trans (e3.symm.trans e4.symm))
  · intro j
    have e1 := hrow_lt_U (c.row2 j) (hrowJ_ne_u j) (hrowJ_ne_v j)
    have e2 : (cd.row2 j).val < cd.u ↔ j.val < cd.m := cd.row_lt_u_J j
    have e3 : (cd.col2 j).val < cd.v ↔ ¬ (j.val < cd.m) := cd.col_lt_v_J j
    have e4 := hcol_lt_V (c.col2 j) (hcolJ_ne_u j) (hcolJ_ne_v j)
    constructor
    · intro h
      have h2 : j.val < cd.m := e2.mp (e1.mp h)
      have h3 : ¬ (gam (c.col2 j) < cd.v) := fun hcon => (e3.mp hcon) h2
      by_contra hcon
      exact h3 (e4.mp (not_le.mp hcon))
    · intro h
      have h4 : ¬ ((c.col2 j).val < (G l0).val + 1) := not_lt.mpr h
      have h5 : ¬ (gam (c.col2 j) < cd.v) := fun hcon => h4 (e4.mpr hcon)
      have h6 : j.val < cd.m := by_contra fun hnb => h5 (e3.mpr hnb)
      exact e1.mpr (e2.mpr h6)
  · -- the centre is white
    intro r cc hr hc
    have hr' : r = R k0 := by
      apply Fin.ext
      show r.val = (R k0).val
      omega
    have hc' : cc = G l0 := by
      apply Fin.ext
      show cc.val = (G l0).val
      omega
    subst hr'
    subst hc'
    intro hmem
    have hmemB : (rho (R k0), gam (G l0)) ∈ B2 :=
      (hmequiv (R k0) (G l0) (hRne k0).1 (hRne k0).2 (hGne l0).1 (hGne l0).2).mp hmem
    rw [hR, hG] at hmemB
    have hk0u : (k0 : Fin (M n)).val + 1 = cd.u := by
      have h1 : 1 ≤ cd.u := cd.one_le_u
      show (⟨cd.u - 1, hu0⟩ : Fin (M n)).val + 1 = cd.u
      simp
      omega
    have hl0v : (l0 : Fin (M n)).val + 1 = cd.v := by
      have h1 : 1 ≤ cd.v := cd.one_le_v
      show (⟨cd.v - 1, hv0⟩ : Fin (M n)).val + 1 = cd.v
      simp
      omega
    exact cd.center_white k0 l0 hk0u hl0v hmemB

end Ctx

end Submission.Obl.FoolingSlack3RigidL4__cut
