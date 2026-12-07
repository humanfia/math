import Mathlib
import ChallengeDeps
import Submission.Obl.chain_compress_cells
import Submission.Lib.FoolingSlots
set_option linter.unusedVariables false

/-!
# Setup for `Submission.FoolingSlack3Rigid.L4`

Bundles the frozen hypotheses of o157, derives the two free black cells, and compresses the
board by their two rows and two columns to a slack-1 board `B2` of size `n - 2` that satisfies
the hypotheses of the accepted `FoolingSlackOne.rigid_L4_cut` / `_build` / `_sep`.
-/

namespace Submission.Obl.FoolingSlack3RigidL4__cut

open Imo2025P6

/-- All the frozen hypotheses of `Submission.FoolingSlack3Rigid.L4` (`L = 4` is a field `hL4`). -/
structure Ctx (n : ℕ) where
  hn : 2 ≤ n
  black : Finset (Point n)
  hcard : black.card = n
  hrow : ∀ p ∈ black, ∀ q ∈ black, p.1.val = q.1.val → p = q
  hcol : ∀ p ∈ black, ∀ q ∈ black, p.2.val = q.2.val → p = q
  L : ℕ
  D : ℕ
  row : Fin L → Fin n
  col : Fin L → Fin n
  row2 : Fin D → Fin n
  col2 : Fin D → Fin n
  hI : ∀ i : Fin L, (row i, col i) ∈ black
  hIrow : ∀ i j : Fin L, i < j → row i < row j
  hIcol : ∀ i j : Fin L, i < j → col i < col j
  hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ black
  hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j
  hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i
  hLmax : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ black) →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L
  hDmax : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ black) →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D
  hsum : L + D = n - 2
  hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)
  hrig : ∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n)
      (row2' : Fin D → Fin n) (col2' : Fin D → Fin n),
      (∀ i : Fin L, (row' i, col' i) ∈ black) →
      (∀ i j : Fin L, i < j → row' i < row' j) →
      (∀ i j : Fin L, i < j → col' i < col' j) →
      (∀ i : Fin D, (row2' i, col2' i) ∈ black) →
      (∀ i j : Fin D, i < j → row2' i < row2' j) →
      (∀ i j : Fin D, i < j → col2' j < col2' i) →
      (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))
  hL4 : L = 4

namespace Ctx

variable {n : ℕ} (c : Ctx n)

/-- The increasing chain as a finite set. -/
def Iset : Finset (Point n) := Finset.univ.image (fun i : Fin c.L => ((c.row i, c.col i) : Point n))

/-- The decreasing chain as a finite set. -/
def Jset : Finset (Point n) := Finset.univ.image (fun j : Fin c.D => ((c.row2 j, c.col2 j) : Point n))

lemma mem_Iset {x : Point n} : x ∈ c.Iset ↔ ∃ i : Fin c.L, (c.row i, c.col i) = x := by
  simp [Iset]

lemma mem_Jset {x : Point n} : x ∈ c.Jset ↔ ∃ j : Fin c.D, (c.row2 j, c.col2 j) = x := by
  simp [Jset]

lemma injI : Function.Injective (fun i : Fin c.L => ((c.row i, c.col i) : Point n)) :=
  fun i j h => StrictMono.injective c.hIrow (congrArg Prod.fst h)

lemma injJ : Function.Injective (fun j : Fin c.D => ((c.row2 j, c.col2 j) : Point n)) :=
  fun i j h => StrictMono.injective c.hJrow (congrArg Prod.fst h)

lemma card_Iset : c.Iset.card = c.L := by
  rw [Iset, Finset.card_image_of_injective _ c.injI, Finset.card_univ, Fintype.card_fin]

lemma card_Jset : c.Jset.card = c.D := by
  rw [Jset, Finset.card_image_of_injective _ c.injJ, Finset.card_univ, Fintype.card_fin]

lemma disjoint_IJ : Disjoint c.Iset c.Jset := by
  rw [Finset.disjoint_left]
  intro p hp hpJ
  rw [mem_Iset] at hp
  rw [mem_Jset] at hpJ
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, hj⟩ := hpJ
  exact c.hdisj i j hj.symm

lemma Iset_subset : c.Iset ⊆ c.black := by
  intro p hp; rw [mem_Iset] at hp; obtain ⟨i, rfl⟩ := hp; exact c.hI i

lemma Jset_subset : c.Jset ⊆ c.black := by
  intro p hp; rw [mem_Jset] at hp; obtain ⟨j, rfl⟩ := hp; exact c.hJ j

/-- The two chains together. -/
def Sset : Finset (Point n) := c.Iset ∪ c.Jset

lemma card_Sset : c.Sset.card = n - 2 := by
  rw [Sset, Finset.card_union_of_disjoint c.disjoint_IJ, c.card_Iset, c.card_Jset, c.hsum]

lemma Sset_subset : c.Sset ⊆ c.black := Finset.union_subset c.Iset_subset c.Jset_subset

lemma six_le (c : Ctx n) : 6 ≤ n := by
  have h1 := c.hsum
  have h2 := c.hL4
  omega

lemma two_free_card : (c.black \ c.Sset).card = 2 := by
  rw [Finset.card_sdiff_of_subset c.Sset_subset, c.hcard, c.card_Sset]
  exact Nat.sub_sub_self c.hn

/-- The two black cells off both chains. -/
theorem exists_free : ∃ u v : Point n, u ≠ v ∧ (c.black \ c.Sset) = {u, v} :=
  Finset.card_eq_two.mp c.two_free_card

/-- Membership of the free cells and the cover of the board by the chains and the free cells. -/
lemma free_mem (u v : Point n) (hT : c.black \ c.Sset = {u, v}) :
    u ∈ c.black ∧ v ∈ c.black ∧ u ∉ c.Sset ∧ v ∉ c.Sset ∧
    (∀ p : Point n, p ∈ c.black → p ∈ c.Sset ∨ p = u ∨ p = v) := by
  have hmem : ∀ x : Point n, x ∈ ({u, v} : Finset (Point n)) ↔ x = u ∨ x = v := by
    intro x; simp
  have h1 : u ∈ c.black \ c.Sset := by rw [hT]; simp
  have h2 : v ∈ c.black \ c.Sset := by rw [hT]; simp
  refine ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1,
    (Finset.mem_sdiff.mp h1).2, (Finset.mem_sdiff.mp h2).2, ?_⟩
  intro p hp
  by_cases hps : p ∈ c.Sset
  · exact Or.inl hps
  · have : p ∈ c.black \ c.Sset := Finset.mem_sdiff.mpr ⟨hp, hps⟩
    rw [hT] at this
    rcases (hmem p).mp this with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- A map that reflects the order on a subset is injective there. -/
private lemma inj_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {p : α → Prop} (h : ∀ a b : α, p a → p b → (f a < f b ↔ a < b))
    {a b : α} (ha : p a) (hb : p b) (heq : f a = f b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h' := (h a b ha hb).mpr hlt; rw [heq] at h'; exact lt_irrefl _ h'
  · have h' := (h b a hb ha).mpr hlt; rw [heq] at h'; exact lt_irrefl _ h'

/-- Surjectivity of a deletion compression onto the compressed board. -/
private lemma compress_surj {n : ℕ} {B : Finset (Point n)}
    {B' : Finset (Point (n - 1))} {rho gam : Fin n → Fin (n - 1)} {r cc : Fin n}
    (hrc : (r, cc) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hcard : B.card = n)
    (hrho : ∀ i i' : Fin n, i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i'))
    (hgam : ∀ j j' : Fin n, j ≠ cc → j' ≠ cc → (gam j < gam j' ↔ j < j'))
    (hequiv : ∀ i j : Fin n, i ≠ r → j ≠ cc → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B'))
    (hcardB' : B'.card = n - 1) :
    ∀ a : Point (n - 1), a ∈ B' →
      ∃ p : Point n, p ∈ B ∧ p ≠ (r, cc) ∧ (rho p.1, gam p.2) = a := by
  intro a ha
  have hrho_inj : ∀ i i' : Fin n, i ≠ r → i' ≠ r → rho i = rho i' → i = i' :=
    fun i i' hi hi' h => inj_of_lt_iff hrho hi hi' h
  have hgam_inj : ∀ j j' : Fin n, j ≠ cc → j' ≠ cc → gam j = gam j' → j = j' :=
    fun j j' hj hj' h => inj_of_lt_iff hgam hj hj' h
  have hsub : (B.erase (r, cc)).image (fun p : Point n => (rho p.1, gam p.2)) ⊆ B' := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hpne, hpB⟩ := Finset.mem_erase.mp hp
    have hp1 : p.1 ≠ r := fun h => hpne (hrow p hpB (r, cc) hrc (congrArg Fin.val h))
    have hp2 : p.2 ≠ cc := fun h => hpne (hcol p hpB (r, cc) hrc (congrArg Fin.val h))
    exact (hequiv p.1 p.2 hp1 hp2).mp hpB
  have hinjOn : Set.InjOn (fun p : Point n => (rho p.1, gam p.2)) ↑(B.erase (r, cc)) := by
    intro p hp q hq hpq
    obtain ⟨hpne, hpB⟩ := Finset.mem_erase.mp hp
    obtain ⟨hqne, hqB⟩ := Finset.mem_erase.mp hq
    have hp1 : p.1 ≠ r := fun h => hpne (hrow p hpB (r, cc) hrc (congrArg Fin.val h))
    have hq1 : q.1 ≠ r := fun h => hqne (hrow q hqB (r, cc) hrc (congrArg Fin.val h))
    have h1 : rho p.1 = rho q.1 := congrArg Prod.fst hpq
    exact hrow p hpB q hqB (by rw [hrho_inj p.1 q.1 hp1 hq1 h1])
  have hcard_erase : (B.erase (r, cc)).card = n - 1 := by
    rw [Finset.card_erase_of_mem hrc, hcard]
  have hcard_img :
      ((B.erase (r, cc)).image (fun p : Point n => (rho p.1, gam p.2))).card = n - 1 := by
    rw [Finset.card_image_of_injOn hinjOn, hcard_erase]
  have himg_eq : (B.erase (r, cc)).image (fun p : Point n => (rho p.1, gam p.2)) = B' := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard_img, hcardB']
  have ha' : a ∈ (B.erase (r, cc)).image (fun p : Point n => (rho p.1, gam p.2)) := by
    rw [himg_eq]; exact ha
  obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha'
  exact ⟨p, (Finset.mem_erase.mp hp).2, (Finset.mem_erase.mp hp).1, hpa⟩

end Ctx

end Submission.Obl.FoolingSlack3RigidL4__cut

namespace Submission.Obl.FoolingSlack3RigidL4__cut

open Imo2025P6

/-- The size of the twice-compressed board. -/
def M (n : ℕ) : ℕ := (n - 1) - 1

namespace Ctx

variable {n : ℕ} (c : Ctx n)

/-- The double compression of the board by the two free cells. -/
theorem compress_data (u v : Point n) (huv : u ≠ v) (hT : c.black \ c.Sset = {u, v}) :
    ∃ (B1 : Finset (Point (n - 1))) (rho1 gam1 : Fin n → Fin (n - 1))
      (B2 : Finset (Point (M n))) (rho2 gam2 : Fin (n - 1) → Fin (M n)),
      B1.card = n - 1 ∧
      (∀ p ∈ B1, ∀ q ∈ B1, p.1.val = q.1.val → p = q) ∧
      (∀ p ∈ B1, ∀ q ∈ B1, p.2.val = q.2.val → p = q) ∧
      (∀ i i' : Fin n, i ≠ u.1 → i' ≠ u.1 → (rho1 i < rho1 i' ↔ i < i')) ∧
      (∀ j j' : Fin n, j ≠ u.2 → j' ≠ u.2 → (gam1 j < gam1 j' ↔ j < j')) ∧
      (∀ i j : Fin n, i ≠ u.1 → j ≠ u.2 → ((i, j) ∈ c.black ↔ (rho1 i, gam1 j) ∈ B1)) ∧
      B2.card = M n ∧
      (∀ p ∈ B2, ∀ q ∈ B2, p.1.val = q.1.val → p = q) ∧
      (∀ p ∈ B2, ∀ q ∈ B2, p.2.val = q.2.val → p = q) ∧
      (∀ i i' : Fin (n - 1), i ≠ rho1 v.1 → i' ≠ rho1 v.1 → (rho2 i < rho2 i' ↔ i < i')) ∧
      (∀ j j' : Fin (n - 1), j ≠ gam1 v.2 → j' ≠ gam1 v.2 → (gam2 j < gam2 j' ↔ j < j')) ∧
      (∀ i j : Fin (n - 1), i ≠ rho1 v.1 → j ≠ gam1 v.2 →
        ((i, j) ∈ B1 ↔ (rho2 i, gam2 j) ∈ B2)) ∧
      (∀ a b : Fin n, a ≠ u.1 → b ≠ u.1 → a ≠ v.1 → b ≠ v.1 →
        ((rho2 (rho1 a) < rho2 (rho1 b)) ↔ a < b)) ∧
      (∀ a b : Fin n, a ≠ u.2 → b ≠ u.2 → a ≠ v.2 → b ≠ v.2 →
        ((gam2 (gam1 a) < gam2 (gam1 b)) ↔ a < b)) ∧
      (∀ i j : Fin n, i ≠ u.1 → i ≠ v.1 → j ≠ u.2 → j ≠ v.2 →
        ((i, j) ∈ c.black ↔ (rho2 (rho1 i), gam2 (gam1 j)) ∈ B2)) ∧
      (∀ x ∈ B2, ∃ p : Point n, p ∈ c.black ∧ p ≠ u ∧ p ≠ v ∧
        (rho2 (rho1 p.1), gam2 (gam1 p.2)) = x) := by
  obtain ⟨hu_mem, hv_mem, hu_notS, hv_notS, hcover⟩ := c.free_mem u v hT
  haveI : NeZero n := ⟨by show n ≠ 0; have := c.hn; omega⟩
  have hn1 : 2 ≤ n - 1 := by have := c.six_le; omega
  haveI : NeZero (n - 1) := ⟨by show n - 1 ≠ 0; have := c.hn; omega⟩
  haveI : NeZero ((n - 1) - 1) := ⟨by show (n - 1) - 1 ≠ 0; have := c.six_le; omega⟩
  obtain ⟨B1, rho1, gam1, hB1card, hB1row, hB1col, hrho1, hgam1, hequiv1⟩ :=
    Submission.chain_compress_cells n c.hn c.black c.hcard c.hrow c.hcol u.1 u.2 hu_mem
  have hv_ne_u : v ≠ u := huv.symm
  have hv1row : v.1 ≠ u.1 := fun h => hv_ne_u (c.hrow v hv_mem u hu_mem (congrArg Fin.val h))
  have hv1col : v.2 ≠ u.2 := fun h => hv_ne_u (c.hcol v hv_mem u hu_mem (congrArg Fin.val h))
  have hv1_mem : ((rho1 v.1, gam1 v.2) : Point (n - 1)) ∈ B1 :=
    (hequiv1 v.1 v.2 hv1row hv1col).mp hv_mem
  obtain ⟨B2, rho2, gam2, hB2card, hB2row, hB2col, hrho2, hgam2, hequiv2⟩ :=
    Submission.chain_compress_cells (n - 1) hn1 B1 hB1card hB1row hB1col
      (rho1 v.1) (gam1 v.2) hv1_mem
  have hrho1_inj : ∀ a b : Fin n, a ≠ u.1 → b ≠ u.1 → rho1 a = rho1 b → a = b :=
    fun a b ha hb h => Ctx.inj_of_lt_iff hrho1 ha hb h
  have hgam1_inj : ∀ a b : Fin n, a ≠ u.2 → b ≠ u.2 → gam1 a = gam1 b → a = b :=
    fun a b ha hb h => Ctx.inj_of_lt_iff hgam1 ha hb h
  have hrho2_inj : ∀ a b : Fin (n - 1), a ≠ rho1 v.1 → b ≠ rho1 v.1 → rho2 a = rho2 b → a = b :=
    fun a b ha hb h => Ctx.inj_of_lt_iff hrho2 ha hb h
  have hgam2_inj : ∀ a b : Fin (n - 1), a ≠ gam1 v.2 → b ≠ gam1 v.2 → gam2 a = gam2 b → a = b :=
    fun a b ha hb h => Ctx.inj_of_lt_iff hgam2 ha hb h
  have hrow_fin : ∀ a b : Fin n, a ≠ u.1 → b ≠ u.1 → a ≠ v.1 → b ≠ v.1 →
      (rho2 (rho1 a) < rho2 (rho1 b) ↔ a < b) := by
    intro a b hau hbu hav hbv
    have h1 : rho1 a ≠ rho1 v.1 := fun h => hav (hrho1_inj a v.1 hau hv1row h)
    have h2 : rho1 b ≠ rho1 v.1 := fun h => hbv (hrho1_inj b v.1 hbu hv1row h)
    exact (hrho2 (rho1 a) (rho1 b) h1 h2).trans (hrho1 a b hau hbu)
  have hcol_fin : ∀ a b : Fin n, a ≠ u.2 → b ≠ u.2 → a ≠ v.2 → b ≠ v.2 →
      (gam2 (gam1 a) < gam2 (gam1 b) ↔ a < b) := by
    intro a b hau hbu hav hbv
    have h1 : gam1 a ≠ gam1 v.2 := fun h => hav (hgam1_inj a v.2 hau hv1col h)
    have h2 : gam1 b ≠ gam1 v.2 := fun h => hbv (hgam1_inj b v.2 hbu hv1col h)
    exact (hgam2 (gam1 a) (gam1 b) h1 h2).trans (hgam1 a b hau hbu)
  have hpi_ne : ∀ a : Fin n, a ≠ u.1 → a ≠ v.1 → rho1 a ≠ rho1 v.1 := by
    intro a ha hb; exact fun h => hb (hrho1_inj a v.1 ha hv1row h)
  have hg_ne : ∀ a : Fin n, a ≠ u.2 → a ≠ v.2 → gam1 a ≠ gam1 v.2 := by
    intro a ha hb; exact fun h => hb (hgam1_inj a v.2 ha hv1col h)
  refine ⟨B1, rho1, gam1, B2, rho2, gam2, hB1card, hB1row, hB1col, hrho1, hgam1, hequiv1,
    hB2card, hB2row, hB2col, hrho2, hgam2, hequiv2, hrow_fin, hcol_fin, ?_, ?_⟩
  · -- membership equivalence for the composite
    intro i j hi1 hi2 hj1 hj2
    have hi : i ≠ u.1 := hi1
    have hj : j ≠ u.2 := hj1
    have hne1 : rho1 i ≠ rho1 v.1 := hpi_ne i hi1 hi2
    have hne2 : gam1 j ≠ gam1 v.2 := hg_ne j hj1 hj2
    have hB1 : ((i, j) ∈ c.black ↔ (rho1 i, gam1 j) ∈ B1) := hequiv1 i j hi hj
    have hB2 : ((rho1 i, gam1 j) ∈ B1 ↔ (rho2 (rho1 i), gam2 (gam1 j)) ∈ B2) :=
      hequiv2 (rho1 i) (gam1 j) hne1 hne2
    exact hB1.trans hB2
  · -- surjectivity
    intro x hx
    have hsurj2 := Ctx.compress_surj hv1_mem hB1row hB1col hB1card hrho2 hgam2 hequiv2 hB2card
    obtain ⟨a, haB1, hane, hfa⟩ := hsurj2 x hx
    have hsurj1 := Ctx.compress_surj hu_mem c.hrow c.hcol c.hcard hrho1 hgam1 hequiv1 hB1card
    obtain ⟨p, hpB, hpu, hfp⟩ := hsurj1 a haB1
    refine ⟨p, hpB, hpu, ?_, ?_⟩
    · intro hpv
      exact hane (by rw [← hfp, hpv])
    · show (rho2 (rho1 p.1), gam2 (gam1 p.2)) = x
      rw [← hfa, ← hfp]

end Ctx

end Submission.Obl.FoolingSlack3RigidL4__cut
