import Mathlib
import ChallengeDeps
import Submission.Obl.chain_compress_cells
import Submission.Obl.FoolingSlackOne__rigid_min_chain
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlack3Rigid.setup`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlack3Rigid__setup`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlack3Rigid__setup/`
belong to this obligation.

The proof compresses the board twice, deleting the two black cells that lie off the two given
chains (they occupy the two free rows and the two free columns), and applies the accepted
`Submission.FoolingSlackOne.rigid_min_chain` (o081) to the resulting slack-1 board: the rigidity
hypothesis makes the two given chains the only maximum chains of the compressed board, which is
exactly o081's essentiality hypothesis.
-/

/-- A map that reflects the order on a subset is injective there. -/
private lemma inj_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} {p : α → Prop} (h : ∀ a b : α, p a → p b → (f a < f b ↔ a < b))
    {a b : α} (ha : p a) (hb : p b) (heq : f a = f b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h' := (h a b ha hb).mpr hlt
    rw [heq] at h'
    exact lt_irrefl _ h'
  · have h' := (h b a hb ha).mpr hlt
    rw [heq] at h'
    exact lt_irrefl _ h'

/-- **Surjectivity of a deletion compression.** Every cell of the compressed board is the image
of a black cell other than the deleted cell `(r, c)`. This is not among the hypotheses that
`Submission.chain_compress_cells` states, but follows from them: the compression map is injective
on `B.erase (r, c)` and both sides have `n - 1` elements. -/
private lemma compress_surj {n : ℕ} {B : Finset (Imo2025P6.Point n)}
    {B' : Finset (Imo2025P6.Point (n - 1))} {rho gam : Fin n → Fin (n - 1)} {r c : Fin n}
    (hrc : (r, c) ∈ B)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hcard : B.card = n)
    (hrho : ∀ i i' : Fin n, i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i'))
    (hgam : ∀ j j' : Fin n, j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j'))
    (hequiv : ∀ i j : Fin n, i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B'))
    (hcardB' : B'.card = n - 1) :
    ∀ a : Imo2025P6.Point (n - 1), a ∈ B' →
      ∃ p : Imo2025P6.Point n, p ∈ B ∧ p ≠ (r, c) ∧ (rho p.1, gam p.2) = a := by
  intro a ha
  have hrho_inj : ∀ i i' : Fin n, i ≠ r → i' ≠ r → rho i = rho i' → i = i' :=
    fun i i' hi hi' h => inj_of_lt_iff hrho hi hi' h
  have hgam_inj : ∀ j j' : Fin n, j ≠ c → j' ≠ c → gam j = gam j' → j = j' :=
    fun j j' hj hj' h => inj_of_lt_iff hgam hj hj' h
  have hsub : (B.erase (r, c)).image (fun p : Imo2025P6.Point n => (rho p.1, gam p.2)) ⊆ B' := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hpne, hpB⟩ := Finset.mem_erase.mp hp
    have hp1 : p.1 ≠ r := fun h => hpne (hrow p hpB (r, c) hrc (congrArg Fin.val h))
    have hp2 : p.2 ≠ c := fun h => hpne (hcol p hpB (r, c) hrc (congrArg Fin.val h))
    exact (hequiv p.1 p.2 hp1 hp2).mp hpB
  have hinjOn : Set.InjOn (fun p : Imo2025P6.Point n => (rho p.1, gam p.2))
      ↑(B.erase (r, c)) := by
    intro p hp q hq hpq
    obtain ⟨hpne, hpB⟩ := Finset.mem_erase.mp hp
    obtain ⟨hqne, hqB⟩ := Finset.mem_erase.mp hq
    have hp1 : p.1 ≠ r := fun h => hpne (hrow p hpB (r, c) hrc (congrArg Fin.val h))
    have hq1 : q.1 ≠ r := fun h => hqne (hrow q hqB (r, c) hrc (congrArg Fin.val h))
    have h1 : rho p.1 = rho q.1 := congrArg Prod.fst hpq
    exact hrow p hpB q hqB (by rw [hrho_inj p.1 q.1 hp1 hq1 h1])
  have hcard_erase : (B.erase (r, c)).card = n - 1 := by
    rw [Finset.card_erase_of_mem hrc, hcard]
  have hcard_img :
      ((B.erase (r, c)).image (fun p : Imo2025P6.Point n => (rho p.1, gam p.2))).card = n - 1 := by
    rw [Finset.card_image_of_injOn hinjOn, hcard_erase]
  have himg_eq : (B.erase (r, c)).image (fun p : Imo2025P6.Point n => (rho p.1, gam p.2)) = B' := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard_img, hcardB']
  have ha' : a ∈ (B.erase (r, c)).image (fun p : Imo2025P6.Point n => (rho p.1, gam p.2)) := by
    rw [himg_eq]
    exact ha
  obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha'
  exact ⟨p, (Finset.mem_erase.mp hp).2, (Finset.mem_erase.mp hp).1, hpa⟩

theorem Submission.FoolingSlack3Rigid.setup : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → 4 ≤ L ∧ 4 ≤ D := by
  intro n hnZ n2 all_black hcard hrow hcol L D row col row2 col2
    hmemI hrowinc hcolinc hmemJ hrow2inc hcol2dec hmaxL hmaxD hsumLe hsum hdisj hrig
  -- The two given chains, as finite sets of black cells.
  let I : Finset (Imo2025P6.Point n) :=
    Finset.univ.image (fun i : Fin L => ((row i, col i) : Imo2025P6.Point n))
  let J : Finset (Imo2025P6.Point n) :=
    Finset.univ.image (fun j : Fin D => ((row2 j, col2 j) : Imo2025P6.Point n))
  let S : Finset (Imo2025P6.Point n) := I ∪ J
  have hinjI : Function.Injective (fun i : Fin L => ((row i, col i) : Imo2025P6.Point n)) := by
    intro i j h
    exact StrictMono.injective hrowinc (congrArg Prod.fst h)
  have hinjJ : Function.Injective (fun j : Fin D => ((row2 j, col2 j) : Imo2025P6.Point n)) := by
    intro i j h
    exact StrictMono.injective hrow2inc (congrArg Prod.fst h)
  have hcardI : I.card = L := by
    show (Finset.univ.image (fun i : Fin L => ((row i, col i) : Imo2025P6.Point n))).card = L
    rw [Finset.card_image_of_injective _ hinjI, Finset.card_univ, Fintype.card_fin]
  have hcardJ : J.card = D := by
    show (Finset.univ.image (fun j : Fin D => ((row2 j, col2 j) : Imo2025P6.Point n))).card = D
    rw [Finset.card_image_of_injective _ hinjJ, Finset.card_univ, Fintype.card_fin]
  have hdisjIJ : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro p hp hpJ
    simp only [I, Finset.mem_image, Finset.mem_univ, true_and] at hp
    simp only [J, Finset.mem_image, Finset.mem_univ, true_and] at hpJ
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, hj⟩ := hpJ
    exact hdisj i j hj.symm
  have hcardS : S.card = L + D := by
    show (I ∪ J).card = L + D
    rw [Finset.card_union_of_disjoint hdisjIJ, hcardI, hcardJ]
  have hSsub : S ⊆ all_black := by
    intro p hp
    simp only [S, I, J, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hmemI i
    · exact hmemJ j
  -- Both chains have length at least one: the board is nonempty.
  have hAllpos : 0 < all_black.card := by rw [hcard]; omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hAllpos
  have hfin1 : ∀ i j : Fin 1, ¬ (i < j) := by
    intro i j h
    have hij : i = j := Subsingleton.elim i j
    rw [hij] at h
    exact lt_irrefl j h
  have hL1 : 1 ≤ L :=
    hmaxL 1 (fun _ => p0.1) (fun _ => p0.2) (fun _ => hp0)
      (fun i j hij => absurd hij (hfin1 i j))
      (fun i j hij => absurd hij (hfin1 i j))
  have hD1 : 1 ≤ D :=
    hmaxD 1 (fun _ => p0.1) (fun _ => p0.2) (fun _ => hp0)
      (fun i j hij => absurd hij (hfin1 i j))
      (fun i j hij => absurd hij (hfin1 i j))
  have hn4 : 4 ≤ n := by omega
  -- The two black cells off the two chains.
  have hTcard : (all_black \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset hSsub, hcard, hcardS]
    omega
  obtain ⟨u, v, huv, hT⟩ := Finset.card_eq_two.mp hTcard
  have hu_mem : u ∈ all_black := by
    have h : u ∈ all_black \ S := by rw [hT]; simp
    exact (Finset.mem_sdiff.mp h).1
  have hu_notS : u ∉ S := by
    have h : u ∈ all_black \ S := by rw [hT]; simp
    exact (Finset.mem_sdiff.mp h).2
  have hv_mem : v ∈ all_black := by
    have h : v ∈ all_black \ S := by rw [hT]; simp
    exact (Finset.mem_sdiff.mp h).1
  have hv_notS : v ∉ S := by
    have h : v ∈ all_black \ S := by rw [hT]; simp
    exact (Finset.mem_sdiff.mp h).2
  have hcover : ∀ p : Imo2025P6.Point n, p ∈ all_black → p ∈ S ∨ p = u ∨ p = v := by
    intro p hp
    by_cases hps : p ∈ S
    · exact Or.inl hps
    · have hpt : p ∈ all_black \ S := Finset.mem_sdiff.mpr ⟨hp, hps⟩
      rw [hT] at hpt
      rcases Finset.mem_insert.mp hpt with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp h))
  -- First compression: delete `u`.
  haveI : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨B1, rho1, gam1, hB1card, hB1row, hB1col, hrho1, hgam1, hequiv1⟩ :=
    Submission.chain_compress_cells n n2 all_black hcard hrow hcol u.1 u.2 hu_mem
  -- Second compression: delete the image of `v`.
  have hv_ne_u : v ≠ u := huv.symm
  have hv1row : v.1 ≠ u.1 := fun h => hv_ne_u (hrow v hv_mem u hu_mem (congrArg Fin.val h))
  have hv1col : v.2 ≠ u.2 := fun h => hv_ne_u (hcol v hv_mem u hu_mem (congrArg Fin.val h))
  have hv1_mem : ((rho1 v.1, gam1 v.2) : Imo2025P6.Point (n - 1)) ∈ B1 :=
    (hequiv1 v.1 v.2 hv1row hv1col).mp hv_mem
  have hn1_2 : 2 ≤ n - 1 := by omega
  haveI : NeZero ((n - 1) - 1) := ⟨by omega⟩
  obtain ⟨B2, rho2, gam2, hB2card, hB2row, hB2col, hrho2, hgam2, hequiv2⟩ :=
    Submission.chain_compress_cells (n - 1) hn1_2 B1 hB1card hB1row hB1col
      (rho1 v.1) (gam1 v.2) hv1_mem
  -- The composite compression map.
  let π : Imo2025P6.Point n → Imo2025P6.Point ((n - 1) - 1) :=
    fun p => (rho2 (rho1 p.1), gam2 (gam1 p.2))
  -- Injectivity of the coordinate maps off the deleted lines.
  have hrho1_inj : ∀ a b : Fin n, a ≠ u.1 → b ≠ u.1 → rho1 a = rho1 b → a = b :=
    fun a b ha hb h => inj_of_lt_iff hrho1 ha hb h
  have hgam1_inj : ∀ a b : Fin n, a ≠ u.2 → b ≠ u.2 → gam1 a = gam1 b → a = b :=
    fun a b ha hb h => inj_of_lt_iff hgam1 ha hb h
  have hrho2_inj : ∀ a b : Fin (n - 1), a ≠ rho1 v.1 → b ≠ rho1 v.1 → rho2 a = rho2 b → a = b :=
    fun a b ha hb h => inj_of_lt_iff hrho2 ha hb h
  have hgam2_inj : ∀ a b : Fin (n - 1), a ≠ gam1 v.2 → b ≠ gam1 v.2 → gam2 a = gam2 b → a = b :=
    fun a b ha hb h => inj_of_lt_iff hgam2 ha hb h
  -- A coordinate step preserves and reflects the order.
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
  -- The same for pair cells of `all_black` off `u` and `v`.
  have hrow_step : ∀ p q : Imo2025P6.Point n, p ∈ all_black → q ∈ all_black →
      p ≠ u → p ≠ v → q ≠ u → q ≠ v → ((π p).1 < (π q).1 ↔ p.1 < q.1) := by
    intro p q hp hq hpu hpv hqu hqv
    have hp1 : p.1 ≠ u.1 := fun h => hpu (hrow p hp u hu_mem (congrArg Fin.val h))
    have hq1 : q.1 ≠ u.1 := fun h => hqu (hrow q hq u hu_mem (congrArg Fin.val h))
    have hpv1 : p.1 ≠ v.1 := fun h => hpv (hrow p hp v hv_mem (congrArg Fin.val h))
    have hqv1 : q.1 ≠ v.1 := fun h => hqv (hrow q hq v hv_mem (congrArg Fin.val h))
    exact hrow_fin p.1 q.1 hp1 hq1 hpv1 hqv1
  have hcol_step : ∀ p q : Imo2025P6.Point n, p ∈ all_black → q ∈ all_black →
      p ≠ u → p ≠ v → q ≠ u → q ≠ v → ((π p).2 < (π q).2 ↔ p.2 < q.2) := by
    intro p q hp hq hpu hpv hqu hqv
    have hp2 : p.2 ≠ u.2 := fun h => hpu (hcol p hp u hu_mem (congrArg Fin.val h))
    have hq2 : q.2 ≠ u.2 := fun h => hqu (hcol q hq u hu_mem (congrArg Fin.val h))
    have hpv2 : p.2 ≠ v.2 := fun h => hpv (hcol p hp v hv_mem (congrArg Fin.val h))
    have hqv2 : q.2 ≠ v.2 := fun h => hqv (hcol q hq v hv_mem (congrArg Fin.val h))
    exact hcol_fin p.2 q.2 hp2 hq2 hpv2 hqv2
  -- A black cell off the two free cells compresses into `B2`.
  have hpi_mem : ∀ p : Imo2025P6.Point n, p ∈ all_black → p ≠ u → p ≠ v → π p ∈ B2 := by
    intro p hp hpu hpv
    have hp1 : p.1 ≠ u.1 := fun h => hpu (hrow p hp u hu_mem (congrArg Fin.val h))
    have hp2 : p.2 ≠ u.2 := fun h => hpu (hcol p hp u hu_mem (congrArg Fin.val h))
    have hB1 : ((rho1 p.1, gam1 p.2) : Imo2025P6.Point (n - 1)) ∈ B1 :=
      (hequiv1 p.1 p.2 hp1 hp2).mp hp
    have hpv1 : p.1 ≠ v.1 := fun h => hpv (hrow p hp v hv_mem (congrArg Fin.val h))
    have hpv2 : p.2 ≠ v.2 := fun h => hpv (hcol p hp v hv_mem (congrArg Fin.val h))
    have hne1 : rho1 p.1 ≠ rho1 v.1 := fun h => hpv1 (hrho1_inj p.1 v.1 hp1 hv1row h)
    have hne2 : gam1 p.2 ≠ gam1 v.2 := fun h => hpv2 (hgam1_inj p.2 v.2 hp2 hv1col h)
    exact (hequiv2 (rho1 p.1) (gam1 p.2) hne1 hne2).mp hB1
  -- Every cell of `B2` has a preimage among the black cells off `u` and `v`.
  have hsurj1 := compress_surj hu_mem hrow hcol hcard hrho1 hgam1 hequiv1 hB1card
  have hsurj2 := compress_surj hv1_mem hB1row hB1col hB1card hrho2 hgam2 hequiv2 hB2card
  have hpre : ∀ x : Imo2025P6.Point ((n - 1) - 1), x ∈ B2 →
      ∃ p : Imo2025P6.Point n, p ∈ all_black ∧ p ≠ u ∧ p ≠ v ∧ π p = x := by
    intro x hx
    obtain ⟨a, haB1, hane, hfa⟩ := hsurj2 x hx
    obtain ⟨p, hpB, hpu, hfp⟩ := hsurj1 a haB1
    refine ⟨p, hpB, hpu, ?_, ?_⟩
    · intro hpv
      exact hane (by rw [← hfp, hpv])
    · show (rho2 (rho1 p.1), gam2 (gam1 p.2)) = x
      rw [← hfa, ← hfp]
  -- Lifting chains of `B2` back to chains of the original board.
  have hlift_inc : ∀ (k : ℕ) (rr cc : Fin k → Fin ((n - 1) - 1)),
      (∀ i, (rr i, cc i) ∈ B2) →
      (∀ i j, i < j → rr i < rr j) →
      (∀ i j, i < j → cc i < cc j) →
      ∃ (p : Fin k → Imo2025P6.Point n), (∀ i, p i ∈ all_black) ∧
        (∀ i, p i ≠ u) ∧ (∀ i, p i ≠ v) ∧ (∀ i, π (p i) = (rr i, cc i)) ∧
        (∀ i j, i < j → (p i).1 < (p j).1) ∧ (∀ i j, i < j → (p i).2 < (p j).2) := by
    intro k rr cc hm hr hc
    choose p hp using fun i => hpre (rr i, cc i) (hm i)
    refine ⟨p, fun i => (hp i).1, fun i => (hp i).2.1, fun i => (hp i).2.2.1,
      fun i => (hp i).2.2.2, ?_, ?_⟩
    · intro i j hij
      have h1 : (π (p i)).1 < (π (p j)).1 := by
        rw [(hp i).2.2.2, (hp j).2.2.2]
        exact hr i j hij
      exact (hrow_step (p i) (p j) (hp i).1 (hp j).1 (hp i).2.1 (hp i).2.2.1
        (hp j).2.1 (hp j).2.2.1).mp h1
    · intro i j hij
      have h1 : (π (p i)).2 < (π (p j)).2 := by
        rw [(hp i).2.2.2, (hp j).2.2.2]
        exact hc i j hij
      exact (hcol_step (p i) (p j) (hp i).1 (hp j).1 (hp i).2.1 (hp i).2.2.1
        (hp j).2.1 (hp j).2.2.1).mp h1
  have hlift_dec : ∀ (k : ℕ) (rr cc : Fin k → Fin ((n - 1) - 1)),
      (∀ i, (rr i, cc i) ∈ B2) →
      (∀ i j, i < j → rr i < rr j) →
      (∀ i j, i < j → cc j < cc i) →
      ∃ (p : Fin k → Imo2025P6.Point n), (∀ i, p i ∈ all_black) ∧
        (∀ i, p i ≠ u) ∧ (∀ i, p i ≠ v) ∧ (∀ i, π (p i) = (rr i, cc i)) ∧
        (∀ i j, i < j → (p i).1 < (p j).1) ∧ (∀ i j, i < j → (p j).2 < (p i).2) := by
    intro k rr cc hm hr hc
    choose p hp using fun i => hpre (rr i, cc i) (hm i)
    refine ⟨p, fun i => (hp i).1, fun i => (hp i).2.1, fun i => (hp i).2.2.1,
      fun i => (hp i).2.2.2, ?_, ?_⟩
    · intro i j hij
      have h1 : (π (p i)).1 < (π (p j)).1 := by
        rw [(hp i).2.2.2, (hp j).2.2.2]
        exact hr i j hij
      exact (hrow_step (p i) (p j) (hp i).1 (hp j).1 (hp i).2.1 (hp i).2.2.1
        (hp j).2.1 (hp j).2.2.1).mp h1
    · intro i j hij
      have h1 : (π (p j)).2 < (π (p i)).2 := by
        rw [(hp i).2.2.2, (hp j).2.2.2]
        exact hc i j hij
      exact (hcol_step (p j) (p i) (hp j).1 (hp i).1 (hp j).2.1 (hp j).2.2.1
        (hp i).2.1 (hp i).2.2.1).mp h1
  -- Maximality of the two chains in `B2`.
  have hmaxL2 : ∀ (L' : ℕ) (rr : Fin L' → Fin ((n - 1) - 1)) (cc : Fin L' → Fin ((n - 1) - 1)),
      (∀ i, (rr i, cc i) ∈ B2) → (∀ i j, i < j → rr i < rr j) →
      (∀ i j, i < j → cc i < cc j) → L' ≤ L := by
    intro L' rr cc hm hr hc
    obtain ⟨p, hpm, hpu, hpv, hppi, hpr, hpc⟩ := hlift_inc L' rr cc hm hr hc
    exact hmaxL L' (fun i => (p i).1) (fun i => (p i).2)
      (fun i => by simpa using hpm i) hpr hpc
  have hmaxD2 : ∀ (D' : ℕ) (rr : Fin D' → Fin ((n - 1) - 1)) (cc : Fin D' → Fin ((n - 1) - 1)),
      (∀ i, (rr i, cc i) ∈ B2) → (∀ i j, i < j → rr i < rr j) →
      (∀ i j, i < j → cc j < cc i) → D' ≤ D := by
    intro D' rr cc hm hr hc
    obtain ⟨p, hpm, hpu, hpv, hppi, hpr, hpc⟩ := hlift_dec D' rr cc hm hr hc
    exact hmaxD D' (fun i => (p i).1) (fun i => (p i).2)
      (fun i => by simpa using hpm i) hpr hpc
  -- The images of the two chains in `B2`.
  let rowI2 : Fin L → Fin ((n - 1) - 1) := fun i => rho2 (rho1 (row i))
  let colI2 : Fin L → Fin ((n - 1) - 1) := fun i => gam2 (gam1 (col i))
  let rowJ2 : Fin D → Fin ((n - 1) - 1) := fun j => rho2 (rho1 (row2 j))
  let colJ2 : Fin D → Fin ((n - 1) - 1) := fun j => gam2 (gam1 (col2 j))
  have hI_ne_u : ∀ i, ((row i, col i) : Imo2025P6.Point n) ≠ u := by
    intro i h
    apply hu_notS
    rw [← h]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hI_ne_v : ∀ i, ((row i, col i) : Imo2025P6.Point n) ≠ v := by
    intro i h
    apply hv_notS
    rw [← h]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hJ_ne_u : ∀ j, ((row2 j, col2 j) : Imo2025P6.Point n) ≠ u := by
    intro j h
    apply hu_notS
    rw [← h]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  have hJ_ne_v : ∀ j, ((row2 j, col2 j) : Imo2025P6.Point n) ≠ v := by
    intro j h
    apply hv_notS
    rw [← h]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  have hmemI2 : ∀ i, (rowI2 i, colI2 i) ∈ B2 := by
    intro i
    have h := hpi_mem ((row i, col i)) (hmemI i) (hI_ne_u i) (hI_ne_v i)
    simpa [π, rowI2, colI2] using h
  have hmemJ2 : ∀ j, (rowJ2 j, colJ2 j) ∈ B2 := by
    intro j
    have h := hpi_mem ((row2 j, col2 j)) (hmemJ j) (hJ_ne_u j) (hJ_ne_v j)
    simpa [π, rowJ2, colJ2] using h
  have hincI2 : ∀ i j : Fin L, i < j → rowI2 i < rowI2 j := by
    intro i j hij
    have hri : row i < row j := hrowinc i j hij
    have hi1 : row i ≠ u.1 := fun h => hI_ne_u i (hrow (row i, col i) (hmemI i) u hu_mem (congrArg Fin.val h))
    have hj1 : row j ≠ u.1 := fun h => hI_ne_u j (hrow (row j, col j) (hmemI j) u hu_mem (congrArg Fin.val h))
    have hi2 : row i ≠ v.1 := fun h => hI_ne_v i (hrow (row i, col i) (hmemI i) v hv_mem (congrArg Fin.val h))
    have hj2 : row j ≠ v.1 := fun h => hI_ne_v j (hrow (row j, col j) (hmemI j) v hv_mem (congrArg Fin.val h))
    exact (hrow_fin (row i) (row j) hi1 hj1 hi2 hj2).mpr hri
  have hcolI2 : ∀ i j : Fin L, i < j → colI2 i < colI2 j := by
    intro i j hij
    have hci : col i < col j := hcolinc i j hij
    have hi1 : col i ≠ u.2 := fun h => hI_ne_u i (hcol (row i, col i) (hmemI i) u hu_mem (congrArg Fin.val h))
    have hj1 : col j ≠ u.2 := fun h => hI_ne_u j (hcol (row j, col j) (hmemI j) u hu_mem (congrArg Fin.val h))
    have hi2 : col i ≠ v.2 := fun h => hI_ne_v i (hcol (row i, col i) (hmemI i) v hv_mem (congrArg Fin.val h))
    have hj2 : col j ≠ v.2 := fun h => hI_ne_v j (hcol (row j, col j) (hmemI j) v hv_mem (congrArg Fin.val h))
    exact (hcol_fin (col i) (col j) hi1 hj1 hi2 hj2).mpr hci
  have hincJ2 : ∀ i j : Fin D, i < j → rowJ2 i < rowJ2 j := by
    intro i j hij
    have hri : row2 i < row2 j := hrow2inc i j hij
    have hi1 : row2 i ≠ u.1 := fun h => hJ_ne_u i (hrow (row2 i, col2 i) (hmemJ i) u hu_mem (congrArg Fin.val h))
    have hj1 : row2 j ≠ u.1 := fun h => hJ_ne_u j (hrow (row2 j, col2 j) (hmemJ j) u hu_mem (congrArg Fin.val h))
    have hi2 : row2 i ≠ v.1 := fun h => hJ_ne_v i (hrow (row2 i, col2 i) (hmemJ i) v hv_mem (congrArg Fin.val h))
    have hj2 : row2 j ≠ v.1 := fun h => hJ_ne_v j (hrow (row2 j, col2 j) (hmemJ j) v hv_mem (congrArg Fin.val h))
    exact (hrow_fin (row2 i) (row2 j) hi1 hj1 hi2 hj2).mpr hri
  have hcolJ2 : ∀ i j : Fin D, i < j → colJ2 j < colJ2 i := by
    intro i j hij
    have hci : col2 j < col2 i := hcol2dec i j hij
    have hi1 : col2 i ≠ u.2 := fun h => hJ_ne_u i (hcol (row2 i, col2 i) (hmemJ i) u hu_mem (congrArg Fin.val h))
    have hj1 : col2 j ≠ u.2 := fun h => hJ_ne_u j (hcol (row2 j, col2 j) (hmemJ j) u hu_mem (congrArg Fin.val h))
    have hi2 : col2 i ≠ v.2 := fun h => hJ_ne_v i (hcol (row2 i, col2 i) (hmemJ i) v hv_mem (congrArg Fin.val h))
    have hj2 : col2 j ≠ v.2 := fun h => hJ_ne_v j (hcol (row2 j, col2 j) (hmemJ j) v hv_mem (congrArg Fin.val h))
    exact (hcol_fin (col2 j) (col2 i) hj1 hi1 hj2 hi2).mpr hci
  -- Essentiality of `B2`: the two given chains are its only maximum chains.
  have hess2 : ∀ x : Imo2025P6.Point ((n - 1) - 1), x ∈ B2 →
      ¬ ((∃ (r1 : Fin L → Fin ((n - 1) - 1)) (c1 : Fin L → Fin ((n - 1) - 1)),
            (∀ i : Fin L, (r1 i, c1 i) ∈ B2) ∧
            (∀ i j : Fin L, i < j → r1 i < r1 j) ∧
            (∀ i j : Fin L, i < j → c1 i < c1 j) ∧
            (∀ i : Fin L, (r1 i, c1 i) ≠ x)) ∧
          (∃ (r2 : Fin D → Fin ((n - 1) - 1)) (c2 : Fin D → Fin ((n - 1) - 1)),
            (∀ i : Fin D, (r2 i, c2 i) ∈ B2) ∧
            (∀ i j : Fin D, i < j → r2 i < r2 j) ∧
            (∀ i j : Fin D, i < j → c2 j < c2 i) ∧
            (∀ i : Fin D, (r2 i, c2 i) ≠ x))) := by
    intro x hx
    rintro ⟨⟨r1, c1, hm1, hr1, hc1, hne1⟩, ⟨r2, c2, hm2, hr2, hc2, hne2⟩⟩
    obtain ⟨p, hp_mem, hp_u, hp_v, hp_pi⟩ := hpre x hx
    have hpS : p ∈ S := by
      rcases hcover p hp_mem with h | h | h
      · exact h
      · exact absurd h hp_u
      · exact absurd h hp_v
    rcases Finset.mem_union.mp hpS with hpI | hpJ
    · -- `p` is on the increasing chain: every maximum increasing chain of `B2` is that chain.
      obtain ⟨pp, hpm, hpu, hpv, hppi, hpr, hpc⟩ := hlift_inc L r1 c1 hm1 hr1 hc1
      have hrig_pp : ∀ (i : Fin L) (j : Fin D), pp i ≠ ((row2 j, col2 j) : Imo2025P6.Point n) := by
        intro i j
        have h := hrig (fun i => (pp i).1) (fun i => (pp i).2) row2 col2
          (fun i => by simpa using hpm i) hpr hpc hmemJ hrow2inc hcol2dec
        simpa using h i j
      have hppI : ∀ i, pp i ∈ I := by
        intro i
        have hSi : pp i ∈ S := by
          rcases hcover (pp i) (hpm i) with h | h | h
          · exact h
          · exact absurd h (hpu i)
          · exact absurd h (hpv i)
        rcases Finset.mem_union.mp hSi with h | h
        · exact h
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          exact absurd hj.symm (hrig_pp i j)
      have hpp_inj : Function.Injective pp := by
        intro i j h
        exact StrictMono.injective hpr (congrArg Prod.fst h)
      have himg_card : (Finset.univ.image pp).card = L := by
        rw [Finset.card_image_of_injective _ hpp_inj, Finset.card_univ, Fintype.card_fin]
      have himg_eq : Finset.univ.image pp = I := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact hppI i
        · rw [himg_card, hcardI]
      have hp_img : p ∈ Finset.univ.image pp := by
        rw [himg_eq]
        exact hpI
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp_img
      exact hne1 i (by rw [← hppi i, hi]; exact hp_pi)
    · -- `p` is on the decreasing chain: every maximum decreasing chain of `B2` is that chain.
      obtain ⟨qq, hqm, hqu, hqv, hqqi, hqr, hqc⟩ := hlift_dec D r2 c2 hm2 hr2 hc2
      have hrig_qq : ∀ j : Fin D, ∀ i : Fin L, qq j ≠ ((row i, col i) : Imo2025P6.Point n) := by
        intro j i hEq
        have h := hrig row col (fun j => (qq j).1) (fun j => (qq j).2)
          hmemI hrowinc hcolinc (fun j => by simpa using hqm j) hqr hqc
        exact h i j (by simpa using hEq.symm)
      have hqqJ : ∀ j, qq j ∈ J := by
        intro j
        have hSj : qq j ∈ S := by
          rcases hcover (qq j) (hqm j) with h | h | h
          · exact h
          · exact absurd h (hqu j)
          · exact absurd h (hqv j)
        rcases Finset.mem_union.mp hSj with h | h
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
          exact absurd hi.symm (hrig_qq j i)
        · exact h
      have hqq_inj : Function.Injective qq := by
        intro i j h
        exact StrictMono.injective hqr (congrArg Prod.fst h)
      have hjimg_card : (Finset.univ.image qq).card = D := by
        rw [Finset.card_image_of_injective _ hqq_inj, Finset.card_univ, Fintype.card_fin]
      have hjimg_eq : Finset.univ.image qq = J := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          exact hqqJ j
        · rw [hjimg_card, hcardJ]
      have hp_img : p ∈ Finset.univ.image qq := by
        rw [hjimg_eq]
        exact hpJ
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp_img
      exact hne2 j (by rw [← hqqi j, hj]; exact hp_pi)
  -- Apply o081 to the compressed board.
  have hsum2 : L + D = ((n - 1) - 1) := by omega
  have htwo : 2 ≤ ((n - 1) - 1) := by omega
  exact Submission.FoolingSlackOne.rigid_min_chain ((n - 1) - 1) htwo B2 hB2card hB2row hB2col
    L D rowI2 colI2 rowJ2 colJ2 hmemI2 hincI2 hcolI2 hmemJ2 hincJ2 hcolJ2
    hmaxL2 hmaxD2 hsum2 hess2
