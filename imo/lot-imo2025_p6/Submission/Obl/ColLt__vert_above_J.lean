import Mathlib
import ChallengeDeps
import Submission.Obl.ColLt__vert_below

open Imo2025P6

set_option linter.unusedVariables false

/-!
# `Submission.ColLt.vert_above_J`

Claim A of the V-set identification, restricted to rows of the decreasing chain `J`: for
`1 ≤ s ≤ r*` with `s` a row of `J`, the cell directly above the black cell of row `s` lies in
the degree set `S`.

The proof is by `180`-degree reflection from the accepted `Submission.ColLt.vert_below`
(Claim B, o098): the rotation `(r, c) ↦ (n - 1 - r, n - 1 - c)` exchanges "above" with
"below" and preserves increasing/decreasing chains (up to reversing their order), so the two
chains of the hypothesis give the two chains that `vert_below` asks for, and its conclusion
for the reflected board is exactly the claim.
-/

namespace Submission.Obl.ColLt__vert_above_J

open Imo2025P6

/-- The `180`-degree rotation `(r, c) ↦ (n - 1 - r, n - 1 - c)` of a cell. -/
def refl {n : ℕ} (p : Point n) : Point n := (Fin.rev p.1, Fin.rev p.2)

@[simp] lemma refl_fst {n : ℕ} (p : Point n) : (refl p).1 = Fin.rev p.1 := rfl
@[simp] lemma refl_snd {n : ℕ} (p : Point n) : (refl p).2 = Fin.rev p.2 := rfl

lemma refl_involutive {n : ℕ} : Function.Involutive (@refl n) := by
  intro p
  exact Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2)

lemma refl_injective {n : ℕ} : Function.Injective (@refl n) := refl_involutive.injective

lemma refl_refl {n : ℕ} (p : Point n) : refl (refl p) = p := by
  exact Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2)

lemma mem_image_refl {n : ℕ} {T : Finset (Point n)} {p : Point n} :
    p ∈ T.image (@refl n) ↔ refl p ∈ T := by
  constructor
  · intro hp
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hp
    have hpe : refl p = q := by rw [← hqp, refl_involutive]
    rw [hpe]; exact hq
  · intro hp
    exact Finset.mem_image.mpr ⟨refl p, hp, refl_involutive p⟩

lemma refl_mem_image {n : ℕ} {T : Finset (Point n)} {p : Point n} :
    refl p ∈ T.image (@refl n) ↔ p ∈ T := by
  rw [mem_image_refl, refl_refl]

lemma existsUnique_image_refl {n : ℕ} {T : Finset (Point n)} {P : Point n → Prop} :
    (∃! z ∈ T.image (@refl n), P z) ↔ (∃! z ∈ T, P (refl z)) := by
  constructor
  · rintro ⟨w, ⟨hw, hP⟩, hu⟩
    have hwT : refl w ∈ T := mem_image_refl.mp hw
    refine ⟨refl w, ⟨hwT, ?_⟩, ?_⟩
    · rw [refl_refl]; exact hP
    · intro z ⟨hz, hPz⟩
      have hz' : refl z ∈ T.image (@refl n) := refl_mem_image.mpr hz
      have hzw : refl z = w := hu (refl z) ⟨hz', hPz⟩
      rw [← hzw, refl_refl]
  · rintro ⟨v, ⟨hv, hPv⟩, hu⟩
    refine ⟨refl v, ⟨refl_mem_image.mpr hv, hPv⟩, ?_⟩
    intro z ⟨hz, hPz⟩
    have hzT : refl z ∈ T := mem_image_refl.mp hz
    have hPz' : P (refl (refl z)) := by rw [refl_refl]; exact hPz
    have hzv : refl z = v := hu (refl z) ⟨hzT, hPz'⟩
    rw [← hzv, refl_refl]

lemma existsUnique_mem_congr {α : Type*} {T : Finset α} {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : (∃! x ∈ T, p x) ↔ (∃! x ∈ T, q x) := by
  constructor
  · rintro ⟨w, ⟨hwT, hw⟩, hu⟩
    exact ⟨w, ⟨hwT, (h w).mp hw⟩, fun y ⟨hyT, hy⟩ => hu y ⟨hyT, (h y).mpr hy⟩⟩
  · rintro ⟨w, ⟨hwT, hw⟩, hu⟩
    exact ⟨w, ⟨hwT, (h w).mpr hw⟩, fun y ⟨hyT, hy⟩ => hu y ⟨hyT, (h y).mp hy⟩⟩

end Submission.Obl.ColLt__vert_above_J

theorem Submission.ColLt.vert_above_J : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ (rstar cstar : Fin n), (rstar, cstar) ∈ all_black → (∃ i : Fin L, row i = rstar ∧ col i = cstar) → (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) → ∀ (s : Fin n), 1 ≤ s.val → s.val ≤ rstar.val → (∃ j : Fin D, row2 j = s) → ∀ (c : Fin n), (s, c) ∈ all_black → ∃ (r : Fin n), r.val + 1 = s.val ∧ (r, c) ∈ S := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    rstar cstar hrcM hiI hjJ s hs1 hsle hsJ c hsc
  classical
  -- the frozen uniqueness hypotheses, in `Fin`-equality form (as the library uses them)
  have hrowBfin : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrowB p hp q hq (by rw [h])
  have hcolBfin : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcolB p hp q hq (by rw [h])
  -- ## The reflected board and degree set
  let B' : Finset (Point n) := B.image (@Submission.Obl.ColLt__vert_above_J.refl n)
  let S' : Finset (Point n) := S.image (@Submission.Obl.ColLt__vert_above_J.refl n)
  have hB'mem : ∀ p : Point n, p ∈ B' ↔ Submission.Obl.ColLt__vert_above_J.refl p ∈ B :=
    fun p => Submission.Obl.ColLt__vert_above_J.mem_image_refl
  have hS'mem : ∀ p : Point n, p ∈ S' ↔ Submission.Obl.ColLt__vert_above_J.refl p ∈ S :=
    fun p => Submission.Obl.ColLt__vert_above_J.mem_image_refl
  have hB'card : B'.card = n := by
    have h : B' = B.image (@Submission.Obl.ColLt__vert_above_J.refl n) := rfl
    rw [h, Finset.card_image_of_injective _ Submission.Obl.ColLt__vert_above_J.refl_injective,
      hcard]
  have hS'card : S'.card = 2 * n - 2 := by
    have h : S' = S.image (@Submission.Obl.ColLt__vert_above_J.refl n) := rfl
    rw [h, Finset.card_image_of_injective _ Submission.Obl.ColLt__vert_above_J.refl_injective,
      hScard]
  have hrowB' : ∀ p ∈ B', ∀ q ∈ B', p.1.val = q.1.val → p = q := by
    intro p hp q hq hpq
    have hpB : Submission.Obl.ColLt__vert_above_J.refl p ∈ B := (hB'mem p).mp hp
    have hqB : Submission.Obl.ColLt__vert_above_J.refl q ∈ B := (hB'mem q).mp hq
    have hval : (Submission.Obl.ColLt__vert_above_J.refl p).1
        = (Submission.Obl.ColLt__vert_above_J.refl q).1 := by
      show Fin.rev p.1 = Fin.rev q.1
      exact Fin.rev_inj.mpr (Fin.ext hpq)
    exact Submission.Obl.ColLt__vert_above_J.refl_injective
      (hrowBfin _ hpB _ hqB hval)
  have hcolB' : ∀ p ∈ B', ∀ q ∈ B', p.2.val = q.2.val → p = q := by
    intro p hp q hq hpq
    have hpB : Submission.Obl.ColLt__vert_above_J.refl p ∈ B := (hB'mem p).mp hp
    have hqB : Submission.Obl.ColLt__vert_above_J.refl q ∈ B := (hB'mem q).mp hq
    have hval : (Submission.Obl.ColLt__vert_above_J.refl p).2
        = (Submission.Obl.ColLt__vert_above_J.refl q).2 := by
      show Fin.rev p.2 = Fin.rev q.2
      exact Fin.rev_inj.mpr (Fin.ext hpq)
    exact Submission.Obl.ColLt__vert_above_J.refl_injective
      (hcolBfin _ hpB _ hqB hval)
  -- ## The two chains of the reflected board: `I` reflects to an increasing chain, `J` to a
  -- decreasing one (both with the order of the indices reversed)
  have hincB : ∀ i : Fin L,
      ((fun i => Fin.rev (row (Fin.rev i))) i, (fun i => Fin.rev (col (Fin.rev i))) i) ∈ B' := by
    intro i
    refine (hB'mem _).mpr ?_
    simpa [Submission.Obl.ColLt__vert_above_J.refl] using hmem (Fin.rev i)
  have hincR : ∀ i j : Fin L, i < j →
      (fun i => Fin.rev (row (Fin.rev i))) i < (fun i => Fin.rev (row (Fin.rev i))) j := by
    intro i j hij
    show Fin.rev (row (Fin.rev i)) < Fin.rev (row (Fin.rev j))
    rw [Fin.rev_lt_rev]
    exact hrowI (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
  have hincC : ∀ i j : Fin L, i < j →
      (fun i => Fin.rev (col (Fin.rev i))) i < (fun i => Fin.rev (col (Fin.rev i))) j := by
    intro i j hij
    show Fin.rev (col (Fin.rev i)) < Fin.rev (col (Fin.rev j))
    rw [Fin.rev_lt_rev]
    exact hcolI (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
  have hdecB : ∀ i : Fin D,
      ((fun i => Fin.rev (row2 (Fin.rev i))) i, (fun i => Fin.rev (col2 (Fin.rev i))) i) ∈ B' := by
    intro i
    refine (hB'mem _).mpr ?_
    simpa [Submission.Obl.ColLt__vert_above_J.refl] using hmem2 (Fin.rev i)
  have hdecR : ∀ i j : Fin D, i < j →
      (fun i => Fin.rev (row2 (Fin.rev i))) i < (fun i => Fin.rev (row2 (Fin.rev i))) j := by
    intro i j hij
    show Fin.rev (row2 (Fin.rev i)) < Fin.rev (row2 (Fin.rev j))
    rw [Fin.rev_lt_rev]
    exact hrow2 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
  have hdecC : ∀ i j : Fin D, i < j →
      (fun i => Fin.rev (col2 (Fin.rev i))) j < (fun i => Fin.rev (col2 (Fin.rev i))) i := by
    intro i j hij
    show Fin.rev (col2 (Fin.rev j)) < Fin.rev (col2 (Fin.rev i))
    rw [Fin.rev_lt_rev]
    exact hcol2 (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
  -- ## Maximality transfers: reflecting a chain of the rotated board gives one of `B`
  have hmaxL' : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ B') →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L := by
    intro L' row' col' hm' hr' hc'
    have hmB : ∀ i : Fin L',
        ((fun i => Fin.rev (row' (Fin.rev i))) i, (fun i => Fin.rev (col' (Fin.rev i))) i) ∈ B := by
      intro i
      exact (hB'mem _).mp (hm' (Fin.rev i))
    have hrB : ∀ i j : Fin L', i < j →
        (fun i => Fin.rev (row' (Fin.rev i))) i < (fun i => Fin.rev (row' (Fin.rev i))) j := by
      intro i j hij
      show Fin.rev (row' (Fin.rev i)) < Fin.rev (row' (Fin.rev j))
      rw [Fin.rev_lt_rev]
      exact hr' (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
    have hcB : ∀ i j : Fin L', i < j →
        (fun i => Fin.rev (col' (Fin.rev i))) i < (fun i => Fin.rev (col' (Fin.rev i))) j := by
      intro i j hij
      show Fin.rev (col' (Fin.rev i)) < Fin.rev (col' (Fin.rev j))
      rw [Fin.rev_lt_rev]
      exact hc' (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
    exact hmaxL L' _ _ hmB hrB hcB
  have hmaxD' : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ B') →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D := by
    intro D' row' col' hm' hr' hc'
    have hmB : ∀ i : Fin D',
        ((fun i => Fin.rev (row' (Fin.rev i))) i, (fun i => Fin.rev (col' (Fin.rev i))) i) ∈ B := by
      intro i
      exact (hB'mem _).mp (hm' (Fin.rev i))
    have hrB : ∀ i j : Fin D', i < j →
        (fun i => Fin.rev (row' (Fin.rev i))) i < (fun i => Fin.rev (row' (Fin.rev i))) j := by
      intro i j hij
      show Fin.rev (row' (Fin.rev i)) < Fin.rev (row' (Fin.rev j))
      rw [Fin.rev_lt_rev]
      exact hr' (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
    have hcB : ∀ i j : Fin D', i < j →
        (fun i => Fin.rev (col' (Fin.rev i))) j < (fun i => Fin.rev (col' (Fin.rev i))) i := by
      intro i j hij
      show Fin.rev (col' (Fin.rev j)) < Fin.rev (col' (Fin.rev i))
      rw [Fin.rev_lt_rev]
      exact hc' (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
    exact hmaxD D' _ _ hmB hrB hcB
  -- ## The four uniqueness hypotheses transfer through the reflection
  have hSB' : ∀ z ∈ S', z ∉ B' := by
    intro z hz hzb
    exact hSB (Submission.Obl.ColLt__vert_above_J.refl z)
      ((hS'mem z).mp hz) ((hB'mem z).mp hzb)
  have hleft' : ∀ (r c : Fin n), (r, c) ∈ B' → 0 < c.val →
      ∃! z ∈ S', z.1 = r ∧ z.2.val < c.val := by
    intro r c hrc hc
    have hrcB : (Fin.rev r, Fin.rev c) ∈ B := (hB'mem (r, c)).mp hrc
    have hlt : (Fin.rev c).val < n - 1 := by
      rw [Fin.val_rev]; omega
    have hh := hright (Fin.rev r) (Fin.rev c) hrcB hlt
    rw [Submission.Obl.ColLt__vert_above_J.existsUnique_image_refl]
    refine (Submission.Obl.ColLt__vert_above_J.existsUnique_mem_congr
      (fun z : Imo2025P6.Point n => ?_)).mpr hh
    show ((Submission.Obl.ColLt__vert_above_J.refl z).1 = r
        ∧ (Submission.Obl.ColLt__vert_above_J.refl z).2.val < c.val)
      ↔ (z.1 = Fin.rev r ∧ (Fin.rev c).val < z.2.val)
    rw [Submission.Obl.ColLt__vert_above_J.refl_fst,
      Submission.Obl.ColLt__vert_above_J.refl_snd]
    have h2 : (Fin.rev z.2).val < c.val ↔ (Fin.rev c).val < z.2.val := by
      rw [Fin.val_rev, Fin.val_rev]; omega
    exact and_congr Fin.rev_eq_iff h2
  have hright' : ∀ (r c : Fin n), (r, c) ∈ B' → c.val < n - 1 →
      ∃! z ∈ S', z.1 = r ∧ c.val < z.2.val := by
    intro r c hrc hc
    have hrcB : (Fin.rev r, Fin.rev c) ∈ B := (hB'mem (r, c)).mp hrc
    have hpos : 0 < (Fin.rev c).val := by
      rw [Fin.val_rev]; omega
    have hh := hleft (Fin.rev r) (Fin.rev c) hrcB hpos
    rw [Submission.Obl.ColLt__vert_above_J.existsUnique_image_refl]
    refine (Submission.Obl.ColLt__vert_above_J.existsUnique_mem_congr
      (fun z : Imo2025P6.Point n => ?_)).mpr hh
    show ((Submission.Obl.ColLt__vert_above_J.refl z).1 = r
        ∧ c.val < (Submission.Obl.ColLt__vert_above_J.refl z).2.val)
      ↔ (z.1 = Fin.rev r ∧ z.2.val < (Fin.rev c).val)
    rw [Submission.Obl.ColLt__vert_above_J.refl_fst,
      Submission.Obl.ColLt__vert_above_J.refl_snd]
    have h2 : c.val < (Fin.rev z.2).val ↔ z.2.val < (Fin.rev c).val := by
      rw [Fin.val_rev, Fin.val_rev]; omega
    exact and_congr Fin.rev_eq_iff h2
  have habove' : ∀ (r c : Fin n), (r, c) ∈ B' → 0 < r.val →
      ∃! z ∈ S', z.2 = c ∧ z.1.val < r.val := by
    intro r c hrc hr
    have hrcB : (Fin.rev r, Fin.rev c) ∈ B := (hB'mem (r, c)).mp hrc
    have hlt : (Fin.rev r).val < n - 1 := by
      rw [Fin.val_rev]; omega
    have hh := hbelow (Fin.rev r) (Fin.rev c) hrcB hlt
    rw [Submission.Obl.ColLt__vert_above_J.existsUnique_image_refl]
    refine (Submission.Obl.ColLt__vert_above_J.existsUnique_mem_congr
      (fun z : Imo2025P6.Point n => ?_)).mpr hh
    show ((Submission.Obl.ColLt__vert_above_J.refl z).2 = c
        ∧ (Submission.Obl.ColLt__vert_above_J.refl z).1.val < r.val)
      ↔ (z.2 = Fin.rev c ∧ (Fin.rev r).val < z.1.val)
    rw [Submission.Obl.ColLt__vert_above_J.refl_fst,
      Submission.Obl.ColLt__vert_above_J.refl_snd]
    have h2 : (Fin.rev z.1).val < r.val ↔ (Fin.rev r).val < z.1.val := by
      rw [Fin.val_rev, Fin.val_rev]; omega
    exact and_congr Fin.rev_eq_iff h2
  have hbelow' : ∀ (r c : Fin n), (r, c) ∈ B' → r.val < n - 1 →
      ∃! z ∈ S', z.2 = c ∧ r.val < z.1.val := by
    intro r c hrc hr
    have hrcB : (Fin.rev r, Fin.rev c) ∈ B := (hB'mem (r, c)).mp hrc
    have hpos : 0 < (Fin.rev r).val := by
      rw [Fin.val_rev]; omega
    have hh := habove (Fin.rev r) (Fin.rev c) hrcB hpos
    rw [Submission.Obl.ColLt__vert_above_J.existsUnique_image_refl]
    refine (Submission.Obl.ColLt__vert_above_J.existsUnique_mem_congr
      (fun z : Imo2025P6.Point n => ?_)).mpr hh
    show ((Submission.Obl.ColLt__vert_above_J.refl z).2 = c
        ∧ r.val < (Submission.Obl.ColLt__vert_above_J.refl z).1.val)
      ↔ (z.2 = Fin.rev c ∧ z.1.val < (Fin.rev r).val)
    rw [Submission.Obl.ColLt__vert_above_J.refl_fst,
      Submission.Obl.ColLt__vert_above_J.refl_snd]
    have h2 : r.val < (Fin.rev z.1).val ↔ z.1.val < (Fin.rev r).val := by
      rw [Fin.val_rev, Fin.val_rev]; omega
    exact and_congr Fin.rev_eq_iff h2
  -- ## The pivot in the rotated board lies on both chains
  have hrcB' : (Fin.rev rstar, Fin.rev cstar) ∈ B' := by
    refine (hB'mem _).mpr ?_
    simpa [Submission.Obl.ColLt__vert_above_J.refl] using hrcM
  obtain ⟨i₀, hi₁, hi₂⟩ := hiI
  obtain ⟨j₀, hj₁, hj₂⟩ := hjJ
  have hpivI : ∃ i : Fin L,
      (fun i => Fin.rev (row (Fin.rev i))) i = Fin.rev rstar
      ∧ (fun i => Fin.rev (col (Fin.rev i))) i = Fin.rev cstar := by
    refine ⟨Fin.rev i₀, ?_, ?_⟩
    · show Fin.rev (row (Fin.rev (Fin.rev i₀))) = Fin.rev rstar
      rw [Fin.rev_rev, hi₁]
    · show Fin.rev (col (Fin.rev (Fin.rev i₀))) = Fin.rev cstar
      rw [Fin.rev_rev, hi₂]
  have hpivD : ∃ j : Fin D,
      (fun i => Fin.rev (row2 (Fin.rev i))) j = Fin.rev rstar
      ∧ (fun i => Fin.rev (col2 (Fin.rev i))) j = Fin.rev cstar := by
    refine ⟨Fin.rev j₀, ?_, ?_⟩
    · show Fin.rev (row2 (Fin.rev (Fin.rev j₀))) = Fin.rev rstar
      rw [Fin.rev_rev, hj₁]
    · show Fin.rev (col2 (Fin.rev (Fin.rev j₀))) = Fin.rev cstar
      rw [Fin.rev_rev, hj₂]
  -- ## Claim B (accepted, o098) for the rotated board
  have hcell : (Fin.rev s, Fin.rev c) ∈ B' := by
    refine (hB'mem _).mpr ?_
    simpa [Submission.Obl.ColLt__vert_above_J.refl] using hsc
  have hsRstar : (Fin.rev rstar).val ≤ (Fin.rev s).val := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  have hsN : (Fin.rev s).val ≤ n - 2 := by
    rw [Fin.val_rev]; omega
  have key := Submission.ColLt.vert_below n h2 B' hB'card hrowB' hcolB'
    L D
    (fun i => Fin.rev (row (Fin.rev i)))
    (fun i => Fin.rev (col (Fin.rev i)))
    (fun i => Fin.rev (row2 (Fin.rev i)))
    (fun i => Fin.rev (col2 (Fin.rev i)))
    hincB hincR hincC hdecB hdecR hdecC hmaxL' hmaxD'
    (by omega : L + D = n + 1)
    S' hS'card hSB' hleft' hright' habove' hbelow'
    (Fin.rev rstar) (Fin.rev cstar) hrcB' hpivI hpivD
    (Fin.rev s) hsRstar hsN (Fin.rev c) hcell
  -- ## Back to the original board
  obtain ⟨r', hr'val, hr'S'⟩ := key
  have hr'S : (Fin.rev r', c) ∈ S := by
    have h := (hS'mem (r', Fin.rev c)).mp hr'S'
    simpa [Submission.Obl.ColLt__vert_above_J.refl] using h
  refine ⟨Fin.rev r', ?_, hr'S⟩
  rw [Fin.val_rev] at hr'val ⊢
  omega
