import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__level_seg
set_option linter.unusedVariables false

/-!
# Helpers for `Submission.FoolingSlackLD5.flag_drops`

Two ingredients of the count of the candidate flags that fall off the board:

* `side_card`: one side of the board carries exactly one black cell, and that cell lies on
  exactly one of the two chains, so exactly one of the two candidate flags looking at that
  side falls off the board;
* `u_lt`, `v_lt`: the cut points `u` and `v` lie strictly inside the board, `u, v ≤ n - 1`.

Everything is proved from the frozen hypotheses of `flag_drops`; no maximality of `L` or `D`
and none of the four counting identities is needed.
-/

namespace Submission.Obl.FoolingSlackLD5__flag_drops

open Imo2025P6

variable {n : ℕ}

/-- **One side of the board gives one dropped flag.** Let `B` be a set of cells with at most
one cell on each of its `π`-lines (a row if `π = Prod.fst`, a column if `π = Prod.snd`). Let
the cells of `B` all be `f`-cells `(row i, col i)` or `g`-cells `(row2 j, col2 j)`, no `f`-cell
being a `g`-cell. If the side `π z = r` carries a black cell, and `PI` (resp. `PJ`) is the
condition that the `f`-cell (resp. `g`-cell) of index `i` (resp. `j`) lies on that side, then
exactly one of the two candidate counts is `1`. -/
theorem side_card {B : Finset (Point n)} {L D : ℕ}
    {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    {π : Point n → Fin n} {r : Fin n} {f : Fin L → Fin n} {g : Fin D → Fin n}
    {PI : Fin L → Prop} {PJ : Fin D → Prop} [DecidablePred PI] [DecidablePred PJ]
    (huniq : ∀ p ∈ B, ∀ q ∈ B, π p = π q → p = q)
    (hside : ∃ z : Point n, z ∈ B ∧ π z = r)
    (hxmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hymem : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hcov : ∀ z : Point n, z ∈ B →
      (∃ i : Fin L, (row i, col i) = z) ∨ (∃ j : Fin D, (row2 j, col2 j) = z))
    (hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j))
    (hfπ : ∀ i : Fin L, π (row i, col i) = f i)
    (hgπ : ∀ j : Fin D, π (row2 j, col2 j) = g j)
    (hPI : ∀ i : Fin L, PI i ↔ f i = r)
    (hPJ : ∀ j : Fin D, PJ j ↔ g j = r)
    (hf_inj : ∀ i i' : Fin L, f i = f i' → i = i')
    (hg_inj : ∀ j j' : Fin D, g j = g j' → j = j') :
    (Finset.univ.filter PI).card + (Finset.univ.filter PJ).card = 1 := by
  classical
  have hL1 : (Finset.univ.filter PI).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hf_inj i i' (((hPI i).mp hi).trans ((hPI i').mp hi').symm)
  have hD1 : (Finset.univ.filter PJ).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j hj j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    exact hg_inj j j' (((hPJ j).mp hj).trans ((hPJ j').mp hj').symm)
  have hne : (Finset.univ.filter PI).card ≠ 0 ∨ (Finset.univ.filter PJ).card ≠ 0 := by
    have h : (Finset.univ.filter PI).Nonempty ∨ (Finset.univ.filter PJ).Nonempty := by
      obtain ⟨z, hzB, hzr⟩ := hside
      rcases hcov z hzB with ⟨i, hi⟩ | ⟨j, hj⟩
      · left
        refine ⟨i, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hPI i, ← hfπ i, hi]
        exact hzr
      · right
        refine ⟨j, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hPJ j, ← hgπ j, hj]
        exact hzr
    rcases h with h | h
    · exact Or.inl (Finset.card_ne_zero.mpr h)
    · exact Or.inr (Finset.card_ne_zero.mpr h)
  have hzero : (Finset.univ.filter PI).card = 0 ∨ (Finset.univ.filter PJ).card = 0 := by
    by_contra h
    have hh1 : (Finset.univ.filter PI).card ≠ 0 := fun hA => h (Or.inl hA)
    have hh2 : (Finset.univ.filter PJ).card ≠ 0 := fun hB => h (Or.inr hB)
    have h1 : (Finset.univ.filter PI).Nonempty := Finset.card_ne_zero.mp hh1
    have h2 : (Finset.univ.filter PJ).Nonempty := Finset.card_ne_zero.mp hh2
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ := h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hdisj i j
      (huniq _ (hxmem i) _ (hymem j) (by rw [hfπ i, hgπ j, (hPI i).mp hi, (hPJ j).mp hj]))
  omega

end Submission.Obl.FoolingSlackLD5__flag_drops
