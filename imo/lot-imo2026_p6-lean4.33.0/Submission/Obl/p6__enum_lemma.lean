import Mathlib
import ChallengeDeps
import Submission.Obl.p6__residue_window
import Submission.Obl.p6__tail_count
set_option linter.unusedVariables false

/-!
# `Submission.p6.enum_lemma`

Glue for the split of this obligation into `p6.residue_window` and `p6.tail_count`.

Let `TAIL = { m : b 0 ≤ m ∧ m % L ∈ R }` and `T = R.card`. From `hb` (strictly
increasing, hence nondecreasing) and `henum`, `m ∈ Set.range b ↔ m ∈ TAIL` for every `m`,
so `b 0`, `b n` and `b (n + T)` are points of `TAIL`.

Now compare two windows of `TAIL`-points with common left end `b n`:

- `[b n, b (n + T)]` holds exactly `T + 1` of them (`p6.tail_count`): the points are the
  terms `b n, …, b (n + T)` themselves, and no other `TAIL`-point lies between two terms.
- `[b n, b n + L]` also holds exactly `T + 1`: by `p6.residue_window` at `m = b n`, the
  window `(b n, b n + L]` contains exactly `T` points whose residue mod `L` lies in `R`,
  and every point of that window is `> b n ≥ b 0`, so there "residue in `R`" is the same
  as being a `TAIL`-point; adding `b n` itself gives `T + 1`.

Two finite windows of equal cardinality with a common left end have equal right ends: if
the right end of the first were smaller, the first window (filtered) would be a proper
subset of the second, and vice versa. The right end of the first window is `b (n + T)`,
itself a `TAIL`-point, and the right end of the second is `b n + L`, also a `TAIL`-point
(since `(b n + L) % L = b n % L ∈ R`). Hence `b (n + T) = b n + L`.
-/

theorem Submission.p6.enum_lemma : ∀ (b : ℕ → ℕ) (hb : StrictMono b) (L : ℕ) (hL : 0 < L) (R : Finset ℕ) (hRsub : R ⊆ Finset.range L) (hRne : R.Nonempty) (henum : ∀ m, b 0 ≤ m → (m ∈ Set.range b ↔ m % L ∈ R)), ∀ n, b (n + R.card) = b n + L := by
  intro b hb L hL R hRsub hRne henum n
  let T := R.card
  let P := fun m => b 0 ≤ m ∧ m % L ∈ R
  -- `b 0` and `b n` are points of the tail set.
  have hbn : b 0 ≤ b n := (StrictMono.le_iff_le hb).mpr (Nat.zero_le n)
  have hb0 : b 0 % L ∈ R := (henum (b 0) (Nat.le_refl _)).mp (Set.mem_range_self 0)
  have hbnm : b n % L ∈ R := (henum (b n) hbn).mp (Set.mem_range_self n)
  -- Window 1: [b n, b (n + T)] holds exactly T + 1 points of the tail set.
  let F1 := (Finset.Icc (b n) (b (n + T))).filter P
  have hF1 : F1.card = T + 1 := by
    simpa [F1, P, T] using Submission.p6.tail_count b hb L R henum n (n + T) (by omega)
  -- Window 2: [b n, b n + L] = {b n} ∪ (b n, b n + L]; the open part holds T points.
  let F2 := (Finset.Icc (b n) (b n + L)).filter P
  have hsplit : F2 = insert (b n) ((Finset.Ioc (b n) (b n + L)).filter P) := by
    ext m
    simp only [F2, P, Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hle, hle2⟩, hP⟩
      by_cases hm : m = b n
      · subst m
        exact Or.inl rfl
      · exact Or.inr ⟨⟨Nat.lt_of_le_of_ne hle (Ne.symm hm), hle2⟩, hP⟩
    · rintro (rfl | h)
      · exact ⟨⟨Nat.le_refl _, by omega⟩, ⟨hbn, hbnm⟩⟩
      · exact ⟨⟨Nat.le_of_lt h.1.1, h.1.2⟩, h.2⟩
  have hnot : b n ∉ (Finset.Ioc (b n) (b n + L)).filter P := by
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    intro h
    exact Nat.lt_irrefl (b n) h.1.1
  have hIocP : ((Finset.Ioc (b n) (b n + L)).filter P).card = T := by
    have htr : (Finset.Ioc (b n) (b n + L)).filter P =
        (Finset.Ioc (b n) (b n + L)).filter (fun k => k % L ∈ R) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨hIoc, hP⟩
        exact ⟨hIoc, hP.2⟩
      · rintro ⟨hIoc, hmL⟩
        exact ⟨hIoc, ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt hbn hIoc.1), hmL⟩⟩
    rw [htr]
    simpa [T] using Submission.p6.residue_window L hL R hRsub (b n) hbnm
  have hF2 : F2.card = T + 1 := by
    rw [hsplit, Finset.card_insert_of_notMem hnot, hIocP]
  -- Both right ends are points of the tail set.
  have hbLm : (b n + L) % L ∈ R := by
    have hlt : b n % L < L := Nat.mod_lt (b n) hL
    simpa [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hlt] using hbnm
  have hbLmem : b n + L ∈ F2 := by
    simp only [F2, P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, Nat.le_refl _⟩, ⟨by omega, hbLm⟩⟩
  have hbTm : b (n + T) % L ∈ R :=
    (henum (b (n + T)) ((StrictMono.le_iff_le hb).mpr (Nat.zero_le (n + T)))).mp (Set.mem_range_self (n + T))
  have hbTmem : b (n + T) ∈ F1 := by
    simp only [F1, P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨(StrictMono.le_iff_le hb).mpr (by omega), Nat.le_refl _⟩,
      ⟨(StrictMono.le_iff_le hb).mpr (Nat.zero_le (n + T)), hbTm⟩⟩
  have hF1mem : ∀ m, m ∈ F1 → b n ≤ m ∧ m ≤ b (n + T) := by
    intro m hm
    simp only [F1, P, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1, hm.1.2⟩
  have hF2mem : ∀ m, m ∈ F2 → b n ≤ m ∧ m ≤ b n + L := by
    intro m hm
    simp only [F2, P, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1, hm.1.2⟩
  -- Same left end, same cardinality: the right ends must agree.
  cases Nat.le_total (b (n + T)) (b n + L) with
  | inl hle =>
    by_cases heq : b (n + T) = b n + L
    · exact heq
    · have hlt : b (n + T) < b n + L := Nat.lt_of_le_of_ne hle heq
      have hsub : (Finset.Icc (b n) (b (n + T))).filter P ⊆ (Finset.Icc (b n) (b n + L)).filter P :=
        Finset.filter_subset_filter P (Finset.Icc_subset_Icc_right hlt.le)
      have heqF : F1 = F2 :=
        (Finset.subset_iff_eq_of_card_le (Nat.le_of_eq (hF2.trans hF1.symm))).mp hsub
      have hmem : b n + L ∈ F1 := by rw [heqF]; exact hbLmem
      exfalso
      exact Nat.lt_irrefl (b n + L) (Nat.lt_of_le_of_lt (hF1mem (b n + L) hmem).2 hlt)
  | inr hle =>
    by_cases heq : b n + L = b (n + T)
    · exact heq.symm
    · have hlt : b n + L < b (n + T) := Nat.lt_of_le_of_ne hle heq
      have hsub : (Finset.Icc (b n) (b n + L)).filter P ⊆ (Finset.Icc (b n) (b (n + T))).filter P :=
        Finset.filter_subset_filter P (Finset.Icc_subset_Icc_right hlt.le)
      have heqF : F1 = F2 :=
        ((Finset.subset_iff_eq_of_card_le (Nat.le_of_eq (hF1.trans hF2.symm))).mp hsub).symm
      have hmem : b (n + T) ∈ F2 := by rw [← heqF]; exact hbTmem
      exfalso
      exact Nat.lt_irrefl (b (n + T)) (Nat.lt_of_le_of_lt (hF2mem (b (n + T)) hmem).2 hlt)
