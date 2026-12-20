import Mathlib
import ChallengeDeps
import Submission.Obl.extend_col
import Submission.Obl.extend_row
set_option linter.unusedVariables false

/-!
# `Submission.extend_cert`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.extend_cert`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/extend_cert/`
belong to this obligation.

This is a dependency split: the two one-side extension lemmas `Submission.extend_col`
(o017) and `Submission.extend_row` (o018) are reused, and this file only converts the
attachment hypotheses of `Submission.extend_cert` (interval form) into the run-start
form `E1`-`E3` of those lemmas, and composes the two membership statements.
-/

namespace Submission.Obl.extend_cert

open Imo2022P6

/-- `∃!` respects a pointwise equivalence of the predicates. -/
lemma existsUnique_congr' {α : Type*} {p q : α → Prop} (h : ∀ a, p a ↔ q a) :
    (∃! a, p a) ↔ ∃! a, q a := by
  constructor
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, (h a).mp ha, fun b hb => hu b ((h b).mpr hb)⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, (h a).mpr ha, fun b hb => hu b ((h b).mp hb)⟩

/-- The interval form of "every maximal zero run contains exactly one attachment"
implies the run-start form: for every start `s` of a zero run of `q`, there is a unique
`j ≥ s` with `att j` and `q` false on the whole interval `[s,j]`. -/
lemma run_form_of_interval_form {m : ℕ} (q att : Fin m → Prop)
    (h : ∀ (a b : Fin m), a.val ≤ b.val →
      (∀ i : Fin m, a.val ≤ i.val → i.val ≤ b.val → ¬ q i) →
      (∀ i : Fin m, i.val + 1 = a.val → q i) →
      (∀ i : Fin m, i.val = b.val + 1 → q i) →
      ∃! i : Fin m, a.val ≤ i.val ∧ i.val ≤ b.val ∧ att i)
    (s : Fin m) (hs : ¬ q s)
    (hstart : s.val = 0 ∨ ∃ s' : Fin m, s'.val + 1 = s.val ∧ q s') :
    ∃! j : Fin m, att j ∧ s.val ≤ j.val ∧ ∀ k : Fin m, s.val ≤ k.val → k.val ≤ j.val → ¬ q k := by
  classical
  -- the end of the zero run of `s`, as the largest valid run end
  let A : Finset ℕ := (Finset.range m).filter
    (fun k => s.val ≤ k ∧ ∀ i : Fin m, s.val ≤ i.val → i.val ≤ k → ¬ q i)
  have memA : ∀ k, k ∈ A ↔ (k < m ∧ s.val ≤ k ∧
      ∀ i : Fin m, s.val ≤ i.val → i.val ≤ k → ¬ q i) := by
    intro k
    simp only [A, Finset.mem_filter, Finset.mem_range]
  have hsA : s.val ∈ A := by
    rw [memA]
    exact ⟨s.isLt, le_rfl, fun i hi1 hi2 => by
      have hii : i = s := Fin.ext (by omega)
      rwa [hii]⟩
  have hAne : A.Nonempty := ⟨s.val, hsA⟩
  have hex : ∃ e : ℕ, e < m ∧ s.val ≤ e ∧
      (∀ i : Fin m, s.val ≤ i.val → i.val ≤ e → ¬ q i) ∧ (∀ k, k ∈ A → k ≤ e) := by
    refine ⟨A.max' hAne, ?_, ?_, ?_, ?_⟩
    · exact (memA _ |>.mp (Finset.max'_mem A hAne)).1
    · exact (memA _ |>.mp (Finset.max'_mem A hAne)).2.1
    · exact (memA _ |>.mp (Finset.max'_mem A hAne)).2.2
    · intro k hk; exact Finset.le_max' A k hk
  obtain ⟨e, helt, hege, hezero, hemax⟩ := hex
  -- the index `e+1` (if it exists) is outside the run, so `q` holds there
  have hsucc : ∀ i : Fin m, i.val = e + 1 → q i := by
    intro i hi
    by_contra hqi
    have hiA : e + 1 ∈ A := by
      rw [memA]
      refine ⟨by omega, by omega, ?_⟩
      intro j hj1 hj2
      rcases Nat.lt_or_ge j.val (e + 1) with hlt | hge
      · exact hezero j hj1 (by omega)
      · have hji : j = i := Fin.ext (by omega)
        rw [hji]; exact hqi
    have := hemax (e + 1) hiA
    omega
  have hpred : ∀ i : Fin m, i.val + 1 = s.val → q i := by
    intro i hi
    rcases hstart with h0 | ⟨s', hs', hqs'⟩
    · omega
    · have : i = s' := Fin.ext (by omega)
      rwa [this]
  -- the interval `[s,e]` is a maximal zero run; `h` gives its attachment
  obtain ⟨i0, ⟨hi0ge, hi0le, hatt⟩, hi0uniq⟩ :=
    h s ⟨e, helt⟩ hege hezero hpred (fun i hi => hsucc i (by simpa using hi))
  have hi0le' : i0.val ≤ e := hi0le
  refine ⟨i0, ⟨hatt, hi0ge, fun k hk1 hk2 => hezero k hk1 (by omega)⟩, ?_⟩
  intro j ⟨hattj, hjge, hjzero⟩
  -- every `j` with the run-start property lies in `[s,e]`, hence equals `i0`
  have hle : j.val ≤ e := by
    by_contra hcon
    have hge : e + 1 ≤ j.val := by omega
    have hltm : e + 1 < m := by omega
    have hsle : s.val ≤ e + 1 := by omega
    exact hjzero ⟨e + 1, hltm⟩ hsle hge (hsucc ⟨e + 1, hltm⟩ rfl)
  exact hi0uniq j ⟨hjge, hle, hattj⟩

end Submission.Obl.extend_cert

open Submission.Obl.extend_cert

theorem Submission.extend_cert : ∀ (n : ℕ), 1 ≤ n → ∀ (S : Finset (Imo2022P6.Cell n)) (ord : List (Imo2022P6.Cell n)) (q1 : Fin n → Prop) (q2 : Fin (n + 1) → Prop), ((∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Imo2022P6.Adjacent c c') ∧ ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell n)) (c : Imo2022P6.Cell n), ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)) → (∀ (i j : Fin n), j.val = i.val + 1 → ¬(q1 i ∧ q1 j)) → (∀ (i : Fin n), q1 i → ∀ (j : Fin n), j.val = n - 1 → (i, j) ∉ S) → (∀ (a b : Fin n), a.val ≤ b.val → (∀ (i : Fin n), a.val ≤ i.val → i.val ≤ b.val → ¬ q1 i) → (∀ (i : Fin n), i.val + 1 = a.val → q1 i) → (∀ (i : Fin n), i.val = b.val + 1 → q1 i) → ∃! (i : Fin n), a.val ≤ i.val ∧ i.val ≤ b.val ∧ (∃ (j : Fin n), j.val = n - 1 ∧ (i, j) ∉ S)) → (∀ (i j : Fin (n + 1)), j.val = i.val + 1 → ¬(q2 i ∧ q2 j)) → (∀ (j : Fin (n + 1)), q2 j → ¬((∃ (i : Fin n), i.val = n - 1 ∧ ∃ (j' : Fin n), j'.val = j.val ∧ (i, j') ∈ S) ∨ (j.val = n ∧ ∃ (i : Fin n), i.val = n - 1 ∧ q1 i))) → (∀ (a b : Fin (n + 1)), a.val ≤ b.val → (∀ (j : Fin (n + 1)), a.val ≤ j.val → j.val ≤ b.val → ¬ q2 j) → (∀ (j : Fin (n + 1)), j.val + 1 = a.val → q2 j) → (∀ (j : Fin (n + 1)), j.val = b.val + 1 → q2 j) → ∃! (j : Fin (n + 1)), a.val ≤ j.val ∧ j.val ≤ b.val ∧ ¬((∃ (i : Fin n), i.val = n - 1 ∧ ∃ (j' : Fin n), j'.val = j.val ∧ (i, j') ∈ S) ∨ (j.val = n ∧ ∃ (i : Fin n), i.val = n - 1 ∧ q1 i))) → ∃ (S' : Finset (Imo2022P6.Cell (n + 1))) (ord' : List (Imo2022P6.Cell (n + 1))), ((∀ c, c ∈ S' → ∀ c', c' ∈ S' → ¬ Imo2022P6.Adjacent c c') ∧ ord'.Nodup ∧ (∀ c, c ∈ ord' ↔ c ∉ S') ∧ ord' ≠ [] ∧ (∀ (pre post : List (Imo2022P6.Cell (n + 1))) (c : Imo2022P6.Cell (n + 1)), ord' = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Imo2022P6.Adjacent c p)) ∧ (∀ (i j : Fin n), ((Fin.castSucc i, Fin.castSucc j) ∈ S' ↔ (i, j) ∈ S)) ∧ (∀ (i : Fin n), ((Fin.castSucc i, Fin.last n) ∈ S' ↔ q1 i)) ∧ (∀ (j : Fin (n + 1)), ((Fin.last n, j) ∈ S' ↔ q2 j)) := by
  intro n hn S ord q1 q2 hcert hC1 hC2 hC3 hD1 hD2 hD3
  classical
  -- the old last column index
  let j0 : Fin n := ⟨n - 1, by omega⟩
  have hj0 : j0.val = n - 1 := rfl
  -- Bool versions of the two patterns and of the old last column
  let p1 : Fin n → Bool := fun i => decide ((i, j0) ∈ S)
  let b1 : Fin n → Bool := fun i => decide (q1 i)
  have hp1 : ∀ i : Fin n, ((i, j0) ∈ S ↔ p1 i = true) := by intro i; simp [p1]
  have hp1f : ∀ i : Fin n, (p1 i = false ↔ ¬((i, j0) ∈ S)) := by intro i; simp [p1]
  have hb1 : ∀ i : Fin n, (b1 i = true ↔ q1 i) := by intro i; simp [b1]
  have hb1f : ∀ i : Fin n, (b1 i = false ↔ ¬ q1 i) := by intro i; simp [b1]
  -- the certificate in the form used by `extend_col`
  have hcert1 : (∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Nat.dist c.1 c'.1 + Nat.dist c.2 c'.2 = 1) ∧
      ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧
      (∀ (pre post : List (Fin n × Fin n)) (c : Fin n × Fin n),
        ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Nat.dist c.1 p.1 + Nat.dist c.2 p.2 = 1) :=
    ⟨hcert.1, hcert.2.1, hcert.2.2.1, hcert.2.2.2.1, hcert.2.2.2.2⟩
  -- the column hypotheses E1-E3 for `extend_col`
  have E1col : ∀ i j : Fin n, (i : ℕ) + 1 = (j : ℕ) → ¬(b1 i = true ∧ b1 j = true) := by
    intro i j hij h
    rw [hb1 i, hb1 j] at h
    exact hC1 i j (by omega) h
  have E2col : ∀ i : Fin n, b1 i = true → p1 i = false := by
    intro i hi
    rw [hp1f, hb1] at *
    exact hC2 i hi j0 hj0
  have E3col : ∀ s : Fin n, b1 s = false →
      (s.val = 0 ∨ ∃ s' : Fin n, s'.val + 1 = s.val ∧ b1 s' = true) →
      ∃! j : Fin n, p1 j = false ∧ s.val ≤ j.val ∧
        ∀ k : Fin n, s.val ≤ k.val → k.val ≤ j.val → b1 k = false := by
    intro s hs hstart
    have hs' : ¬ q1 s := (hb1f s).mp hs
    have hstart' : s.val = 0 ∨ ∃ s' : Fin n, s'.val + 1 = s.val ∧ q1 s' := by
      rcases hstart with h0 | ⟨s', hs', hq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨s', hs', (hb1 s').mp hq⟩
    refine (existsUnique_congr' (fun j => ?_)).mp
      (run_form_of_interval_form q1 (fun i => ∃ j : Fin n, j.val = n - 1 ∧ (i, j) ∉ S)
        hC3 s hs' hstart')
    constructor
    · rintro ⟨ha, hge, hz⟩
      refine ⟨(hp1f j).mpr ?_, hge, fun k hk1 hk2 => (hb1f k).mpr (hz k hk1 hk2)⟩
      rintro hmem
      obtain ⟨j', hj', hnot⟩ := ha
      have hje : j' = j0 := Fin.ext (by rw [hj', hj0])
      rw [hje] at hnot
      exact hnot hmem
    · rintro ⟨hp, hge, hz⟩
      refine ⟨⟨j0, hj0, ?_⟩, hge, fun k hk1 hk2 => (hb1f k).mp (hz k hk1 hk2)⟩
      intro hmem
      exact (hp1f j).mp hp hmem
  obtain ⟨S1, ord1, hcertS1, hold1, hcol1⟩ :=
    Submission.extend_col n n S ord p1 b1 j0
      (fun j => by have := j.isLt; omega) hp1 hcert1 E1col E2col E3col
  -- membership of the intermediate board's last row, in the form of `hD2`/`hD3`
  have hmem : ∀ j : Fin (n + 1), ((j0, j) ∈ S1 ↔
      ((∃ i : Fin n, i.val = n - 1 ∧ ∃ j' : Fin n, j'.val = j.val ∧ (i, j') ∈ S) ∨
        (j.val = n ∧ ∃ i : Fin n, i.val = n - 1 ∧ q1 i))) := by
    intro j
    rcases Nat.lt_or_ge j.val n with hlt | hge
    · have hj : j = Fin.castSucc ⟨j.val, hlt⟩ := Fin.ext rfl
      rw [hj, hold1 j0 ⟨j.val, hlt⟩]
      constructor
      · intro h
        exact Or.inl ⟨j0, hj0, ⟨j.val, hlt⟩, rfl, h⟩
      · rintro (⟨i, hi, j', hj', hS⟩ | ⟨hjn, i, hi, hq⟩)
        · have hi' : i = j0 := Fin.ext (by rw [hi, hj0])
          have hj' : j' = ⟨j.val, hlt⟩ := Fin.ext hj'
          rwa [hi', hj'] at hS
        · omega
    · have hjn : j.val = n := by omega
      have hj : j = Fin.last n := Fin.ext hjn
      rw [hj, hcol1 j0]
      constructor
      · intro h
        exact Or.inr ⟨by simp, j0, hj0, (hb1 j0).mp h⟩
      · rintro (⟨i, hi, j', hj', hS⟩ | ⟨_, i, hi, hq⟩)
        · omega
        · have hi' : i = j0 := Fin.ext (by rw [hi, hj0])
          rw [hi'] at hq
          exact (hb1 j0).mpr hq
  -- Bool versions of the new row pattern and of the intermediate last row
  let p2 : Fin (n + 1) → Bool := fun j => decide ((j0, j) ∈ S1)
  let b2 : Fin (n + 1) → Bool := fun j => decide (q2 j)
  have hp2 : ∀ j : Fin (n + 1), ((j0, j) ∈ S1 ↔ p2 j = true) := by intro j; simp [p2]
  have hp2f : ∀ j : Fin (n + 1), (p2 j = false ↔ ¬((j0, j) ∈ S1)) := by intro j; simp [p2]
  have hb2 : ∀ j : Fin (n + 1), (b2 j = true ↔ q2 j) := by intro j; simp [b2]
  have hb2f : ∀ j : Fin (n + 1), (b2 j = false ↔ ¬ q2 j) := by intro j; simp [b2]
  have E1row : ∀ i j : Fin (n + 1), (i : ℕ) + 1 = (j : ℕ) → ¬(b2 i = true ∧ b2 j = true) := by
    intro i j hij h
    rw [hb2 i, hb2 j] at h
    exact hD1 i j (by omega) h
  have E2row : ∀ j : Fin (n + 1), b2 j = true → p2 j = false := by
    intro j hj
    have hq2 : q2 j := (hb2 j).mp hj
    rw [hp2f]
    intro hmem1
    exact hD2 j hq2 ((hmem j).mp hmem1)
  have E3row : ∀ s : Fin (n + 1), b2 s = false →
      (s.val = 0 ∨ ∃ s' : Fin (n + 1), s'.val + 1 = s.val ∧ b2 s' = true) →
      ∃! j : Fin (n + 1), p2 j = false ∧ s.val ≤ j.val ∧
        ∀ k : Fin (n + 1), s.val ≤ k.val → k.val ≤ j.val → b2 k = false := by
    intro s hs hstart
    have hs' : ¬ q2 s := (hb2f s).mp hs
    have hstart' : s.val = 0 ∨ ∃ s' : Fin (n + 1), s'.val + 1 = s.val ∧ q2 s' := by
      rcases hstart with h0 | ⟨s', hs', hq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨s', hs', (hb2 s').mp hq⟩
    refine (existsUnique_congr' (fun j => ?_)).mp
      (run_form_of_interval_form q2 (fun j => ¬((∃ i : Fin n, i.val = n - 1 ∧
          ∃ j' : Fin n, j'.val = j.val ∧ (i, j') ∈ S) ∨
          (j.val = n ∧ ∃ i : Fin n, i.val = n - 1 ∧ q1 i))) hD3 s hs' hstart')
    constructor
    · rintro ⟨ha, hge, hz⟩
      refine ⟨(hp2f j).mpr ?_, hge, fun k hk1 hk2 => (hb2f k).mpr (hz k hk1 hk2)⟩
      rintro hmem1
      exact ha ((hmem j).mp hmem1)
    · rintro ⟨hp, hge, hz⟩
      refine ⟨?_, hge, fun k hk1 hk2 => (hb2f k).mp (hz k hk1 hk2)⟩
      intro hd
      exact (hp2f j).mp hp ((hmem j).mpr hd)
  obtain ⟨S2, ord2, hcertS2, hold2, hrow2⟩ :=
    Submission.extend_row n (n + 1) S1 ord1 p2 b2 j0
      (fun i => by have := i.isLt; omega) hp2 hcertS1 E1row E2row E3row
  refine ⟨S2, ord2, hcertS2, ?_, ?_, ?_⟩
  · intro i j
    rw [hold2 i (Fin.castSucc j), hold1 i j]
  · intro i
    rw [hold2 i (Fin.last n), hcol1 i]
    exact hb1 i
  · intro j
    rw [hrow2 j]
    exact hb2 j
