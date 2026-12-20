import ChallengeDeps

/-!
# IMO 2025 Problem 5: the structure of plays

We set up an abstract description of a play of the inequalaty game: a rule
`f : (k : ℕ) → (Fin k → ℝ) → ℝ` assigns to a prefix of length `k` the `k`-th move.
`mkPlay f k` is the resulting prefix of length `k`, `seqMove f k` the `k`-th move,
`P f k` and `Q f k` the sum and the sum of squares of the first `k` moves.

The main results are `validSeq_mkPlay_iff` (validity of a prefix is validity of each
move against its constraint) and `wins_mkPlay_iff` (a player wins iff the first
invalid move belongs to the opponent).
-/

open Imo2025P5
open scoped BigOperators

namespace Submission.Obl.Root

/-- The prefix of length `k` of the play of the rule `f`. -/
noncomputable def mkPlay (f : (k : ℕ) → (Fin k → ℝ) → ℝ) : (k : ℕ) → Fin k → ℝ
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (mkPlay f k) (f k (mkPlay f k))

/-- The `k`-th move of the play of the rule `f`. -/
noncomputable def seqMove (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (k : ℕ) : ℝ := f k (mkPlay f k)

lemma mkPlay_succ (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (k : ℕ) :
    mkPlay f (k + 1) = Fin.snoc (mkPlay f k) (seqMove f k) := rfl

lemma mkPlay_last (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (k : ℕ) :
    (mkPlay f (k + 1)) (Fin.last k) = seqMove f k := by
  simp [mkPlay, seqMove]

lemma mkPlay_castSucc (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (k : ℕ) (i : Fin k) :
    (mkPlay f (k + 1)) i.castSucc = mkPlay f k i := by
  simp [mkPlay]

/-- The prefixes of a play are compatible. -/
lemma mkPlay_take (f : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    ∀ k m (h : k ≤ m), Fin.take k h (mkPlay f m) = mkPlay f k := by
  intro k m
  induction m with
  | zero =>
    intro h
    interval_cases k
    ext i; exact Fin.elim0 i
  | succ m ih =>
    intro h
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [Fin.take_eq_self]
    · have hle : k ≤ m := Nat.lt_succ_iff.mp hlt
      ext i
      rw [Fin.take_apply]
      have hcast : Fin.castLE h i = (Fin.castLE hle i).castSucc := Fin.ext rfl
      rw [mkPlay_succ, hcast, Fin.snoc_castSucc]
      exact congrFun (ih hle) i

/-- The `i`-th entry of a prefix is the `i`-th move. -/
lemma mkPlay_val (f : (k : ℕ) → (Fin k → ℝ) → ℝ) {n : ℕ} (i : Fin n) :
    mkPlay f n i = seqMove f i := by
  have h := congrFun (mkPlay_take f ((i:ℕ)+1) n (Nat.succ_le_of_lt i.isLt)) (Fin.last i)
  rw [Fin.take_apply] at h
  have hcast : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i) = i := Fin.ext rfl
  rw [hcast] at h
  rw [mkPlay_last] at h
  exact h

lemma Iic_eq_image_univ {n : ℕ} (i : Fin n) :
    (Finset.Iic i : Finset (Fin n)) = Finset.univ.image (Fin.castLE (Nat.succ_le_of_lt i.isLt)) := by
  ext j
  simp only [Finset.mem_Iic, Finset.mem_image, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
  constructor
  · intro h; exact ⟨⟨j.val, Nat.lt_succ_of_le h⟩, Fin.ext rfl⟩
  · rintro ⟨k, rfl⟩; exact Nat.lt_succ_iff.mp k.isLt

lemma sum_Iic_eq_sum_univ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ j ≤ i, x j) = ∑ j : Fin ((i:ℕ)+1), x (Fin.castLE (Nat.succ_le_of_lt i.isLt) j) := by
  conv_lhs => rw [Iic_eq_image_univ i]
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact Fin.castLE_injective _ hab

/-- Sum of the first `n` moves. -/
noncomputable def P (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, mkPlay f n i

/-- Sum of squares of the first `n` moves. -/
noncomputable def Q (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (n : ℕ) : ℝ :=
  ∑ i : Fin n, (mkPlay f n i)^2

lemma P_succ (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (n : ℕ) :
    P f (n+1) = P f n + seqMove f n := by
  simp only [P, Fin.sum_univ_castSucc, mkPlay_castSucc, mkPlay_last]

lemma Q_succ (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (n : ℕ) :
    Q f (n+1) = Q f n + (seqMove f n)^2 := by
  simp only [Q, Fin.sum_univ_castSucc, mkPlay_castSucc, mkPlay_last]

lemma sum_Iic_mkPlay (f : (k : ℕ) → (Fin k → ℝ) → ℝ) {n : ℕ} (i : Fin n) :
    (∑ j ≤ i, mkPlay f n j) = P f ((i:ℕ)+1) := by
  rw [sum_Iic_eq_sum_univ]
  simp only [P]
  congr 1
  ext j
  have h := congrFun (mkPlay_take f ((i:ℕ)+1) n (Nat.succ_le_of_lt i.isLt)) j
  rw [Fin.take_apply] at h
  exact h

lemma sum_sq_Iic_mkPlay (f : (k : ℕ) → (Fin k → ℝ) → ℝ) {n : ℕ} (i : Fin n) :
    (∑ j ≤ i, (mkPlay f n j)^2) = Q f ((i:ℕ)+1) := by
  rw [sum_Iic_eq_sum_univ]
  simp only [Q]
  congr 1
  ext j
  have h := congrFun (mkPlay_take f ((i:ℕ)+1) n (Nat.succ_le_of_lt i.isLt)) j
  rw [Fin.take_apply] at h
  rw [h]

/-- The `j`-th move of the play is allowed. -/
def Good (c : ℝ) (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (j : ℕ) : Prop :=
  0 ≤ seqMove f j ∧ (Even j → P f (j+1) ≤ c * (j+1)) ∧ (Odd j → Q f (j+1) ≤ (j+1))

/-- A prefix is valid iff each of its moves is allowed. -/
lemma validSeq_mkPlay_iff (c : ℝ) (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (n : ℕ) :
    ValidSeq c (mkPlay f n) ↔ ∀ j < n, Good c f j := by
  constructor
  · rintro ⟨h1, h2, h3⟩ j hj
    refine ⟨?_, ?_, ?_⟩
    · rw [← mkPlay_val f (⟨j, hj⟩ : Fin n)]; exact h1 _
    · intro hev
      have := h2 ⟨j, hj⟩ hev
      rwa [sum_Iic_mkPlay] at this
    · intro hod
      have := h3 ⟨j, hj⟩ hod
      rwa [sum_sq_Iic_mkPlay] at this
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [mkPlay_val f i]
      exact (h i.val i.isLt).1
    · intro i hev
      rw [sum_Iic_mkPlay]
      exact (h i.val i.isLt).2.1 hev
    · intro i hod
      rw [sum_sq_Iic_mkPlay]
      exact (h i.val i.isLt).2.2 hod

/-- `i` is the first move of the play that is not allowed. -/
def FirstBad (c : ℝ) (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (i : ℕ) : Prop :=
  ¬ Good c f i ∧ ∀ j < i, Good c f j

lemma isLeast_iff_lt {α : Type*} [LinearOrder α] (s : Set α) (a : α) :
    IsLeast s a ↔ a ∈ s ∧ ∀ b, b < a → b ∉ s := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun b hb hbs => not_le.mpr hb (h2 hbs)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro b hb
    by_contra h
    exact h2 b (lt_of_not_ge h) hb

lemma wins_mkPlay_iff (c : ℝ) (p : ℕ) (f : (k : ℕ) → (Fin k → ℝ) → ℝ) (n : ℕ) :
    Wins c p (mkPlay f n) ↔
      ∃ i, i < n ∧ i % 2 ≠ p ∧ ¬ Good c f i ∧ ∀ j < i, Good c f j := by
  unfold Wins
  constructor
  · rintro ⟨i, hpar, hleast⟩
    rw [isLeast_iff_lt] at hleast
    obtain ⟨hbad, hlt⟩ := hleast
    simp only [Set.mem_ofPred_eq] at hbad hlt
    rw [mkPlay_take, validSeq_mkPlay_iff] at hbad
    refine ⟨i.val, i.isLt, hpar, ?_, ?_⟩
    · intro hg
      exact hbad fun k hk => by
        rcases Nat.lt_or_ge k i.val with h | h
        · have hkn : k < n := Nat.lt_trans h i.isLt
          have hlti : (⟨k, hkn⟩ : Fin n) < i := h
          have hh := hlt ⟨k, hkn⟩ hlti
          simp only [Set.mem_ofPred_eq, not_not] at hh
          rw [mkPlay_take, validSeq_mkPlay_iff] at hh
          exact hh k (Nat.lt_succ_self k)
        · have : k = i.val := by omega
          rw [this]; exact hg
    · intro j hj
      have hjn : j < n := Nat.lt_trans hj i.isLt
      have hlti : (⟨j, hjn⟩ : Fin n) < i := hj
      have hh := hlt ⟨j, hjn⟩ hlti
      simp only [Set.mem_ofPred_eq, not_not] at hh
      rw [mkPlay_take, validSeq_mkPlay_iff] at hh
      exact hh j (Nat.lt_succ_self j)
  · rintro ⟨i, hin, hpar, hbad, hgood⟩
    refine ⟨⟨i, hin⟩, hpar, ?_⟩
    rw [isLeast_iff_lt]
    constructor
    · simp only [Set.mem_ofPred_eq]
      rw [mkPlay_take, validSeq_mkPlay_iff]
      intro hall
      exact hbad (hall i (Nat.lt_succ_self i))
    · intro b hb hbs
      have hbv : b.val < i := hb
      simp only [Set.mem_ofPred_eq] at hbs
      rw [mkPlay_take, validSeq_mkPlay_iff] at hbs
      exact hbs (fun k hk => hgood k (by omega))

end Submission.Obl.Root
