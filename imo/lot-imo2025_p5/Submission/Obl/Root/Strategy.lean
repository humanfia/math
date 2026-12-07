import Submission.Obl.Root.Game

/-!
# IMO 2025 Problem 5: the strategies and the four implications

We package the moves of the two players as `Strategy`s and transfer the results about
abstract plays (`Game.lean`) to the game.
-/

open Imo2025P5
open scoped BigOperators

namespace Submission.Obl.Root

/-- Bazza's rule: answer the preceding move `a` by `√(2 - a²)`. -/
noncomputable def bazzaRule (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  if h : 0 < k then Real.sqrt (2 - (x ⟨k-1, Nat.sub_lt h Nat.zero_lt_one⟩)^2) else 0

/-- Bazza's saturating strategy. -/
noncomputable def bazzaStrategy : Strategy := fun {k} x => bazzaRule k x

/-- Alice's greedy strategy. -/
noncomputable def aliceStrategy (c : ℝ) : Strategy := fun {k} x => aliceRule c k x

/-- The play of a strategy against a move rule. -/
lemma play_eq_mkPlay_gen (s : Strategy) (p : ℕ) (opp : ℕ → ℝ)
    (f : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (h1 : ∀ k x, k % 2 = p → f k x = s x)
    (h2 : ∀ k, k % 2 ≠ p → f k (mkPlay f k) = opp k) :
    ∀ k, s.play p opp k = mkPlay f k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Strategy.play, mkPlay_succ, ih]
    congr 1
    by_cases hk : k % 2 = p
    · rw [if_pos hk]
      exact (h1 k (mkPlay f k) hk).symm
    · rw [if_neg hk]
      exact (h2 k hk).symm

/-- The saturation hypothesis for Bazza's rule. -/
lemma bazza_sat (f : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (hf : ∀ k x, k % 2 = 1 → f k x = bazzaRule k x) :
    ∀ j : ℕ, seqMove f (2*j+1) = Real.sqrt (2 - (seqMove f (2*j))^2) := by
  intro j
  have hmod : (2*j+1) % 2 = 1 := by omega
  have hsub : 2*j+1-1 = 2*j := by omega
  have hpos : 0 < 2*j+1 := by omega
  have step : seqMove f (2*j+1) = bazzaRule (2*j+1) (mkPlay f (2*j+1)) := by
    simp only [seqMove]
    exact hf (2*j+1) (mkPlay f (2*j+1)) hmod
  rw [step]
  simp only [bazzaRule, dif_pos hpos, hsub]
  have hlast : mkPlay f (2*j+1) ⟨2*j, by omega⟩ = seqMove f (2*j) := by
    have h := mkPlay_last f (2*j)
    convert h using 2
    exact Fin.ext rfl
  rw [hlast]


/-- The mirroring rule for the critical value. -/
noncomputable def mirrorRule (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  if h : 0 < k then Real.sqrt 2 - x ⟨k-1, Nat.sub_lt h Nat.zero_lt_one⟩ else 0

/-- The mirroring hypothesis. -/
lemma mirror_hyp (f : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (hf : ∀ k x, k % 2 = 1 → f k x = mirrorRule k x) :
    ∀ j : ℕ, seqMove f (2*j+1) = Real.sqrt 2 - seqMove f (2*j) := by
  intro j
  have hmod : (2*j+1) % 2 = 1 := by omega
  have hsub : 2*j+1-1 = 2*j := by omega
  have hpos : 0 < 2*j+1 := by omega
  have step : seqMove f (2*j+1) = mirrorRule (2*j+1) (mkPlay f (2*j+1)) := by
    simp only [seqMove]
    exact hf (2*j+1) (mkPlay f (2*j+1)) hmod
  rw [step]
  simp only [mirrorRule, dif_pos hpos, hsub]
  have hlast : mkPlay f (2*j+1) ⟨2*j, by omega⟩ = seqMove f (2*j) := by
    have h := mkPlay_last f (2*j)
    convert h using 2
    exact Fin.ext rfl
  rw [hlast]

/-- If every first invalid move has parity `p`, then the player of parity `p` never wins. -/
lemma no_wins_of_firstBad (c : ℝ) (p : ℕ) (f : (k : ℕ) → (Fin k → ℝ) → ℝ)
    (hpar : ∀ i, FirstBad c f i → i % 2 = p) :
    ∀ k, ¬ Wins c p (mkPlay f k) := by
  intro k hk
  rw [wins_mkPlay_iff] at hk
  obtain ⟨i, -, hne, hbad, hprev⟩ := hk
  exact hne (hpar i ⟨hbad, hprev⟩)

/-- Parity helpers. -/
lemma even_mod (i : ℕ) (h : Even i) : i % 2 = 0 := by obtain ⟨r, hr⟩ := h; omega
lemma odd_mod (i : ℕ) (h : Odd i) : i % 2 = 1 := by obtain ⟨r, hr⟩ := h; omega

/-- Alice wins when `c > √2/2`. -/
lemma alice_winning_exists (c : ℝ) (hc : Real.sqrt 2 / 2 < c) :
    ∃ s : Strategy, s.Winning c 0 := by
  refine ⟨aliceStrategy c, ?_⟩
  intro opp
  set f : (k : ℕ) → (Fin k → ℝ) → ℝ :=
    fun k x => if k % 2 = 0 then aliceStrategy c x else opp k with hf
  have h1 : ∀ k x, k % 2 = 0 → f k x = aliceStrategy c x := by
    intro k x hk; simp only [hf]; rw [if_pos hk]
  have h2 : ∀ k, k % 2 ≠ 0 → f k (mkPlay f k) = opp k := by
    intro k hk; simp only [hf]; rw [if_neg hk]
  have hplay : ∀ k, (aliceStrategy c).play 0 opp k = mkPlay f k :=
    play_eq_mkPlay_gen _ _ _ _ h1 h2
  have hrule : ∀ j : ℕ, seqMove f (2*j) =
      (if (c*(2*(j:ℝ)+1) - P f (2*j))^2 > (2*(j:ℝ)+2) - Q f (2*j)
       then c*(2*(j:ℝ)+1) - P f (2*j) else 0) := by
    intro j
    have hmod : (2*j) % 2 = 0 := by omega
    have step : seqMove f (2*j) = aliceStrategy c (mkPlay f (2*j)) := by
      simp only [seqMove]
      exact h1 (2*j) (mkPlay f (2*j)) hmod
    rw [step]
    exact aliceRule_even c f j
  obtain ⟨i, hFB, hodd⟩ := alice_dump c hc f hrule
  refine ⟨i+1, ?_⟩
  rw [hplay (i+1), wins_mkPlay_iff]
  refine ⟨i, Nat.lt_succ_self i, ?_, hFB.1, hFB.2⟩
  rw [odd_mod i hodd]
  norm_num

/-- Bazza wins when `c < √2/2`. -/
lemma bazza_winning_exists (c : ℝ) (hc : c < Real.sqrt 2 / 2) :
    ∃ s : Strategy, s.Winning c 1 := by
  refine ⟨bazzaStrategy, ?_⟩
  intro opp
  set f : (k : ℕ) → (Fin k → ℝ) → ℝ :=
    fun k x => if k % 2 = 1 then bazzaStrategy x else opp k with hf
  have h1 : ∀ k x, k % 2 = 1 → f k x = bazzaStrategy x := by
    intro k x hk; simp only [hf]; rw [if_pos hk]
  have h2 : ∀ k, k % 2 ≠ 1 → f k (mkPlay f k) = opp k := by
    intro k hk; simp only [hf]; rw [if_neg hk]
  have hplay : ∀ k, bazzaStrategy.play 1 opp k = mkPlay f k :=
    play_eq_mkPlay_gen _ _ _ _ h1 h2
  have hsat : ∀ j : ℕ, seqMove f (2*j+1) = Real.sqrt (2 - (seqMove f (2*j))^2) := by
    apply bazza_sat
    intro k x hk
    simp only [hf]
    rw [if_pos hk]
    rfl
  obtain ⟨i, hFB, heven⟩ := bazza_saturation c hc f hsat
  refine ⟨i+1, ?_⟩
  rw [hplay (i+1), wins_mkPlay_iff]
  refine ⟨i, Nat.lt_succ_self i, ?_, hFB.1, hFB.2⟩
  rw [even_mod i heven]
  norm_num

/-- Below the critical value Alice has no winning strategy: Bazza saturates. -/
lemma alice_no_winning_of_lt (c : ℝ) (hc : c < Real.sqrt 2 / 2) :
    ¬ ∃ s : Strategy, s.Winning c 0 := by
  rintro ⟨s, hs⟩
  set f : (k : ℕ) → (Fin k → ℝ) → ℝ :=
    fun k x => if k % 2 = 0 then s x else bazzaRule k x with hf
  set opp : ℕ → ℝ := fun k => if k % 2 = 0 then 0 else seqMove f k with hopp
  have h1 : ∀ k x, k % 2 = 0 → f k x = s x := by
    intro k x hk; simp only [hf]; rw [if_pos hk]
  have h2 : ∀ k, k % 2 ≠ 0 → f k (mkPlay f k) = opp k := by
    intro k hk
    have ho : opp k = seqMove f k := by
      show (if k % 2 = 0 then 0 else seqMove f k) = seqMove f k
      rw [if_neg hk]
    rw [ho]
    rfl
  have hplay : ∀ k, s.play 0 opp k = mkPlay f k := play_eq_mkPlay_gen _ _ _ _ h1 h2
  have hsat : ∀ j : ℕ, seqMove f (2*j+1) = Real.sqrt (2 - (seqMove f (2*j))^2) := by
    apply bazza_sat
    intro k x hk
    simp only [hf]
    rw [if_neg (by omega : ¬ k % 2 = 0)]
  obtain ⟨i, hFB, heven⟩ := bazza_saturation c hc f hsat
  have hpar : ∀ i', FirstBad c f i' → i' % 2 = 0 := by
    intro i' hi
    rw [firstBad_unique hi hFB]
    exact even_mod i heven
  obtain ⟨k, hk⟩ := hs opp
  rw [hplay k] at hk
  exact no_wins_of_firstBad c 0 f hpar k hk

/-- At the critical value Alice has no winning strategy: Bazza mirrors. -/
lemma alice_no_winning_at (c : ℝ) (hc : c = Real.sqrt 2 / 2) :
    ¬ ∃ s : Strategy, s.Winning c 0 := by
  subst hc
  rintro ⟨s, hs⟩
  set f : (k : ℕ) → (Fin k → ℝ) → ℝ :=
    fun k x => if k % 2 = 0 then s x else mirrorRule k x with hf
  set opp : ℕ → ℝ := fun k => if k % 2 = 0 then 0 else seqMove f k with hopp
  have h1 : ∀ k x, k % 2 = 0 → f k x = s x := by
    intro k x hk; simp only [hf]; rw [if_pos hk]
  have h2 : ∀ k, k % 2 ≠ 0 → f k (mkPlay f k) = opp k := by
    intro k hk
    have ho : opp k = seqMove f k := by
      show (if k % 2 = 0 then 0 else seqMove f k) = seqMove f k
      rw [if_neg hk]
    rw [ho]
    rfl
  have hplay : ∀ k, s.play 0 opp k = mkPlay f k := play_eq_mkPlay_gen _ _ _ _ h1 h2
  have hM : ∀ j : ℕ, seqMove f (2*j+1) = Real.sqrt 2 - seqMove f (2*j) := by
    apply mirror_hyp
    intro k x hk
    simp only [hf]
    rw [if_neg (by omega : ¬ k % 2 = 0)]
  have hpar : ∀ i', FirstBad (Real.sqrt 2 / 2) f i' → i' % 2 = 0 := by
    intro i' hi
    exact even_mod i' (mirror_no_odd f hM i' hi)
  obtain ⟨k, hk⟩ := hs opp
  rw [hplay k] at hk
  exact no_wins_of_firstBad (Real.sqrt 2 / 2) 0 f hpar k hk

/-- At and above the critical value Bazza has no winning strategy: Alice plays zero. -/
lemma bazza_no_winning (c : ℝ) (hc : Real.sqrt 2 / 2 ≤ c) :
    ¬ ∃ s : Strategy, s.Winning c 1 := by
  rintro ⟨s, hs⟩
  set f : (k : ℕ) → (Fin k → ℝ) → ℝ :=
    fun k x => if k % 2 = 0 then 0 else s x with hf
  set opp : ℕ → ℝ := fun k => if k % 2 = 0 then 0 else seqMove f k with hopp
  have h1 : ∀ k x, k % 2 = 1 → f k x = s x := by
    intro k x hk; simp only [hf]; rw [if_neg (by omega : ¬ k % 2 = 0)]
  have h2 : ∀ k, k % 2 ≠ 1 → f k (mkPlay f k) = opp k := by
    intro k hk
    have hk0 : k % 2 = 0 := by omega
    show (if k % 2 = 0 then (0:ℝ) else s (mkPlay f k)) = opp k
    rw [if_pos hk0]
    show (0:ℝ) = opp k
    rw [show opp k = (if k % 2 = 0 then (0:ℝ) else seqMove f k) from rfl, if_pos hk0]
  have hplay : ∀ k, s.play 1 opp k = mkPlay f k := play_eq_mkPlay_gen _ _ _ _ h1 h2
  have hzero : ∀ j : ℕ, seqMove f (2*j) = 0 := by
    intro j
    have hmod : (2*j) % 2 = 0 := by omega
    simp only [seqMove, hf]
    rw [if_pos hmod]
  have hpar : ∀ i', FirstBad c f i' → i' % 2 = 1 := by
    intro i' hi
    exact odd_mod i' (zero_no_even c hc f hzero i' hi)
  obtain ⟨k, hk⟩ := hs opp
  rw [hplay k] at hk
  exact no_wins_of_firstBad c 1 f hpar k hk

end Submission.Obl.Root
