import Mathlib
import ChallengeDeps
import Submission.Obl.p1__move_prod_drop
import Submission.Obl.p1__move_large_count
import Submission.Obl.p1__exp_gcd_invariant
set_option linter.unusedVariables false

/- Glue for the root obligation (IMO 2026 Problem 1).

   The three frozen holes are proved from the children of the (revised)
   split of root — `Submission.p1.move_prod_drop` (o001),
   `Submission.p1.move_large_count` (o002) and
   `Submission.p1.exp_gcd_invariant` (o004), all accepted and imported from
   lib — together with the local lemmas below.  The reachability fact
   `reach_has_large` (o003, a child of the first split) was judged small by
   the review and is now proved here as a private lemma of the glue, with
   the same statement.  See the prose proof in `.hmz/lot/outbox/PROOF.md`
   for the overall argument. -/

open _root_.IMO2026P1

/-- Number of entries of a board that are `> 1` (the quantity appearing in
    `IsTerminal` and `HasUniqueLarge`). -/
def largeCount (B : Board) : ℕ := (B.filter (fun a => 1 < a)).card

/-- Rank used for termination: on a move the product drops by a factor
    `gcd m n ≥ 1`, and the large count drops by `1` exactly when that factor is
    `1`, so `2 * P(B) + L(B)` strictly decreases. -/
def rank (B : Board) : ℕ := 2 * B.prod + largeCount B

/-- For each `p`, the gcd of the multiset of `p`-valuations of the entries. -/
def expGcd (p : ℕ) (B : Board) : ℕ := (B.map (fun a => a.factorization p)).gcd

/-- (Child o003 of the first split, now a lemma of the glue.)  Every board
    reachable from an initial board has at least one entry `> 1`: the initial
    board has 2026 such entries, and a single move leaves at least one
    (`p1.move_large_count`), iterated along the play. -/
private theorem reach_has_large (B₀ B' : Board) (hB₀ : IsInitial B₀)
    (hreach : Reachable B₀ B') : 1 ≤ largeCount B' := by
  induction hreach with
  | refl =>
      rw [largeCount,
          (Multiset.filter_eq_self (s := B₀)).mpr (fun a ha => hB₀.2 a ha),
          hB₀.1]
      norm_num
  | tail _ hmove =>
      exact (Submission.p1.move_large_count _ _ hmove).1

/-- A multiset all of whose entries are `≥ 1` has product `≥ 1`. -/
private theorem prod_ge_one {B : Board} (hB : ∀ a ∈ B, 1 ≤ a) : 1 ≤ B.prod := by
  exact Nat.succ_le_of_lt (Multiset.prod_pos fun a ha =>
    lt_of_lt_of_le Nat.zero_lt_one (hB a ha))

/-- `largeCount` of a cons: the head contributes `1` iff it is `> 1`. -/
private theorem largeCount_cons (a : ℕ) (s : Board) :
    largeCount (a ::ₘ s) = largeCount s + (if 1 < a then 1 else 0) := by
  by_cases ha : 1 < a
  · rw [largeCount, largeCount, Multiset.filter_cons_of_pos (s := s) ha,
      Multiset.card_cons a (s.filter (fun x => 1 < x)), if_pos ha]
  · rw [largeCount, largeCount, Multiset.filter_cons_of_neg (s := s) ha,
      if_neg ha, Nat.add_zero]

/-- `gcd m n` is positive when `m` is (it is `0` only if both arguments are). -/
private theorem gcd_pos_of_pos (m n : ℕ) (hm : 0 < m) : 0 < Nat.gcd m n := by
  by_contra h
  have h0 : Nat.gcd m n = 0 := by omega
  have hm0 : m = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
  rw [hm0] at hm
  exact (Nat.not_lt.mpr (Nat.le_refl 0)) hm

/-- The rank strictly decreases on a single move, provided the source board has
    all entries `≥ 1` (so that its product is `≥ 1`). -/
private theorem rank_decreases (B B' : Board) (hB : Move B B') (hBpos : ∀ a ∈ B, 1 ≤ a) :
    rank B' < rank B := by
  obtain ⟨m, n, s, hm, hn, rB, rB'⟩ := hB
  have hprod : B.prod = B'.prod * Nat.gcd m n :=
    Submission.p1.move_prod_drop B B' m n s hm hn rB rB'
  have hlc := Submission.p1.move_large_count B B' ⟨m, n, s, hm, hn, rB, rB'⟩
  by_cases hg2 : 2 ≤ Nat.gcd m n
  · have h2prod : 2 * B'.prod ≤ B.prod := by
      calc 2 * B'.prod = B'.prod * 2 := Nat.mul_comm 2 B'.prod
        _ ≤ B'.prod * Nat.gcd m n := Nat.mul_le_mul_left B'.prod hg2
        _ = B.prod := hprod.symm
    have h1 : 1 ≤ B.prod := prod_ge_one hBpos
    calc rank B' = 2 * B'.prod + largeCount B' := rfl
      _ ≤ B.prod + largeCount B' := Nat.add_le_add_right h2prod (largeCount B')
      _ ≤ B.prod + largeCount B := Nat.add_le_add_left hlc.2 B.prod
      _ < 2 * B.prod + largeCount B := by
          rw [Nat.two_mul (B.prod)]
          exact Nat.add_lt_add_right
              (Nat.lt_add_of_pos_right (lt_of_lt_of_le Nat.zero_lt_one h1)) (largeCount B)
      _ = rank B := rfl
  · have hg1 : Nat.gcd m n = 1 := by
      have hg0 : 0 < Nat.gcd m n :=
        gcd_pos_of_pos m n (lt_of_lt_of_le Nat.zero_lt_one hm.le)
      have hlt2 : Nat.gcd m n < 2 := by omega
      omega
    -- the new pair is `{1, lcm m n}` and has exactly one entry `> 1`
    have hlcm : 1 < Nat.lcm m n := by
      have hml : m ∣ Nat.lcm m n := Nat.dvd_lcm_left m n
      have hlcm0 : 0 < Nat.lcm m n :=
        Nat.lcm_pos (lt_of_lt_of_le Nat.zero_lt_one hm.le)
                   (lt_of_lt_of_le Nat.zero_lt_one hn.le)
      exact lt_of_lt_of_le hm (Nat.le_of_dvd hlcm0 hml)
    have hL : largeCount B' < largeCount B := by
      have hLB : largeCount B = largeCount s + 2 := by
        rw [rB]
        simp only [largeCount_cons, if_pos hm, if_pos hn]
      have hLB' : largeCount B' = largeCount s + 1 := by
        rw [rB', hg1, Nat.div_one]
        simp only [largeCount_cons, if_neg (Nat.lt_irrefl 1), if_pos hlcm, Nat.add_zero]
      omega
    have hbprod : B'.prod = B.prod := by
      rw [hprod, hg1, Nat.mul_one (B'.prod)]
    calc rank B' = 2 * B'.prod + largeCount B' := rfl
      _ = 2 * B.prod + largeCount B' := by rw [hbprod]
      _ < 2 * B.prod + largeCount B := Nat.add_lt_add_left hL (2 * B.prod)
      _ = rank B := rfl

/-- If `M` is the unique entry `> 1` of `B`, then for each `p` the
    `expGcd` of `B` is the `p`-valuation of `M`. -/
private theorem unique_large_expGcd {B : Board} (M : ℕ) (hmem : M ∈ B)
    (hun : ∀ a, 1 < a → a ∈ B → a = M) (p : ℕ) : expGcd p B = M.factorization p := by
  let f : ℕ → ℕ := fun a => a.factorization p
  -- every value `f a` for `a ∈ B` is either `0` or `f M`
  have hall : ∀ a ∈ B, f a = 0 ∨ f a = f M := by
    intro a ha
    by_cases hl : 1 < a
    · have haM : a = M := hun a hl ha
      subst haM
      exact Or.inr rfl
    · have ha01' : a = 0 ∨ a = 1 := by omega
      rcases ha01' with (rfl | rfl)
      · exact Or.inl (by simp only [f, Nat.factorization_zero, Finsupp.zero_apply])
      · exact Or.inl (by simp only [f, Nat.factorization_one, Finsupp.zero_apply])
  -- `M.factorization p` divides the gcd (every entry is `0` or a multiple of it),
  -- and the gcd divides it (it is one of the entries)
  have hdv : M.factorization p ∣ (B.map f).gcd :=
    Multiset.dvd_gcd.mpr fun x hx => by
      obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.1 hx
      rcases hall b hb with (h0 | hfbm)
      · rw [← hfb, h0]
        exact Nat.dvd_zero _
      · rw [← hfb, hfbm]
  have hgdv : (B.map f).gcd ∣ M.factorization p :=
    Multiset.gcd_dvd (Multiset.mem_map_of_mem f hmem)
  exact Nat.dvd_antisymm hgdv hdv

/-- The `expGcd` is unchanged along reachability: the child invariance,
    iterated along the moves of the play. -/
private theorem expGcd_reachable {B₀ B₁ : Board} (h : Reachable B₀ B₁) (p : ℕ) :
    expGcd p B₁ = expGcd p B₀ := by
  induction h with
  | refl => rfl
  | tail _ hmove ih =>
    have hstep := Submission.p1.exp_gcd_invariant p _ _ hmove
    exact hstep.symm.trans ih

namespace Submission.IMO2026P1

open _root_.IMO2026P1

theorem statement_a_termination (B₀ : Board) (hB₀ : IsInitial B₀) :
    ¬ ∃ f : ℕ → Board, f 0 = B₀ ∧ ∀ k, Move (f k) (f (k + 1)) := by
  rintro ⟨f, hf0, hmove⟩
  -- (i) every entry of every board in the play stays `≥ 1`
  have hpos : ∀ k, ∀ a ∈ f k, 1 ≤ a := by
    intro k
    induction k with
    | zero =>
        intro a ha
        rw [hf0] at ha
        exact (hB₀.2 a ha).le
    | succ k ih =>
        obtain ⟨m, n, s, hm, hn, rB, rB'⟩ := hmove k
        intro a ha
        rw [rB'] at ha
        rcases Multiset.mem_cons.1 ha with (rfl | ha)
        · -- a = gcd m n
          exact Nat.succ_le_of_lt (gcd_pos_of_pos m n
              (lt_of_lt_of_le Nat.zero_lt_one hm.le))
        · rcases Multiset.mem_cons.1 ha with (rfl | ha)
          · -- a = lcm m n / gcd m n
            have hgl : Nat.gcd m n ∣ Nat.lcm m n :=
              (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)
            have hlcm0 : 0 < Nat.lcm m n :=
              Nat.lcm_pos (lt_of_lt_of_le Nat.zero_lt_one hm.le)
                         (lt_of_lt_of_le Nat.zero_lt_one hn.le)
            have hg0 : 0 < Nat.gcd m n :=
              gcd_pos_of_pos m n (lt_of_lt_of_le Nat.zero_lt_one hm.le)
            rw [Nat.le_div_iff_mul_le hg0, Nat.one_mul (Nat.gcd m n)]
            exact Nat.le_of_dvd hlcm0 hgl
          · -- a ∈ s
            exact ih a (rB.symm ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ha))
  -- (ii) the rank strictly decreases at every step
  have hdesc : ∀ k, rank (f (k + 1)) < rank (f k) :=
    fun k => rank_decreases (f k) (f (k + 1)) (hmove k) (hpos k)
  -- (iii) so rank (f k) + k ≤ rank (f 0) for every k
  have hb : ∀ k, rank (f k) + k ≤ rank (f 0) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      have hstep : rank (f (k + 1)) + (k + 1) ≤ rank (f k) + k := by
        have hlt1 : rank (f (k + 1)) + 1 ≤ rank (f k) := Nat.succ_le_of_lt (hdesc k)
        omega
      omega
  -- plugging in k = rank (f 0) + 1 is impossible
  have hcontra := hb (rank (f 0) + 1)
  omega

theorem statement_a_unique_large (B₀ : Board) (hB₀ : IsInitial B₀)
    (B' : Board) (hreach : Reachable B₀ B') (hterm : IsTerminal B') :
    HasUniqueLarge B' := by
  have h1 : 1 ≤ largeCount B' := reach_has_large B₀ B' hB₀ hreach
  exact Nat.le_antisymm hterm h1

theorem statement_b_invariance (B₀ : Board) (hB₀ : IsInitial B₀)
    (B₁ B₂ : Board) (h₁ : Reachable B₀ B₁) (h₂ : Reachable B₀ B₂)
    (t₁ : IsTerminal B₁) (t₂ : IsTerminal B₂) :
    ∀ M, (1 < M ∧ M ∈ B₁) ↔ (1 < M ∧ M ∈ B₂) := by
  have hL1 : largeCount B₁ = 1 := Nat.le_antisymm t₁ (reach_has_large B₀ B₁ hB₀ h₁)
  have hL2 : largeCount B₂ = 1 := Nat.le_antisymm t₂ (reach_has_large B₀ B₂ hB₀ h₂)
  -- each board has a unique entry > 1
  have e1 : ∃ M₁, 1 < M₁ ∧ M₁ ∈ B₁ ∧ ∀ M, 1 < M → M ∈ B₁ → M = M₁ := by
    obtain ⟨a, ha⟩ : ∃ a, B₁.filter (fun x => 1 < x) = {a} :=
      Multiset.card_eq_one.mp (by simpa [largeCount] using hL1)
    have hmemf : a ∈ B₁.filter (fun x => 1 < x) := by
      rw [ha]
      exact Multiset.mem_singleton_self a
    refine ⟨a, ?_, ?_, fun M hM hmem => ?_⟩
    · exact (Multiset.mem_filter).1 hmemf |>.2
    · exact (Multiset.mem_filter).1 hmemf |>.1
    · have hmemfM : M ∈ B₁.filter (fun x => 1 < x) := (Multiset.mem_filter).2 ⟨hmem, hM⟩
      rw [ha] at hmemfM
      exact (Multiset.mem_singleton).1 hmemfM
  have e2 : ∃ M₂, 1 < M₂ ∧ M₂ ∈ B₂ ∧ ∀ M, 1 < M → M ∈ B₂ → M = M₂ := by
    obtain ⟨a, ha⟩ : ∃ a, B₂.filter (fun x => 1 < x) = {a} :=
      Multiset.card_eq_one.mp (by simpa [largeCount] using hL2)
    have hmemf : a ∈ B₂.filter (fun x => 1 < x) := by
      rw [ha]
      exact Multiset.mem_singleton_self a
    refine ⟨a, ?_, ?_, fun M hM hmem => ?_⟩
    · exact (Multiset.mem_filter).1 hmemf |>.2
    · exact (Multiset.mem_filter).1 hmemf |>.1
    · have hmemfM : M ∈ B₂.filter (fun x => 1 < x) := (Multiset.mem_filter).2 ⟨hmem, hM⟩
      rw [ha] at hmemfM
      exact (Multiset.mem_singleton).1 hmemfM
  obtain ⟨M₁, hm₁, hmem₁, hu₁⟩ := e1
  obtain ⟨M₂, hm₂, hmem₂, hu₂⟩ := e2
  -- the large entry of a board determines the expGcd
  have hM₁exp : ∀ p, M₁.factorization p = expGcd p B₁ := by
    intro p
    exact (unique_large_expGcd M₁ hmem₁ hu₁ p).symm
  have hM₂exp : ∀ p, M₂.factorization p = expGcd p B₂ := by
    intro p
    exact (unique_large_expGcd M₂ hmem₂ hu₂ p).symm
  -- the expGcd is the same along reachability (the child invariance, iterated)
  have hexp : ∀ p, expGcd p B₁ = expGcd p B₂ := by
    intro p
    calc expGcd p B₁ = expGcd p B₀ := expGcd_reachable h₁ p
      _ = expGcd p B₂ := (expGcd_reachable h₂ p).symm
  -- M₁ and M₂ have the same factorization, hence are equal
  have hfact : ∀ p, M₁.factorization p = M₂.factorization p := by
    intro p
    calc M₁.factorization p = expGcd p B₁ := hM₁exp p
      _ = expGcd p B₂ := hexp p
      _ = M₂.factorization p := (hM₂exp p).symm
  have hM1M2 : M₁ = M₂ :=
    Nat.eq_of_factorization_eq (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm₁.le))
        (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm₂.le)) hfact
  intro M
  constructor
  · rintro ⟨hM, hmem⟩
    have hM₁eq : M = M₁ := hu₁ M hM hmem
    subst hM₁eq
    rw [← hM1M2] at hmem₂
    exact ⟨hm₁, hmem₂⟩
  · rintro ⟨hM, hmem⟩
    have hM₂eq : M = M₂ := hu₂ M hM hmem
    subst hM₂eq
    rw [hM1M2] at hmem₁
    exact ⟨hm₂, hmem₁⟩

end Submission.IMO2026P1
