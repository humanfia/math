-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurAudit/Incidence.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurAudit.PackedComparisonData
import Mathlib.Data.List.Sort
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Incidence

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit

abbrev Before (a b : Term) := code a < code b
abbrev DotLT (a b : ℕ × ℤ) := a.1 < b.1

local instance : Std.Irrefl DotLT := ⟨fun _ => Nat.lt_irrefl _⟩
local instance : Std.Antisymm DotLT := ⟨fun _ _ h k => (Nat.lt_asymm h k).elim⟩

theorem sorted_iff (r : Row) : sorted r = true ↔ (r.map code).IsChain (· < ·) := by
  have after (last : Nat) (ts : Row) :
      sortedAfter last ts = true ↔ (last :: ts.map code).IsChain (· < ·) := by
    induction ts generalizing last with
    | nil => exact ⟨fun _ => .singleton _, fun _ => rfl⟩
    | cons t ts ih =>
      simp only [sortedAfter, Bool.and_eq_true, decide_eq_true_eq,
        List.map_cons, List.isChain_cons_cons, ih]
  cases r with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons t ts => exact after (code t) ts

theorem order_of_sorted {r : Row} (h : sorted r = true) : r.Pairwise Before := by
  have h' : (r.map code).IsChain (· < ·) := (sorted_iff r).mp h
  exact (List.pairwise_map (f := code) (R := fun a b : ℕ => a < b)).mp (List.isChain_iff_pairwise.mp h')

private theorem mem_values (i : ℕ) (p : ℕ × ℤ) (r : Row) :
    p ∈ valuesAt i r ↔ (⟨i,p.1,p.2⟩ : Term) ∈ r := by
  induction r with
  | nil => simp [valuesAt]
  | cons a u ih =>
    rcases a with ⟨j,d,c⟩
    rcases p with ⟨e,v⟩
    by_cases h : j = i
    · subst j; simp [valuesAt,ih,Term.mk.injEq]
    · simp [valuesAt,h,ih,Term.mk.injEq,Ne.symm h]

private theorem order_values (i : ℕ) (r : Row) (h : r.Pairwise Before) :
    (valuesAt i r).Pairwise DotLT := by
  induction r with
  | nil => exact .nil
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.pairwise_cons.mp h
    specialize ih hu
    by_cases e : a.dest = i
    · rw [valuesAt,ite_eq_left e,List.pairwise_cons]
      refine ⟨?_,ih⟩
      intro p hp
      have hh := ha _ ((mem_values i p u).1 hp)
      change 128*a.dest+a.dots < 128*i+p.1 at hh
      change a.dots < p.1
      omega
    · simpa only [valuesAt,e,ite_false] using ih

/-- Every retained entry has a matching occurrence in the opposite reading.
The order on dot masks recovers the exact ordered list at a matrix entry. -/
structure Coherent (S : Stage) (f : Bool) (inc : ℕ → Row) : Prop where
  outOrder : ∀ i < S.size, S.keepColumn f i = true → (S.columnsAt f i).Pairwise Before
  inOrder : ∀ z ≤ S.size, S.keepRow f z = true → (inc z).Pairwise Before
  forward : ∀ i < S.size, S.keepColumn f i = true → ∀ a ∈ S.columnsAt f i,
    S.keepRow f a.dest = true → a.dest ≤ S.size ∧ (⟨i,a.dots,a.coeff⟩ : Term) ∈ inc a.dest
  back : ∀ z ≤ S.size, S.keepRow f z = true → ∀ b ∈ inc z,
    S.keepColumn f b.dest = true → b.dest < S.size ∧
      (⟨z,b.dots,b.coeff⟩ : Term) ∈ S.columnsAt f b.dest

variable {S : Stage} {f : Bool} {inc : ℕ → Row}

theorem Coherent.atPair (H : Coherent S f inc)
    (i : ℕ) (hi : i < S.size) (ci : S.keepColumn f i = true)
    (z : ℕ) (hz : z ≤ S.size) (cz : S.keepRow f z = true) :
    valuesAt z (S.columnsAt f i) = valuesAt i (inc z) := by
  apply List.Subset.antisymm_of_pairwise (order_values _ _ (H.outOrder i hi ci))
    (order_values _ _ (H.inOrder z hz cz))
  · intro p hp
    apply (mem_values _ p _).2
    exact (H.forward i hi ci _ ((mem_values _ p _).1 hp) cz).2
  · intro p hp
    apply (mem_values _ p _).2
    exact (H.back z hz cz _ ((mem_values _ p _).1 hp) ci).2

theorem Coherent.incidence (H : Coherent S f inc) (n : ℕ) (hn : n ≤ S.size) :
    S.incidenceAt f inc n = true := by
  unfold Stage.incidenceAt
  apply Bool.and_eq_true_iff.mpr
  constructor
  · split
    next h =>
      apply List.all_eq_true.mpr
      intro a ha
      split
      next c => exact decide_eq_true (H.atPair n h.1 h.2 _ (H.forward n h.1 h.2 a ha c).1 c)
      next => rfl
    next => rfl
  · split
    next h =>
      apply List.all_eq_true.mpr
      intro b hb
      split
      next c => exact decide_eq_true (H.atPair _ (H.back n hn h b hb c).1 c n hn h)
      next => rfl
    next => rfl

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Audit
