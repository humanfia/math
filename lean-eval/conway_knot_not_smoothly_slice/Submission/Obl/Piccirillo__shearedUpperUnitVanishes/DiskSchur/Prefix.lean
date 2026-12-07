-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Prefix.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Lower

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Prefix.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

variable {T : ProductTable} {F : Type*} [CommRing F]

/-- Extend a functional on the remaining targets backwards across the first
n pivots, in reverse order. A prefix exposes the actual intermediate pivot. -/
def pull (A : Interpretation T F) (m : ℕ → ℕ) (S : Schedule) : ℕ → (ℕ → F) → ℕ → F
  | 0, v => v
  | n+1, v => pull A m S n (patch A m v (S.pivot n))

theorem pull_fixed (A : Interpretation T F) (m : ℕ → ℕ) (S : Schedule) (hs : Ordered S)
    (n : ℕ) (hn : n ≤ S.count) (v : ℕ → F) (i : ℕ) (hi : n ≤ S.rank i) :
    pull A m S n v i = v i := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pull,ih (by omega) _ (by omega)]
    have hn' : n < S.count := by omega
    have hu := hs.upper n hn'
    have ne : i ≠ (S.pivot n).upper := by intro e; rw [e,hu] at hi; omega
    simp [patch,ne]

theorem pull_obeys (A : Interpretation T F) (m : ℕ → ℕ) (S : Schedule) (hs : Ordered S)
    (n : ℕ) (hn : n ≤ S.count) (v : ℕ → F) (j : ℕ) (hj : j < n) :
    Obeys A m (pull A m S n v) (S.pivot j) := by
  induction n generalizing j v with
  | zero => omega
  | succ n ih =>
    have hn' : n < S.count := by omega
    rw [pull]
    by_cases he : j = n
    · subst j
      have hu := hs.upper n hn'
      unfold Obeys
      rw [pull_fixed A m S hs n (by omega) _ _ (by omega)]
      simp only [patch,ite_true]
      congr 1
      apply action_congr
      intro t ht
      have later := hs.later n hn' t ht
      have ne : t.dest ≠ (S.pivot n).upper := by intro he; rw [he,hu] at later; omega
      rw [pull_fixed A m S hs n (by omega) _ _ (by omega)]
      simp [patch,ne]
    · exact ih (by omega) _ j (by omega)

/-- Reading a normalized numerical pivot column on a functional after all
earlier eliminations gives its signed undotted diagonal plus the recorded tail. -/
theorem Stage.Certified.pivot_prefix {S : Stage} (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true)
    (j : ℕ) (hj : j < S.count) (v : ℕ → F) :
    action A S.matching (pull A S.matching S.schedule j v) (S.matching (S.pivot j).lower)
        (S.before (S.pivot j).lower) =
      ((S.pivot j).sign : F) * (A.value (S.matching (S.pivot j).upper)
        (S.matching (S.pivot j).upper) 0 * v (S.pivot j).upper) +
      action A S.matching v (S.matching (S.pivot j).upper) (S.pivot j).tail := by
  have hs := S.ordered C.pivots
  have hm := (of_decide_eq_true (Bool.and_eq_true_iff.mp (C.pivots j hj)).1).2.2.1
  rw [hm,of_replay_check A _ _ _ S.schedule j _ _ (C.lower_replay look j hj)
    (pull_obeys A _ S.schedule hs j hj.le v)]
  unfold pivotRow action
  rw [sum_normalize]
  change ((S.pivot j).sign : F) * (_ * pull A S.matching S.schedule j v (S.pivot j).upper) +
    action A S.matching _ _ _ = _
  have fixed : pull A S.matching S.schedule j v (S.pivot j).upper = v (S.pivot j).upper :=
    pull_fixed A S.matching S.schedule hs j hj.le v _ (hs.upper j hj).ge
  rw [fixed]
  congr 1
  apply action_congr
  intro t ht
  exact pull_fixed A S.matching S.schedule hs j hj.le v _ (hs.later j hj t ht).le

/-- At the end of the pivot list the pulled functional reads exactly the
declared output column, with its original target IDs. -/
theorem Stage.Certified.survivor_prefix {S : Stage} (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true)
    (i : ℕ) (hi : i < S.size) (kept : S.role i = 0) (v : ℕ → F) :
    action A S.matching (pull A S.matching S.schedule S.count v) (S.matching i) (S.before i) =
      action A S.matching v (S.matching i) (S.after i) := by
  have hs := S.ordered C.pivots
  have he : lift A S.matching S.schedule v S.count = pull A S.matching S.schedule S.count v := by
    apply lift_unique A _ _ hs C.upper_of_rank v
    · intro t ht
      exact (pull_fixed A _ S.schedule hs _ le_rfl _ _ ht).symm
    · exact pull_obeys A _ S.schedule hs _ le_rfl v
  rw [← he]
  exact C.survivor A v look i hi kept

/-- A coordinate functional at an original target ID. -/
def delta (i : ℕ) (z : ℕ) : F := if z = i then 1 else 0

/-- One matrix entry after the specified prefix of the signed Gaussian edits. -/
def Stage.entry (S : Stage) (A : Interpretation T F) (n z i : ℕ) : F :=
  action A S.matching (pull A S.matching S.schedule n (delta z)) (S.matching i) (S.before i)

theorem Stage.Certified.pivot_entry {S : Stage} (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true) (j : ℕ) (hj : j < S.count)
    (one : A.value (S.matching (S.pivot j).upper) (S.matching (S.pivot j).upper) 0 = 1) :
    S.entry A j (S.pivot j).upper (S.pivot j).lower = ((S.pivot j).sign : F) := by
  rw [Stage.entry,C.pivot_prefix A look j hj]
  have hs := S.ordered C.pivots
  have hz : action A S.matching (delta (F := F) (S.pivot j).upper)
      (S.matching (S.pivot j).upper) (S.pivot j).tail =
      action A S.matching (fun _ => 0) (S.matching (S.pivot j).upper) (S.pivot j).tail := by
    apply action_congr
    intro t ht
    have later := hs.later j hj t ht
    have hu : S.schedule.rank (S.pivot j).upper = j := hs.upper j hj
    have ne : t.dest ≠ (S.pivot j).upper := by intro he; rw [he,hu] at later; omega
    simp [delta,ne]
  have zero (r : Row) (src : ℕ) : action A S.matching (fun _ => 0) src r = 0 := by
    induction r with
    | nil => rfl
    | cons a r ih => change _ * (_ * 0) + action A _ _ _ r = 0; simp [ih]
  simp [one,delta,hz,zero]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
