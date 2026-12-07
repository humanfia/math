-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Replay.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.ReplayData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Rows

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Replay.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

/-- Skip earlier pivots whose upper coordinates already vanish. At a pivot
source the limit is its own pivot number. At a survivor it is the total count. -/
def replay (T : ProductTable) (matching : ℕ → ℕ) (src : ℕ) (S : Schedule) (limit : ℕ) :
    ℕ → Row → Row
  | 0, r => r
  | n+1, r =>
    let j := nextPivot S limit r
    if j < limit then replay T matching src S limit n (step T matching src (S.pivot j) r)
    else r

variable {T : ProductTable} {F : Type*} [CommRing F]

/-- The scalar equation which makes the lifted vector vanish on the pivot
column. It uses the fact that the inverse of the sign ±1 is the same sign. -/
def Obeys (A : Interpretation T F) (matching : ℕ → ℕ) (v : ℕ → F) (p : Pivot) : Prop :=
  v p.upper = (-p.sign : ℤ) * action A matching v (matching p.upper) p.tail

private theorem action_composite (A : Interpretation T F) (matching : ℕ → ℕ)
    (v : ℕ → F) (src mid : ℕ) (scale : ℤ) (t : Term) (s : Row) :
    action A matching v src (s.flatMap (productTerms T src mid matching scale t)) =
      (scale : F) * ((t.coeff : F) * A.value src mid t.dots) * action A matching v mid s := by
  induction s with
  | nil => simp [action,sum]
  | cons b s ih =>
    rw [List.flatMap_cons]
    change sum _ _ = _
    rw [sum_append]
    change action A matching v src _ + action A matching v src _ = _
    rw [action_product,ih]
    change _ = _ * (_ + action A matching v mid s)
    ring

/-- Pull back an arbitrary functional through one entrywise Schur update. -/
def patch (A : Interpretation T F) (matching : ℕ → ℕ) (v : ℕ → F) (p : Pivot) (z : ℕ) : F :=
  if z = p.upper then (-p.sign : ℤ) * action A matching v (matching p.upper) p.tail else v z

theorem action_patch (A : Interpretation T F) (matching : ℕ → ℕ) (v : ℕ → F)
    (src : ℕ) (p : Pivot) (r : Row) :
    action A matching v src (step T matching src p r) = action A matching (patch A matching v p) src r := by
  change sum _ (normalize _) = _
  rw [sum_normalize]
  induction r with
  | nil => rfl
  | cons t r ih =>
    rw [List.flatMap_cons,sum_append,ih]
    congr 1
    change action A matching v src (redirect T matching src p t) = _
    by_cases h : t.dest = p.upper
    · rw [redirect,ite_eq_left h,action_composite]
      change _ = (t.coeff : F) * (A.value src (matching t.dest) t.dots * patch A matching v p t.dest)
      simp only [patch,h,ite_true,eq_self]
      ring
    · simp [redirect,h,action,sum,patch]

theorem action_step (A : Interpretation T F) (matching : ℕ → ℕ) (v : ℕ → F)
    (src : ℕ) (p : Pivot) (hp : Obeys A matching v p) (r : Row) :
    action A matching v src (step T matching src p r) = action A matching v src r := by
  rw [action_patch]
  have h : patch A matching v p = v := by
    funext z
    by_cases e : z = p.upper
    · simpa [patch,e] using hp.symm
    · simp [patch,e]
  rw [h]

theorem action_replay (A : Interpretation T F) (matching : ℕ → ℕ) (v : ℕ → F)
    (src : ℕ) (S : Schedule) (limit fuel : ℕ)
    (hp : ∀ j < limit, Obeys A matching v (S.pivot j)) (r : Row) :
    action A matching v src (replay T matching src S limit fuel r) = action A matching v src r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [replay]
    split
    · rename_i h
      rw [ih,action_step A matching v src _ (hp _ h)]
    · rfl

/-- An entrywise check with recorded input and output rows can be used on
any vector satisfying the backward pivot equations. -/
theorem of_replay_check (A : Interpretation T F) (matching : ℕ → ℕ) (v : ℕ → F)
    (src : ℕ) (S : Schedule) (limit : ℕ) (r expected : Row)
    (ok : replay T matching src S limit limit r = expected)
    (hp : ∀ j < limit, Obeys A matching v (S.pivot j)) :
    action A matching v src r = action A matching v src expected := by
  rw [← ok,action_replay A matching v src S limit limit hp]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
