-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Backward.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Replay

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Backward.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

/-- A recorded pivot row only retains later upper targets or survivors. -/
structure Ordered (S : Schedule) : Prop where
  upper : ∀ j < S.count, S.rank (S.pivot j).upper = j
  later : ∀ j < S.count, ∀ t ∈ (S.pivot j).tail, j < S.rank t.dest

variable {T : ProductTable} {F : Type*} [CommRing F]

theorem action_congr (A : Interpretation T F) (m : ℕ → ℕ) (v w : ℕ → F) (src : ℕ) (r : Row)
    (h : ∀ t ∈ r, v t.dest = w t.dest) : action A m v src r = action A m w src r := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    change _ * (_ * v t.dest) + action A m v src r = _ * (_ * w t.dest) + action A m w src r
    rw [h t List.mem_cons_self,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

/-- Backward substitution in the recorded pivot rows extends a functional from
surviving targets to all pivot targets. -/
def lift (A : Interpretation T F) (m : ℕ → ℕ) (S : Schedule) (v : ℕ → F) : ℕ → ℕ → F
  | 0, z => v z
  | n+1, z =>
    let j := S.rank z
    let p := S.pivot j
    if j < S.count then (-p.sign : ℤ) * action A m (lift A m S v n) (m p.upper) p.tail else v z

private theorem lift_stable (A : Interpretation T F) (m : ℕ → ℕ) (S : Schedule)
    (hs : Ordered S) (v : ℕ → F) (n z : ℕ) (hz : S.count ≤ n + S.rank z) :
    lift A m S v (n+1) z = lift A m S v n z := by
  induction n generalizing z with
  | zero =>
    have h : ¬ S.rank z < S.count := by omega
    simp [lift,h]
  | succ n ih =>
    by_cases h : S.rank z < S.count
    · simp only [lift,h,ite_true]
      congr 1
      apply action_congr
      intro t ht
      apply ih
      have := hs.later _ h t ht
      omega
    · simp [lift,h]

theorem lift_obeys (A : Interpretation T F) (m : ℕ → ℕ) (S : Schedule) (hs : Ordered S)
    (v : ℕ → F) (j : ℕ) (hj : j < S.count) :
    Obeys A m (lift A m S v S.count) (S.pivot j) := by
  unfold Obeys
  calc
    _ = lift A m S v (S.count+1) (S.pivot j).upper := (lift_stable A m S hs v _ _ (by omega)).symm
    _ = _ := by rw [lift,hs.upper j hj,ite_eq_left hj]

theorem lift_fixed (A : Interpretation T F) (m : ℕ → ℕ) (S : Schedule) (v : ℕ → F)
    (n z : ℕ) (hs : S.count ≤ S.rank z) : lift A m S v n z = v z := by
  cases n <;> simp [lift,Nat.not_lt.mpr hs]

/-- A checked surviving column really induces the recorded map on the
survivors, including its value at the marked destination. -/
theorem survivor (A : Interpretation T F) (m : ℕ → ℕ) (S : Schedule) (hs : Ordered S)
    (v : ℕ → F) (src : ℕ) (before after : Row)
    (checked : replay T m src S S.count S.count before = after)
    (kept : ∀ t ∈ after, S.count ≤ S.rank t.dest) :
    action A m (lift A m S v S.count) src before = action A m v src after := by
  rw [of_replay_check A m _ src S S.count before after checked (lift_obeys A m S hs v)]
  exact action_congr _ _ _ _ _ _ fun t ht => lift_fixed A m S v _ _ (kept t ht)

/-- On a coloring admitting the pivot matching, an undotted identity disk
has coefficient one. Its row vanishes exactly when the backward equation holds. -/
theorem pivotRow_zero (A : Interpretation T F) (m : ℕ → ℕ) (v : ℕ → F) (p : Pivot)
    (one : A.value (m p.upper) (m p.upper) 0 = 1) (unitSign : (p.sign : F)*(p.sign : F) = 1) :
    action A m v (m p.upper) (pivotRow p) = 0 ↔ Obeys A m v p := by
  unfold action pivotRow Obeys
  rw [sum_normalize]
  change (p.sign : F) * (A.value (m p.upper) (m p.upper) 0 * v p.upper) +
    action A m v (m p.upper) p.tail = 0 ↔ _
  rw [one,one_mul]
  push_cast
  constructor
  · intro h
    calc
      v p.upper = ((p.sign : F)*(p.sign : F)) * v p.upper := by rw [unitSign,one_mul]
      _ = _ := by linear_combination (p.sign : F) * h
  · intro h
    change v p.upper = -(p.sign : F) * action A m v (m p.upper) p.tail at h
    rw [h]
    linear_combination -action A m v (m p.upper) p.tail * unitSign

/-- At a pivot source, its checked recorded row is sufficient to transport a
zero equation through all earlier pivots. -/
theorem lower_zero_iff (A : Interpretation T F) (m : ℕ → ℕ) (S : Schedule) (j : ℕ)
    (v : ℕ → F) (before : Row)
    (checked : replay T m (m (S.pivot j).upper) S j j before = pivotRow (S.pivot j))
    (earlier : ∀ k < j, Obeys A m v (S.pivot k))
    (one : A.value (m (S.pivot j).upper) (m (S.pivot j).upper) 0 = 1)
    (sign : ((S.pivot j).sign : F) * ((S.pivot j).sign : F) = 1) :
    action A m v (m (S.pivot j).upper) before = 0 ↔ Obeys A m v (S.pivot j) := by
  rw [of_replay_check A m v _ S j before _ checked earlier,pivotRow_zero A m v _ one sign]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
