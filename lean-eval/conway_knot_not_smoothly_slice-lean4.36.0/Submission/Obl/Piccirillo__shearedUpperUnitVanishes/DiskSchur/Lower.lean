-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Lower.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Packed

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Lower.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

variable {S : Stage} {T : ProductTable} {F : Type*} [CommRing F]

theorem Stage.pivot_unit (S : Stage) (j : ℕ) :
    ((S.pivot j).sign : F) * ((S.pivot j).sign : F) = 1 := by
  simp only [pivot]
  split <;> norm_num

theorem Stage.Certified.upper_of_rank (C : S.Certified) (i : ℕ) (h : S.rank i < S.count) :
    (S.pivot (S.rank i)).upper = i := by
  have odd : S.role i % 2 = 1 := by
    by_contra he
    simp [Stage.rank,he] at h
  have inside : i < S.size := by
    by_contra he
    simp [Stage.role,he] at odd
  have nonzero : S.role i ≠ 0 := by omega
  have hv := C.roles i inside
  simp only [Stage.roleCheck,nonzero,ite_false,odd,ite_true,decide_eq_true_eq] at hv
  simpa [Stage.rank,odd] using hv.2

/-- The certified pivot column replays to its signed diagonal and stored tail
when the substitution stops just before that pivot. -/
theorem Stage.Certified.lower_replay (C : S.Certified)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true) (j : ℕ) (hj : j < S.count) :
    replay T S.matching (S.matching (S.pivot j).upper) S.schedule j j
      (S.before (S.pivot j).lower) = pivotRow (S.pivot j) := by
  have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp (C.pivots j hj)).1
  obtain ⟨hl,hu,hm,hv,lo,up⟩ := hp
  have ok := C.columns _ lo
  have even : (2*j+2) % 2 ≠ 1 := by omega
  have nz : 2*j+2 ≠ 0 := by omega
  have lim : (2*j+2-2)/2 = j := by omega
  simp only [Stage.sourceCheck,hl,even,ite_false,nz,lim,decide_eq_true_eq,hm] at ok
  rw [← S.lookup.eq_of_slots T look]
  exact S.lookup.checked_sound T _ _ _ _ _ _ _ ok

/-- Once earlier pivot equations hold, the evaluated original lower column
vanishes exactly when this pivot's backward equation holds. -/
theorem Stage.Certified.lower_iff (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true) (j : ℕ) (hj : j < S.count)
    (v : ℕ → F) (earlier : ∀ k < j, Obeys A S.matching v (S.pivot k))
    (one : A.value (S.matching (S.pivot j).upper) (S.matching (S.pivot j).upper) 0 = 1) :
    action A S.matching v (S.matching (S.pivot j).lower) (S.before (S.pivot j).lower) = 0 ↔
      Obeys A S.matching v (S.pivot j) := by
  have hm := (of_decide_eq_true (Bool.and_eq_true_iff.mp (C.pivots j hj)).1).2.2.1
  rw [hm]
  exact lower_zero_iff A _ S.schedule j v _ (C.lower_replay look j hj) earlier one (S.pivot_unit j)

/-- The lifted functional annihilates each original lower column present in
the chosen coloring. -/
theorem Stage.Certified.lower (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true) (j : ℕ) (hj : j < S.count)
    (v : ℕ → F)
    (one : A.value (S.matching (S.pivot j).upper) (S.matching (S.pivot j).upper) 0 = 1) :
    action A S.matching (lift A S.matching S.schedule v S.count)
      (S.matching (S.pivot j).lower) (S.before (S.pivot j).lower) = 0 := by
  have obey := lift_obeys A S.matching S.schedule (S.ordered C.pivots) v
  exact (C.lower_iff A look j hj _ (fun k hk => obey k (lt_trans hk hj)) one).2 (obey j hj)

/-- A functional on retained targets has at most one extension satisfying all
backward pivot equations. -/
theorem lift_unique (A : Interpretation T F) (m : ℕ → ℕ) (P : Schedule) (hs : Ordered P)
    (cover : ∀ i, P.rank i < P.count → (P.pivot (P.rank i)).upper = i)
    (v w : ℕ → F) (fixed : ∀ i, P.count ≤ P.rank i → v i = w i)
    (obey : ∀ j < P.count, Obeys A m w (P.pivot j)) :
    lift A m P v P.count = w := by
  have agree (k i : ℕ) (hi : P.count ≤ k + P.rank i) : lift A m P v k i = w i := by
    induction k generalizing i with
    | zero => exact fixed i (by omega)
    | succ k ih =>
      by_cases h : P.rank i < P.count
      · rw [lift,ite_eq_left h]
        calc
          _ = (-(P.pivot (P.rank i)).sign : ℤ) *
              action A m w (m (P.pivot (P.rank i)).upper) (P.pivot (P.rank i)).tail := by
            congr 1
            apply action_congr
            intro t ht
            apply ih
            have := hs.later _ h t ht
            omega
          _ = w i := by simpa only [cover i h] using (obey _ h).symm
      · rw [lift,ite_eq_right h]
        exact fixed i (Nat.le_of_not_gt h)
  funext i
  exact agree P.count i (by omega)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
