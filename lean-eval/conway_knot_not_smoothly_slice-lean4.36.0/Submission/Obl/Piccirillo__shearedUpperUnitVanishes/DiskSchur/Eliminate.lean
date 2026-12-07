-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Eliminate.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Prefix

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Eliminate.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

variable {T : ProductTable} {F : Type*} [CommRing F]

private theorem action_sub_smul (A : Interpretation T F) (m : ℕ → ℕ)
    (v w : ℕ → F) (c : F) (src : ℕ) (r : Row) :
    action A m (fun x => v x-c*w x) src r = action A m v src r - c*action A m w src r := by
  induction r with
  | nil => simp [action,sum]
  | cons t r ih =>
    change _ * (_ * (_-_)) + action A _ _ _ r =
      _ * (_ * _) + action A _ _ _ r - c * (_ * (_ * _) + action A _ _ _ r)
    rw [ih]
    ring

private theorem patch_sub_smul (A : Interpretation T F) (m : ℕ → ℕ) (p : Pivot)
    (v w : ℕ → F) (c : F) :
    patch A m (fun x => v x-c*w x) p = fun x => patch A m v p x-c*patch A m w p x := by
  funext x
  by_cases h : x = p.upper
  · simp only [patch,h,ite_true,action_sub_smul]
    ring
  · simp [patch,h]

private theorem pull_sub_smul (A : Interpretation T F) (m : ℕ → ℕ) (P : Schedule)
    (n : ℕ) (v w : ℕ → F) (c : F) :
    pull A m P n (fun x => v x-c*w x) = fun x => pull A m P n v x - c*pull A m P n w x := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih => simp only [pull,patch_sub_smul,ih]

private theorem patch_delta (A : Interpretation T F) (m : ℕ → ℕ) (p : Pivot) (z : ℕ)
    (ne : z ≠ p.upper) : patch A m (delta z) p = fun x =>
    delta z x - (p.sign * action A m (delta z) (m p.upper) p.tail) * delta p.upper x := by
  funext x
  by_cases h : x = p.upper
  · subst x
    simp [patch,delta,ne.symm]
  · simp [patch,delta,h]

/-- For a target retained at this edit, the projected intermediate entries
satisfy exactly the signed one-pivot Schur formula. -/
theorem Stage.Certified.entry_next {S : Stage} (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true) (j : ℕ) (hj : j < S.count)
    (z i : ℕ) (ne : z ≠ (S.pivot j).upper) :
    S.entry A (j+1) z i = S.entry A j z i -
      S.entry A j z (S.pivot j).lower * ((S.pivot j).sign : F) * S.entry A j (S.pivot j).upper i := by
  have col := C.pivot_prefix A look j hj (delta z)
  change S.entry A j z (S.pivot j).lower = _ at col
  simp [delta,ne.symm] at col
  rw [col]
  unfold Stage.entry
  rw [pull,patch_delta A S.matching (S.schedule.pivot j) z ne,pull_sub_smul,action_sub_smul]
  simp only [Stage.schedule]
  ring

/-- Matrix entries after eliminating the first n signed pivots. Values at a
deleted index are irrelevant when restricting this matrix to the live set. -/
def Stage.eliminate (S : Stage) (D : ℕ → ℕ → F) : ℕ → ℕ → ℕ → F
  | 0 => D
  | n+1 => fun z i =>
    let E := S.eliminate D n
    let p := S.pivot n
    E z i - E z p.lower * (p.sign : F) * E p.upper i

/-- Agreement with the uncompressed input matrix on the only rows and
columns needed to read surviving entries and future pivot diagonals. The
orientation output has target ID S.size. -/
def Stage.Agrees (S : Stage) (A : Interpretation T F) (D : ℕ → ℕ → F) : Prop :=
  ∀ z ≤ S.size, (S.role z = 0 ∨ S.role z % 2 = 1) →
    ∀ i < S.size, S.role i % 2 = 0 → D z i = S.entry A 0 z i

/-- Unrecorded outgoing entries at future lower targets and entries from
upper sources can have arbitrary values in the uncompressed matrix. -/
theorem Stage.Certified.prefix_eq {S : Stage} (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true)
    (D : ℕ → ℕ → F) (raw : S.Agrees A D)
    (n : ℕ) (hn : n ≤ S.count) (z : ℕ) (hz : z ≤ S.size)
    (tag : S.role z = 0 ∨ S.role z % 2 = 1) (later : n ≤ S.rank z)
    (i : ℕ) (hi : i < S.size) (even : S.role i % 2 = 0) :
    S.eliminate D n z i = S.entry A n z i := by
  induction n generalizing z i with
  | zero => exact raw z hz tag i hi even
  | succ n ih =>
    have hn' : n < S.count := by omega
    have hu : S.rank (S.pivot n).upper = n := (S.ordered C.pivots).upper n hn'
    have ne : z ≠ (S.pivot n).upper := by intro e; rw [e,hu] at later; omega
    have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp (C.pivots n hn')).1
    obtain ⟨ltag,utag,_,_,low,up⟩ := hp
    have hlow : S.role (S.pivot n).lower % 2 = 0 := by omega
    have hup : S.role (S.pivot n).upper % 2 = 1 := by omega
    rw [Stage.eliminate,C.entry_next A look n hn' z i ne]
    change S.eliminate D n z i - S.eliminate D n z (S.pivot n).lower *
      ((S.pivot n).sign : F) * S.eliminate D n (S.pivot n).upper i = _
    rw [ih hn'.le z hz tag (by omega) i hi even,
      ih hn'.le z hz tag (by omega) _ low hlow,
      ih hn'.le _ up.le (Or.inr hup) hu.ge i hi even]

/-- Every actual pivot in the ordered elimination is a signed unit on each
color fiber admitting its matching. -/
theorem Stage.Certified.actual_pivot {S : Stage} (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true)
    (D : ℕ → ℕ → F) (raw : S.Agrees A D) (j : ℕ) (hj : j < S.count)
    (one : A.value (S.matching (S.pivot j).upper) (S.matching (S.pivot j).upper) 0 = 1) :
    S.eliminate D j (S.pivot j).upper (S.pivot j).lower = ((S.pivot j).sign : F) := by
  obtain ⟨ltag,utag,_,_,low,up⟩ :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (C.pivots j hj)).1
  rw [C.prefix_eq A look D raw j hj.le _ up.le (Or.inr (by omega))
    ((S.ordered C.pivots).upper j hj).ge _ low (by omega)]
  exact C.pivot_entry A look j hj one

/-- The actual outgoing matrix and marked row on the surviving generators
agree with the table obtained at the end of the crossing stage. -/
theorem Stage.Certified.actual_survivor {S : Stage} (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true)
    (D : ℕ → ℕ → F) (raw : S.Agrees A D)
    (z : ℕ) (hz : z ≤ S.size) (keptZ : S.role z = 0)
    (i : ℕ) (hi : i < S.size) (keptI : S.role i = 0) :
    S.eliminate D S.count z i = action A S.matching (delta z) (S.matching i) (S.after i) := by
  rw [C.prefix_eq A look D raw _ le_rfl z hz (Or.inl keptZ)
    (by simp [Stage.rank,keptZ]) i hi (by simp [keptI])]
  exact C.survivor_prefix A look i hi keptI (delta z)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
