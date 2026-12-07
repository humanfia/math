import Mathlib
import Submission.MorseEvents

/-!
# The finite Morse-event ledger

The geometric event analysis produces, at each regular time, a finite collection
of northern fiber circles and a `ZMod 2` frame class for each circle.  This file
forgets the names of the circles and retains precisely the multiset of frame
classes.  It then proves once and for all that births, deaths, saddle splices and
harmless reorderings preserve

`sum (frame class + 1)`.

Consequently the local calculations in `MorseEvents` compose through an arbitrary
finite chronological schedule without any further parity bookkeeping.
-/

noncomputable section

namespace Submission

open scoped BigOperators

/-- The component ledger at a regular slice.  One entry records the stable frame
class of one positively labelled circle. -/
abbrev MorseLedger := List (ZMod 2)

namespace MorseLedger

/-- The framed one-manifold invariant evaluated on a component ledger. -/
def delta (L : MorseLedger) : ZMod 2 :=
  (L.map fun β => β + 1).sum

@[simp] theorem delta_nil : delta [] = 0 := rfl

@[simp] theorem delta_cons (β : ZMod 2) (L : MorseLedger) :
    delta (β :: L) = β + 1 + delta L := by
  rfl

theorem delta_eq_sum_add_length (L : MorseLedger) :
    delta L = L.sum + L.length := by
  induction L with
  | nil => simp [delta]
  | cons β L ih =>
      simp only [delta_cons, List.sum_cons, List.length_cons, ih]
      push_cast
      abel

/-- Reordering components does not alter the ledger invariant. -/
theorem delta_eq_of_perm {L R : MorseLedger} (h : L.Perm R) :
    delta L = delta R := by
  unfold delta
  exact List.Perm.sum_eq (h.map fun β => β + 1)

end MorseLedger

/-- The four elementary changes which can occur while crossing one isolated
Morse time.  The list `tail` denotes all components outside the event chart.
The `perm` constructor accounts for the lack of a canonical enumeration. -/
inductive MorseLedgerStep : MorseLedger → MorseLedger → Prop
  | perm {L R : MorseLedger} (h : L.Perm R) : MorseLedgerStep L R
  | birth (tail : MorseLedger) : MorseLedgerStep tail (1 :: tail)
  | death (tail : MorseLedger) : MorseLedgerStep (1 :: tail) tail
  | saddleMerge (β₁ β₂ βhat : ZMod 2) (tail : MorseLedger)
      (hβ : βhat = β₁ + β₂ + 1) :
      MorseLedgerStep (β₁ :: β₂ :: tail) (βhat :: tail)
  | saddleSplit (β₁ β₂ βhat : ZMod 2) (tail : MorseLedger)
      (hβ : βhat = β₁ + β₂ + 1) :
      MorseLedgerStep (βhat :: tail) (β₁ :: β₂ :: tail)

namespace MorseLedgerStep

/-- Every elementary Morse move preserves the framed ledger invariant. -/
theorem delta_eq {L R : MorseLedger} (h : MorseLedgerStep L R) :
    L.delta = R.delta := by
  cases h with
  | perm hperm => exact MorseLedger.delta_eq_of_perm hperm
  | birth tail =>
      simp only [MorseLedger.delta_cons]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zero_add]
  | death tail =>
      simp only [MorseLedger.delta_cons]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zero_add]
  | saddleMerge β₁ β₂ βhat tail hβ =>
      simp only [MorseLedger.delta_cons]
      rw [hβ]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      calc
        β₁ + 1 + (β₂ + 1 + tail.delta)
            = β₁ + β₂ + (1 + 1) + tail.delta := by abel
        _ = β₁ + β₂ + tail.delta := by rw [h11, add_zero]
        _ = β₁ + β₂ + (1 + 1) + tail.delta := by rw [h11, add_zero]
        _ = β₁ + β₂ + 1 + 1 + tail.delta := by abel
  | saddleSplit β₁ β₂ βhat tail hβ =>
      symm
      exact (saddleMerge β₁ β₂ βhat tail hβ).delta_eq

/-- Every elementary move can be read backwards. -/
theorem symm {L R : MorseLedger} (h : MorseLedgerStep L R) :
    MorseLedgerStep R L := by
  cases h with
  | perm hperm => exact .perm hperm.symm
  | birth => exact .death _
  | death => exact .birth _
  | saddleMerge β₁ β₂ βhat tail hβ => exact .saddleSplit β₁ β₂ βhat tail hβ
  | saddleSplit β₁ β₂ βhat tail hβ => exact .saddleMerge β₁ β₂ βhat tail hβ

/-- A contracted saddle model supplies the corresponding merge ledger step. -/
theorem ofSaddleMerge {m : ℕ} (hm : 3 ≤ m) (S : SaddleModelContract)
    (tail : MorseLedger) :
    MorseLedgerStep
      (loopClassZ2 (S.incoming₁.frame m) (S.incoming₁.frame_closed m) ::
        loopClassZ2 (S.incoming₂.frame m) (S.incoming₂.frame_closed m) :: tail)
      (loopClassZ2 (S.outgoing.frame m) (S.outgoing.frame_closed m) :: tail) :=
  .saddleMerge _ _ _ tail (S.frame_class_splice hm)

/-- The same contracted saddle read backwards supplies a split ledger step. -/
theorem ofSaddleSplit {m : ℕ} (hm : 3 ≤ m) (S : SaddleModelContract)
    (tail : MorseLedger) :
    MorseLedgerStep
      (loopClassZ2 (S.outgoing.frame m) (S.outgoing.frame_closed m) :: tail)
      (loopClassZ2 (S.incoming₁.frame m) (S.incoming₁.frame_closed m) ::
        loopClassZ2 (S.incoming₂.frame m) (S.incoming₂.frame_closed m) :: tail) :=
  .saddleSplit _ _ _ tail (S.frame_class_splice hm)

/-- A definite local model contributes the class-one component used by a birth. -/
theorem ofDefiniteBirth {m : ℕ} (hm : 3 ≤ m) (D : DefiniteModelContract)
    (tail : MorseLedger) :
    MorseLedgerStep tail
      (loopClassZ2 (D.frameLoop.frame m) (D.frameLoop.frame_closed m) :: tail) := by
  rw [D.frame_class hm]
  exact .birth tail

/-- A definite local model contributes the class-one component removed by a death. -/
theorem ofDefiniteDeath {m : ℕ} (hm : 3 ≤ m) (D : DefiniteModelContract)
    (tail : MorseLedger) :
    MorseLedgerStep
      (loopClassZ2 (D.frameLoop.frame m) (D.frameLoop.frame_closed m) :: tail) tail := by
  rw [D.frame_class hm]
  exact .death tail

end MorseLedgerStep

/-- Reflexive-transitive chronological composition of isolated Morse moves. -/
inductive MorseLedgerTrace : MorseLedger → MorseLedger → Prop
  | refl (L : MorseLedger) : MorseLedgerTrace L L
  | cons {L M R : MorseLedger} (step : MorseLedgerStep L M)
      (tail : MorseLedgerTrace M R) : MorseLedgerTrace L R

namespace MorseLedgerTrace

/-- Concatenation of two finite event schedules. -/
theorem trans {L M R : MorseLedger}
    (hLM : MorseLedgerTrace L M) (hMR : MorseLedgerTrace M R) :
    MorseLedgerTrace L R := by
  induction hLM with
  | refl => exact hMR
  | cons step tail ih => exact .cons step (ih hMR)

/-- A finite chronological schedule preserves `delta` from its first regular
slice to its last regular slice. -/
theorem delta_eq {L R : MorseLedger} (h : MorseLedgerTrace L R) :
    L.delta = R.delta := by
  induction h with
  | refl => rfl
  | cons step tail ih => exact step.delta_eq.trans ih

/-- Reverse a finite event schedule. -/
theorem symm {L R : MorseLedger} (h : MorseLedgerTrace L R) :
    MorseLedgerTrace R L := by
  induction h with
  | refl L => exact .refl L
  | @cons L M R step tail ih =>
      exact ih.trans (.cons step.symm (.refl L))

end MorseLedgerTrace

namespace MorseLedger

/-- Canonical framed link for a parity: the empty link for `0`, and one
class-zero circle for `1`. -/
def canonical (d : ZMod 2) : MorseLedger :=
  if d = 0 then [] else [0]

@[simp] theorem canonical_zero : canonical 0 = [] := by simp [canonical]

@[simp] theorem canonical_one : canonical 1 = [0] := by simp [canonical]

@[simp] theorem delta_canonical (d : ZMod 2) : (canonical d).delta = d := by
  have hle : d.val ≤ 1 := Nat.lt_succ_iff.mp d.val_lt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hzero | hone
  · have hd : d = 0 := (ZMod.val_eq_zero d).mp hzero
    subst d
    rw [canonical_zero, delta_nil]
  · have hd : d = 1 := (ZMod.val_eq_one (by norm_num) d).mp hone
    subst d
    rw [canonical_one, delta_cons, delta_nil]
    decide

/-- Repeated saddle merges reduce every nonempty ledger to one component; a final
class-one death removes that component exactly in parity zero. -/
theorem trace_to_canonical : ∀ L : MorseLedger,
    MorseLedgerTrace L (canonical L.delta)
  | [] => by simp; exact .refl []
  | [β] => by
      fin_cases β
      · simp [canonical]
        exact .refl [0]
      · simp [canonical]
        exact .cons (.death []) (.refl [])
  | β₁ :: β₂ :: tail => by
      let βhat : ZMod 2 := β₁ + β₂ + 1
      have hstep : MorseLedgerStep (β₁ :: β₂ :: tail) (βhat :: tail) :=
        .saddleMerge β₁ β₂ βhat tail rfl
      have hdelta : MorseLedger.delta (β₁ :: β₂ :: tail) =
          MorseLedger.delta (βhat :: tail) :=
        hstep.delta_eq
      exact .cons hstep (by
        simpa only [hdelta] using trace_to_canonical (βhat :: tail))
  termination_by L => L.length
  decreasing_by simp_wf

/-- The ledger invariant is complete for the abstract Morse moves: two framed
one-manifold ledgers are connected exactly when their `delta` values agree. -/
theorem exists_trace_iff_delta_eq {L R : MorseLedger} :
    Nonempty (MorseLedgerTrace L R) ↔ L.delta = R.delta := by
  constructor
  · rintro ⟨h⟩
    exact h.delta_eq
  · intro hδ
    refine ⟨(trace_to_canonical L).trans ?_⟩
    have hcanon : canonical L.delta = canonical R.delta := congrArg canonical hδ
    rw [hcanon]
    exact (trace_to_canonical R).symm

end MorseLedger

end Submission
