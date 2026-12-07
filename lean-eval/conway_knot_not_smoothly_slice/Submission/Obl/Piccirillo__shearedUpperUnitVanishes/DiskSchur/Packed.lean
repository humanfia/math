-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Packed.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Blocks
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Backward
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.WordTape
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.ProductWords

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Packed.lean. -/

/-! Tables extracted from the two dotted-disk computations at o145,
issue/disk-computation 989b770. The matching indices are local to each stage.
The final destination of each stage is its orientation row. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

open Lookup (key probe emptyProduct)

theorem Lookup.withFallback_eq (L : Lookup) (f : ProductTable)
    (h : ∀ a b c d e v, L.find a b c d e = some v → v = f a b c d e) : L.withFallback f = f := by
  funext a b c d e
  unfold withFallback
  cases he : L.find a b c d e with
  | none => rfl
  | some v => exact h _ _ _ _ _ v he

/-- Check one physical table slot against the actual composition of dotted
surfaces. There are finitely many slots, and empty ones require no equation. -/
def Lookup.slotCheck (L : Lookup) (f : ProductTable) (i : ℕ) : Bool :=
  let v := readBank L.slots i
  let k := v % 1099511627776 - 1
  if v = 0 then true else decide (unpackProduct (v >>> 40) =
    f (k / 1073741824) (k / 4194304 % 256) (k / 16384 % 256) (k / 128 % 128) (k % 128))

/-- The five coordinates encoded by one physical product slot. -/
structure Query where
  src : ℕ
  mid : ℕ
  dst : ℕ
  first : ℕ
  second : ℕ
  deriving DecidableEq

def Query.read (q : Query) (f : ProductTable) := f q.src q.mid q.dst q.first q.second

def Lookup.queryAt (L : Lookup) (i : ℕ) : Query :=
  let k := readBank L.slots i % 1099511627776 - 1
  ⟨k / 1073741824,k / 4194304 % 256,k / 16384 % 256,k / 128 % 128,k % 128⟩

def Lookup.resultAt (L : Lookup) (i : ℕ) := unpackProduct (readBank L.slots i >>> 40)

/-- Every matching-table result is a list of genuine dotted masks. -/
theorem Lookup.resultAt_bounded (L : Lookup) (i : ℕ) :
    ∀ p ∈ L.resultAt i, p.1 < 128 := by
  exact unpackProduct_bounded _

theorem Lookup.slotCheck_result (L : Lookup) (f : ProductTable) (i : ℕ)
    (nonempty : readBank L.slots i ≠ 0) :
    L.slotCheck f i = true ↔ L.resultAt i = (L.queryAt i).read f := by
  simp only [slotCheck,nonempty,ite_false,decide_eq_true_eq]
  rfl

private theorem probe_hit (L : Lookup) (k fuel i z : ℕ) (hi : i < 2^L.bits)
    (h : probe L k fuel i = some z) : ∃ j < 2^L.bits,
      let v := readBank L.slots j
      v ≠ 0 ∧ v % 1099511627776 = k+1 ∧ v >>> 40 = z := by
  induction fuel generalizing i with
  | zero => simp [probe] at h
  | succ n ih =>
    rw [probe] at h
    split at h
    · contradiction
    · rename_i hn
      split at h
      · rename_i hk
        exact ⟨i,hi,hn,hk,Option.some.inj h⟩
      · exact ih _ (Nat.mod_lt _ (by positivity)) h

/-- Slotwise checks suffice for every product lookup, including arbitrary
requests outside the ranges recorded in the stage. -/
theorem Lookup.eq_of_slots (L : Lookup) (f : ProductTable)
    (ok : ∀ i < 2^L.bits, L.slotCheck f i = true) : L.withFallback f = f := by
  apply L.withFallback_eq
  intro a b c d e v found
  unfold find at found
  split at found
  · rename_i bounds
    rcases bounds with ⟨ha,hb,hc,hd,he⟩
    change (probe L (key a b c d e) L.probes (L.index (key a b c d e))).map unpackProduct = some v at found
    cases hz : probe L (key a b c d e) L.probes (L.index (key a b c d e)) with
    | none => simp [hz] at found
    | some z =>
      have hv : unpackProduct z = v := by simpa only [hz,Option.map_some,Option.some.injEq] using found
      obtain ⟨j,hj,hn,hk,hy⟩ := probe_hit L _ _ _ _ (Nat.mod_lt _ (by positivity)) hz
      have hh := ok j hj
      simp only [slotCheck,hn,ite_false,hk,Nat.add_sub_cancel_right,decide_eq_true_eq,hy] at hh
      have h₁ : key a b c d e / 1073741824 = a := by unfold key; omega
      have h₂ : key a b c d e / 4194304 % 256 = b := by unfold key; omega
      have h₃ : key a b c d e / 16384 % 256 = c := by unfold key; omega
      have h₄ : key a b c d e / 128 % 128 = d := by unfold key; omega
      have h₅ : key a b c d e % 128 = e := by unfold key; omega
      simpa only [h₁,h₂,h₃,h₄,h₅,← hv] using hh
  · contradiction

private theorem hit_step (L : Lookup) (f : ProductTable) (m : ℕ → ℕ) (src : ℕ)
    (p : Pivot) (r : Row) (h : L.hits m src p r = true) :
    step (L.withFallback f) m src p r = step (L.withFallback emptyProduct) m src p r := by
  unfold step
  congr 1
  apply List.flatMap_congr
  intro a ha
  by_cases e : a.dest = p.upper
  · simp only [redirect,e,ite_true]
    apply List.flatMap_congr
    intro b hb
    have hh := List.all_eq_true.mp h a ha
    simp only [e,ite_true] at hh
    have found := List.all_eq_true.mp hh b hb
    cases he : L.find src (m p.upper) (m b.dest) a.dots b.dots with
    | none => simp [he] at found
    | some z => simp [productTerms,Lookup.withFallback,he]
  · simp [redirect,e]

theorem Lookup.checked_sound (L : Lookup) (f : ProductTable) (m : ℕ → ℕ) (src : ℕ)
    (S : Schedule) (limit fuel : ℕ) (r out : Row) (h : L.checked m src S limit fuel r = some out) :
    replay (L.withFallback f) m src S limit fuel r = out := by
  induction fuel generalizing r with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [checked] at h
    rw [replay]
    split
    · rename_i hj
      rw [ite_eq_left hj] at h
      split at h
      · rename_i hh
        rw [hit_step L f m src _ r hh]
        exact ih _ h
      · contradiction
    · rename_i hj
      rw [ite_eq_right hj] at h
      exact Option.some.inj h

theorem Stage.ordered (S : Stage) (h : ∀ j < S.count, S.pivotCheck j = true) : Ordered S.schedule := by
  constructor
  · intro j hj
    have hp := of_decide_eq_true (Bool.and_eq_true_iff.mp (h j hj)).1
    change S.rank (S.pivot j).upper = j
    rw [rank,hp.2.1]
    split <;> omega
  · intro j hj t ht
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (h j hj)).2 t ht)

theorem Stage.survivor_checked (S : Stage) {f : ProductTable} {F : Type*} [CommRing F]
    (A : Interpretation f F) (v : ℕ → F) (hs : Ordered S.schedule) (i : ℕ) (hi : S.role i = 0)
    (hlook : S.lookup.withFallback f = f) (ok : S.sourceCheck i = true)
    (kept : ∀ t ∈ S.after i, S.count ≤ S.rank t.dest) :
    action A S.matching (lift A S.matching S.schedule v S.count) (S.matching i) (S.before i) =
      action A S.matching v (S.matching i) (S.after i) := by
  apply survivor A _ _ hs v _ _ _ _ kept
  change replay f S.matching (S.matching i) S.schedule S.count S.count (S.before i) = S.after i
  rw [← hlook]
  apply Lookup.checked_sound
  simpa [sourceCheck,hi] using ok

/-- Apply a completely checked numerical stage to any certified geometric
product table and external coloring. -/
theorem Stage.Certified.survivor {S : Stage} (C : S.Certified) {f : ProductTable}
    {F : Type*} [CommRing F] (A : Interpretation f F) (v : ℕ → F)
    (hlook : ∀ j < 2^S.lookup.bits, S.lookup.slotCheck f j = true)
    (i : ℕ) (hi : i < S.size) (hrole : S.role i = 0) :
    action A S.matching (lift A S.matching S.schedule v S.count) (S.matching i) (S.before i) =
      action A S.matching v (S.matching i) (S.after i) := by
  apply S.survivor_checked A v (S.ordered C.pivots) i hrole
    (S.lookup.eq_of_slots f hlook) (C.columns i hi)
  intro t ht
  have hh := C.roles i hi
  simp only [roleCheck,hrole,ite_true] at hh
  have hk := of_decide_eq_true (List.all_eq_true.mp hh t ht)
  simp [rank,hk.2]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
