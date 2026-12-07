-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Recorded.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Packed
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PartialProduct

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Recorded.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

variable {F : Type*} [CommRing F]

/-- A key belongs to the finite set where a geometric product was checked. -/
def Lookup.Recorded (L : Lookup) (q : Query) : Prop :=
  ∃ i < 2^L.bits, readBank L.slots i ≠ 0 ∧ L.queryAt i = q

noncomputable def Lookup.onRecorded (L : Lookup) (f : ProductTable) : PartialProduct.Lookup := by
  classical
  exact fun a b c d e => if L.Recorded ⟨a,b,c,d,e⟩ then some (f a b c d e) else none

noncomputable def Lookup.complete (L : Lookup) (f : ProductTable) : ProductTable :=
  PartialProduct.table (L.onRecorded f)

theorem Lookup.complete_slots (L : Lookup) (f : ProductTable)
    (ok : ∀ i < 2^L.bits, L.slotCheck f i = true) (i : ℕ) (hi : i < 2^L.bits) :
    L.slotCheck (L.complete f) i = true := by
  classical
  by_cases empty : readBank L.slots i = 0
  · simp [slotCheck,empty]
  · apply (L.slotCheck_result _ i empty).2
    let q := L.queryAt i
    have recorded : L.Recorded q := ⟨i,hi,empty,rfl⟩
    calc
      L.resultAt i = q.read f := (L.slotCheck_result f i empty).1 (ok i hi)
      _ = q.read (L.complete f) := by
        change _ = ((if L.Recorded q then some (q.read f) else none).getD _)
        rw [ite_eq_left recorded]
        rfl

def Query.ValueLaw (q : Query) (xs : List (ℕ × ℤ)) (v : ℕ → ℕ → ℕ → F) : Prop :=
  (xs.map (fun p => (p.2 : F) * v q.src q.dst p.1)).sum =
    v q.src q.mid q.first * v q.mid q.dst q.second

/-- Choosing the geometric product on physical keys and a formal composite
elsewhere gives a total, multiplicative interpretation. A color check is
needed at each occupied slot only. -/
theorem Lookup.partial_correct (L : Lookup) (f : ProductTable)
    (v : ℕ → ℕ → ℕ → F) (ok : ∀ i < 2^L.bits, L.slotCheck f i = true)
    (value : ∀ i < 2^L.bits, readBank L.slots i ≠ 0 →
      (L.queryAt i).ValueLaw (L.resultAt i) v) :
    PartialProduct.Correct (L.onRecorded f) v := by
  have witness (a b c d e : ℕ) (xs : List (ℕ × ℤ))
      (hit : L.onRecorded f a b c d e = some xs) :
      ∃ i, L.queryAt i = ⟨a,b,c,d,e⟩ ∧ L.resultAt i = xs ∧
        (L.queryAt i).ValueLaw (L.resultAt i) v := by
    classical
    by_cases h : L.Recorded ⟨a,b,c,d,e⟩
    · have records : f a b c d e = xs := by simpa only [Lookup.onRecorded,h,ite_true,Option.some.injEq] using hit
      obtain ⟨i,hi,hn,hq⟩ := h
      have result := (L.slotCheck_result f i hn).1 (ok i hi)
      rw [hq] at result
      exact ⟨i,hq,result.trans records,value i hi hn⟩
    · simp [Lookup.onRecorded,h] at hit
  constructor
  · intro a b c d e xs hit
    obtain ⟨i,hq,hr,_⟩ := witness a b c d e xs hit
    have bd : (L.queryAt i).first < 128 := Nat.mod_lt _ (by decide)
    have be : (L.queryAt i).second < 128 := Nat.mod_lt _ (by decide)
    rw [hq] at bd be
    exact ⟨bd,be,hr ▸ L.resultAt_bounded i⟩
  · intro a b c d e xs hit
    obtain ⟨i,hq,hr,law⟩ := witness a b c d e xs hit
    rw [hq,hr] at law
    exact law

noncomputable def Lookup.interpret (L : Lookup) (f : ProductTable)
    (v : ℕ → ℕ → ℕ → F) (ok : ∀ i < 2^L.bits, L.slotCheck f i = true)
    (value : ∀ i < 2^L.bits, readBank L.slots i ≠ 0 → (L.queryAt i).ValueLaw (L.resultAt i) v) :
    Interpretation (L.complete f) F :=
  ⟨PartialProduct.extend v,PartialProduct.product _ _ (L.partial_correct f v ok value)⟩

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
