-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/Incidence.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.EndpointData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Eliminate

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/Incidence.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

/-- Dot masks and integer coefficients at one source-target pair. The index
in a Term is a target in an outgoing column and a source in an incoming row. -/
def valuesAt (i : ℕ) : Row → List (ℕ × ℤ)
  | [] => []
  | t :: rest => if t.dest = i then (t.dots,t.coeff) :: valuesAt i rest else valuesAt i rest

private theorem present_of_values {i : ℕ} {xs : Row} (h : valuesAt i xs ≠ []) :
    ∃ t ∈ xs, t.dest = i := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons t xs ih =>
    by_cases e : t.dest = i
    · exact ⟨t,List.mem_cons_self,e⟩
    · obtain ⟨a,ha,et⟩ := ih (by simpa [valuesAt,e] using h)
      exact ⟨a,List.mem_cons_of_mem _ ha,et⟩

def evalDots {F : Type*} [CommRing F] (χ : ℕ → F) : List (ℕ × ℤ) → F
  | [] => 0
  | (d,k) :: rest => (k : F) * χ d + evalDots χ rest

theorem action_delta {T : ProductTable} {F : Type*} [CommRing F]
    (A : Interpretation T F) (m : ℕ → ℕ) (src z : ℕ) (r : Row) :
    action A m (delta z) src r = evalDots (A.value src (m z)) (valuesAt z r) := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    change (t.coeff : F) * (A.value src (m t.dest) t.dots * delta z t.dest) +
      action A m (delta z) src r = _
    rw [ih]
    by_cases h : t.dest = z
    · simp [valuesAt,h,delta,evalDots]
    · simp [valuesAt,h,delta]

/-- A forward check visits each destination occurring in an outgoing column.
An equality of dot lists accounts for multiplicities as well as ordering. -/
def checkColumn (out inc : ℕ → Row) (keepRow : ℕ → Bool) (i : ℕ) : Bool :=
  (out i).all fun t => if keepRow t.dest then
    decide (valuesAt t.dest (out i) = valuesAt i (inc t.dest)) else true

/-- The reverse direction also visits entries absent from an outgoing column. -/
def checkIncoming (out inc : ℕ → Row) (keepCol : ℕ → Bool) (z : ℕ) : Bool :=
  (inc z).all fun t => if keepCol t.dest then
    decide (valuesAt z (out t.dest) = valuesAt t.dest (inc z)) else true

theorem valuesAt_eq (out inc : ℕ → Row) {keepCol keepRow : ℕ → Bool} {z i : ℕ}
    (hi : keepCol i = true) (hz : keepRow z = true)
    (forward : checkColumn out inc keepRow i = true) (back : checkIncoming out inc keepCol z = true) :
    valuesAt z (out i) = valuesAt i (inc z) := by
  by_cases h : valuesAt z (out i) = []
  · by_cases k : valuesAt i (inc z) = []
    · rw [h,k]
    · obtain ⟨t,ht,e⟩ := present_of_values k
      have hh := List.all_eq_true.mp back t ht
      simpa only [e,hi,ite_true,decide_eq_true_eq] using hh
  · obtain ⟨t,ht,e⟩ := present_of_values h
    have hh := List.all_eq_true.mp forward t ht
    simpa only [e,hz,ite_true,decide_eq_true_eq] using hh

/-- A sparse two-way incidence check for the raw expanded or reduced table.
The final possible destination is the stage's marked row. -/
def Stage.incidenceAt (S : Stage) (final : Bool) (inc : ℕ → Row) (n : ℕ) : Bool :=
  (if n < S.size ∧ S.keepColumn final n = true then
    checkColumn (S.columnsAt final) inc (S.keepRow final) n else true) &&
  (if S.keepRow final n then checkIncoming (S.columnsAt final) inc (S.keepColumn final) n else true)

theorem Stage.incidence_eq (S : Stage) (final : Bool) (inc : ℕ → Row)
    (all : ∀ n ≤ S.size, S.incidenceAt final inc n = true)
    (i : ℕ) (hi : i < S.size) (ci : S.keepColumn final i = true)
    (z : ℕ) (hz : z ≤ S.size) (cz : S.keepRow final z = true) :
    valuesAt z (S.columnsAt final i) = valuesAt i (inc z) := by
  apply valuesAt_eq _ _ ci cz
  · have hh := (Bool.and_eq_true_iff.mp (all i hi.le)).1
    simpa only [hi,ci,and_self,ite_true] using hh
  · have hh := (Bool.and_eq_true_iff.mp (all z hz)).2
    simpa only [cz,ite_true] using hh

/-- The incoming sparse row expressed as a colored scalar matrix entry. -/
def Stage.rowEntry {T : ProductTable} {F : Type*} [CommRing F]
    (S : Stage) (A : Interpretation T F) (inc : ℕ → Row) (z i : ℕ) : F :=
  evalDots (A.value (S.matching i) (S.matching z)) (valuesAt i (inc z))

theorem Stage.agrees_of_incidence {T : ProductTable} {F : Type*} [CommRing F]
    (S : Stage) (A : Interpretation T F) (inc : ℕ → Row)
    (all : ∀ n ≤ S.size, S.incidenceAt false inc n = true) : S.Agrees A (S.rowEntry A inc) := by
  intro z hz rz i hi ri
  have e := S.incidence_eq false inc all i hi (by simp [keepColumn,ri]) z hz (by simp [keepRow,rz])
  change valuesAt z (S.before i) = valuesAt i (inc z) at e
  change _ = action A S.matching (delta z) (S.matching i) (S.before i)
  rw [action_delta,e]
  rfl

/-- Both endpoint matrices may be supplied in the incoming-row format of
the crossing and closure readers. -/
theorem Stage.Certified.incoming_survivor {T : ProductTable} {F : Type*} [CommRing F]
    {S : Stage} (C : S.Certified) (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true) (raw final : ℕ → Row)
    (start : ∀ n ≤ S.size, S.incidenceAt false raw n = true)
    (finish : ∀ n ≤ S.size, S.incidenceAt true final n = true)
    (z : ℕ) (hz : z ≤ S.size) (rz : S.role z = 0)
    (i : ℕ) (hi : i < S.size) (ri : S.role i = 0) :
    S.eliminate (S.rowEntry A raw) S.count z i = S.rowEntry A final z i := by
  rw [C.actual_survivor A look _ (S.agrees_of_incidence A raw start) z hz rz i hi ri,action_delta]
  have e := S.incidence_eq true final finish i hi (by simp [Stage.keepColumn,ri])
    z hz (by simp [Stage.keepRow,rz])
  change valuesAt z (S.after i) = valuesAt i (final z) at e
  rw [e]
  rfl

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
