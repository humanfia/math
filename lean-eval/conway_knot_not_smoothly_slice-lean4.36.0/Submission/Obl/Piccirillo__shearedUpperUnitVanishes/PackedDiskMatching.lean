-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/PackedDiskMatching.lean.
import Mathlib

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching

/-- Matchings use one hexadecimal digit for each endpoint. -/
def digit (word i : ℕ) : ℕ := (word >>> (4*i)) % 16

@[mk_iff isMatchingConditions] structure IsMatching (n word : ℕ) : Prop where
  bounded : ∀ i : Fin n, digit word i.val < n
  involution : ∀ i : Fin n, digit word (digit word i.val) = i.val
  free : ∀ i : Fin n, digit word i.val ≠ i.val

scoped instance (n word : ℕ) : Decidable (IsMatching n word) :=
  decidable_of_iff _ (isMatchingConditions ..).symm

variable {n word : ℕ} (M : IsMatching n word)

def IsMatching.mate (i : Fin n) : Fin n := ⟨digit word i.val,M.bounded i⟩

theorem IsMatching.mate_mate (i : Fin n) : M.mate (M.mate i) = i := Fin.ext (M.involution i)

theorem IsMatching.mate_ne (i : Fin n) : M.mate i ≠ i := fun h => M.free i (Fin.ext_iff.mp h)

/-- The lesser of a pair of boundary indices names the open arc. -/
abbrev OpenArc := {i : Fin n // i < M.mate i}

def IsMatching.owner (i : Fin n) : OpenArc M := by
  by_cases h : i < M.mate i
  · exact ⟨i,h⟩
  · exact ⟨M.mate i, by rw [M.mate_mate]; exact lt_of_le_of_ne (le_of_not_gt h) (M.mate_ne i)⟩

theorem IsMatching.owner_val (i : Fin n) : (M.owner i).val.val = min i.val (digit word i.val) := by
  by_cases h : i < M.mate i
  · simp [IsMatching.owner,h,min_eq_left (le_of_lt h : i.val ≤ digit word i.val)]
  · simp only [IsMatching.owner,dite_eq_right h,min_eq_right (le_of_not_gt h : digit word i.val ≤ i.val)]
    rfl

theorem IsMatching.owner_self (i : OpenArc M) : M.owner i.val = i := by
  simp [IsMatching.owner,i.property]

theorem IsMatching.owner_mate (i : Fin n) : M.owner (M.mate i) = M.owner i := by
  apply Subtype.ext
  apply Fin.ext
  rw [M.owner_val,M.owner_val]
  exact (congrArg (min (digit word i.val)) (M.involution i)).trans (min_comm _ _)

/-- The list of old endpoints followed by four crossing corners. The wire
involution joins equal arc IDs and fixes all surviving frontier endpoints. -/
structure Layout where
  before : ℕ
  after : ℕ
  wire : ℕ
  output : ℕ

/-- The parent forest supplies short edge paths to the least original
endpoint of every component. A single closed component is recorded by its
least endpoint, or by the sentinel 16 when no component closed. -/
structure Move where
  source : ℕ
  vertical : Bool
  target : ℕ
  root : ℕ
  parent : ℕ
  depth : ℕ
  owner : ℕ
  closed : ℕ

variable (G : Layout) (T : Move)

abbrev Size := G.before + 4

def pair (i : ℕ) : ℕ := if i < G.before then digit T.source i
  else G.before + ((i-G.before) ^^^ (if T.vertical then 3 else 2))

def wireAt (i : ℕ) : ℕ := digit G.wire i
def outputAt (i : ℕ) : ℕ := digit G.output i
def rootAt (i : ℕ) : ℕ := digit T.root i
def parentAt (i : ℕ) : ℕ := digit T.parent i
def depthAt (i : ℕ) : ℕ := digit T.depth i
def ownerAt (i : ℕ) : ℕ := digit T.owner i

@[mk_iff forestOKConditions] structure ForestOK : Prop where
  pair_lt : ∀ i : Fin (Size G), pair G T i.val < Size G
  wire_lt : ∀ i : Fin (Size G), wireAt G i.val < Size G
  root_le : ∀ i : Fin (Size G), rootAt T i.val ≤ i.val
  root_pair : ∀ i : Fin (Size G), rootAt T (pair G T i.val) = rootAt T i.val
  root_wire : ∀ i : Fin (Size G), rootAt T (wireAt G i.val) = rootAt T i.val
  descend : ∀ i : Fin (Size G), i.val ≠ rootAt T i.val →
    (parentAt T i.val = pair G T i.val ∨ parentAt T i.val = wireAt G i.val) ∧
      depthAt T (parentAt T i.val) < depthAt T i.val

scoped instance : Decidable (ForestOK G T) :=
  decidable_of_iff _ (forestOKConditions ..).symm

/-- The component labels agree exactly with the new boundary matching and
the closed-circle order returned by the disk computation. -/
@[mk_iff outputOKConditions] structure OutputOK : Prop where
  oldMatch : IsMatching G.before T.source
  newMatch : IsMatching G.after T.target
  bound : Size G ≤ 16
  out_lt : ∀ k : Fin G.after, outputAt G k.val < Size G
  closed_ok : T.closed = 16 ∨ T.closed < Size G ∧ rootAt T T.closed = T.closed
  out_open : ∀ k : Fin G.after, rootAt T (outputAt G k.val) ≠ T.closed
  out_label : ∀ k : Fin G.after, ownerAt T (rootAt T (outputAt G k.val)) = min k.val (digit T.target k.val)
  out_mate : ∀ k : Fin G.after,
    rootAt T (outputAt G (digit T.target k.val)) = rootAt T (outputAt G k.val)
  total : ∀ i : Fin (Size G), rootAt T i.val ≠ T.closed →
    ownerAt T (rootAt T i.val) < G.after ∧
      rootAt T (outputAt G (ownerAt T (rootAt T i.val))) = rootAt T i.val

scoped instance : Decidable (OutputOK G T) :=
  decidable_of_iff _ (outputOKConditions ..).symm

/-- On the combined pre-attachment port list, the only identifications are
the two local matchings and equality of the wire on a glued port. -/
def Stride (i j : Fin (Size G)) : Prop := pair G T i.val = j.val ∨ wireAt G i.val = j.val

abbrev Pieces := Quot (Stride G T)

variable {G T}

theorem root_lt (F : ForestOK G T) (i : Fin (Size G)) : rootAt T i.val < Size G :=
  lt_of_le_of_lt (F.root_le i) i.isLt

private def representative (F : ForestOK G T) (i : Fin (Size G)) : Fin (Size G) :=
  ⟨rootAt T i.val,root_lt F i⟩

theorem path_to_root (F : ForestOK G T) (i : Fin (Size G)) :
    Quot.mk (Stride G T) i = Quot.mk _ (representative F i) := by
  by_cases h : i.val = rootAt T i.val
  · exact congrArg (Quot.mk _) (Fin.ext h)
  obtain ⟨edge,drop⟩ := F.descend i h
  have hp : parentAt T i.val < Size G := by
    rcases edge with e | e
    · rw [e]; exact F.pair_lt i
    · rw [e]; exact F.wire_lt i
  let j : Fin (Size G) := ⟨parentAt T i.val,hp⟩
  have step : Stride G T i j := edge.imp Eq.symm Eq.symm
  have same : representative F j = representative F i := by
    apply Fin.ext
    change rootAt T (parentAt T i.val) = rootAt T i.val
    rcases edge with e | e
    · rw [e]; exact F.root_pair i
    · rw [e]; exact F.root_wire i
  exact (Quot.sound step).trans ((path_to_root F j).trans (congrArg (Quot.mk _) same))
termination_by depthAt T i.val

def readRoot (F : ForestOK G T) : Pieces G T → Fin (Size G) :=
  Quot.lift (representative F) (by
    intro i j h
    apply Fin.ext
    rcases h with h | h
    · exact (F.root_pair i).symm.trans (congrArg (rootAt T) h)
    · exact (F.root_wire i).symm.trans (congrArg (rootAt T) h))

theorem root_idem (F : ForestOK G T) (i : Fin (Size G)) :
    rootAt T (rootAt T i.val) = rootAt T i.val :=
  (congrArg (fun z => (readRoot F z).val) (path_to_root F i)).symm

abbrev Roots (G : Layout) (T : Move) := {i : Fin (Size G) // rootAt T i.val = i.val}

def forestPieces (F : ForestOK G T) : Pieces G T ≃ Roots G T where
  toFun z := ⟨readRoot F z,by induction z using Quot.ind with | _ i => exact root_idem F i⟩
  invFun i := Quot.mk _ i.val
  left_inv z := by induction z using Quot.ind with | _ i => exact (path_to_root F i).symm
  right_inv i := Subtype.ext (Fin.ext i.property)

abbrev ClosedCount (T : Move) := if T.closed = 16 then 0 else 1

private theorem closed_lt {T : Move} (O : OutputOK G T) (h : T.closed ≠ 16) :
    T.closed < Size G ∧ rootAt T T.closed = T.closed := O.closed_ok.resolve_left h

private def atOutput (F : ForestOK G T) (O : OutputOK G T) (k : Fin G.after) : Roots G T :=
  ⟨⟨_,root_lt F ⟨outputAt G k.val,O.out_lt k⟩⟩,root_idem F ⟨_,O.out_lt k⟩⟩

private def classify (O : OutputOK G T) (i : Roots G T) :
    Fin (ClosedCount T) ⊕ OpenArc O.newMatch :=
  if h : i.val.val = T.closed then .inl ⟨0,by
    have hh : T.closed ≠ 16 := by have := i.val.isLt; have := O.bound; omega
    simp [ClosedCount,hh]⟩
  else .inr (O.newMatch.owner ⟨ownerAt T i.val.val,by
    simpa only [i.property] using (O.total i.val (by simpa only [i.property] using h)).1⟩)

private def fromClass (F : ForestOK G T) (O : OutputOK G T) :
    Fin (ClosedCount T) ⊕ OpenArc O.newMatch → Roots G T
  | .inl i => by
    have h : T.closed ≠ 16 := by intro h; have := i.isLt; simp [ClosedCount,h] at this
    exact ⟨⟨T.closed,(closed_lt O h).1⟩,(closed_lt O h).2⟩
  | .inr k => atOutput F O k.val

/-- The forest certificate recovers the new open matching, with an additional
circle precisely when the trace records one. -/
def outputPieces (F : ForestOK G T) (O : OutputOK G T) :
    Roots G T ≃ Fin (ClosedCount T) ⊕ OpenArc O.newMatch where
  toFun := classify O
  invFun := fromClass F O
  left_inv i := by
    by_cases h : i.val.val = T.closed
    · unfold classify
      rw [dite_eq_left h]
      exact Subtype.ext (Fin.ext h.symm)
    · let k : Fin G.after := ⟨ownerAt T i.val.val,by
        simpa only [i.property] using (O.total i.val (by simpa only [i.property] using h)).1⟩
      have hk : rootAt T (outputAt G k.val) = i.val.val := by
        simpa only [i.property] using (O.total i.val (by simpa only [i.property] using h)).2
      unfold classify
      rw [dite_eq_right h]
      apply Subtype.ext
      apply Fin.ext
      change rootAt T (outputAt G (O.newMatch.owner k).val.val) = i.val.val
      rw [O.newMatch.owner_val]
      by_cases hm : k.val ≤ digit T.target k.val
      · rwa [min_eq_left hm]
      · rw [min_eq_right (le_of_not_ge hm)]
        exact (O.out_mate k).trans hk
  right_inv x := by
    rcases x with i | k
    · have h : (fromClass F O (.inl i)).val.val = T.closed := rfl
      unfold classify
      rw [dite_eq_left h]
      apply congrArg Sum.inl
      apply Fin.ext
      have hi := i.isLt
      by_cases hc : T.closed = 16 <;> simp_all [ClosedCount]
    · have h : (fromClass F O (.inr k)).val.val ≠ T.closed := O.out_open k.val
      unfold classify
      rw [dite_eq_right h]
      apply congrArg Sum.inr
      have eq : ownerAt T (rootAt T (outputAt G k.val.val)) = k.val.val := by
        rw [O.out_label k.val]
        exact min_eq_left (le_of_lt k.property)
      convert O.newMatch.owner_self k using 2
      exact Fin.ext eq

def matchingPieces (F : ForestOK G T) (O : OutputOK G T) :
    Pieces G T ≃ Fin (ClosedCount T) ⊕ OpenArc O.newMatch :=
  (forestPieces F).trans (outputPieces F O)

theorem matching_output (F : ForestOK G T) (O : OutputOK G T) (k : Fin G.after) :
    matchingPieces F O (Quot.mk _ ⟨outputAt G k.val,O.out_lt k⟩) = .inr (O.newMatch.owner k) := by
  change classify O (atOutput F O k) = _
  unfold classify
  rw [dite_eq_right (show (atOutput F O k).val.val ≠ T.closed from O.out_open k)]
  apply congrArg Sum.inr
  have e : ownerAt T (rootAt T (outputAt G k.val)) = (O.newMatch.owner k).val.val :=
    (O.out_label k).trans (O.newMatch.owner_val k).symm
  convert O.newMatch.owner_self (O.newMatch.owner k) using 2
  exact Fin.ext e

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching
