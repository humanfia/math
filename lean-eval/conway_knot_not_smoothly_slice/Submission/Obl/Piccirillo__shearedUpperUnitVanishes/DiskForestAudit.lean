-- Adapted from LOT o145, a1661424 at a1661424d574, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskForestAudit.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger

/- From this LOT tree, root/x0402 at 53c39b08cdf3, DiskForestAudit.lean,
following the port audit of root/x0137 at 0917867. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestAudit

open PackedDiskMatching DiskMatchingLedger

/-- Read all bounds and incidence data at a given endpoint together. -/
def node (G : Layout) (T : Move) (i : ℕ) : Bool :=
  let a := pair G T i
  let w := wireAt G i
  let r := rootAt T i
  let p := parentAt T i
  let t := ownerAt T r
  a < Size G && w < Size G && r ≤ i &&
    rootAt T a == r && rootAt T w == r &&
    (i == r || ((p == a || p == w) && depthAt T p < depthAt T i)) &&
    (r == T.closed || (t < G.after && rootAt T (outputAt G t) == r))

def mate (n word i : ℕ) : Bool :=
  let j := digit word i
  j < n && digit word j == i && j != i

def boundary (G : Layout) (T : Move) (k : ℕ) : Bool :=
  let i := outputAt G k
  let r := rootAt T i
  let j := digit T.target k
  i < Size G && r != T.closed && ownerAt T r == min k j &&
    rootAt T (outputAt G j) == r && mate G.after T.target k

/-- A successful check records each input, output and forest fact at its source port. -/
def check (G : Layout) (T : Move) : Bool :=
  Size G ≤ 16 && (T.closed == 16 || (T.closed < Size G && rootAt T T.closed == T.closed)) &&
    (List.range G.before).all (mate G.before T.source) &&
    (List.range G.after).all (boundary G T) &&
    (List.range (Size G)).all (node G T)

theorem check_sound {G : Layout} {T : Move} (h : check G T = true) :
    ForestOK G T ∧ OutputOK G T := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨size,closed⟩,old⟩,rim⟩,nodes⟩ := h
  simp only [node,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at nodes
  simp only [boundary,mate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,and_assoc] at rim
  simp only [mate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,and_assoc] at old
  constructor
  · refine ⟨fun i => (nodes i i.isLt).1, fun i => (nodes i i.isLt).2.1,
      fun i => (nodes i i.isLt).2.2.1, fun i => (nodes i i.isLt).2.2.2.1,
      fun i => (nodes i i.isLt).2.2.2.2.1, ?_⟩
    exact fun i hi => (nodes i i.isLt).2.2.2.2.2.1.resolve_left hi
  · refine ⟨⟨fun i => (old i i.isLt).1, fun i => (old i i.isLt).2.1,
      fun i => (old i i.isLt).2.2⟩,
      ⟨fun k => (rim k k.isLt).2.2.2.2.1, fun k => (rim k k.isLt).2.2.2.2.2.1,
      fun k => (rim k k.isLt).2.2.2.2.2.2⟩, size, fun k => (rim k k.isLt).1, closed,
      fun k => (rim k k.isLt).2.1, fun k => (rim k k.isLt).2.2.1,
      fun k => (rim k k.isLt).2.2.2.1, ?_⟩
    exact fun i hi => (nodes i i.isLt).2.2.2.2.2.2.resolve_left hi

def checkInput (L : Ledger) (i : ℕ) : Bool :=
  let run := fun v => L.next i v < L.after.size && check L.layout (L.transition i v)
  run true && run false

theorem row_sound {L : Ledger} {i : ℕ} (h : checkInput L i = true) :
    ∀ v : Bool, L.RowOK i v := by
  simp only [checkInput,Bool.and_eq_true,decide_eq_true_eq] at h
  intro v
  cases v
  · exact ⟨h.2.1,check_sound h.2.2⟩
  · exact ⟨h.1.1,check_sound h.1.2⟩

/-- A range of successive inputs can be verified independently of the other ranges. -/
def segment (L : Ledger) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => segment L lo n && checkInput L (lo+n)

theorem in_segment {L : Ledger} {lo n : ℕ} (h : segment L lo n = true)
    {i : ℕ} (left : lo ≤ i) (right : i < lo+n) : ∀ v : Bool, L.RowOK i v := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨before,last⟩ := Bool.and_eq_true_iff.mp h
    by_cases eq : i = lo+n
    · subst i
      exact row_sound last
    · exact ih before (by omega)

theorem segment_add (L : Ledger) (lo a b : ℕ) :
    segment L lo (a+b) = (segment L lo a && segment L (lo+a) b) := by
  induction b with
  | zero => simp [segment]
  | succ b ih =>
    change (segment L lo (a+b) && checkInput L (lo+(a+b))) =
      (segment L lo a && (segment L (lo+a) b && checkInput L ((lo+a)+b)))
    rw [ih,Bool.and_assoc,Nat.add_assoc]

theorem join {L : Ledger} {lo a b : ℕ} (left : segment L lo a = true)
    (right : segment L (lo+a) b = true) : segment L lo (a+b) = true := by
  simp only [segment_add,left,right,Bool.and_self]

theorem valid {L : Ledger} {n : ℕ} (size : L.before.size ≤ n) (h : segment L 0 n = true) :
    L.Valid := fun i => in_segment h (Nat.zero_le _) (by have := i.isLt; omega)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskForestAudit
