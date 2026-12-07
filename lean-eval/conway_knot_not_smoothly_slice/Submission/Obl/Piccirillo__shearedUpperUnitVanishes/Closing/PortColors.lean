-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/PortColors.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Surface

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

namespace PortColors

private def relabel (a b v : ℕ) := if v = max a b then min a b else v

private theorem relabel_eq (a b x y : ℕ) :
    relabel a b x = relabel a b y ↔ x = y ∨ x = a ∧ y = b ∨ x = b ∧ y = a := by
  unfold relabel
  split_ifs <;> omega

private theorem join_size (t : Array ℕ) (a b : ℕ) : (joinPorts t a b).size = t.size := by
  simp only [joinPorts]
  split <;> simp

private theorem get_join (t : Array ℕ) (a b i : ℕ) (h : i < t.size) :
    (joinPorts t a b).getD i i = relabel (t.getD a a) (t.getD b b) (t.getD i i) := by
  simp only [joinPorts]
  split <;> rename_i e
  · rw [e]
    simp [relabel]
  · simp [Array.getD, h, relabel]

/-- A boundary color is constant on each current class of port labels. -/
def Constant {D : Type*} {n : ℕ} (t : Array ℕ) (c : Fin n → D) : Prop :=
  ∀ i j : Fin n, t.getD i i = t.getD j j → c i = c j

private theorem constant_join {D : Type*} {n : ℕ} (t : Array ℕ) (ht : t.size = n)
    (a b : Fin n) (c : Fin n → D) :
    Constant (joinPorts t a b) c ↔ Constant t c ∧ c a = c b := by
  have get (i : Fin n) := get_join t a b i (ht.symm ▸ i.isLt)
  constructor
  · intro h
    constructor
    · intro i j e
      apply h
      rw [get,get,e]
    · apply h
      rw [get,get]
      exact (relabel_eq ..).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · rintro ⟨h,e⟩ i j hij
    rw [get,get,relabel_eq] at hij
    rcases hij with z | ⟨u,v⟩ | ⟨u,v⟩
    · exact h i j z
    · exact (h i a u).trans (e.trans (h j b v).symm)
    · exact (h i b u).trans (e.symm.trans (h j a v).symm)

/-- Join the endpoints of every listed edge in the finite port table. -/
def addEdges {n : ℕ} (t : Array ℕ) (es : List (Fin n × Fin n)) : Array ℕ :=
  es.foldl (fun a p => joinPorts a p.1 p.2) t

theorem constant_addEdges {D : Type*} {n : ℕ} (t : Array ℕ) (ht : t.size = n)
    (es : List (Fin n × Fin n)) (c : Fin n → D) :
    Constant (addEdges t es) c ↔ Constant t c ∧ ∀ e ∈ es, c e.1 = c e.2 := by
  induction es generalizing t with
  | nil => simp [addEdges]
  | cons p es ih =>
    change Constant (addEdges (joinPorts t p.1 p.2) es) c ↔ _
    rw [ih _ ((join_size ..).trans ht), constant_join _ ht]
    simp [and_assoc]

def roots {n : ℕ} (es : List (Fin n × Fin n)) := addEdges (List.range n).toArray es

theorem constant_roots {D : Type*} {n : ℕ} (es : List (Fin n × Fin n)) (c : Fin n → D) :
    Constant (roots es) c ↔ ∀ e ∈ es, c e.1 = c e.2 := by
  rw [roots, constant_addEdges _ (by simp)]
  refine and_iff_right ?_
  intro i j h
  have get (k : Fin n) : (List.range n).toArray.getD k k = k.val := by simp [Array.getD,k.isLt]
  rw [get,get] at h
  exact congrArg c (Fin.ext h)

def index {α : Type*} (ps : List α) (mask : α → ℕ) (i : ℕ) :=
  ps.findIdx fun p => (mask p).testBit i

def representative (mask : ℕ) := (leastBit mask).log2

def Boundary {n : ℕ} (es : List (Fin n × Fin n)) :=
  {c : Fin n → Bool // ∀ e ∈ es, c e.1 = c e.2}

/-- The masks partition the ports. Each assignment which respects the edges
is constant on the indicated classes, and each class can be colored freely. -/
@[mk_iff specification_iff]
structure Specification {α : Type*} {n : ℕ} (es : List (Fin n × Fin n))
    (ps : List α) (mask : α → ℕ) : Prop where
  width : ∀ j : Fin ps.length, mask (ps.get j) < 2^n
  index_lt : ∀ i : Fin n, index ps mask i < ps.length
  rep_lt : ∀ j : Fin ps.length, representative (mask (ps.get j)) < n
  index_rep : ∀ j : Fin ps.length, index ps mask (representative (mask (ps.get j))) = j.val
  bits : ∀ (i : Fin n) (j : Fin ps.length), (mask (ps.get j)).testBit i ↔ index ps mask i = j.val
  edge : es.all (fun (a,b) => index ps mask a == index ps mask b) = true
  path : ∀ i : Fin n, let r := roots es
    let k := representative (mask (ps.get ⟨index ps mask i, index_lt i⟩))
    r.getD i i = r.getD k k

local instance {α : Type*} {n : ℕ} (es : List (Fin n × Fin n))
    (ps : List α) (mask : α → ℕ) : Decidable (Specification es ps mask) :=
  decidable_of_iff _ (specification_iff ..).symm

def check {α : Type*} {n : ℕ} (es : List (Fin n × Fin n)) (ps : List α) (mask : α → ℕ) :=
  decide (Specification es ps mask)

theorem specification_of_check {α : Type*} {n : ℕ} {es : List (Fin n × Fin n)} {ps : List α}
    {mask : α → ℕ} (h : check es ps mask = true) : Specification es ps mask := of_decide_eq_true h

namespace Specification

variable {α : Type*} {n : ℕ} {es : List (Fin n × Fin n)} {ps : List α} {mask : α → ℕ}
  (H : Specification es ps mask)

def owner (i : Fin n) : Fin ps.length := ⟨index ps mask i,H.index_lt i⟩

def rep (j : Fin ps.length) : Fin n :=
  ⟨representative (mask (ps.get j)),H.rep_lt j⟩

theorem owner_rep (j : Fin ps.length) : H.owner (H.rep j) = j := Fin.ext (H.index_rep j)

theorem root_owner (c : Boundary es) (i : Fin n) : c.val i = c.val (H.rep (H.owner i)) :=
  ((constant_roots es c.val).mpr c.property) i _ (H.path i)

def chart : Boundary es ≃ (Fin ps.length → Bool) where
  toFun c j := c.val (H.rep j)
  invFun c := ⟨fun i => c (H.owner i), by
    intro e he
    apply congrArg c
    exact Fin.ext (beq_iff_eq.mp ((List.all_eq_true.mp H.edge) e he))⟩
  left_inv c := Subtype.ext (funext fun i => (H.root_owner c i).symm)
  right_inv c := funext fun j => congrArg c (H.owner_rep j)

/-- Evaluate a port color by its component color in the mask numbering. -/
theorem chart_owner (c : Boundary es) (i : Fin n) : H.chart c (H.owner i) = c.val i :=
  (H.root_owner c i).symm

/-- The same checked forest numbers the actual quotient of ports, as well
as its functions into the two colors. -/
def quotient : Quot (fun i j => (i,j) ∈ es) ≃ Fin ps.length where
  toFun := Quot.lift H.owner (by
    intro i j hij
    exact Fin.ext (beq_iff_eq.mp ((List.all_eq_true.mp H.edge) (i,j) hij)))
  invFun j := Quot.mk _ (H.rep j)
  left_inv q := by
    induction q using Quot.ind with
    | _ i =>
      have hc := (constant_roots es (Quot.mk (fun i j => (i,j) ∈ es))).mpr
        (fun e he => Quot.sound he)
      exact (hc i _ (H.path i)).symm
  right_inv j := H.owner_rep j

theorem quotient_port (i : Fin n) : H.quotient (Quot.mk _ i) = H.owner i := rfl

end Specification

def partner {n : ℕ} (m : ℕ) (i : Fin n) : Fin n :=
  ⟨mate m i % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def edges (n : ℕ) (ms : List ℕ) : List (Fin n × Fin n) :=
  ms.flatMap fun m => (List.finRange n).map fun i => (i,partner m i)

theorem edge_iff {n : ℕ} (ms : List ℕ) (c : Fin n → Bool) :
    (∀ e ∈ edges n ms, c e.1 = c e.2) ↔ ∀ m ∈ ms, ∀ i, c (partner m i) = c i := by
  simp [edges,eq_comm]
  grind

end PortColors
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
