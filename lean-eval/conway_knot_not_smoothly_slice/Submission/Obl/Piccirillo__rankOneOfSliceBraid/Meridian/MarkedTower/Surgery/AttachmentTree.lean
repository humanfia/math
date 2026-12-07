-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/AttachmentTree.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/AttachmentTree.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/AttachmentTree.lean.
import Mathlib

/-! The component carrying the prescribed boundary after reattaching all
the fillings of paired circles. Each nonroot piece has just one parent. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Function Set

noncomputable section

namespace AttachmentTree

variable {I : Type*} (parent : I → Option I)

def up : Option I → Option I
  | none => none
  | some i => parent i

def Reached (v : Option I) : Prop := ∃ n : ℕ, (up parent)^[n] v = none

theorem root_reached : Reached parent none := ⟨0,rfl⟩

theorem child_reached (i : I) (h : Reached parent (parent i)) : Reached parent (some i) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1,by rw [iterate_succ_apply]; exact hn⟩

/-- Number of attaching circles on the unique path back to the outside. -/
def depth (v : Option I) : ℕ := by
  classical
  exact if h : Reached parent v then Nat.find h else 0

theorem depth_of_reached (v : Option I) (h : Reached parent v) : depth parent v = Nat.find h :=
  dite_eq_left h

theorem depth_root : depth parent none = 0 :=
  (depth_of_reached parent _ (root_reached parent)).trans (Nat.le_zero.mp (Nat.find_min' _ rfl))

theorem depth_child (i : I) (h : Reached parent (parent i)) :
    depth parent (some i) = depth parent (parent i)+1 := by
  classical
  let hc := child_reached parent i h
  rw [depth_of_reached parent _ hc,depth_of_reached parent _ h]
  apply le_antisymm
  · exact Nat.find_min' hc (by rw [iterate_succ_apply]; exact Nat.find_spec h)
  · have back := Nat.find_spec hc
    cases n : Nat.find hc with
    | zero => rw [n] at back; contradiction
    | succ k =>
      rw [n,iterate_succ_apply] at back
      exact Nat.succ_le_succ (Nat.find_min' h back)

/-- The root component has finite depth even if other reattachments form
closed components. Definitions on a reached cap may recurse into every
cap directly sewn to it. -/
theorem from_children [Finite I] {P : Option I → Prop}
    (step : ∀ v, Reached parent v → (∀ i, parent i = v → P (some i)) → P v) :
    ∀ v, Reached parent v → P v := by
  classical
  let := Fintype.ofFinite I
  let bound := Finset.univ.sup (depth parent)
  have bounded (v : Option I) : depth parent v ≤ bound := Finset.le_sup (Finset.mem_univ v)
  suffices all : ∀ (n : ℕ) v, bound-depth parent v = n → Reached parent v → P v by
    exact fun v hv => all _ v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v rank reached
    apply step v reached
    intro i hp
    have prior : Reached parent (parent i) := hp ▸ reached
    have more := depth_child parent i prior
    rw [hp] at more
    have less : bound-depth parent (some i) < n := by have := bounded (some i); omega
    exact ih _ less _ rfl (child_reached parent i prior)

/-- A coordinate on any placed patch can be read in the root disk by
walking up its unique chain of attaching maps. -/
def advance {C : Option I → Type*} (attach : ∀ i, C (some i) → C (parent i)) :
    (v : (i : Option I) × C i) → (i : Option I) × C i
  | ⟨none,x⟩ => ⟨none,x⟩
  | ⟨some i,x⟩ => ⟨parent i,attach i x⟩

def position {X : Type*} {C : Option I → Type*} (point : ∀ v, C v → X)
    (attach : ∀ i, C (some i) → C (parent i)) (v : Option I) (x : C v) : X :=
  let z := (advance parent attach)^[depth parent v] ⟨v,x⟩
  point z.1 z.2

theorem position_root {X : Type*} {C : Option I → Type*} (point : ∀ v, C v → X)
    (attach : ∀ i, C (some i) → C (parent i)) (x : C none) :
    position parent point attach none x = point none x := by rw [position,depth_root]; rfl

theorem position_child {X : Type*} {C : Option I → Type*} (point : ∀ v, C v → X)
    (attach : ∀ i, C (some i) → C (parent i)) (i : I) (h : Reached parent (parent i)) (x : C (some i)) :
    position parent point attach (some i) x = position parent point attach (parent i) (attach i x) := by
  rw [position,depth_child parent i h,iterate_succ_apply]
  rfl

end AttachmentTree

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
