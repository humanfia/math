-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskLayoutGeometry.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionAttachment

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionAttachment Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable (r : Bool) (n : Fin 32)

def frontKey (k : Fin (frontier r n).length) := (frontier r n).get k

theorem frontKey_lt (k : Fin (frontier r n).length) : frontKey r n k < 124 := by
  have h := List.all_eq_true.mp (frontier_lt r n) (frontKey r n k) (List.get_mem _ k)
  exact of_decide_eq_true h

theorem frontKey_inj : Function.Injective (frontKey r n) :=
  List.nodup_iff_injective_get.mp ((sorted_frontier r n).imp Nat.ne_of_lt)

def frontArc (k : Fin (frontier r n).length) := decode (frontKey r n k)

theorem frontArc_code (k : Fin (frontier r n).length) : CompanionCut.code (frontArc r n k) = frontKey r n k :=
  code_decode ⟨_,frontKey_lt r n k⟩

theorem frontArc_exposed (k : Fin (frontier r n).length) : exposed r n.val (frontArc r n k) = true := by
  apply (mem_frontier r n _).mp
  rw [frontArc_code]
  exact List.get_mem _ k

theorem exposed_touched (a : BraidArc) (h : exposed r n.val a = true) : touched r n.val a = true := by
  unfold exposed at h
  unfold touched
  cases hl : visited r n.val (endpoint a false).1 <;> cases hr : visited r n.val (endpoint a true).1 <;>
    simp_all

def boundaryPoint (k : Fin (frontier r n).length) : Arc r n.val :=
  ⟨frontArc r n k,exposed_touched r n _ (frontArc_exposed r n k)⟩

def boundaryCircle (s : Resolution braid) (k : Fin (frontier r n).length) : Parts s r n.val :=
  Quot.mk _ (boundaryPoint r n k)

/-- Every open endpoint in an actual partial resolution occurs exactly once
in its sorted boundary list. -/
def boundaryEquiv : Fin (frontier r n).length ≃ {a : BraidArc // exposed r n.val a = true} where
  toFun k := ⟨frontArc r n k,frontArc_exposed r n k⟩
  invFun a := ⟨(frontier r n).idxOf (CompanionCut.code a.val),
    List.idxOf_lt_length_iff.mpr ((mem_frontier r n _).mpr a.property)⟩
  left_inv k := by
    apply Fin.ext
    change (frontier r n).idxOf (CompanionCut.code (frontArc r n k)) = k.val
    rw [frontArc_code]
    exact List.get_idxOf ((sorted_frontier r n).imp Nat.ne_of_lt) k
  right_inv a := by
    apply Subtype.ext
    change decode ((frontier r n).get ⟨(frontier r n).idxOf (CompanionCut.code a.val),_⟩) = a.val
    rw [List.get_eq_getElem,List.getElem_idxOf]
    exact decode_code a.val

variable (i : Fin 31)

def key (j : Fin (Size (layout r i))) : ℕ := (keys r i).getD j.val 0

theorem wire_bounded : ∀ r i (j : Fin (Size (layout r i))), wireAt (layout r i) j.val < Size (layout r i) := by
  decide +kernel

theorem output_bounded : ∀ r i (k : Fin (layout r i).after), outputAt (layout r i) k.val < Size (layout r i) := by
  decide +kernel

def wire (j : Fin (Size (layout r i))) : Fin (Size (layout r i)) := ⟨_,wire_bounded r i j⟩
def output (k : Fin (layout r i).after) : Fin (Size (layout r i)) := ⟨_,output_bounded r i k⟩

theorem wire_involution : ∀ r i j, wire r i (wire r i j) = j := by decide +kernel

theorem wire_key : ∀ r i j, key r i (wire r i j) = key r i j := by decide +kernel

theorem key_eq : ∀ r i j k, key r i j = key r i k ↔ j = k ∨ wire r i j = k := by decide +kernel

theorem out_key : ∀ r i k, key r i (output r i k) = frontKey r i.succ k := by
  change ∀ (r : Bool) (i : Fin 31) (k : Fin (frontier r i.succ).length), _ = _
  decide +kernel

theorem old_key : ∀ r i k, key r i (old (layout r i) k) = frontKey r i.castSucc k := by
  change ∀ (r : Bool) (i : Fin 31) (k : Fin (frontier r i.castSucc).length), _ = _
  decide +kernel

theorem corner_key : ∀ r i k, key r i (corner (layout r i) k) = CompanionCut.code (port (cell r i) k) := by
  decide +kernel

theorem out_wire : ∀ r i k, wire r i (output r i k) = output r i k := by decide +kernel

theorem max_boundary : ∀ r n, (frontier r n).length ≤ 12 := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry
