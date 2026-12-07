-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/CompanionFrontiers.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut

/- Numerical data use the published crossing order and quadrilaterals of
o145/x0319, issue/disk-computation at 989b770. The endpoint bijection and all
frontier lists are verified against the frozen braid. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

abbrev Corner := Crossing braid × Fin 4

def arcAt (p : Corner) : BraidArc := port p.1 p.2
def outgoing (p : Corner) : Bool := p.2.val % 2 == 1

private def incomingTable : Array ℕ := #[
  2, 0, 6, 4, 10, 8, 12, 14, 16, 18, 20, 22, 26, 24, 30, 28,
  34, 32, 36, 38, 40, 42, 46, 44, 50, 48, 54, 52, 56, 58, 60, 62,
  64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94,
  96, 98, 102, 100, 106, 104, 110, 108, 114, 112, 118, 116, 120, 122, 124, 126,
  128, 130, 132, 134, 138, 136, 142, 140, 146, 144, 150, 148, 154, 152, 156, 158,
  160, 162, 166, 164, 168, 170, 172, 174, 178, 176, 182, 180, 186, 184, 188, 190,
  192, 194, 198, 196, 200, 202, 206, 204, 210, 208, 214, 212, 218, 216, 222, 220,
  226, 224, 230, 228, 234, 232, 238, 236, 242, 240, 246, 244]

private def outgoingTable : Array ℕ := #[
  247, 231, 3, 219, 7, 187, 245, 1, 237, 15, 233, 19, 197, 23, 27, 21,
  31, 17, 29, 33, 25, 39, 165, 43, 47, 41, 51, 37, 49, 53, 45, 59,
  61, 57, 5, 9, 13, 71, 35, 75, 55, 79, 73, 69, 77, 87, 81, 91,
  83, 95, 65, 99, 103, 97, 107, 93, 111, 89, 115, 85, 113, 117, 109, 123,
  105, 127, 101, 131, 67, 135, 139, 133, 143, 129, 147, 125, 151, 121, 149, 153,
  145, 159, 63, 137, 119, 11, 155, 171, 157, 175, 179, 173, 183, 169, 181, 185,
  177, 191, 167, 141, 199, 163, 201, 161, 207, 195, 211, 193, 215, 189, 205, 209,
  223, 213, 227, 217, 203, 221, 235, 225, 239, 229, 241, 243]


def endpoint (a : BraidArc) (out : Bool) : Corner :=
  let x := (if out then outgoingTable else incomingTable).getD (code a) 0
  (⟨(x / 4) % 62,Nat.mod_lt _ (by decide)⟩,⟨x % 4,Nat.mod_lt _ (by decide)⟩)

theorem endpoint_arc : ∀ p, endpoint (arcAt p) (outgoing p) = p := by decide +kernel

theorem arc_endpoint : ∀ a o, arcAt (endpoint a o) = a ∧ outgoing (endpoint a o) = o := by
  decide +kernel

/-- The two ends of each of the 124 arc labels are exactly the 248
four-port occurrences that appear while processing the crossings. -/
def cornerEquiv : Corner ≃ BraidArc × Bool where
  toFun p := (arcAt p,outgoing p)
  invFun p := endpoint p.1 p.2
  left_inv := endpoint_arc
  right_inv p := Prod.ext (arc_endpoint p.1 p.2).1 (arc_endpoint p.1 p.2).2

theorem port_injective : ∀ (j : Crossing braid) (i k : Fin 4), port j i = port j k → i = k := by
  decide +kernel

def cell (right : Bool) (i : Fin 31) := if right then rightCrossing i else leftCrossing i

def position (right : Bool) (j : Crossing braid) : ℕ :=
  let k := (scanOrder.symm j).val
  if right then 61 - k else k

theorem position_cell : ∀ right i, position right (cell right i) = i.val := by decide +kernel

theorem position_injective (right : Bool) : Function.Injective (position right) := by
  intro a b h
  have H : ∀ (r : Bool) (i j : Crossing braid),
      position r i = position r j → i = j := by decide +kernel
  exact H right a b h

def visited (right : Bool) (n : ℕ) (j : Crossing braid) : Bool := decide (position right j < n)

def touched (right : Bool) (n : ℕ) (a : BraidArc) : Bool :=
  visited right n (endpoint a false).1 || visited right n (endpoint a true).1

def exposed (right : Bool) (n : ℕ) (a : BraidArc) : Bool :=
  xor (visited right n (endpoint a false).1) (visited right n (endpoint a true).1)

theorem touched_iff (right : Bool) (n : ℕ) (a : BraidArc) :
    touched right n a = true ↔
      ∃ j : Crossing braid, visited right n j = true ∧ ∃ k : Fin 4, port j k = a := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨_,h,(endpoint a false).2,(arc_endpoint a false).1⟩
    · exact ⟨_,h,(endpoint a true).2,(arc_endpoint a true).1⟩
  · rintro ⟨j,h,k,rfl⟩
    have e := congrArg Prod.fst (endpoint_arc (j,k))
    cases h' : outgoing (j,k) <;> rw [h'] at e
    · exact Bool.or_eq_true_iff.mpr (Or.inl (e ▸ h))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (e ▸ h))

theorem visited_next (right : Bool) (i : Fin 31) (j : Crossing braid) :
    visited right (i.val + 1) j = true ↔ visited right i.val j = true ∨ j = cell right i := by
  simp only [visited,decide_eq_true_eq]
  rw [← (position_injective right).eq_iff,position_cell]
  omega

theorem touched_next (right : Bool) (i : Fin 31) (a : BraidArc) :
    touched right (i.val + 1) a = true ↔
      touched right i.val a = true ∨ ∃ k : Fin 4, port (cell right i) k = a := by
  rw [touched_iff,touched_iff]
  constructor
  · rintro ⟨j,h,k,hk⟩
    rcases (visited_next right i j).mp h with h | rfl
    · exact Or.inl ⟨j,h,k,hk⟩
    · exact Or.inr ⟨k,hk⟩
  · rintro (⟨j,h,k,hk⟩ | ⟨k,hk⟩)
    · exact ⟨j,(visited_next right i j).mpr (Or.inl h),k,hk⟩
    · exact ⟨_,(visited_next right i _).mpr (Or.inr rfl),k,hk⟩

theorem touched_terminal : ∀ right a, touched right 31 a = if right then inRight a else inLeft a := by
  decide +kernel

theorem visited_terminal : ∀ right j, visited right 31 j = if right then !firstHalf j else firstHalf j := by
  decide +kernel

private def leftTable : Array (List ℕ) := #[
  [],
  [120, 121, 122, 123],
  [0, 6, 120, 121],
  [1, 2, 6, 7, 120, 121],
  [1, 2, 9, 36, 120, 121],
  [2, 9, 36, 114, 115, 120],
  [3, 4, 9, 34, 36, 114, 115, 120],
  [4, 9, 34, 36, 108, 109, 114, 120],
  [4, 9, 34, 37, 39, 42, 108, 109, 114, 120],
  [4, 9, 35, 39, 42, 43, 108, 109, 114, 120],
  [5, 9, 39, 42, 43, 85, 108, 109, 114, 120],
  [5, 9, 39, 45, 59, 85, 108, 109, 114, 120],
  [9, 39, 45, 59, 85, 92, 93, 95, 108, 109, 114, 120],
  [9, 39, 45, 59, 85, 92, 93, 94, 97, 108, 114, 120],
  [9, 39, 45, 59, 85, 90, 91, 93, 97, 108, 114, 120],
  [9, 39, 45, 59, 84, 87, 90, 91, 97, 108, 114, 120],
  [9, 39, 45, 59, 84, 86, 89, 90, 97, 108, 114, 120],
  [9, 39, 45, 59, 84, 86, 88, 96, 97, 108, 114, 120],
  [9, 39, 45, 59, 84, 86, 88, 105, 107, 108, 114, 120],
  [9, 39, 45, 59, 84, 86, 88, 105, 106, 113, 114, 120],
  [9, 39, 45, 59, 84, 86, 88, 104, 111, 113, 114, 120],
  [9, 39, 45, 59, 84, 86, 88, 104, 111, 112, 119, 120],
  [9, 39, 45, 59, 84, 86, 88, 104, 110, 117, 119, 120],
  [9, 39, 45, 59, 84, 86, 88, 102, 103, 117, 119, 120],
  [8, 9, 39, 45, 59, 84, 86, 88, 102, 103, 117, 118],
  [8, 9, 10, 39, 45, 59, 84, 86, 88, 102, 103, 116],
  [8, 9, 10, 39, 45, 59, 84, 86, 88, 100, 101, 103],
  [8, 9, 10, 39, 45, 59, 80, 81, 84, 86, 88, 100],
  [8, 9, 10, 39, 45, 59, 78, 79, 80, 84, 86, 100],
  [8, 9, 10, 39, 45, 59, 76, 77, 78, 80, 84, 100],
  [8, 9, 10, 39, 45, 59, 74, 75, 77, 80, 84, 100],
  [8, 9, 10, 39, 45, 58, 61, 74, 75, 77, 80, 100]]

private def rightTable : Array (List ℕ) := #[
  [],
  [28, 29, 31, 33],
  [28, 29, 31, 32, 50, 68],
  [28, 29, 30, 50, 68, 82],
  [28, 29, 30, 50, 69, 70, 82, 83],
  [22, 28, 29, 30, 50, 69, 70, 98],
  [23, 24, 28, 29, 50, 69, 70, 98],
  [23, 25, 26, 29, 50, 69, 70, 98],
  [23, 25, 27, 40, 50, 69, 70, 98],
  [20, 21, 27, 40, 50, 69, 70, 98],
  [18, 19, 20, 40, 50, 69, 70, 98],
  [12, 18, 19, 20, 40, 50, 69, 70, 99, 100],
  [13, 14, 18, 19, 40, 50, 69, 70, 99, 100],
  [13, 15, 16, 19, 40, 50, 69, 70, 99, 100],
  [13, 15, 17, 38, 40, 50, 69, 70, 99, 100],
  [10, 11, 17, 38, 40, 50, 69, 70, 99, 100],
  [10, 11, 17, 38, 40, 50, 69, 71, 72, 100],
  [8, 9, 10, 38, 40, 50, 69, 71, 72, 100],
  [8, 9, 10, 38, 40, 50, 66, 67, 72, 100],
  [8, 9, 10, 38, 40, 51, 52, 67, 72, 100],
  [8, 9, 10, 38, 40, 51, 52, 64, 65, 72, 73, 100],
  [8, 9, 10, 38, 40, 51, 53, 54, 65, 72, 73, 100],
  [8, 9, 10, 38, 40, 51, 53, 54, 65, 74, 80, 100],
  [8, 9, 10, 38, 40, 48, 49, 54, 65, 74, 80, 100],
  [8, 9, 10, 38, 41, 46, 49, 54, 65, 74, 80, 100],
  [8, 9, 10, 38, 41, 47, 54, 55, 65, 74, 80, 100],
  [8, 9, 10, 39, 44, 47, 54, 55, 65, 74, 80, 100],
  [8, 9, 10, 39, 44, 47, 56, 62, 65, 74, 80, 100],
  [8, 9, 10, 39, 44, 47, 56, 63, 74, 75, 80, 100],
  [8, 9, 10, 39, 45, 56, 57, 63, 74, 75, 80, 100],
  [8, 9, 10, 39, 45, 58, 60, 63, 74, 75, 80, 100],
  [8, 9, 10, 39, 45, 58, 61, 74, 75, 77, 80, 100]]


/-- The sorted boundary arc IDs after exactly n crossings on a disk. -/
def frontier (right : Bool) (n : Fin 32) : List ℕ :=
  (if right then rightTable else leftTable).getD n.val []

def keys (right : Bool) (i : Fin 31) : List ℕ :=
  frontier right i.castSucc ++ List.ofFn (fun k : Fin 4 => code (port (cell right i) k))

theorem mem_frontier : ∀ right (n : Fin 32) (a : BraidArc), CompanionCut.code a ∈ frontier right n ↔ exposed right n.val a = true := by
  decide +kernel

theorem sorted_frontier : ∀ right n, (frontier right n).Pairwise (· < ·) := by decide +kernel

theorem size_frontier : ∀ right n, (frontier right n).length ≤ 14 := by decide +kernel

theorem frontier_next : ∀ right i, frontier right i.succ =
    ((keys right i).filter fun a => (keys right i).count a == 1).mergeSort := by
  simp_rw [List.mergeSort_eq_insertionSort (· ≤ ·)]
  decide +kernel

theorem starting_frontier : ∀ right, frontier right 0 = [] := by decide +kernel

theorem ending_frontier : ∀ right, frontier right 31 =
    List.ofFn (fun i : Fin 12 => code (seam i)) := by decide +kernel

theorem decode_code : ∀ a : BraidArc, decode (CompanionCut.code a) = a := by decide +kernel

theorem code_decode : ∀ n : Fin 124, CompanionCut.code (decode n.val) = n.val := by decide +kernel

theorem frontier_lt : ∀ right n, (frontier right n).all (· < 124) = true := by decide +kernel

/-- The local corners that attach to the preceding patch are precisely the
old boundary keys occurring a second time in the enlarged list. -/
theorem attaches_at_frontier : ∀ right i k, touched right i.val (port (cell right i) k) =
    decide (CompanionCut.code (port (cell right i) k) ∈ frontier right i.castSucc) := by decide +kernel

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers
