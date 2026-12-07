import Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.Marked
import Submission.Obl.Piccirillo__leeFusionRetraction.Oriented
import Submission.Obl.Piccirillo__leeRankStabilization.Close

namespace Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

open Submission.Lib BraidLee SparseLeePairing LeeExtremal
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
open Submission.Obl.Piccirillo__leeFusionRetraction (vertical vertical_degree)
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing (totalRows)
open scoped Classical

variable {b : KnotBraid}

theorem range_ofFn (n : ℕ) : List.range n = List.ofFn (Fin.val : Fin n → ℕ) := by
  apply List.ext_getElem <;> simp

private theorem character_labels (a : Enhancement b) (o : Bool) :
    (character b.strands (shape a.1) o (labels a) : ℚ) =
    LeeMovieRank.character o (fun k => a.2 (circleOf a.1 (⟨0,word_pos b⟩,k))) := by
  have h (i : Fin b.strands) :
      (labels a).getD ((shape a.1).component.getD i.val 0) false =
        a.2 (circleOf a.1 (⟨0,word_pos b⟩,i)) := by
    have hi := component_node a.1 (⟨0,word_pos b⟩,i)
    simp only [address, Nat.zero_mul, Nat.zero_add] at hi
    rw [hi, labels_at]
  unfold character LeeMovieRank.character
  rw [range_ofFn, List.countP_ofFn]
  simp only [h, Int.cast_ite, Int.cast_one, Int.cast_neg]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one, neg_one_pow_eq_ite, Nat.even_iff]
  simp only [Bool.and_comm]

def readKey (b : KnotBraid) (o : Bool) (k : Key) : ℤ :=
  if k.1 = orientedMask b then character b.strands (layout b k.1) o k.2 else 0

theorem read_key (a : Enhancement b) (o : Bool) :
    (readKey b o (key a) : ℚ) = orientationRow b o a := by
  have he : Nat.ofBits a.1 = orientedMask b ↔ a.1 = vertical b := by
    change Nat.ofBits a.1 = Nat.ofBits (vertical b) ↔ _
    exact ⟨fun h => by simpa only [bits_ofBits] using congrArg (bits b) h, congrArg Nat.ofBits⟩
  change ((if Nat.ofBits a.1 = orientedMask b then _ else 0 : ℤ) : ℚ) =
    if a.1 = vertical b then LeeMovieRank.character o (fun k => a.2 (circleOf a.1 (⟨0,word_pos b⟩,k))) else 0
  by_cases hv : a.1 = vertical b
  · simpa only [ite_eq_left hv, ite_eq_left (he.mpr hv), key, layout_eq_shape] using
      character_labels a o
  · simp only [ite_eq_right hv, ite_eq_right (he.not.mpr hv), Int.cast_zero]

/-- The mask range enumerates every labeling exactly once, in checker order. -/
def labelMasks (s : Resolution b) : Fin (2 ^ (shape s).count) ≃ (Circle s → Bool) where
  toFun i c := i.val.testBit (circleIndex s c).val
  invFun l := ⟨Nat.ofBits (fun i => l ((circleIndex s).symm i)), Nat.ofBits_lt_two_pow _⟩
  left_inv i := by
    apply Fin.ext
    simp only [Equiv.apply_symm_apply, Nat.ofBits_testBit]
    exact Nat.mod_eq_of_lt i.isLt
  right_inv l := by
    funext c
    simp [Nat.testBit_ofBits_lt, (circleIndex s c).isLt]

def verticalEntries (b : KnotBraid) (o : Bool) : Entries b :=
  let s := vertical b
  (List.finRange (2 ^ (shape s).count)).map fun i =>
    let a : Enhancement b := ⟨s, labelMasks s i⟩
    (a, readKey b o (key a))

theorem encode_vertical (b : KnotBraid) (o : Bool) :
    encode (verticalEntries b o) = orientation b o := by
  let s := vertical b
  have hm : orientedMask b = Nat.ofBits s := rfl
  have hls (i : Fin (2 ^ (shape s).count)) :
      labels (b := b) ⟨s,labelMasks s i⟩ = (List.range (shape s).count).map i.val.testBit := by
    rw [range_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext k
    simp [labelMasks]
    rfl
  simp only [verticalEntries, encode, List.map_map, orientation, hm, layout_eq_shape]
  change (List.finRange _).map _ = (List.range (2 ^ (shape s).count)).map _
  rw [range_ofFn (2 ^ (shape s).count), List.ofFn_eq_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, readKey, key, hm, ite_true, layout_eq_shape, s] at *
  rw [hls]

theorem supported_vertical (o low d : Bool) (h : low ≠ d) :
    Supported (verticalEntries b o) low d := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨vertical_degree b _, fun e => (h e).elim⟩

noncomputable section

local instance (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

theorem evaluate_vertical (o : Bool) (f : Enhancement b → ℚ) :
    evaluate (verticalEntries b o) f = ∑ a : Enhancement b, orientationRow b o a * f a := by
  let s := vertical b
  have hz (r : Resolution b) (hr : r ≠ s) (l : Circle r → Bool) :
      orientationRow b o ⟨r,l⟩ = 0 := by
    exact ite_eq_right hr
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · rw [← (labelMasks s).sum_comp (fun l => orientationRow b o ⟨s,l⟩ * f ⟨s,l⟩),
      Fin.sum_univ_def]
    simp only [evaluate, verticalEntries, List.map_map, Function.comp_def, read_key, s]
  · exact fun r _ hr => Finset.sum_eq_zero (fun l _ => by rw [hz r hr l, zero_mul])
  · simp

open Submission.Obl.Piccirillo__leeRankStabilization (State cut_closed Cube closedStates
  closed_entry coeffAt entry row row_boundary) in
theorem closed_vertical (o d : Bool) : Closed (verticalEntries b o) d := by
  intro z
  let D := diagram b
  let h : 0 < D.word.length := word_pos b
  let e : State D ≃ Enhancement b := closedStates (d := D) h
  let : Fintype (State D) := Fintype.ofFinite _
  have r (x : State D) : orientationRow b o (e x) = row o x :=
    congrFun (congrFun (congrArg Cube.R (cut_closed h)) o) x
  obtain ⟨y,rfl⟩ := e.surjective z
  rw [evaluate_vertical, ← e.sum_comp (fun a => orientationRow b o a * edge d (e y) a)]
  have hd : D.Valid := ⟨RibbonBoundary.strands_pos b, b.valid⟩
  have c (x : State D) : edge d (e y) (e x) = coeffAt entry (!d) x y := by
    cases d
    · exact closed_entry h x y
    · exact closed_entry h y x
  simp_rw [r, c]
  exact row_boundary hd o (!d) y

end
end Submission.Obl.Piccirillo__sparsePairingOfExtremalChain
