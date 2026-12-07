-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/FastPickup/Bits.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup.Certificate

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup

/-- The mask records a set of distinct directed edges in any cyclic order. -/
structure Valid (p : List ℕ) (bits : ℕ) : Prop where
  distinct : p.Nodup
  member : ∀ i, bits.testBit i = true ↔ i ∈ p

private theorem scan_sound {bits : ℕ} {xs : List ℕ} (h : scan bits xs = true) :
    xs.Nodup ∧ ∀ i ∈ xs, bits.testBit i = false := by
  induction xs generalizing bits with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨distinct,avoid⟩ := ih tail
    have a (i) (hi : i ∈ xs) : bits.testBit i = false ∧ (flag x).testBit i = false := by
      simpa only [Nat.testBit_or,Bool.or_eq_false_iff] using avoid i hi
    refine ⟨List.nodup_cons.mpr ⟨fun hx => ?_,distinct⟩,?_⟩
    · have nz := (a x hx).2
      simp [bit_flag.mpr (rfl : x = x)] at nz
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · simpa using no
      · exact (a i hi).1

theorem valid_of_test {p bits} (h : validTest p bits = true) : Valid p bits := by
  obtain ⟨hs,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain rfl := of_decide_eq_true hb
  exact ⟨(scan_sound hs).1,fun i => by simp [bit_mask,bit_flag]⟩

theorem Valid.rotate {p bits} (h : Valid p bits) (n : ℕ) : Valid (p.rotate n) bits :=
  ⟨((p.rotate_perm n).nodup_iff).mpr h.distinct,
    fun i => (h.member i).trans ((p.rotate_perm n).mem_iff.symm)⟩

theorem Valid.tail {x p bits} (h : Valid (x::p) bits) : Valid p (bits ^^^ flag x) := by
  obtain ⟨hx,hn⟩ := List.nodup_cons.mp h.distinct
  refine ⟨hn,fun i => ?_⟩
  rw [Nat.testBit_xor]
  by_cases hi : x = i
  · subst i
    simp [bit_flag.mpr (rfl : x = x),(h.member x).mpr (List.mem_cons_self ..),hx]
  · have hf : (flag x).testBit i = false := Bool.eq_false_iff.mpr (fun hh => hi (bit_flag.mp hh))
    simp [hf,h.member,List.mem_cons,Ne.symm hi]

theorem Valid.cons {p bits} (h : Valid p bits) (x : ℕ) (fresh : bits.testBit x = false) :
    Valid (x::p) (bits ||| flag x) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hx => ?_,h.distinct⟩,fun i => ?_⟩
  · have ht := (h.member x).mpr hx
    rw [fresh] at ht
    contradiction
  · rw [Nat.testBit_or,Bool.or_eq_true,h.member i,bit_flag,List.mem_cons]
    exact or_comm.trans (or_congr eq_comm Iff.rfl)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup
