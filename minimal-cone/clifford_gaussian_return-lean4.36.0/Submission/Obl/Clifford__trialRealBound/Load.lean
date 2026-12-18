-- Adapted from o046 x0136:371041e, Clifford__stripDescent/Load.lean
import Submission.Obl.Clifford__trialRealBound.Input
import Submission.Obl.Clifford__trialRealBound.Packed

/-! # Verify compression and grid sizes for the six input arrays -/
open Set
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Packed
open Rounded Tensor Pack Compute Series

def o : Rows := [[(bit 248:ℤ)]]
def c : Rows := [[5*(bit 243:ℤ)]]
def d : Rows := [[3*(bit 247:ℤ)]]
def sRow : Rows := [[(bit 247:ℤ),(bit 246:ℤ)]]
def xRow : Rows := [[(bit 247:ℤ)],[(bit 246:ℤ)]]

/- Keep each conversion within a single block of the growth certificate,
so reduction can release the intermediate natural numbers after each block. -/
open Repair.High (originals0 originals1 originals2 originals3 originals4 originals5
  originals6 originals7)

private theorem rows0 : originals0.map radial = (source.drop 0).take 15 := by
  decide +kernel

private theorem rows1 : originals1.map radial = (source.drop 15).take 15 := by
  decide +kernel

private theorem rows2 : originals2.map radial = (source.drop 30).take 15 := by
  decide +kernel

private theorem rows3 : originals3.map radial = (source.drop 45).take 15 := by
  decide +kernel

private theorem rows4 : originals4.map radial = (source.drop 60).take 15 := by
  decide +kernel

private theorem rows5 : originals5.map radial = (source.drop 75).take 15 := by
  decide +kernel

private theorem rows6 : originals6.map radial = (source.drop 90).take 15 := by
  decide +kernel

private theorem rows7 : originals7.map radial = (source.drop 105).take 15 := by
  decide +kernel

theorem saved : Fast.inputs g input = source := by
  rw [Fast.inputs, ← radial_input, Repair.High.grouped]
  simp only [List.map_append, rows0, rows1, rows2, rows3, rows4, rows5, rows6, rows7]
  rfl

theorem basics :
    (fits g cap o ∧ inspect g cap o 0 0 ∧ code g 0 0 o = one (bit 248)) ∧
    (fits g cap c ∧ inspect g cap c 0 0 ∧ code g 0 0 c = one (5*(bit 243:ℤ))) ∧
    (fits g cap d ∧ inspect g cap d 0 0 ∧ code g 0 0 d = one (3*(bit 247:ℤ))) ∧
    (fits g cap sRow ∧ inspect g cap sRow 0 0 ∧ code g 0 0 sRow = axis 1) ∧
    (fits g cap xRow ∧ inspect g cap xRow 0 0 ∧ code g 0 0 xRow = axis g.width) := by
  decide +kernel

def ready (i j : ℕ) : Bool :=
  decide (diffSize g.m i cap < bit (g.b+1)) &&
  decide (g.k ≤ g.b) && decide (height g cap i j < bit g.b) &&
  check g.b ((2*g.n+1)*g.width) g.k (raw i j)

theorem rad_ready : ready 0 0 ∧ ready 1 0 ∧ ready 2 0 := by decide +kernel

theorem ang_ready : ready 0 1 ∧ ready 0 2 ∧ ready 1 1 := by decide +kernel

theorem loads {i j : ℕ} (h : ready i j) :
    inspect g cap input i j ∧ code g i j input = raw i j := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,bit_eq (g.b+1)] at h
  have he : code g i j input = raw i j := by
    rw [raw,←saved,Fast.packed_eq fits_input (by decide +kernel) h.1.1.1, code_eq fits_input]
  refine ⟨?_,he⟩
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,he]
  exact ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩

end Submission.Obl.Clifford__trialRealBound.Packed
