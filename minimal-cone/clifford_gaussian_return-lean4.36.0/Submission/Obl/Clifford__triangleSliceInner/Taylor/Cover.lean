-- Adapted from LOT o022, x0063 commit 1efa3d2, Clifford__angularGaussian/Taylor/Cover.lean
import Submission.Obl.Clifford__triangleSliceInner.Taylor.Center
import Submission.Obl.Clifford__triangleSliceInner.Taylor.Tiles

/-! # From rectangular tests to positivity on an entire cell

The evaluator is an argument of the cover theorem. Its last input
contains suggested shear coefficients and is allowed to be ignored. -/

open Set
open Submission.Lib.CliffordPacked (Point)
open Submission.Lib.CliffordSliceSchur (ratio)
open Submission.Lib.CliffordRanges (arg)
open Submission.Obl.Clifford__triangleSliceInner.Road (Cell Frame Interior)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__triangleSliceInner.Taylor

abbrev Test := Frame → M → M → M → M → M → M → ℤ × ℤ → Bool

def Valid (test : Test) : Prop :=
  ∀ {F : Frame} {P : Point} {X R Z B A C : M} {x r z b a c : ℝ} {q : ℤ × ℤ},
    X.Has P x → R.Has P r → Z.Has P z → B.Has P b → A.Has P a → C.Has P c →
    0 ≤ Submission.Lib.CliffordSliceDual.e z → test F X R Z B A C q →
    ∃ U V : ℝ, (F.reduced x r z b a c (ratio z b a c) U V).Pos

def boxTest (test : Test) (F : Frame) (c : Cell) (l u i j : ℕ) (q : ℤ × ℤ) :=
  let t := radial l u
  let z := height i j
  let r := recover t
  let s := enclose t z
  test F (axisModel c r) r z s.b s.a s.c q

def pass (test : Test) (F : Frame) (c : Cell) (m : Mesh) : Bool :=
  covers c m.1 m.2.1 &&
    strips (fun l u => strips (boxTest test F c l u) D 0) m.2.1 m.1 m.2.2

theorem interior_of_pass {test : Test} (hv : Valid test)
    {F : Frame} {c : Cell} (m : Mesh) (h : pass test F c m) : Interior F c := by
  intro r hr hr0 hr1 z hz b a y hb ha hy
  obtain ⟨he,hs⟩ := Bool.and_eq_true _ _ |>.mp h
  have ht := covers_spec he hr
  have hz' : z ∈ Ico (atCoord 0) (atCoord D) := by
    simpa only [atCoord,Nat.cast_zero,zero_div,div_self D_pos.ne',mem_Ico] using
      (show 0 ≤ z ∧ z < 1 from ⟨hz.1.le,hz.2⟩)
  obtain ⟨l,u,L,hl,ht'⟩ := strips_cover hs ht
  obtain ⟨i,j,q,hq,hz''⟩ := strips_cover hl hz'
  obtain ⟨P,hT,hZ⟩ := point_of_mem ht' hz''
  obtain ⟨hB,hA,hC⟩ := enclose_has hr0 hT hZ hb ha hy
  have hR := recover_has hT ⟨hr0.le,hr1.le⟩
  exact hv (axis_has hR hr) hR hZ hB hA hC (sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)) hq

end Submission.Obl.Clifford__triangleSliceInner.Taylor
