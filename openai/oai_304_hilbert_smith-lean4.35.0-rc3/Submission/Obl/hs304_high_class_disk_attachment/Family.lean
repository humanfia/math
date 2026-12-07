import Submission.Obl.hs304_high_class_disk_attachment.Killing

/-!
# The small family of disks used to kill all high classes

There is one cell for every based cubical loop of every required dimension.
The index uses actual loops, so the construction needs no choice of class
representatives.
-/

namespace Submission.Obl.hs304_high_class_disk_attachment

open scoped Topology

noncomputable section

/-- All the based loops in the degrees to be killed. -/
abbrev KillingCell (X : TopCat.{0}) (r : ℕ) :=
  Σ i : {i : ℕ // r < i}, Σ x : X, GenLoop (Fin (i.val + 2)) X x

/-- A loop of dimension `i+2` receives a disk of dimension `i+3`. -/
def killingDimension (X : TopCat.{0}) (r : ℕ) (e : KillingCell X r) :
    {d : ℕ // r + 4 ≤ d} :=
  ⟨e.1.val + 3, by have := e.1.property; omega⟩

/-- The boundary attaching map for each killing disk. -/
def killingAttachingMap (X : TopCat.{0}) (r : ℕ) (e : KillingCell X r) :
    C(TopCat.diskBoundary.{0} (killingDimension X r e).val, X) :=
  loopBoundaryMap (by omega : 0 < e.1.val + 2) e.2.2

/-- Any simultaneous extensions of this family kill every high source class. -/
theorem killsHigh_of_characteristic_maps (X Y : TopCat.{0}) (r : ℕ) (f : C(X, Y))
    (c : ∀ e : KillingCell X r, C(TopCat.disk.{0} (killingDimension X r e).val, Y))
    (hc : ∀ (e : KillingCell X r) (z : TopCat.diskBoundary.{0} (killingDimension X r e).val),
      c e (TopCat.diskBoundaryInclusion (killingDimension X r e).val z) =
        f (killingAttachingMap X r e z)) :
    ∀ (x : X) (i : ℕ), r < i → ∀ a : HomotopyGroup.Pi (i + 2) X x,
      Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x f a = 1 := by
  intro x i hi a
  induction a using Quotient.inductionOn with
  | h p =>
    let e : KillingCell X r := ⟨⟨i, hi⟩, x, p⟩
    apply inducedMapHom_eq_one_of_disk_extension i p f (c e)
    ext z
    exact hc e z

end

end Submission.Obl.hs304_high_class_disk_attachment
