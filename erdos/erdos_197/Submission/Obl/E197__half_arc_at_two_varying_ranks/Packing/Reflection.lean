module

-- Adapted from the supplied Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/Reflection.lean.

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Order.Defs.LinearOrder

public section

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

private theorem compare_reverse {α : Type*} [LinearOrder α] (first second : α) :
    compare first second = (compare second first).swap :=
  Std.OrientedCmp.eq_swap

private theorem compare_eq_of_compare_ne {α : Type*} [LinearOrder α]
    {pivot first second third fourth : α}
    (hfirst : compare pivot first = compare pivot third)
    (hsecond : compare pivot second = compare pivot fourth)
    (hne : compare pivot first ≠ compare pivot second) :
    compare first second = compare third fourth ∧ compare first second ≠ .eq := by
  cases hfirstOrder : compare pivot first <;> cases hsecondOrder : compare pivot second <;>
    simp only [hfirstOrder, hsecondOrder] at hne
  all_goals try contradiction
  all_goals
    rw [hfirstOrder] at hfirst
    rw [hsecondOrder] at hsecond
    have hthirdOrder := hfirst.symm
    have hfourthOrder := hsecond.symm
    simp only [compare_lt_iff_lt, compare_eq_iff_eq, compare_gt_iff_gt]
      at hfirstOrder hsecondOrder hthirdOrder hfourthOrder
    first
    | have hleft : first < second := by grind
      have hright : third < fourth := by grind
      simp [compare_lt_iff_lt.mpr hleft, compare_lt_iff_lt.mpr hright]
    | have hleft : second < first := by grind
      have hright : fourth < third := by grind
      simp [compare_gt_iff_gt.mpr hleft, compare_gt_iff_gt.mpr hright]

private theorem compare_step_two_eq {α : Type*} [LinearOrder α] {seq : ℤ → α}
    {lower upper start : ℤ}
    (hreflect : ∀ center stride : ℤ, 0 < stride → lower ≤ center - stride →
      center + stride ≤ upper →
      compare (seq center) (seq (center - stride)) =
        compare (seq center) (seq (center + stride)))
    (hstart : lower ≤ start) (count : ℕ) (hend : start + 4 * count + 2 ≤ upper) :
    compare (seq start) (seq (start + 2)) =
      compare (seq (start + 4 * count)) (seq (start + 4 * count + 2)) := by
  induction count with
  | zero => simp
  | succ count ih =>
    let index : ℤ := start + 4 * count
    have hfirst := hreflect (index + 2) 2 (by omega) (by dsimp [index]; omega)
      (by dsimp [index]; omega)
    have hsecond := hreflect (index + 4) 2 (by omega) (by dsimp [index]; omega)
      (by dsimp [index]; omega)
    rw [show index + 2 - 2 = index by omega, show index + 2 + 2 = index + 4 by omega]
      at hfirst
    rw [show index + 4 - 2 = index + 2 by omega, show index + 4 + 2 = index + 6 by omega]
      at hsecond
    rw [ih (by omega), show start + 4 * (↑(count + 1) : ℤ) = index + 4 by dsimp [index]; omega,
      show index + 4 + 2 = index + 6 by omega]
    rw [compare_reverse (seq index) (seq (index + 2)), hfirst,
      compare_reverse (seq (index + 2)) (seq (index + 4)), hsecond, Ordering.swap_swap]

private theorem compare_add_odd_eq_compare_add_one {α : Type*} [LinearOrder α]
    {seq : ℤ → α} {lower upper center : ℤ}
    (hreflect : ∀ midpoint stride : ℤ, 0 < stride → lower ≤ midpoint - stride →
      midpoint + stride ≤ upper →
      compare (seq midpoint) (seq (midpoint - stride)) =
        compare (seq midpoint) (seq (midpoint + stride)))
    (half : ℕ) (hlower : lower ≤ center - (2 * half + 1))
    (hupper : center + (2 * half + 1) ≤ upper) :
    compare (seq center) (seq (center + (2 * half + 1))) =
      compare (seq center) (seq (center + 1)) := by
  induction half with
  | zero => simp
  | succ half ih =>
    let outer : ℤ := 2 * (↑(half + 1) : ℤ) + 1
    let inner : ℤ := 2 * (half : ℤ) + 1
    have hsteps : outer = inner + 2 := by dsimp [outer, inner]; omega
    change compare (seq center) (seq (center + outer)) = _
    rw [← ih (by change lower ≤ center - inner; change lower ≤ center - outer at hlower; omega)
      (by change center + inner ≤ upper; change center + outer ≤ upper at hupper; omega)]
    change lower ≤ center - outer at hlower
    change center + outer ≤ upper at hupper
    by_contra hne
    have houter := hreflect center outer (by dsimp [outer]; omega) hlower hupper
    have hinner := hreflect center inner (by dsimp [inner]; omega) (by omega) (by omega)
    rw [← houter, ← hinner] at hne
    obtain ⟨hcompare, hstrict⟩ := compare_eq_of_compare_ne houter hinner hne
    have hladder := compare_step_two_eq hreflect hlower (half + 1)
      (by dsimp [outer] at *; omega)
    rw [show center - outer + 2 = center - inner by omega,
      show center - outer + 4 * (↑(half + 1) : ℤ) = center + inner by
        dsimp [outer, inner]; omega,
      show center + inner + 2 = center + outer by omega] at hladder
    rw [compare_reverse (seq (center + inner)) (seq (center + outer)), ← hcompare] at hladder
    exact hstrict (by
      cases horder : compare (seq (center - outer)) (seq (center - inner)) <;>
        simp [horder, Ordering.swap] at hladder ⊢)

theorem compare_add_eq_compare_add_one_of_odd_of_reflection {α : Type*} [LinearOrder α]
    {seq : ℤ → α} {lower upper center radius : ℤ}
    (hreflect : ∀ midpoint stride : ℤ, 0 < stride → lower ≤ midpoint - stride →
      midpoint + stride ≤ upper →
      compare (seq midpoint) (seq (midpoint - stride)) =
        compare (seq midpoint) (seq (midpoint + stride)))
    (hodd : Odd radius) (hradius : 0 < radius) (hlower : lower ≤ center - radius)
    (hupper : center + radius ≤ upper) :
    compare (seq center) (seq (center + radius)) = compare (seq center) (seq (center + 1)) := by
  obtain ⟨half, rfl⟩ := hodd
  have hhalf : 0 ≤ half := by omega
  lift half to ℕ using hhalf
  exact compare_add_odd_eq_compare_add_one hreflect half hlower hupper

end Submission.Obl.E197__half_arc_at_two_varying_ranks
